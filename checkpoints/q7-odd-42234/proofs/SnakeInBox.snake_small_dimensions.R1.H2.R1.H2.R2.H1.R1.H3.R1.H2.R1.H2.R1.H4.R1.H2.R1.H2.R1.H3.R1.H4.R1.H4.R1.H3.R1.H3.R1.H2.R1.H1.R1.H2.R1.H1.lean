import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2437894 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3178833) (lf 548869) (lf 548869)) (lf 102816082649251) (lf 1646665) (lf 1071984270166769830)) (node (node (lf 139273) (lf 10201735192) (lf 139273) (lf 139273)) (lf 31339638464533) (lf 14027448519) (lf 132507057873101)) (node (node (lf 102814874558611) (lf 102266661453876) (lf 102814874558611) (lf 102814874558611)) (lf 855787295844155546) (lf 1794139) (lf 132507192074449)) (node (node (lf 1351717) (lf 15704342612) (lf 1351717) (lf 1351717)) (lf 9371806279240076607646) (lf 1843297) (lf 17249050845))) (node (node (node (lf 565253) (lf 12214255621) (lf 565253) (lf 565253)) (lf 15906250925) (lf 128107132035269) (lf 7047258153)) (node (node (lf 46732801122323) (lf 14630469649) (lf 46732801122323) (lf 46732801122323)) (lf 105015777091735) (lf 114912858317001) (lf 8855504637150434525356)) (node (node (lf 12684861595) (lf 12214501430) (lf 12684861595) (lf 12684861595)) (lf 139101174472891) (lf 68725718605909) (lf 9445818464106941382832)) (node (node (lf 8412526037914533249156) (lf 131956025983066) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557171377) (lf 141302345474257) (lf 140203773386943))) (node (node (node (lf 6198790635083801870468) (lf 15704342533) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226795) (lf 120410282221763) (lf 1080992019110461640)) (node (node (lf 87421443301523) (lf 92369177608216) (lf 87421443301523) (lf 87421443301523)) (lf 35737953542185) (lf 5839151171) (lf 132507192090855)) (node (node (lf 10805829787) (lf 125356808634426) (lf 10805829787) (lf 10805829787)) (lf 9298023808193998979228) (lf 139103053766813) (lf 1040503)) (node (node (lf 127005875298467) (lf 138553901154406) (lf 127005875298467) (lf 127005875298467)) (lf 6644359235) (lf 7181459491) (lf 141303419248833))) (node (node (node (lf 1679533) (lf 704519) (lf 1679533) (lf 1679533)) (lf 106114751766697) (lf 14832738507) (lf 130857655943338)) (node (node (lf 88520954929289) (lf 98967321215016) (lf 88520954929289) (lf 88520954929289)) (lf 106115288703145) (lf 6510288983) (lf 9372026984762366017742)) (node (node (lf 106113677910169) (lf 139650862661696) (lf 106113677910169) (lf 106113677910169)) (lf 106115691372703) (lf 69825364451407) (lf 8389615723)) (node (lf 101716168335497) (lf 1026930679425286276) (lf 1062977070777794724) (lf 3244303)))) (node (node (node (node (lf 1335429) (lf 3277149) (lf 1335429) (lf 1335429)) (lf 837765199746654370) (lf 57729796874311) (lf 62129454243941)) (node (node (lf 1187977) (lf 12080783412) (lf 1187977) (lf 1187977)) (lf 12685090997) (lf 14966972619) (lf 130307900350637)) (node (node (lf 120407194820755) (lf 12080300084) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026805) (lf 121510733373595) (lf 141303419347177)) (node (node (lf 55528894308389) (lf 14630469718) (lf 55528894308389) (lf 55528894308389)) (lf 35738222010401) (lf 436899747296051232) (lf 16980484285))) (node (node (node (lf 1613957) (lf 13422862408) (lf 1613957) (lf 1613957)) (lf 8707709976289488486564) (lf 128107668971721) (lf 62129453998121)) (node (node (lf 99516071190675) (lf 15301640209) (lf 99516071190675) (lf 99516071190675)) (lf 101167352037526) (lf 132506252353743) (lf 1957999)) (node (node (lf 14832378013) (lf 125356540198966) (lf 14832378013) (lf 14832378013)) (lf 139100906021037) (lf 53332555767885) (lf 974931)) (node (node (lf 56628540153895) (lf 126458870415456) (lf 56628540153895) (lf 56628540153895)) (lf 141300197728433) (lf 141302345375905) (lf 1153061708313116862))) (node (node (node (lf 368657) (lf 16912523388) (lf 368657) (lf 368657)) (lf 16040583343) (lf 129206509461699) (lf 1080992018976014504)) (node (node (lf 6715326495144419672198) (lf 105563317338136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3825639465) (lf 414379549934632980) (lf 140203907735783)) (node (node (lf 10671579287) (lf 138550948364346) (lf 10671579287) (lf 10671579287)) (lf 69823350956087) (lf 1008927827197264028) (lf 8523800679)) (node (node (lf 8486322024707295297670) (lf 139653681234026) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 111063963566275) (lf 486445941139456036) (lf 1157564758318907584))) (node (node (node (lf 647185) (lf 15301640199) (lf 647185) (lf 647185)) (lf 7084346957107568115856) (lf 15906513101) (lf 68726792478821)) (node (node (lf 119309428007063) (lf 109962437656616) (lf 119309428007063) (lf 119309428007063)) (lf 864792845495992472) (lf 53332287332377) (lf 9372026984762097385646)) (node (node (lf 123705863938201) (lf 123158724870216) (lf 123705863938201) (lf 123705863938201)) (lf 105015911309487) (lf 123710025195727) (lf 8523833435)) (node (lf 6789194545579406164104) (lf 56630687899719) (lf 61029942616135) (lf 3277079)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 119310502125765) (lf 7584161895)) (node (node (lf 1204243) (lf 12885426193) (lf 1204243) (lf 1204243)) (lf 846777897163456660) (lf 16040845519) (lf 132507057823949)) (node (node (lf 981871590655615122) (lf 126455917625396) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860061) (lf 122060556427418) (lf 132507057660081)) (node (node (lf 125905424130211) (lf 15704342614) (lf 125905424130211) (lf 125905424130211)) (lf 106115691421873) (lf 123710025212065) (lf 572024230805094494))) (node (node (node (lf 581639) (lf 1089622) (lf 581639) (lf 581639)) (lf 4228243495) (lf 8560262138234951729288) (lf 128108608659625)) (node (node (lf 810733704834072708) (lf 15704342545) (lf 810733704834072708) (lf 810733704834072708)) (lf 35737953558581) (lf 132506252353737) (lf 62129856897071)) (node (node (lf 8117414157133615939732) (lf 138550679928886) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472885) (lf 68725987057693) (lf 1007667)) (node (node (lf 96218610196643) (lf 139653010145376) (lf 96218610196643) (lf 96218610196643)) (lf 7121298999747529801888) (lf 9445746397716005126304) (lf 141304359002337))) (node (node (node (lf 1286289) (lf 11275395112) (lf 1286289) (lf 1286289)) (lf 91880723694654925561987088) (lf 1053955576194228418) (lf 131407546245323)) (node (node (lf 1253401) (lf 119856968712216) (lf 1253401) (lf 1253401)) (lf 4362543129) (lf 4353854988144777773078) (lf 140203907735727)) (node (node (lf 14966579351) (lf 12885606464) (lf 14966579351) (lf 14966579351)) (lf 69823216672815) (lf 1826911) (lf 7986798647)) (node (lf 3837174995301750325256) (lf 55531042086981) (lf 130307766132933) (lf 3219847))) (node (node (node (lf 1695889) (lf 15704342535) (lf 1695889) (lf 1695889)) (lf 3959857203) (lf 8707854109071898132676) (lf 68726792478765)) (node (node (lf 7969714099905612644488) (lf 123156577386536) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4501284810151336230954) (lf 53332287234073) (lf 62129856913457)) (node (node (lf 8264866511433774596240) (lf 131954818023496) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551866527) (lf 140202833862815) (lf 8255135803)) (node (lf 8560118009301034123400) (lf 98531217785703672605851654) (lf 4353927054535982596134) (lf 3178801)))) (node (node (node (node (lf 873787397950718084) (lf 11274616837) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992683) (lf 114912455614601) (lf 7584161893)) (node (node (lf 10403094675) (lf 688145) (lf 10403094675) (lf 10403094675)) (lf 4353710855362368126998) (lf 62128917192777) (lf 139104127590605)) (node (node (lf 4093878293) (lf 139650057355316) (lf 4093878293) (lf 4093878293)) (lf 95507501207548606221221916) (lf 1810525) (lf 9445818464107210014928)) (node (node (lf 125905692598437) (lf 123159932829786) (lf 125905692598437) (lf 125905692598437)) (lf 141300197744825) (lf 123710025113761) (lf 4686022498755334094910))) (node (node (node (lf 1630343) (lf 15301640197) (lf 1630343) (lf 1630343)) (lf 11879702695) (lf 12175256455500821782594) (lf 132506789388489)) (node (node (lf 47832447000599) (lf 16912449553) (lf 47832447000599) (lf 47832447000599)) (lf 4362543159) (lf 5839167571) (lf 69826438324303)) (node (node (lf 6375612447) (lf 12482936890) (lf 6375612447) (lf 6375612447)) (lf 9298023808194401697964) (lf 123709890977997) (lf 2072805)) (node (node (lf 127005338443943) (lf 138553766936676) (lf 127005338443943) (lf 127005338443943)) (lf 9445602264933327044768) (lf 7181475939) (lf 141304358772929))) (node (node (node (lf 1417349) (lf 12886007872) (lf 1417349) (lf 1417349)) (lf 132503030849709) (lf 6241787981) (lf 130857723322570)) (node (node (lf 3246879172297385738248) (lf 128653061865496) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 101717107974297) (lf 53332287348821) (lf 140203773485263)) (node (node (lf 87045020344130017658339344) (lf 126456722931776) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691405487) (lf 69825498701911) (lf 7919566904)) (node (lf 128104447402149) (lf 125907840311491) (lf 128108474179749) (lf 3195149))) (node (node (node (lf 1433759) (lf 16912449543) (lf 1433759) (lf 1433759)) (lf 1482805) (lf 6375989319) (lf 68726792429645)) (node (node (lf 7969822190145161560200) (lf 131952670539816) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399583387) (lf 123709622395033) (lf 141303419363565)) (node (node (lf 11208532131) (lf 14630469716) (lf 11208532131) (lf 11208532131)) (lf 9371810785588751548590) (lf 1008928926708908190) (lf 68727664771132)) (node (lf 129204361732267) (lf 127007486173379) (lf 128108608413863) (lf 3342661))))) (node (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (lf 129204361715875) (lf 44535120453701) (lf 127558852591782)) (node (node (lf 270353) (lf 11274616849) (lf 270353) (lf 270353)) (lf 270246767524986916) (lf 14966989007) (lf 132507057873069)) (node (node (lf 120407060603027) (lf 105565196386356) (lf 120407060603027) (lf 120407060603027)) (lf 103366643761306) (lf 52233044189259) (lf 132507192074417)) (node (node (lf 55528088969251) (lf 16107044948) (lf 55528088969251) (lf 55528088969251)) (lf 1581121) (lf 436900847076180048) (lf 17249050813))) (node (node (node (lf 1122437) (lf 12214902838) (lf 1122437) (lf 1122437)) (lf 12684992677) (lf 114912455598217) (lf 57731139051561)) (node (node (lf 46732801155093) (lf 14630920282) (lf 46732801155093) (lf 46732801155093)) (lf 105015642742935) (lf 123709085573325) (lf 9298240007368015970476)) (node (node (lf 14832345243) (lf 12214517814) (lf 14832345243) (lf 14832345243)) (lf 103916399665325) (lf 51133398294557) (lf 9445818463007429755056)) (node (node (lf 8412526040113556504708) (lf 138553095848026) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557171361) (lf 123709890896033) (lf 140754603065566))) (node (node (node (lf 7379382255801213173892) (lf 15704563818) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452267) (lf 129206375243971) (lf 1080992019110461608)) (node (node (lf 100615582834835) (lf 98966247473176) (lf 100615582834835) (lf 100615582834835)) (lf 35737953542169) (lf 51133264076821) (lf 140203907735787)) (node (node (lf 10805829783) (lf 126456320278586) (lf 10805829783) (lf 10805829783)) (lf 1564735) (lf 139103322218701) (lf 974951)) (node (node (lf 127005875364007) (lf 139653412798566) (lf 127005875364007) (lf 127005875364007)) (lf 13356277955) (lf 1876069) (lf 1157564759124345056))) (node (node (node (lf 918828892453732484) (lf 1106006) (lf 918828892453732484) (lf 918828892453732484)) (lf 132503030833321) (lf 15906480331) (lf 1941613)) (node (node (lf 101715631349911) (lf 100066832859176) (lf 101715631349911) (lf 101715631349911)) (lf 106115288703129) (lf 5973401673) (lf 9372026984762366017710)) (node (node (lf 123705863954585) (lf 13422461000) (lf 123705863954585) (lf 123705863954585)) (lf 140200686117047) (lf 69825364451359) (lf 8389615707)) (node (lf 128105521160359) (lf 1026932878448541828) (lf 1892455) (lf 3260687)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 3837319124235667931144) (lf 7047274597)) (node (node (lf 1319057) (lf 12214255633) (lf 1319057) (lf 1319057)) (lf 103915996881045) (lf 16040714443) (lf 139104127639757)) (node (node (lf 120409073901723) (lf 119858847760436) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311931) (lf 122610245001371) (lf 132507057856721)) (node (node (lf 55528894341157) (lf 15033172054) (lf 55528894341157) (lf 55528894341157)) (lf 292768064666533936) (lf 123710025212121) (lf 16980353213))) (node (node (node (lf 73735) (lf 688133) (lf 73735) (lf 73735)) (lf 1433647) (lf 8560262142083443769540) (lf 7047028777)) (node (node (lf 99516339626131) (lf 15302008932) (lf 99516339626131) (lf 99516339626131)) (lf 855785096552431766) (lf 123709085556937) (lf 62129856929895)) (node (node (lf 12684861589) (lf 126456051843126) (lf 12684861589) (lf 12684861589)) (lf 139100906021021) (lf 68725987057749) (lf 974899)) (node (node (lf 56628540137507) (lf 128657893703776) (lf 56628540137507) (lf 56628540137507)) (lf 141300197728417) (lf 9445746397716005191888) (lf 1153061708313116862))) (node (node (node (lf 630801) (lf 17046741118) (lf 630801) (lf 630801)) (lf 8781505959783715651750) (lf 129207314800843) (lf 1925227)) (node (node (lf 711652314142883974) (lf 109961363914776) (lf 711652314142883974) (lf 711652314142883974)) (lf 3825639449) (lf 396363501956268052) (lf 132507192058063)) (node (node (lf 12819095707) (lf 139650460008506) (lf 12819095707) (lf 12819095707)) (lf 69823216705591) (lf 1135030266232520860) (lf 8523800663)) (node (node (lf 1384489) (lf 138554572243056) (lf 1384489) (lf 1384489)) (lf 1613893) (lf 468429893160960036) (lf 1157563658807279808))) (node (node (node (lf 9961593105864873607174) (lf 15301927012) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8855234388183685070992) (lf 14832738501) (lf 59930565189709)) (node (node (lf 119307817394325) (lf 11274977320) (lf 119307817394325) (lf 119307817394325)) (lf 833265998702641304) (lf 5973385289) (lf 9372022478413690945710)) (node (node (lf 123708011454621) (lf 125357748158536) (lf 123708011454621) (lf 123708011454621)) (lf 105015911309471) (lf 140202833862875) (lf 8523833403)) (node (lf 8560118009301034123428) (lf 56630687883331) (lf 57731273252903) (lf 3277089)))) (node (node (node (node (lf 1335443) (lf 1106053) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 128106595147973) (lf 7047274569)) (node (node (lf 3422740499) (lf 12886089792) (lf 3422740499) (lf 3422740499)) (lf 1499191) (lf 8781650092566125297862) (lf 132507057823917)) (node (node (lf 981886983952629915) (lf 128654940913716) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723839311925) (lf 999920078253801626) (lf 141303419314385)) (node (node (lf 99517413499043) (lf 16107044950) (lf 99517413499043) (lf 99517413499043)) (lf 106115691421857) (lf 141302345490649) (lf 572024230805094462))) (node (node (node (lf 1122439) (lf 14630821978) (lf 1122439) (lf 1122439)) (lf 7449468967) (lf 8560262142083443769480) (lf 132506789404873)) (node (node (lf 810733705035423876) (lf 15704662122) (lf 810733705035423876) (lf 810733705035423876)) (lf 31339772813337) (lf 8265082710607389065360) (lf 69826572574799)) (node (node (lf 1302559) (lf 139650191573046) (lf 1302559) (lf 1302559)) (lf 139101174472877) (lf 68725718556749) (lf 811059)) (node (node (lf 100616656707747) (lf 126459138850916) (lf 100616656707747) (lf 100616656707747)) (lf 9445602264933595545776) (lf 9445746397715736690848) (lf 141304359002305))) (node (node (node (lf 1417361) (lf 12080701492) (lf 1417361) (lf 1417361)) (lf 91882494649641645356941328) (lf 1679437) (lf 131407546245291)) (node (node (lf 31338296188951) (lf 123155503644696) (lf 31338296188951) (lf 31338296188951)) (lf 3825541145) (lf 4353827965996922093590) (lf 140203773485287)) (node (node (lf 14966841503) (lf 119859653066816) (lf 14966841503) (lf 14966841503)) (lf 69823216672799) (lf 53332690034775) (lf 7986667575)) (node (lf 97318121824421) (lf 97926681079912863791333380) (lf 130307766132901) (lf 3350935))) (node (node (node (lf 1302663) (lf 15704580202) (lf 1302663) (lf 1302663)) (lf 3959873587) (lf 1695823) (lf 68727060930661)) (node (node (lf 7969822190145161576596) (lf 125355600674856) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4501284810151336230938) (lf 6510288921) (lf 508967238281003088)) (node (node (lf 8265006124671624773776) (lf 138551887888456) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551833775) (lf 140202699612367) (lf 2072701)) (node (lf 8560118009301034107016) (lf 113812943986883) (lf 4353900032388126785574) (lf 3277117)))) (node (node (node (node (lf 73733) (lf 11275378728) (lf 73733) (lf 73733)) (lf 15906218155) (lf 128107668906183) (lf 62129454227529)) (node (node (lf 10403111059) (lf 1187924) (lf 10403111059) (lf 10403111059)) (lf 4353683833214512447510) (lf 101553310987325458780586000) (lf 139104127590573)) (node (node (lf 6241624093) (lf 102266795671606) (lf 6241624093) (lf 6241624093)) (lf 106115557187765) (lf 53332555817045) (lf 9445818464107210014896)) (node (node (lf 125906229469349) (lf 125358956118106) (lf 125906229469349) (lf 125906229469349)) (lf 106115691323553) (lf 141302345490593) (lf 141304358887647))) (node (node (node (lf 1122313) (lf 15301910628) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 113813212455107) (lf 132506789388457)) (node (node (lf 47832446984211) (lf 16912621692) (lf 47832446984211) (lf 47832446984211)) (lf 31339772715033) (lf 6107603027) (lf 69826438324271)) (node (node (lf 4228112407) (lf 12482953274) (lf 4228112407) (lf 4228112407)) (lf 9298023808194401697948) (lf 139103322218715) (lf 2072757)) (node (node (lf 127005875314855) (lf 139653278580836) (lf 127005875314855) (lf 127005875314855)) (lf 9445602263833815416992) (lf 7181492323) (lf 141304224686305))) (node (node (node (lf 1679493) (lf 13422878792) (lf 1679493) (lf 1679493)) (lf 106114751783081) (lf 6241755205) (lf 130857723322538)) (node (node (lf 88520954929301) (lf 131951596797976) (lf 88520954929301) (lf 88520954929301)) (lf 106115288719529) (lf 48934106603593) (lf 140203773485231)) (node (node (lf 88521357631641) (lf 128655746220096) (lf 88521357631641) (lf 88521357631641)) (lf 106115691405471) (lf 69825498701903) (lf 64878166081592)) (node (lf 101716705222823) (lf 125907840344261) (lf 15906676933) (lf 3260685))) (node (node (node (lf 1695903) (lf 16912539772) (lf 1695903) (lf 1695903)) (lf 31339638579237) (lf 7449731143) (lf 68726792429613)) (node (node (lf 1269787) (lf 138549740404776) (lf 1269787) (lf 1269787)) (lf 105015911211163) (lf 15034163400) (lf 132507192107217)) (node (node (lf 11476967587) (lf 15033172052) (lf 11476967587) (lf 11476967587)) (lf 9371810785588751548574) (lf 1144037465621479582) (lf 563017030879117372)) (node (lf 102815948431523) (lf 927851487757353094) (lf 131407143297191) (lf 3211591))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342673) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167055019) (lf 57729259987013) (lf 130857387475110)) (node (node (lf 401425) (lf 11275477032) (lf 401425) (lf 401425)) (lf 270246767524986900) (lf 16040730831) (lf 139104127639781)) (node (node (lf 120409073885339) (lf 109963242962996) (lf 120409073885339) (lf 120409073885339)) (lf 104466155389082) (lf 122610379350219) (lf 141303419363537)) (node (node (lf 55528894275619) (lf 16912449620) (lf 55528894275619) (lf 55528894275619)) (lf 35738356260921) (lf 436900847076180000) (lf 141304224653533))) (node (node (node (lf 1220741) (lf 12483338298) (lf 1220741) (lf 1220741)) (lf 15906218149) (lf 128107668906181) (lf 7584161865)) (node (node (lf 46732801187861) (lf 15033171985) (lf 46732801187861) (lf 46732801187861)) (lf 104465954168998) (lf 123709085573321) (lf 9298226494919463764140)) (node (node (lf 10805813397) (lf 119858981978166) (lf 10805813397) (lf 10805813397)) (lf 103916399665309) (lf 68725718605901) (lf 1007735)) (node (node (lf 8412526040113757855876) (lf 139652607492186) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 141300197728441) (lf 141302345474209) (lf 140754603065534))) (node (node (node (lf 7379454313395251101828) (lf 16107217008) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819226791) (lf 129207314784459) (lf 1049465172316979368)) (node (node (lf 100615985504407) (lf 100065759117336) (lf 100615985504407) (lf 100615985504407)) (lf 4362543157) (lf 48933972254741) (lf 132507192090831)) (node (node (lf 12819112095) (lf 128655343566906) (lf 12819112095) (lf 12819112095)) (lf 35738356244535) (lf 139103322218653) (lf 974935)) (node (node (lf 6715398561535624495238) (lf 131957099724906) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13624713411) (lf 59930430971973) (lf 1157564759124345024))) (node (node (node (lf 253969) (lf 14630838362) (lf 253969) (lf 253969)) (lf 132504104607917) (lf 14027432133) (lf 62129722712165)) (node (node (lf 119307817394327) (lf 102265856147496) (lf 119307817394327) (lf 119307817394327)) (lf 101716973658265) (lf 5973401625) (lf 8855513644349823500462)) (node (node (lf 123708011454623) (lf 13422477384) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117039) (lf 69825364418639) (lf 8389615675)) (node (lf 128105521160357) (lf 1026932878649892996) (lf 61029942616163) (lf 3326223)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 1053944579064430763) (lf 3837319128084159971336) (lf 57731273498697)) (node (node (lf 1450129) (lf 12215001142) (lf 1450129) (lf 1450129)) (lf 12685058213) (lf 14966972615) (lf 139104127639725)) (node (node (lf 120409073868947) (lf 123157382692916) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860085) (lf 122060556427466) (lf 141303419347153)) (node (node (lf 95119098552483) (lf 15301640278) (lf 95119098552483) (lf 95119098552483)) (lf 292768064666533920) (lf 123710025212113) (lf 1153060608667254972))) (node (node (node (lf 188423) (lf 1089620) (lf 188423) (lf 188423)) (lf 3288719399) (lf 7969930299079227113608) (lf 132506789404901)) (node (node (lf 99516339658901) (lf 15435874321) (lf 99516339658901) (lf 99516339658901)) (lf 104465886920854) (lf 132505178579145) (lf 69826572574827)) (node (node (lf 14832345237) (lf 128655075131446) (lf 14832345237) (lf 14832345237)) (lf 106115557138605) (lf 53332555767837) (lf 1007715)) (node (node (lf 56628540203047) (lf 131956428636256) (lf 56628540203047) (lf 56628540203047)) (lf 106115288670369) (lf 8302034753247350751392) (lf 140203706269886))) (node (node (node (lf 630813) (lf 10201653272) (lf 630813) (lf 630813)) (lf 1450033) (lf 129207314768067) (lf 4501501009324950700106)) (node (node (lf 819742003801809030) (lf 10201235480) (lf 819742003801809030) (lf 819742003801809030)) (lf 35737953443865) (lf 52232775721031) (lf 132507192058031)) (node (node (lf 14966579355) (lf 109964048269376) (lf 14966579355) (lf 14966579355)) (lf 69823216705583) (lf 1135028616763637916) (lf 8523800631)) (node (node (lf 31338833174565) (lf 139654083887216) (lf 31338833174565) (lf 31338833174565)) (lf 55531042021443) (lf 486445941139210276) (lf 3162371))) (node (node (node (lf 1302673) (lf 15435874311) (lf 1302673) (lf 1302673)) (lf 8855301943827497320592) (lf 15906480325) (lf 59930565189677)) (node (node (lf 119307280490633) (lf 11274993704) (lf 119307280490633) (lf 119307280490633)) (lf 864792845361676440) (lf 5973385241) (lf 1974385)) (node (node (lf 123708011454617) (lf 126457259802696) (lf 123708011454617) (lf 123708011454617)) (lf 140200551866551) (lf 123710025195679) (lf 8255266907)) (node (lf 8560081976655523119240) (lf 56630687948871) (lf 61029808365607) (lf 3326241)))) (node (node (node (node (lf 1597587) (lf 1187973) (lf 1597587) (lf 1597587)) (lf 11879686315) (lf 119311039013063) (lf 7047274537)) (node (node (lf 5570224147) (lf 13422362641) (lf 5570224147) (lf 5570224147)) (lf 34638441930775) (lf 1712209) (lf 139104396091597)) (node (node (lf 1286173) (lf 131953475846196) (lf 1286173) (lf 1286173)) (lf 68723570810925) (lf 120960977551514) (lf 141303419314353)) (node (node (lf 125905692565667) (lf 16912449622) (lf 125905692565667) (lf 125905692565667)) (lf 141300197744829) (lf 123710025179297) (lf 572024230804963390))) (node (node (node (lf 1237127) (lf 15033171973) (lf 1237127) (lf 1237127)) (lf 7449600047) (lf 8560262142083443753096) (lf 132506789404841)) (node (node (lf 1237015) (lf 16107044881) (lf 1237015) (lf 1237015)) (lf 3825655861) (lf 8855378520966094717072) (lf 69826572574767)) (node (node (lf 2214846487) (lf 105565599039546) (lf 2214846487) (lf 2214846487)) (lf 139101174472861) (lf 68725718556701) (lf 679987)) (node (node (lf 127004935774371) (lf 128658162139236) (lf 127004935774371) (lf 127004935774371)) (lf 9445602264933595545760) (lf 9445746396616225063072) (lf 141304358904033))) (node (node (node (lf 1679505) (lf 12214919222) (lf 1679505) (lf 1679505)) (lf 97318524526761) (lf 6241755211) (lf 130307900137643)) (node (node (lf 48930482233365) (lf 125354526933016) (lf 48930482233365) (lf 48930482233365)) (lf 106115288719541) (lf 4353854988144777674774) (lf 131407411994831)) (node (node (lf 1318945) (lf 123158187999296) (lf 1318945) (lf 1318945)) (lf 96111964126363120197550110) (lf 53332690034767) (lf 7919698008)) (node (lf 101716168335525) (lf 112713432342723) (lf 15638241477) (lf 3211529))) (node (node (node (lf 1433735) (lf 16107044871) (lf 1433735) (lf 1433735)) (lf 3959840803) (lf 5436465223) (lf 68727060930637)) (node (node (lf 7969822186296669536392) (lf 126455112319016) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105016045559979) (lf 5973286937) (lf 508967238281003056)) (node (node (lf 8265006124671490523280) (lf 139651399532616) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200551833759) (lf 140202699612319) (lf 68727664902236)) (node (lf 1400875) (lf 127007083520195) (lf 4353927054535982366758) (lf 3277119)))) (node (node (node (node (lf 172037) (lf 12080021509) (lf 172037) (lf 172037)) (lf 11879686309) (lf 119310502125705) (lf 62129454227497)) (node (node (lf 84672462880915) (lf 704529) (lf 84672462880915) (lf 84672462880915)) (lf 4353710855362368028694) (lf 101553901283135817486237712) (lf 9298240007368016167116)) (node (node (lf 10805813403) (lf 105565330604086) (lf 10805813403) (lf 10805813403)) (lf 106115557187757) (lf 68725987057755) (lf 8892402629997261095088)) (node (node (lf 6641602578041397330052) (lf 126458467762266) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 141300197744817) (lf 123709890961617) (lf 141304358887615))) (node (node (node (lf 79790579942186610048679940) (lf 15435874309) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040468655) (lf 120410416455883) (lf 128108474212521)) (node (node (lf 84022336846697872777953286) (lf 17046683665) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3825655849) (lf 5704933395) (lf 69826438291535)) (node (node (lf 6375596055) (lf 119859250413626) (lf 6375596055) (lf 6375596055)) (lf 9298023808194401632412) (lf 123709890977949) (lf 1876149)) (node (node (lf 100617059360931) (lf 128658296356966) (lf 100617059360931) (lf 100617059360931)) (lf 1597507) (lf 6913024035) (lf 141304224686273))) (node (node (node (lf 1417373) (lf 688135) (lf 1417373) (lf 1417373)) (lf 132503030849705) (lf 14027432139) (lf 1071986469458493610)) (node (node (lf 84122774184073) (lf 138548666662936) (lf 84122774184073) (lf 84122774184073)) (lf 106115288719513) (lf 5973401685) (lf 140203773452495)) (node (node (lf 106113677910173) (lf 131954281152576) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117051) (lf 69825498701855) (lf 6980042808)) (node (lf 97318121824393) (lf 918844288368394372) (lf 15906676901) (lf 3162383))) (node (node (node (lf 1695919) (lf 17046757502) (lf 1695919) (lf 1695919)) (lf 31339638579221) (lf 7449862223) (lf 132507057873125)) (node (node (lf 102815008792731) (lf 139649252048936) (lf 102815008792731) (lf 102815008792731)) (lf 104466222637226) (lf 15034163352) (lf 132507192107185)) (node (node (lf 11476983971) (lf 15301640276) (lf 11476983971) (lf 11476983971)) (lf 9371810785588751483038) (lf 1144037465621381278) (lf 68726725247036)) (node (lf 129204227498147) (lf 1035941177416278150) (lf 130857454854342) (lf 3342663))))) (node (node (node (node (node (lf 1204357) (lf 3277145) (lf 1204357) (lf 1204357)) (lf 129205167022243) (lf 48933703852103) (lf 1908841)) (node (node (lf 663569) (lf 12080021521) (lf 663569) (lf 663569)) (lf 252230719546621972) (lf 13893198023) (lf 130307900350669)) (node (node (lf 102815008776339) (lf 12080283700) (lf 102815008776339) (lf 102815008776339)) (lf 1548349) (lf 122610379350171) (lf 132507191877809)) (node (node (lf 55528357437477) (lf 17046683732) (lf 55528357437477) (lf 55528357437477)) (lf 35738356228129) (lf 436900846807679008) (lf 16980484317))) (node (node (node (lf 1351813) (lf 12885991488) (lf 1351813) (lf 1351813)) (lf 15906349229) (lf 128106595131529) (lf 7584161833)) (node (node (lf 86321931657363) (lf 15033573472) (lf 86321931657363) (lf 86321931657363)) (lf 104465954168982) (lf 132505178595529) (lf 9298240007367613317292)) (node (node (lf 12684894365) (lf 123157516910646) (lf 12684894365) (lf 12684894365)) (lf 139100906021045) (lf 68725718605853) (lf 974947)) (node (node (lf 1368103) (lf 125359358771296) (lf 1368103) (lf 1368103)) (lf 106115557105825) (lf 141302345441441) (lf 140754602934462))) (node (node (node (lf 237585) (lf 16912449541) (lf 237585) (lf 237585)) (lf 16040452263) (lf 120410416439491) (lf 1080992019110232232)) (node (node (lf 100615985488019) (lf 102264782405656) (lf 100615985488019) (lf 100615985488019)) (lf 31339638497305) (lf 414379549934633028) (lf 132507192090799)) (node (node (lf 14966595743) (lf 131953878499386) (lf 14966595743) (lf 14966595743)) (lf 69823350956091) (lf 1135030266232520908) (lf 974903)) (node (node (lf 8486285992611741450374) (lf 138554169589866) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13624729795) (lf 486445941139456068) (lf 1157564759124213952))) (node (node (node (lf 385041) (lf 15033491552) (lf 385041) (lf 385041)) (lf 132504104607913) (lf 14832771277) (lf 68727060930667)) (node (node (lf 119307280507017) (lf 105564391079976) (lf 119307280507017) (lf 119307280507017)) (lf 106115288604825) (lf 6510288981) (lf 9372026984762365821102)) (node (node (lf 106113677893785) (lf 119860189937736) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117023) (lf 69825364418591) (lf 8523833451)) (node (lf 128105521225897) (lf 1630279) (lf 57731273482311) (lf 3227927)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 4094009387) (lf 3837319128084159954952) (lf 57731273498665)) (node (node (lf 1712273) (lf 12483436602) (lf 1712273) (lf 1712273)) (lf 12148056213) (lf 16040714439) (lf 139104396091621)) (node (node (lf 837756402579759250) (lf 125356405981236) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860077) (lf 999920078253801626) (lf 141303419347121)) (node (node (lf 99517145063587) (lf 15435874390) (lf 99517145063587) (lf 99517145063587)) (lf 292768064398032928) (lf 141302345490653) (lf 2089087))) (node (node (node (lf 319495) (lf 704517) (lf 319495) (lf 319495)) (lf 4228259887) (lf 8560226109437932765320) (lf 128108608659657)) (node (node (lf 702645114753925252) (lf 15436226662) (lf 702645114753925252) (lf 702645114753925252)) (lf 1515577) (lf 132506252353741) (lf 69826572574823)) (node (node (lf 14832607389) (lf 131953610063926) (lf 14832607389) (lf 14832607389)) (lf 106115557138589) (lf 68725987057741) (lf 1007699)) (node (node (lf 88858040197222780681601030) (lf 138553498501216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 141300197630113) (lf 9445746397716005191840) (lf 141304359002353))) (node (node (node (lf 9887797121271134814212) (lf 11274616839) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 62126769446953) (lf 981897982156300482) (lf 4501501009324950700074)) (node (node (lf 819742003734659206) (lf 10201251864) (lf 819742003734659206) (lf 819742003734659206)) (lf 4362543145) (lf 4353854988144777773126) (lf 140203907735759)) (node (node (lf 12819095703) (lf 12885590080) (lf 12819095703) (lf 12819095703)) (lf 69823216705567) (lf 1135030266232406172) (lf 7986798679)) (node (node (lf 57727112224777) (lf 139654889193596) (lf 57727112224777) (lf 57727112224777)) (lf 55531042054213) (lf 15906709733) (lf 3195139))) (node (node (node (lf 1433745) (lf 15436144742) (lf 1433745) (lf 1433745)) (lf 3691421747) (lf 15906611405) (lf 68726792478797)) (node (node (lf 6789122479188201341064) (lf 119858042454056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1531963) (lf 6510288969) (lf 62129856946281)) (node (node (lf 7084274890716363292816) (lf 128656283091016) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200551866543) (lf 140202833862863) (lf 8255266875)) (node (lf 8560118005452542083208) (lf 98530627489893313900199942) (lf 4353927054535982596166) (lf 3227943)))) (node (node (node (node (lf 1597603) (lf 10201636888) (lf 1597603) (lf 1597603)) (lf 11611234469) (lf 128107132035271) (lf 57731273269289)) (node (node (lf 10134659219) (lf 13422960712) (lf 10134659219) (lf 10134659219)) (lf 4353710855362368127014) (lf 62128917192783) (lf 139104396091565)) (node (node (lf 6241394717) (lf 138550545711156) (lf 6241394717) (lf 6241394717)) (lf 68723570810909) (lf 122060489179290) (lf 132506789224625)) (node (node (lf 99517413531813) (lf 17046683734) (lf 99517413531813) (lf 99517413531813)) (lf 106115691389089) (lf 141302345490641) (lf 572022031244836926))) (node (node (node (lf 1368199) (lf 15033475168) (lf 1368199) (lf 1368199)) (lf 11879702699) (lf 1663051) (lf 128108608430249)) (node (node (lf 30238247673875) (lf 16107315312) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558553) (lf 8855446076609906966672) (lf 69826438324327)) (node (node (lf 4228128799) (lf 109963645616186) (lf 4228128799) (lf 4228128799)) (lf 7084401006900703232156) (lf 105180088500219139439820828) (lf 549504032302579762)) (node (node (lf 100617059377319) (lf 131956697071716) (lf 100617059377319) (lf 100617059377319)) (lf 9445602264933595480224) (lf 6913040483) (lf 141304358904001))) (node (node (node (lf 1286277) (lf 12483354682) (lf 1286277) (lf 1286277)) (lf 106114751783085) (lf 5436448837) (lf 131407411765419)) (node (node (lf 3246879176145877778452) (lf 126454038577176) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 101717107974313) (lf 1777753) (lf 131407411994799)) (node (node (lf 53330676293657) (lf 125357211287616) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405495) (lf 69825498701915) (lf 7919697976)) (node (lf 92919941079177) (lf 125907571876035) (lf 15638241445) (lf 3178765))) (node (node (node (lf 1695879) (lf 16107233392) (lf 1695879) (lf 1695879)) (lf 3959840787) (lf 6376005711) (lf 68727060930605)) (node (node (lf 7969822190145161576584) (lf 128654135607336) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105016045559963) (lf 103971162662587912732344344) (lf 508967238012370992)) (node (node (lf 6644097059) (lf 704596) (lf 6644097059) (lf 6644097059)) (lf 7084410014100092207262) (lf 1144037465621479630) (lf 68727664902204)) (node (lf 102816082665643) (lf 127007486189767) (lf 131407277777063) (lf 3350935)))) (node (node (node (node (lf 303109) (lf 12080685108) (lf 303109) (lf 303109)) (lf 12685025453) (lf 119311039013061) (lf 7047258185)) (node (node (lf 1220629) (lf 1187926) (lf 1220629) (lf 1220629)) (lf 105015777091751) (lf 101553901350691461298487312) (lf 9298240007368016167084)) (node (node (lf 10537361557) (lf 109963377180726) (lf 10537361557) (lf 10537361557)) (lf 106115557187741) (lf 51133398294605) (lf 9445818464107209818288)) (node (node (lf 8412490009117514285188) (lf 128657491050586) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197744801) (lf 141302345474265) (lf 141304358756543))) (node (node (node (lf 110512261243017) (lf 15436128358) (lf 110512261243017) (lf 110512261243017)) (lf 11745452199) (lf 129206509478091) (lf 132506789159081)) (node (node (lf 84023517438318590189256710) (lf 17046839422) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3825655833) (lf 6107619411) (lf 69826438291503)) (node (node (lf 6375858207) (lf 123157785346106) (lf 6375858207) (lf 6375858207)) (lf 9298010295745849426076) (lf 139103053766861) (lf 16913301684)) (node (node (lf 127005338427555) (lf 131956831289446) (lf 127005338427555) (lf 127005338427555)) (lf 4765294659) (lf 7181459523) (lf 141304224555201))) (node (node (node (lf 1679517) (lf 1106004) (lf 1679517) (lf 1679517)) (lf 132504104607919) (lf 13758980293) (lf 129758144315562)) (node (node (lf 119307280507029) (lf 139648178307096) (lf 119307280507029) (lf 119307280507029)) (lf 101717107875993) (lf 48934106603545) (lf 140203773452463)) (node (node (lf 123705863954589) (lf 138551351017536) (lf 123705863954589) (lf 123705863954589)) (lf 106115691372719) (lf 69825364451415) (lf 8523849851)) (node (lf 128104984289447) (lf 8412634141899923931268) (lf 15369543845) (lf 3211535))) (node (node (node (lf 927837191354318982) (lf 10200743953) (lf 927837191354318982) (lf 927837191354318982)) (lf 33538930286613) (lf 14027448523) (lf 139104396091627)) (node (node (lf 120407194837147) (lf 100067638165556) (lf 120407194837147) (lf 120407194837147)) (lf 104466222637210) (lf 14564262040) (lf 141303419363561)) (node (node (lf 93469629776035) (lf 15435874388) (lf 93469629776035) (lf 93469629776035)) (lf 9371810785588483047582) (lf 1144036915530023070) (lf 17249050861)) (node (lf 129205167038635) (lf 1035941177349128326) (lf 130857454854310) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p2437894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x157c3ca4a978042007454ac4b909952a4e18587788d371a6c0314a918d921e92547c1bb05512a361ae8a149517155c3ca4a8985aa0a9a543c4b10b652a1613383ba9507113428b4a8184ce07c253fc6c90f4529f6199806294f70b5c1544a7985c229de0cd81ea94eb14743bc4a738b6e172a3f7c80d0fdd29c616a8a6c94df1b243904a6d86620eea535c271061a0a0a534c3cf0b95299e2db85c894cb1db425d873693ef123c4fb4a638dbe123c03f4a61840e198252fc6cb00fd295e360866094971d043c94a058b7219a432649f7849201fa3bfc77f13561d843b389af1362281452589f70f45292e3bf89ab0eda26643b389b110ce229c525836f140a1d844d789f70f4928de2318514945f06a42f84a058efe26ac3b089af0ece26c450287a110ce229c3b689991496090c17e832112aa1b444d686df146e26a2502ca050efe26ac3b389b10eda2664453886714ae297c5174a57940a1dfc4d5876d1332295c52fc48b0a1928de3bf89ab0ec226bc1938a371219295e3bf89ab0ece26c43b089af0f4e1ecc4aa8a570f5e26b4502876d133214443bf89ab0ec226bc193890d058a1d9c4d8876d1332229c433810b00fe1b7c52ec9f51351295e3bf89ab0eda2664453886705fa0bfc121810b00fd28be1b8836f00fd28163bf89ab0ec226bc3b689990a7e229c41b854100c60ca44338a2f05fa0bfc0fb810b140928be3bf89ab0eda266445387671362219c1ae837106da0dbc4aa807f124e292c3b089af0e7228bc4d34a4f8d9e28d63d787a2945f1d844d7876713621c9451787af144226b2517c76713621e8c36789ad0ec226bc3928a4e9407280c0024a05940a01fa50fc09f099127be07e82fe8eff1dfc4d889ef13151dfe52b89af0efe28bc102820703fe229c43388370ed228d44cc844d0896111400c807f00c604342a08a5a93df295c4d78a1f06ba27ba50fca2f0efe295c4d78657143e1e9252bc77f145e081410381ff114e219c41b875f0ec626c44cc844d0896111400c807f00c6295c0868371025e0bfa52dc2ff14b3054c2884a578efe28bc1028207114e219c41b875f0ec626c44cc844d1496006452ac10d0a2129361ad82fe947b02e414c4a3383520a5a515c0b909a11dfe517820503fe229c4338837147a1dfc4d8875f0ed226bc4cc810b020a01fc34680630cb214fc248850c8eff28f4517820503fe229c43388370efe26bc3b18999021604145258a3300c61434503c46f0cb11dfe5178a3d05f6281c3bf87a4940f281c5178a2b0ca627dc3c64a07945e28f417d88a710ce2934519814d140d2936453883702461a3432c4a3d9456229c4338a3d0a2e26643b48763136229344d74a53857227d2528c37105fd293617f837114661e8c3bfc77f0cb128f65158a2f040a07fc3928a3d13321da43b189b1135e290432c86850cfe269c4d68a4d06da0d744938955149f1cec48682b113e1293651582fe94831e8417f4a3d914e219c41b8515149626c43af89af147a15040314a2b945e0814453886705f229044d88a2b135e1d8c4cc8517149715d42b9807e945729044d88a2f05ea1c94190832712aa243452389ad0e7228ac4d34a49858a1d5a523c7af148b1b0c3d247cd800a062c3e64a41945e0be40ff88a7106e1d7c3b489af13320cac0318a3d8a7e145251dc53f00c528be517830310ce229c51d89b1148228cc330865b145e20dc51e89af0ec62664225807f14870dbc1824a41947626c45178371060928f6195868c947728bc45388370ebe26bc51d8303146b1d7c4d7832b146928ee32f868d06560c0a517c8a710ce20dc51d8121145e042c51c8a3313621d7c51a89af0d1a197a51cc65b0cc2089c2318062945f28ec09088a7106e266451c8763145d28ee4538867106e2904085810505fa28ec32d86610d1a112c4d7807f0ebe28f2520c72513321da43b189b1135e0bf451d836d06ba196c49389550cfe1a1415c89ad13e2269a51fc24502fd28f61b789b09477052c4538867106e092403f86d9091626c432f875f0ed226bc4cc81050d1928e64cc8763135e1da44d88321064e2554486865b0d861b4c4d689a9146f1c9416286110ead28d645388370ebe1da44d78999065211140314a338db61b6403f4a318fbe1f4602787d10fb128be34689ae945b1aac2f84a2b858a27c2514c44d0cbd289e00287cd809e1f3440787d6944b18642e44a2384360bf2510c2b913e1287e3d989ef93de255250ec4cf07ce0f2250dc4d70ea91a36346868b00c528662258a178ae6143250ac31b05fd284e308875494231d341a58792941f0c4c3bb4a0d8e9e17ba505c3f31413111c1e44a058ece1db44d889990ae6281424585170a1a0bec503c7810f4d28163d187ad0f020bec2884a0380d61f3c40887de94031f7c03549ff85721d5a4fec2730e6d27ee1e2865893f31d1c3aa87590c220ae44ae49f78f621ecc4aa89ef131527d630887430ead27ce0dd860293e318643ab49ef93da0b1439d890c93db1d144f5c9d30eb127a648886111229279e162891c93cb24744f1c2cf11c527864bf86111305277e4ef898b09de25924efc4e109c625a24eec91f09c6248a4edc9d9123a0b1447f49d9856a0ae448149d793ae26cc30889b693af182c30c89be93ab263427089a693a7274c4bb84e112f5274e27384dd13152746087800700c5) (q (ReplayFast.packedGroup 6 0x17ba24cc49909de160a5f5c26f05052ee61f38bb897d313bc3ac4b5f89e62d7a5f3c60b0ead2f960c48a6697c7139c3aa4be18c321d525dbc767176d2f7e33185c697bb139c5094bdb82ae16125ecc0a3050d2f5e137873697ab06241414bd38b6e1cda5e8c4ed0eb529b6046808b055e0ae4536889294e313b45af4781811a022c538458b80e201b43c0858b0af91e0602a80510f02153c2b5854c8f03162c44d889f114e136439c87810f0e22ac3a28bcf96c21d525b3c74f16cd2f0625c8bc0978f1d3c25c8b668b17162c5e34bc98e421c8c364868f115e182c4554bc79136227c5e385191792220444f84dd0e8a023404487550eb2181c15782cb05a622244428b7703e622bc0cd8b9911552d96046808b055e0afc5b24bc989ba022c0448bc894571d4c5154bcd849e07425e3c0b51136227c25c8551178d2f2e26e84b90e8a13425e4cbc501e12db626f8b6c978f1d1426e84d0978b027c5d74bc3849e1bd25e0c3cf098d2efe354871c977b19a42e44bbb8972131a5dcc6a90bdd2ede3568790976b16e433285c897670f2c2654bb18a561dd25d7c4b909912dde0468089055e0afc5bb4bad8c321d725d5c4b90e6d2ea60e08604974f12ec2644ba58a3613225d1c4510a2d2e8604680890c0e18840f98884973f1adc2f74b9d8ab21e425cdc52b09912e663a1860b0ea92e5e35b85f0972b0b541dd4b93855e1d625c8c761171f19a43bb466b8b7219ac1e885c6971b16e433286190b8d1f3e40887ce946328c40354b8b89321bca5c4c26f05312e06046808b058a0ad45b2889294df1d0c3ad459f89ae167c39d8739111222ac5c08893058a29bc4578b878e86182c3ad4b85834e17c25bcc2c504e20c241414a6f8e762224162873911562e143038619116e2de4047808d0f5e29ba5c2c73b11120b143ae47d78fae013a5b0c08f011a181c30c8b6097032e042cf4b838aa216c25c0c4d70e7222ac39d8889011a02245ba86070c42182c44288af169622345bec2b515512de657688be8b3f167c44d4b69811a022c15782b507620d5c446459f8b3e229c45988bb0ec2135c047808d011201c4037852b16d21cf44448b5711262de445f874116ea1d6430382af056a0b24446888503e62d2c2ee88af0dd6184438e88b696f322cc45d859f114e14ac5b4873d11121d8426b889f16fa2de45bfc3070ef12df61ae888f16f70c343bc4b79811a022c1d882af15352dde0f881bb11192dd63ae8755058a0ad416487410e86224c4468885117e22bc5b9c36316e306ec5a24b6f8cd21dd25b6c4b916d7028c2644b69917622cc45586690b3e229c29587610ee9167e2cf889e96c7187c5a8459f96c61cf44448b690b3e1d1426b8b6b112e189445b87c111260b143ac4b6b96c61cf4444874509ae2dba5b1cb690b3e1d1426b88ab0c3e186444b88b709f21f04440889316bf0b443ac459f913e2dac5af873d1112167c047808b0b62154445988bb0ec2135c3a28b63117e2db444b8b6f89f22bc44404b6d8c0e023c0468625116e2c443904b6396d6226c2cf808f011616c445d856b114614845b14b6b913e2da626b8acc96cf0fa4267459f89ae015402885190a9e167c44f874516c61d525b2cb5911192d8e45988bb0ec2023c04686070eea198c3338b618e4622da5afc607011a22ac59d8b5d8c3222da5adc6630ee92d661b183b896af0c4c3bc4b5581460a125a9c6670ee92d461e785c6969f19a42e3433b878a117c1f143398676017419c4b4d8ebe1de2565c4af15952d2e16d8b49837607c253ec33514f92d1e36681bf0bfd2d1616d82a4968705ac2a285ae968311bc03185450d492cfe23583dc967311ac1f14629967218a4474861d12d518a6314861b11e52cf636687209677014c02a808f0d4a1c8a59cc9b712e2188c47c4b378286053c1db4a3b8a8228ea59ac48b08fe1c82599c3650f571b443d54b318d9e129c3904b2f86c61e9a596c2e702da03da595c4f90b652ca61fb85fc94bf1b3452f4b278c6617fa592c4e315992c8e13383b296430b1454d4b1f83e208f42ff4b1d8ed21fd254bc82b09ba2a5a58dc7431633184c3aa4b178ed61e5258ac6070ea92c4e303875696231aa43c84b0f89ae1d72586c7470ead2c2e315875c9613069c14b4b0786962af2582c4d70eb12c0e31087569603069c2ff4aff8c4e1d5a57ec349052d1fd63a683490f290d5603583550fc6202c3fa4afb8abe2be61a3879495ef1d142dd861107d217ba57ac67f0a761e32579c7250eb12bc6165875895df1d043aa4aed8e821d62575c2e1153d2ba61708a8495cf18943ae47e5857e2aa23e9c06b0fa61f92572c34315792b8e1a1879494e720f453988388d7b1d2435e4ae1821a0c1256fc69100c52b7630a875695b7090c17e4ad98e821e5235ec6bd0f212b5e3a0875695ab1abc3c84ad386260e32568c5590f2d29ce010801f14e52b3e34a8722959b1d143aa4acb8d221c8a558c69515612b261b18a88958f16dc2f74ac587d216dc2f94ac386ae0a9a560c1bb0bfd2afe1b682fe957b15643a5879495771b743d14ab9837629ea55bc24500fd2ad628e8584956715443c84ab18d2e018a557c6af0f252ab61398296955715443ca4aa98e8e1d62553c15306fd2a9619082fe95470a9c1d282fe95431acc3c84a9f84ce0ee254ec32705fd2a6e3a287589533) (ReplayFast.packedGroup 6 0x7c268bc1f7049527be3548ca90c0e217c44d882d13de345c4bf4d21855e347e1738d1d919a346e27987589a33059c65f4d1785fa081468a49ef993e260c3db898704ce32a4303860b13de25f264fc6a91952181c42f889b105a327c12d83a91a1a261c35786ad12fe26043128cf912c534562ff85fd19a2333267cc2fd040e17f4666c3f707ea33e264fcca90dde327c1838321075626144f68cad8f9e261a4f6cc3512421ee456f89ed12ed327e3548c35124234344c3874d12ee327c17382e11959327e65486a91a1a261c68a861912fa18944b18c3512421d3442f83b10e7a33340b68907195e327a68acd0d0dda32a43e186191a271ce44be4d1180fe343e0a082fe9a1b1bb4654860710be226c4f0862512c61eb42ff85fd03720fdc03f8d0b829a0bfa684c4bf12ed341e25785b09a0b1a0434180629a0707fc17e4ce999d2258a3eec7dd00d53406157875a99ff086c1054bed87d22fb22c4c1550b1133f629883170ef114be3bb8775062e0c54297804e846708d4119829699f70d4c2aec55d0f2932a661a89210e8e32a4655896299f301fc67882fe995732ac4bb4cf78abe33d625f84ce99e704b42d64cf1820e0062677c31b0e7d33b63b08ceb8cce1dda674c4ef0ea9339e28e897899cb1c6c234872099c71cf44834ce1828e0ee266fc1550b0d33760b583b68f9f1d7c3bb40058f9e0012654cc35124232a43a38cdb855e1d5a66cc51d16a527be354885f113620b435b89810cfa196c0ff871d040a12b4253806313de01fa659c20505f9329601f8ca5196532c615a875a995330d449089770ea632a446684e5057e1d6a654cc35124225dc3a98cb1195200fc61a892112ee1d4c4168ca7194b13e40b680f9194a0ed266bc099023e02c266ac17b0345334e01f80ee99a305f417e4ccf8ec614743ba4cc984de32f40f94ca9995230d449089770ea632c2662c03f086932a665483a910be25dc61a8c2f019e052450a890712421d4c65c4ca9998a30d44bb89210ea632a466489829953217c61a8977199e24843a9882d0dda1f0c654803f09f205b407c83b1194b025c6524ccf864233361d88c2f0286033a665c3070eed33263e08ca6998b30d449089770ea63312663c6d30f5933163dc8ca6961b0ad458645bd8d5217f20d5c751035616f42f84cc3913620b41838321063e0c74141898500c606043af83db0eee198c2f04cc1840e0bf265fc2ff196a0ec265ec181050503260a183ab019132ee39d890719730ad43ab4cb7896205ac64c4cb5828204740b84cb3807e05b427c80f699631d54657c97709ae274c27288cd007e2cb2656c907119a13945784b1989c62c62655c4e30ea932a646684e50ea9329e4e98754986b0b6c15281b3036e2b0c42f889b105a30d426b897713a6138c2728963119a030c01f8c7502da006407c807f07e6129421981df0762329618d831f0161328e3d287a70922054403f4ca1897e25e264fcaf1119932763e084b10e41326e44d882d07720ec43de8307063e0c744c2877700c6198c256871c986b0b6c15281bb12fe1d0c0d981b71586217c44d882d186a181c4f0860b0c2625f44b1873d120e2bc446680c3007e31d400c807f07e60f5c253842e99331a7c3914c9787e60f5c2184c95860a0bf40908a3895bf0abc15a890706360ec234fc69315bd1a7634e80610d3d324e16282b5129e0d5c4904c918b6e1d2435785f0991f06ec1524c8d868e2472645c7450e8e248a644c9c30e96263a643c1c105590dee1fb860286f30dec03c8378990b0d4c2b387949907123c38e4c8186d627da63fc243041531f62a1854500c531ee1d2839505490cde02f8061066d31e60a9837c98ef13645dd4be78e862f9a63ac36118e703141534c718ea231be2dd873698db2514185895a98d711a42594c698b6e2d42633c5bb0be131961398c638ea228ca55bc037156d3186368836f0f49317e3a8873698bb0974368872098b70dd43d34c5984e209bc48d4c57897e1cda407c5b70b7226f23eec80f0fb93156138873698a70f142284c519136313e26e8754989b1eb43d1835d0f95312e3a28be28fd301ac05e87e310161fa25f7c271050529b63d982af14da2fbc4464c4986da0ab2623c74f099d31161378a3c96df1d845b74b9d8ebe2e72621c75f0ee9310628c8774987f156435687670e961e42326c6ab0c9930f60ab838c94231dac5084c3b8ebe2d5a5d1c01501362e8a61cc7670f252f763a18bdc986f1b4c3d14c358e861d52619c2e7076130c61e788aa81930324617c09b05fd30b63a284e10ea929fe3d78a7e97a712fc5e94c2b89ea1d72614c6af1495309e25f855309c2133a612c625184713ac3aa4c218f7616ca60fc5570f2130761a38792983709c41424c198b721722536c2af170229b444447e18fc201aa60bc6250ea9305658c88ae98270d0c3cc478185a20afc1658893111a1e044444b6596ca224a5e4c08f011a181c5e44c11897e1342607c6a90e3d303635b879098170d2c3ca4b7785a62ddc4424c098f662cba603c4bf0aa613425a9c76116a53016273875898070ad44fa4c018a322a4a5ffc1810b912ff63b1877897f71d8c3ba4bf997f222125bdc76516f52fe65a588ae97ef0ae45544a938eca2a4a5fac4e515352fce36486c3115e16ec4594bf18ce61dd25f7c08d01161ecc5ac4bed8b76))) (q (ReplayFast.packedGroup 6 0x3241ae898706861bbc59bc7bd0f8226143af881112f52b7e01f843290232af44bb46ef92fe03241ae898706ae248437789850fb3182c3a68cba8ddf03241ae898713061b9e357834308471d7c525437b8ebe1e4a064cca90192258c1bd82670c4a260a1bdc0c912c632a461a89210e8e187c4be89ed06f60b9c40888cc86f7108c064896319f225fc654862513061b244c38c351242226c42f8a5f0e8e0dec37783b307720c840b287d913090dee0648963195230d4490861f12fa1d1c31289ed13061f045f4897a81930dec064825b04ce0c6c4838c35124209bc18e889b105a0c7c03183071932108c6548607171e25f41ed8adf056a2cdc24786e70d0e327a59bc3db0c0607740e98b36971f032413389830c3232a2064c37b0636241c61a80c905ce233449082b50e8e332259bc5e108d210ba064c0c907722cdc1bd831b120e30d449082b5105a0324652816519792cde56f898706f630d449087470642261437787d895bf0dec18d8907186a248415a874701923264211885f11361b7c6518cae86f7226c42f8ca90c0e108c64c80c915be2cdc13389830c3225f4130825b06f52cde12d86dd00fe342c3d34adf9136217c2118c9901920edc56f8c3512422e3c1578b371a212b7e36f8ade966f217c44d8a5f166e33f25c7c89b10be108c64c80c9076a0ecc12d8adf1952181c13389830c3225f4130837b90be226c416837a95bf1b7403f81470f4d032664c84230dde30d449080c9064226143a38adf197e1edc3ec898695bf0324654842319320c1c1d48321130a30d449083ab15be2e3c4be831b120e09bc30387b91986261a65fc983130a0c1c3e186d319da26025c7c61913061edc360898713021d7c5c740c9986a24843a380c90f8225ec690889b10be32642118a5f04ce0ec40b08cbe997b248442f8d148193326465489830c3225f4211860710be226c4168cbd0f723444064825b04c20dee66682ff05fa33c4373820b036a0dea678c6530daa081c2f0807f07ae33c2688c2e7186a248465489830c3225f44f6842310be2b6c17f8d110dce01ec68ac0cd19f9344664c8423186a248442f889b0daa01fc0a48cfc819330d449089ed10be0ec40b680c919fb1d1c657ccaf0eb132f665489830c3225f467e889b10be32a42118c99130618644be8d11197a096c4bd87b30dba1b4c4c2807f13020bfc0858cd912f133360c881d3199a180a688c97b186a248465489830c3225f44f687471a3d32f61d88cbd19fb1ce43e14cbd8dba1b7c6884cb7807e03e264ccca90c0e226c416897f19fa32dc18f831d00c627843058267095a32644be4cb799fa30d4490897f0ea232a4303889b105a2784305826712fa0ecc1db89ed05ce233465b8cbc99fb1bbc65489e10f7a26143e087b7130e30d4490897f0ea21f624f7c19903e5108e3778ca90c0e30d4490889b105a108c4f789630f4a261c3a686250c3e260c4be82670e361a3c34f8985063e0edc0b587d899f3184c6544c9b8abe1e424f7c4230dde30d4490882d19360c6c1908907130a27bc1d087a5130e1d3415a89770fb2329465688cc93df326c1908985186a248418e889b105a0c7c03184230dde32a4303885f19ca260c4f787a5130e1d3430c897d0fb20f6c2ff85fd037206d41fb83f500fe00640b2810707720c140ea820b0d0e178264dcca90c0e217c44d882d1936099c67c89ee9937108c6548607186a248442f889b105a1d1c67c8c9a999325dc656c4e50eb1326e1d982af076e181c4bf89e10c16327438d897d195a25ea211cca90846099c4c18c9b0c4a258a64dc82d10be32a43038c9b08460ea467e4c9b8846099c4f7c9e119511f663ec897a884732a461a89210e8e108c4b186250c3e260c4be87c112f613bc69349ed856a338a211cc35124232a4303889b105a27b44c3842306360c8418f83a507560c74483898515be018c3af8c9b1a2a261c4c2875f060e181c4c1861912fa27bc1ed83070d0e17842ff81d719913456303889b105a25fc4f0860b095a25f434f871c9a1b13cc5784423884632a4416885f0c0e33f644d8cf98bfe06e468a4cbd9a3625ea211cc3512421d1c65489e10f8225ec6908c35124232a44bf860b12fa1cf448382b5076225ec4f087470c0e226c4168cad0e3a12b42114cad913620b434f81671a39108e1d8871d0846066468c8062884707cc21185e093db1edc4c18d0d075627b264fccbd0bc127be67589808fb32e744bb46ef9952181c42f889b105a1aa43ec86ef04ce09844c189e10c4a18643d2896312fa261c356898113de0c7c03183db0d0e17840e985fe93df096c67c47df823a0ed2377cca90fb21aa430387df063e226c416831d00c633944c186ef0642261418387a51959204627a87588fbf1f641d982e7119a0abc5fa89768fb332a43038c351242327c4c182670f6e1ef43e08987130a25ec3a6875f13de0e941d58adf0fb22fa44b147d98d52326a297c75f19fa1ae403587df10221f64691852e93df32a464f898313de187c4be87c112f613bc3db8987186a24843a68d278e7a241c692c2b50eb1348e338866f009d27be4b18c9f13061f044bd87b7130e099c3548ca90c0e30d4490885f113620b44f789810d6e25fc6928d230e3a349c66881b919fe0bf2693c1f1007e32fa691c2671a4534963a68d209a4734540dc86010832) (q (ReplayFast.packedGroup 6 0x1d844cf4b978b761d245cb4d1d868e0d2c48e4c8d8f2a15ec6464d119a22346e4e48669137534662bd892f176e24b268ac14d021d34464e48cd513752d3e4078b4e99fb24d43fa891a99f7214c4058cd58b72171a605ccd5138a19a44db457b8e9a302a2bbc57b00f615da67cc6ff0e121962678c7650ebe252a674c1510195335e0a880ce808702240214cd58cce19cc4da4ccd934e13cc46a4cbd997a262c27288d299931d8c3b2893c998709ac1108cbf842a196a65ec4e109e6233a65dc85b09c2218a65ac7e70a3a216a657c90d195b13844844c9380be043a5eac039006e181258cc65904361a9a439c17b10e529ae0c48a6a90fb09c443dc2c117a921de22683c88437196410d866090e7085c0ce486f830e299a433c7431631219626d8bc68033211400c48639062218a42fc82d10bd2166413885890ab208c42a48499092219a42dc83710c9215e425885a90a7210c42b48519052214a426c81f10a120ce40b884c901b20fc406480b9076202a3fbc81b0fed1fb641287ec8fcf20cc3f3486b86ae2a9203fc81500fd00ce01180329027009c6564045846e324a021c0230089010601180408057008c021401b810200ac00d407f902601fa008c01100fd003e007807e801b003403f401990ee0062431c8630031217e42f801890b3216400c485590aa0062433c87b00312196433801890b721f400c485790e60062429c85b003121464298018909b213400c480d90de0062405c86b00311fde42880188fdb215c00c47e790ca006203ac075003101ce0398018807300e400c4037806e0062019c033003101de03b8018806b00d400c47e38fee1fb2035c80b00d5013e405804e8fb720343f3406b8fc601aa027c7db009d327e15f8c9e99231d2c3aa4a658b722992634c60d18d12f461658bd0990b1d3467d4c818e9a32125cec74b17392cee0468b3a960f1dac5834af78d562bda551c36d154531d63048c9097cb00e46404bc985ba31d25c0c60f17c92d0e3d78bc896671edc5994b218f7e2d0a531c2af1701126e2708b2084a700e453140bf805a02fa128c08504a505660418158835f021412840bd805a02f2017c02f035d0fbe01883ee87e300c41f843d380420f4a01ec0870935006e00d803c893f021c24f449d810e1272502c761140932b610b8cd4992702346494c6b811e31aa59fc029167d2ce60148b3887ff00e41ff43fb80720fea1fec03907f90f8601483e0808b00cc02244b3811e12ca25bc08f096d12d604784b4815f009405740b1804a02c2135c08d04d509a6046826882df022c0b74041806601020bac08b02e9010e019804282e3022c0b849f7807227da065c0350195033601a80cc838b00dc0e240cf806a033a1eec02907b902ce01280b284db023413641a5804e06920b9c08b02e5072601b81c8838f00dc0e343e380520f8a1efc02907bd0f9601483e48347009c0d1419f804e067a0d0c02703410676013819c9957022c65a4ca5804a335a629c45f18a50cee014833a993f1d1c6564c93842a09b252fc12f0a9e204603083408f2f00fc07b46ef8896197a373c75f157916f61a187928193032442f889b06b20d6c03f86ef0dce16f41338a5f0c6a1c8424085fc8b7b260c37380c906ae24841ae89870e9a217c44d835906b601fc1a1881112f616f439d890704de0ad43cb874d0686324a2dec0c906ba261c1a189850ebe292c064835d130e1b9c1ab89210e9a0d0c2de890704de0ad4649cb13194916f637380c906ba261c4c2835712421d3442f889b06b20d6c03f83430e7a25f42de8c9f12c52e3e2d885ab02da13fa408c9830dce03241ab892106ba261c3a6885f11360d641ad807f171e26144088343113620b43c98c390ed226044bc86d51925204644d882d0d521ab44c08c9312f21da44084c9388961964330868d05f6150428a4c4787d2157c25f8c468dcf1b9c4bf86ef01920d5c490835d130e1d341a18cab12f6324c65782e705c22334483826f053202e44bb4caf9926217c44d80c906b20d6c03f826706ae24841ae89870e9a32bc3ab889b105a181c30587d90d3e25f2649c0c906ae248464982bf120e233418d816d15d132be18f816b077532ae4bf80c906ae24841ae89870e9a2e3c4c287390e7625f4483860b197132a62258658971f03241ae89870ebe2e3a651c16707752e3e064835d1022261a4f6c49109061c823ecc71b090a1c8a3cbca4b0f2e30e43b48551130225e4225853b0a191b9e4bf898301920d744c3835712421b9c4c289ed0fb225f24f6c0c906ba261c1ab892113da2e3a373c0c906ba1b9c4c34be986860dea377c0c906ba261c37787bd130a1d7c3e0897b10230d0c40846ef81921bbc1ae898710be226c1ac835b00fe0d5c490834317d218c439e89ed120e09bc651897b0f7e26143af8a4b194b1d343548b090bfd328e4c189870e9a160465183f712c6274c60b4ca38e9a2c243014be9930625f45f4897b01920d0c1ab892110be226c1ac835b00fe0d744c386ef12fa1efc4c285bd12c61d3464fc6191955326627189768b7b1d7c1fb86370b7a292a5f4c9830c320324377835712420d744c3874d10be226c1ac835b00fe0d0c5f48ce8986b112c36a865897d31d341fb86370b7a1e5c59bc55912ed1bbe064835712420d744c383430dde25f44f68b37171f1d344f087568ddf) (ReplayFast.packedGroup 6 0x1e9a70fc00b0012001c70f4c718016002400387b310921d846388e1f84e609bc3f6881f1c3b0c6c17e4e1b80160024003872f0f4e1ee43d988490eea27460058009000e14642868cb4902b01fc36c805b00b21b7400580091086001c406848b0922208c40a805706ba20944e882730ede31c470cc00b0012001c28b87e70976217a70bc1e9103515763b5834f0ab92e9e0058009000e146429d8ba70fcd38563d887a29c2715945504351836e0d7c155423386a208cc5254e11840a196a60ec76b1839383e27588289833188460c4e0d86c62a4260cc1891831382e0b683b89c0b008c0138e049c13054c0a683009c0f15bc5274e0584ce07ca701c5190ef10b3612782cc9c030164011802703de07cc11c826c9bff06a43a885f09bfb1abc37a4dfb86260a126fcc67f0cb137de2458516941b0fa450644bd8ce600620c5c52b1525061625e818b030a02946fac3d1079a289a6f9c8331be3136425c8a2a9bdf052c1bb4a3d856e1d4c51e417582ea05bc2ca81450f4d37b6077814702e537ae1698a9a9bd3062c60c4de78d121a1c0314de580be01743524a0387d60fb45014de387860ffa66ac2ff04320c12400c1410b590a0e0c482828e67187466a42838b921ccc14147cd86da0bf223cc8a7001e003442d44038a22145c097846100c50fbe0c287cc807b16dc30487490d5e17bc3af86af0e921e4423c840300621e4c6f1813f0c1216dc33980850de61f743e988010ffa171c23c83bf08ae0fbc2ac803c88071abc30485b70ce61bcc20185c69bc708c463a4de1861a0a126efc6dd0f59377631e803f086128b62dd8a2c9bb7003c00880349bb305b407c4dd78ac21af25f7c2c917dd374636085fe9b9f0e845654d13895e16d25b5c2650e3d213e0b683b490332dac6be88f91b9e23ac58b884f1032220c3b58b7b0cee14cc29a87d11a2623b26e7cdd111f2213c40c888311da15946e788ea9bab18644794dd389da2bc26e8c8f911d6213c44188191ba1344e2b385651a2535f65b58d7d13062dec1648271061a0a142618d489ba31dac3c886b31b9f1dac5bd86770a6a14cc6b04dcd8c562b5a6e5c4b911d5372620983c307bd344e3b58d129b8f0f1c24383fa9b8b06245da4dc383ea0bc25b5cdc311f623e447688eb09ba2f845b54d139402344c6de4085810e021437b469b8ed60d346de46998d321a6a2c5cdc50116023c2c585b49b8735f46e14b9f8b762e7a6e2c08b011e16ca6e1c9cb05921d5c3108739136d147e28f84c69b8313744c14dbf952614ac4834dbd8d6a1e4a33bc30f0cee1dda1c7cdb312050b361668157071d36ee4868c05120d36e61e2845f07bd36de6a687569b6b189c3aa4b558976131a163c271058e2d52260c4c1099d049607a80f7024a05ca6d9c347162d0f061e083f08f0b19643c2850c85830c241604db1890e11426d6cdad0a1936be05a82989b5b053428a47eb82b201ac3f54dab838618126bec2c915fd344e1a7834d1401135626a8d1305de33c448c8d7d120d358e1398d629b47185456b4d7d9b4624344708d4d1a960b4c6be890d157a24226d4c45d096535f61a188c309ce35f261ec30b18792226444800d0022003c4264da3980a2432673c4e1132d27ae2958ce6901314745bd45378a6e013c40444d59b4627ac47540bd801e1fda04ac4d5099e025405e4da784ca1c8a6aec5591ab936962708a9a9b47344c6a788f113d70b244f544bd897a0284264447b88f6133a6d0c5650d79353e2958b7a9a27344c6a74d9f922a1abc4884d9d92261ab448a4d7d85ba0a9c05a8d551211344e6898d7c9b371adc4d54d998c721c6a6cbc17d0411363e3b58abc9af302d42684d139a26363c3b58d789b1f363c6bc4d958972265a6bccd7911f9364e4b083451265363e6028d791a96363c3ca855911d9364630f87549b1f139c1578343054e02d44768d558ab2361a05fc2990466355405f4d8d82aa16126c5c9b70d5a26d26c4c5b91321361e25c84d09a27344c4c24d85828e0eda6c1c011001a00da689c8eb0592344a5f7c18917dd36062448c529a9f241c470890d122e353c6bfc739121d35f64d788f11aea1ce44d34d7b8d8217f26bcc2c91809344e3ab86211a2535de28d84bb09d12dae39c88f289d313a45b54d7585922c0a6b9cd4b0ead21b6456886d146135c6315896a9adf0b243ab4d6d8d1e1c626b5c1a9172d35a624a85829acf12e42674d6595f22552160c24f05820e2a6b1c34b053135861a7834d1461357e05a82a69abb021c04185869ab716e439b4d59934e26342a9899a9147228c008800d001e1f9a6abc76b0ee226926aac7db0fc1354e4858553121135464c886d3131d353e3108be29a9b353416782c511c1353647382c91205352e6a582bd059223fa6a5c8e1056a238a6a4c2c90eb121f6184887c9a8f1dac3b4893c99fb33f46a389990abe262a6a3c5570ab2262267ec9b1132e154c4d24c8d991a33f26a2c483091a10ca6a1c34506160e2a6a0c207192934fe5cc898e883f107c212871c9a7b34f447182d3118934f615f82bd118134ee4968669125134e63aa87410e8e24ca69bc9bb0c4223f269ac243048e05fa699c1bf0c0934c61038d050cb534be68286589a5b01f4244866104360822695c6330bf934a63b287611289349e64587549a47123424483c89a4312341ff4d1f8ec6)))) (q (q (ReplayFast.packedGroup 6 0x38960128e250e82212c706c7b71c193896004800700161cf44268daf0fee0b240038009001620b46f087589c370ab416e80ca9c2f09140e34e0585ba05b41d84df3834e0ab26ecc7650eed37160e382ac902f1edc40b4daf804a0b6c31d8e04902f0d8c3d2481586c6212a24fc4d70016002400388311976139440a881688eb11d424f4d5b8a422ff266bc4bb0a4213225d3c26f05622c22591c6c30f952c1631a85fe948708141824845847e196a41bc26f056236ba411c24906fd0096003800b00120094431481f840a290a3f9c31307150eae2b783538f6a1e8a18cc6ad1871009641684dd104600945fb882680ff1db46ad405b8ec62d5a02bc2430609009618c807f109600940058009000e009c02b881f06360a4439e82af05c220ec3fb862115ad015e411807f10961d340148023001600240038027056a0eac3fb835310761fcc41b86070c4e18ac30a85e1108a214441f80570df62c1421a4057804e00a42f0867d063201fc02b800b0012016c00385fd0bfe0fdc0e2823908a201e41ac823f193a15f4182854f0a1a044241bc82300fe0a6442548298d721f723f9c00b0012001c3fb83531b891f9e243860486a7188414cc2b515ad04f63a68353053204f43ca43ab905201fc42587e70756208a261c2fd047e082a1d5c74d0016002400387f3075620542618832902b0b9c40a47f38016002400387f3106d20a63f3807f1096208c01480230016002400380271052099c5d388371646214431f84b103da327421782470bf607225d3c829001600240038ba709de13cc42888170c7e37625d3c2b519ad20a63af82b50e9a002c004800700322e9c414862515ad2e9e0058009000e00644f8883b0052009c31e8b5b0bc12c8e3af8ba710762d6c5914ba7856a187c56b4b238052009c31d85e08fcf208c137831900fe212c3a6800b0012001c4248321164620cc6f988450f7a20b43f38ba70a76386a5d3c00b0012001c3c687390cfe20ec42187670b72385c39b47e7905a002c00480070fce1da425d873910762e9c3c6867f1ab6210a5d3c82d014613b402b805b174e152270dcd0d106d37ce00380090016212415a874d1be52c8e41182b500fe212c3a6800b0012001c1738b23003237ce4f88dc58e7220ea591c3190642008c004802704ce381457881e90c6a0d640e44af18f7a2c8a18cc82300fe212c3a680250046002c0048007104a09cc1a5831910921cec4268af1056a205c6928dc5106e05b46f9881b05ce36bc0774df3800e002400588490e7220ec425873b109a0ad4692874d0c421d6c0058009000e378626e88629bb30b9c7024dc58e9a3012692c0070016002442f4af180160024003884910960024003800b0e762134261c82d09da1d345784319904a0c64411807f0986207c4258d25055e0afc40b873d102a13e441d84d71052187c6934d258e9a1d643a6875709ae0094011873d105a20ec2768621102e206c0b682e701f1130e4258273061a0ad466b828516f6002c00480070986217a66bc74d0eb1205601280231bb10c66412800b0012001c41b8319109a001c0058009106e2dec3f9c52b10bd0eae26b8d24863301fc42588250ed6208c3a68025004e20b42958b7f05220abc602407f90460c643f98de107561e7c1ae836506ce01fc2b78483001234b44188753106e001c004800b00b2016c65d8815108a20b465a881f0e7a1a9458a8718996b0ad460243ab800e00240058de110921fcc2a8831910461e943dc87b7106e006465a85750ae620c466b807f102a002c004800710be0094011800b0012001c6e283ab074a03bc6f94dc58a560bf41028b53108520560038009001621244128765105a14ac70d874700160024003881516f6213265ac747106e001c004800b10921f9c65a87631c3620546e2884c902b009401382910e7a0abc40a4e1b800e00240058b7f1091378641183190fe620c43a987b300160024003873b0e721e94426883b105a0d741b2836704de386c412807f0ae634b43f388430ee2356a3f9c31910460024003800b0fe621343d187b9106e1d1c6e2c2b5180a217a40ac9f110751fce01280270f5a1e8c1ca839905210c66411881506ce371418c87b91bc10c6640f800b0012001c3a38367106e20c465d83190f4e15d40a687e7142a20943b8873b0e7a212441689eb10761d545dd85c50ee90c6640f800b0012001c3db80190e7a2f8441d404f809e1fcc18c4dc59046371440a4e238aea14326f0c5710f4d37160058009000e0ad43a383671bc21e9c2b88dc49bc30ad43a3800b0012001c3dc8dc599761d6230ec61d1b8927460518de0902b208c40a86d10dbe274400580070012203400c873d180621324e8c823102a1b4436f823d048e20ec0058007001220343a889d10031386e0058009000e385e25c886298e31d4415e8afe93a3008c01389f1055e0af470b481590460164004807f0d9e124424586dd0db2082c40a89d100160024003880d108631c470d4e218e721a8a70fc32105f9386e0058009000e386c39c88489c3716ec3b08c5e98e3002c004800704e6387c1ae87ec93a3210c0058009000e006463887b90f6621244e88b5298e3015c0038c709c330d743d34c718f4e38641ae810e902b01fc36c88430016002400386cf003220ec33286dd101a0164411820b0916124440a8e1b18e2) (q (ReplayFast.packedGroup 6 0x225c44f84d7011e02345b2871f0cc631a42f988ab0b7619f44594bf38b3e22ec047808b0a3239c42d845f3811a023c38f866307d2181c3a284b918d222ac31d888516ce17cc537855103520b3c3d4888d06c6224a5b2ca630b1613e444b889f07d22d8430387450d522fcc2f74b61913e298c2c5874509f2225c047808d0e421aa43648bf3115e0fa430985ee94c7227c3a28a63117e2d84440889f09be29c45b28a9a94c72d842c5889f09fe298c45b859f11761d7c3a5888109be02340458a7115361d5444982af0c0e0ee464e834317f31aa45254a63913e1d2c44084df0eaa181c5314bcf82fa0c125b0c89f0e8a220426f8b6105a20afc449888d0f8222dc23e875496c3227c44084df153511f604680890c0e18443138bf888f711f423d4a6395361d545bb8611115d286e3b2830b0eed11de23b847d0de5167e2cf87b10f76286a3c0c44d0a19167e2c584d716c2298c45f8bcf0f02220427c88971cfa22dc33f859e9cfb1d0460b4bcf94c622fc5b0858b0e72167c455867f116e186456b4a638b16135c037806d00e2227c3a287390e7622ac444840314c527ce31889f296c32f3c2c584d700de01b4038889f0e721cec3a288ab11122d84531ca630eb52f3e39c88bf0e82162c26b8bcf115539ee5608884943722fc50d8739115539e63128c2a94371d0445b861914362b36566889e9cef0b2c3ab4e75855a078c1534e73821a0c0a72bce57113d39c6037806d00e214ac29088a70ad6228a737ca13115d39b62718b669cd714843ba4e698cc631a2733c6730b8d39962958c429cc7043428a4e618a562d4a72ec6130eb5396666881c4959b395c5664c51811a02240dd82df03e12b3662888971cb222bc3a2808d011602240368acd11361d54713862b055e2ddc442888103e203e407b81bb1cb9397e07c80f71cbb025c0674e5b8cc61c72566c607159931463a28e5b0c0e314272dce5b011e022402a8433086a0f0c1f14e5b9cb222bc04780890c5e10cc21a889b07ce0f2c25c8745011e022c26785510ab2229c2d68519098d396672b8acd0bc6023c04480710c0e184c6f188969caf137444d4de38866378c21a4e558d0e0f6432c848f0791394e1ab8e53023e2852729c73d00ba0d5c16a8291054a0bf417f817d023a067c0e983b09ca3099c38d4e318c6238c2727c91b129635ac4a24e178552385c1534e4d8e9230e2725c2070cbd392626587290ea9391e191832500c536f630c8d38947f19441128a3f192908be1178dbc8ceb1dd43bc867506221f5a722c46f025e018a721c11d0221390631a8e3f837217fa71ec3f50c0538ee1b387a69c731ecc71bc6df06ca1e9271ac88d001e003400888549c67099c3914e318c6a1a9a632c4b10f8216d25aec021003e1732419c881001e0044006883296871aac48942c192760b044a844c1931e319449d440396862d721dfc3bf0981001e00384029bb7001c6ed4699800e1a626f3c0071bcd360e0038d829a63001c6984d41800e350203ac00700e934be0038d2e80e7001c0394035800e00d203bc00700ed00de00380368073001c01c4bd5800e2f5234fc0070d3d31f60038c7c992b001c64a4d05800e34125a0c00716812ac60038ab094fb001c53e4a3b800e28ea031c00700c528e60038a388d1b001c3464185830a2eba64dc769193538be31b86029c5b117c2274e2b8242043a6f0c6270c321fdc0cd880a9a4b085c1044a27855e2b5a1f7c5590b050f361e883cd07dd21be2588633085d008e533886f0045060e0c380238306289a005c2db06ae323a004c36305b60aaa003c023001600240038de11a49384636b8e109c531b4c3d24afb8e8a1dc457d4d558f5e1e9263bc14901952a6637d85b0909718d456048458c421d72421c30705fd20fe01e80189077071c123884490630ed41d887150f8520b625f883a804720b401188309077157c268482789521c6206bc15701ad206e303875c902b14ac63b429f86da1e9202cc769153100a630f875c804f1ebc3d340258e963552011c2af005220ec01280590046009c5cc883f053e205440d81bb03d207bc11d86070c6a09b44138754902b0a7c014883b004a002c00480070c420b3c3aa88590e82205214fc025005220ec5cc883f055e002c0048007191e1fdc310829f0ea9209e01287430e8220fc4258363191d127e25c84d2805300940058009000e1cf442688430032209c0148e29058a0b2442c881b0376127c509880c9c53002c0048007105a378441387589c0314346d7c4910cb104e636c85730f5900a6014882d004a0a941578830826f04dc09c87949063389c418482780160024003829e8053002c004800700520a7e3a288628053002c00480071086006439e884d1b5e00a441382c5053e2bfc3fb429f80b220940128023004e380414f81ec904b08ec1364029804e00a46d785e10cc6002c00480070e72212439e884d004a0d8c1ab882519e2383e18687769b5f002c0048007108620b439e884d004a181c6d7885906c60d5c4258825103218f470787549b5f181c0058009000e1cf4524884c908720b40058009000e210c40687431b5e20c426e87589c4b1eb437f87a69b5f002c00480070e7a213416282c910b236bc40d484380160024003873910921cf44268029004e18b42f086630cfa210c3b08e25141e209a713c4dd1535) (ReplayFast.packedGroup 6 0x1b8a2a3c54700be152a0c1c61b1715007e00f8182879b007c1e64a038062280a606c78f09a92f6e3b38c0c974313cc5ed4b758ed63462594c43b1ca927462758d9090db09c44e847eb81061faa41ec83d10d92bf63a08790956f1d3457e4aa18ea63112536c747196919de3b28676917f13946f548bb892234b245bc6b71c9922be3668e40915713745d740598e960162416c74b1059229e3b48dd68af71dac2bd489f8da618121a8c2db06a1226e11f8d96912f05ec69248939a9e26a2447c431090210d2446c051001e0034008880c910b19cc50d487b86261cac43d458b80a2003c006801110b111f65948070811f014436e825300de180a046c09b18ed02261b682ff055a052461780ca80e301440068011001e2f52037c051156d01b60078d8280a301c4036806f1ce22224618889b00a222ac5d0889716ea221431e889300e201bc0368e711112162c45384e7011222ec55088b7011a0ad4536888d117e11f4577408d91262dd4442858b114e01444558ba1112e18f404488bb154222dc273808d111a11f43ae408d8b16229c2738aa88113223c331858b114e139c02888ab1742225c31e807100de01b47388889011e02340448e57055e0ad40f8888d037622bc5ee889f116e1c8c38e87b70d52314272bc75915521d0c4468e57115d2dd6038806f00da39c444488930b16229c047808d1d1a3a4445d888f0cc6226c2738b751a92189c3a088b7117e1edc3914e919d1a224c038806f00da39c444482c90b16229c55088b70c4e226c747c4e70eb92a86047808d15421ef43914e8d80e201bc0368e7111120b245d0889700a222ac31c862f116e22bc3a18afe9d170b541b182a49d13069c5564beb85622faa742c3131ab52f062ab851d0b052e8602888ab0b16229c047808d1d0a1ce445d888f09de198c5d086250c2622dc45787230e3a1b2445f8bc10f8d2e8602888ab0b16229c277807100de01b439e8ba09d0f0db41524aa180a222ac331868f15413a1630380511156162c453806f00da01c4277875d1ce222241648755110a1d0c31888ae9ce3014439e88aa9543223c45d455b8e82156c5504b69802a043a447c0511156226c39e888f0b16229c2738a9b113d223e038806f00da222416288930b16229c44d852b16f61df4447830716d1395e02888ab011a02243188b4a9c1f028c15982848d7b156c35e4c51973a22fa028ce8500a12f0e2708c06914705ec0cf405180a239c2440c7651c1d100e04f829080ab081c32d4051880601544408051117e181c30586190c4222bc45b888518a21edc44688930e8e2f0a201c051117e395c30386190806228a72bce570eaa3a163a2889e9863162c453849b113d30560d982a4976b004c0584ba196ea2222451c8a3116d2dde36187b716770d743d248a380a222fc2e1808f011a1c843618b3a80ab0154457858b114e13c62798b9880ab162c45384f1112e015431b8633110a22dc169859e80ab13c444b8051117e03442e1858b114e2ddc02a86c9114501562c5808f011201542fe83f509fa2e4e1f18434964f332c1dd44f18c3e2e4c2e18401164e2e843248051117e13c45b9888c89e3162c45384f10fc92e8630f8b7718552c9e30f8051117e2c9c3db8b9391262d861688c2a964f014445f86c90b16229c278808f011a1c8431a888505a602340478051117e1b2438f86630c3e2c9c5b1889a964f1c9c3ad48b386c62d12451c8b70b3f13cc5d6408b8c322ed2029c6c9164d0146038806f00da014444487410b16229c686888116c201442cf88930b86014c3038621110a0b9c6188ba080a3226c2c588a709ce1d0439d88bb0a560154028854f0b3e224c046808b182a0c6c5c9858b114e1d043af806f00da01c41a184230f2a1aa42a885571146144417d8c4316de198c32d88b2982b162c39d88bb114e139c742888d182a1aa45ce889e982b1d043aa8b99182a22ba742c58b114e1d7c295859f11261e3c046808b00de01b414983811d0a0abc5bf83b09d0b162c45384e715d92e4e5c983b09d07139c5774e818196385a73dc74b0ab2359a60ac6070c4239ea2cfcc150b16229c7408607113e188430584e1110a22bc628859e986330c40d14e818e8239c273fc5b70be139c62c588a716c32d843aa402589b20092737c2cf160528be3a685b70c1e28ba6dac7c70e3d30c6046808903e605e40f84c1783e607c40bc81a2982b22343a68bc38572162c453875916c3138444f458b8b16226a566c6671785298e189826f0509167e44082d11535162e566859f1126162c45f8a6316c213e444b8bc18e822f025f9c795027613425e0c08d011201bc03680710eaa1d6430386130c3e18ac15788af115622145a581f3111a066c15a8888959b162c45f84d715992d9629a87788b3f298c5b084f9112e135c2c588bf0e82167c60a4b618b162b3445f45f38ebe1e522cfc58b117e1d04531889f09ba2a6c3aa8bf7059e181c4468c511109162e531859f1176023c045858b0f6a22dc2f9889f0e8a2d8428c8e7116ca16b25b0c58b14c6227c3a285f30f72224c3da88b716c239bc5fb888d1b6a221462886370c6230c444b4b6589f2305c44b4b61977617ce26e889e8b17298c2c5889f09f2225c3a285f3184a22da2f9cbf3113e298c2c584f9112e135c5b085f3115e18b45e088aa8be72d84531858b09f2))) (q (q (ReplayFast.packedGroup 6 0x36fe2ff85fd048a12044448dbf06c22b046a64dbf8bb624642ac88ff13b20d6c75c4d018c0e12c448286130c5624444708ac111fe27645cdc7c11ca12aa602885db12321d043ac82af0eaa181c38c871d073a240c4ec8d4d05a223fc13188c3158224445cc8613121e241439c803f0f8e13e421a83db0bbe018c0f78169054603da3a3c2af0c0e24544f486190c4e18942ff85fd1dba243c4708905036a01bc39c8ac107ea21340a7814b028a241c48b88ff013a12e415f809f118600fc07b84f9173624322edcaa90f421e7c3a3856f0906242465787450bb61d543038eaf0e3227a22edcdbf11fe0d8c4818aa90e8e24243a2856f195e120c24687a10eaa1d643038d011daa3534168890f1222230c2ed8613120a00fc2174dbf95521d1c48487450ade32bc3cf87a1052636fc3aa87590c0e352c75789e904ce27b26dfcaa90e8e24242b78caf13b22a6a3a3ced311fe2aa43a3870b13b21e846df89170e72243c68087569b7f3b4c47f87470e1627643ab8dbf122a2aa40a9888906de240411d870b12061e7c3d086070e36198c50d4dbf95523b4c47f87470e1627643d089f50eae24443038eae95532aa439c890f1b7e2444773c907173213744844dbf955236fc48187b306ce0d943d186dd111136fe5548739121e29fc48a86191b7e3b4c47f8ee58e8e27fa769c37506e622226dfcaa90e72243c53f89150c32241c36e87a31da61ec45f1890c955336fc1ba836306e6222455486dd1daa3b4c3aa87571a9a2b0431b8ee3920a3b86271890895532aa476fc91113d21d0c76dc7551db3242426e89069b7f23fc76c87a30e8e2aa448a8edb122236fc3d187b906ce0d944448caf0eaa3b7630386250bfa0fdc4824edb8e8e18444fa875513b21ee46574ed98e8e2aa448a82490f3a36fc1b38889090a1b7448889e90eaa32bc3a389f50eaa0afc26b88c31daf05b42d94dbf93b236ee4838e2712112aa66dd82490d921b3c3ce891111120d9c0a28375120623fc4ec8aa9121a1d0c5fb875709ae184c2d984b112092aa62c08caf155136ee48b8ed31b7e1e8c3db88ff13b21ed46dd4dbf8f461edc48187b5121a0db46df89009dab181c2fe8ac107ee238431589049da71d144844ec18d9e1e8a680c6070c163abc4884b638c7e1c8a4fec03f08591c2e1b3836511110e86385891107260abc39c8b87121d0e4e028839313fa1c2c4888741074215445b1878d0cfe2ac4489816b0d6e304c1da4b6380a231f42c88af584ca0eea4fec7670ed2244c57a890a87430e4c4fe878d074214ec3b4890a93fb0144558878702d616c438883ba874301441c987410f1a14ec63e890b04ca0eec1d985a306863b3c35489090abe1e621c9c0510e72243c38589110c161d043c48a7d095e0e840b68393074e0e8c461871f0d5227f476088fe93fb241c2768739121e182c15f8a6e8743014419089010ed629f425787890f161ce4487870b1222182c3a085b10b6a135c1d0871f092227f41578a6e93fb0ee4680824911110e860288a7d095e1e2c2da85b1064224043c48739121e24442db890704be099c1d08909097227f475e8889092212247658471084a1912385c0510e72243c3a0870b0d9a1b2c444816516c6099413386fd0e0e31f4470878d0b6216d431083a11d7a135c768cd4b0eb52d8e38586cd0d9622240b28d0116c6241431984b10e461e243c383b702a616c2680c05102ca0eec1dc878b14fa054c6834b638e72243c30f890709d61d04680470b8e72243c48387411d9a18cc482870b0cc619fc48985b916c51c2e3a089071d9a18cc48284eb0e72243c1e7870b1d9e18d4303871f0f1a0e441d383a10b621544275875b1a960a9c05a8d8712113b3e028878716d631f2385c0510e1612bc53e878d0a3214ec5aa890a9d9b014439c890f120e3b2c3318ab10f0e05ac33f8909122612e426e85b91d9a12c45b189049d9b17f41f385b10aa2133a765c0510e361c6413284af18fa29f43c64ec99cca245a763c14f01393b163318c429ad335a43904da988fe36a2761c0c100e5399e1e58e669d8335f415244df89be361a75fc03d12293af60a88153054d3aee10a82689d7315ec4804eb780a216640b58d050e3d3ad60db8b449d6706d40f74623879e188c2e34eb1838617fa73dc4d91cf53abe0a985ff0bfa3ab6246806e9d5714ac5b74ea9958223fa753c22305f93a961f486b7158d28fe028844d088a04140868063147e01d2751c75f15c53a8635b8a2e9d3f14846214e9d8aa22eda74dc75f0f2127f64fe88fe9d332d4c4894e97920209cc47f4e9588c21142749c94103122392748c14f06ed3a3628b850d0246043a738c05d0a9d395e4a386731281395604d810e9c9b01443d38c310f453906028800d1bb52d0e48a8b43122127ae4f5897b0a4226626f5c3e108e137a623f845d096d375e19d85170a1a048c235854e9b2f06dc15240d781460b0c06b4d9180a2081464a4d8382560d026bec1a71cfd34b61b98cb49a4b0d9c1b8895f0612252268cc6d90f4532d636d87a498ef0924372484980a2003c008800d109131461ff8c45886210cc23283e29863053c4fb4c2f807e07ca606c03f03e12f6e123806d80a201b25cfc1cb1af91cce3328732971709e46064b4f8e922f6a550c64b169d1b8e1598aa08dc319b46f4461b8e922e7a2a5c6e100fa) (ReplayFast.packedGroup 6 0xec06280fb05b2174c19387291bb60fe40e8472983860dcc15241d1864e174c01d80c50e4e18140dd81d08e4f1b7436f8e4083a30c9c01d85d30c0a0a8c3d685d3064e00ec06285fd0c0a0a8c0e180fb1bb607443a2873b132a181c3938e0d0e7a348c4c98e6713190746303874511da25443d682cf03a100ee19380fb0ba60b643a28ac905520a9c54781a703820dd401b806f07f21b742fe860712a223b41678729007607462b7872a807700ec0e88d2b0e760bce3e587a283a3010c27d80f4807723b44a8803b05e61e8a01dc2cf0bfa181c69584f9132603d4127803b03a12f3602180f68e57274c3ae47298e8a174c19382d9055203ec0e08037054e0dd403783f912ee027c36e85fd0c0e1ca42b78d2313a60f2c72447298e8a174c19382d90552070c07d81c1006e0a9c1ba806f07f202b404f8ac912a22a3c47682cf0dba17f439584d701d61ca46958f2713262eb44c6472989ae1d144bb84fb0e5211fc223843b0e7a192452787b50a9a16c2394c7291eb51cae2e9832705b22a3c15481a703860a9c1ba80fb038200dc03783f90e8a2b244a8872b12ee02b404f86dd0bfa1ca407b8173174a25942758bcd1eb72ecc1e44bcd88fe111c21d8bcd0e7a19225e6ca4f0f6a15342d54ba59e4e1294249833b08591cae3a288ed059e1b741fc85fd0c0e00ec0218d2b179a264a2d3c4e717490c9e3a18745131d03ee2e983270e8a03ea179c04301ea03bc2d384fa81f702a4061809d01f62b2416c82a712a224ec1a1872b0e4a1cec4ca830b05e5174e3a08745132d0c9e3a187410e8a265c16c836d1d0e0a9c06280c3131e070c64781c100da00d41fc86dd1eae1e942fe85730ade12242e9832306360c9419381110f960c1467c820a8ba70b643e68abf02220174056820b052219642e9819e9eb3246439e89ba9eaf0db43d64ed58ada3b527aac25d0e3932c63058cb09ea712e43a587369ea308e41354f4f8c561d6a414c6bb10513d3616e8ac29e970d9c3d24f4998c21e943678e40870b1d7c29587791c4e0e1455e4f47989e26327a2c7150e1208a27a1c32f065a018a7a0c5110a1a041422280628bdb1d7c1a4874d0bda1e4a79fc21b1135340e1948d029e7b3cf446482b911893cf616882bf12393cee46c82d112b53c1e3b7876d1279083610c820c81bb0abc79c82a91c8218141fc8863019617fc24082a506c63a1c3d180dd12a20b14167890911da18d439d87ca81bb254415787b50f620b14167890911da063c0bf804503d2039c07080dd0b5a0a4410c8f069e730dcc7664f3793ea263a79ac203001d2be63a08af89e6718142ff8f318c5e0fea797c6df0f493cb64ef875c9e5707040d986469e530c7c18e80629e4f18bc23e432b86560ca40314ce986da3a1c3d682ad05be33a2792c8ed0c422632675c31319d53c8e1ab82a49e4323b416789509e3f157c7364ee985f63ba278ec6c50d8e003278dc6590cbe090c36280bc9c8b3914479861513653916305862111e9379e4dc862111f501460288e44800f01440034ddb80a2376a34cc0510d3135060288de69a6301446984d2f80a23502682c0511a5d003e028800e801b0144006401180a2004234fc0510d3d2f960288be498fb014463e4c9580a232525a0c0511a092ac60288b4094fb01445584a3b80a229f251cc0511475094e028825280830144020402b80a200aa4fbc05113ed018e02880628d1b014451c421380a21a32027c213009d2b763a18adc9e33014417e82ff03fe04140314f178c661b2c78ac3f70c013c4e028806d001a004400780390c013c462db860b0b8d3c3e16289f4977b16e45de4f0d8446068a785c7a517b60ab2784c9cd0692257225ac5af0b66119c25a4e4780a2391a783c12f06793c16113822505213c0e29587789e03356c4774eff80a21a3432d4a998df22a6205ec051002202f2618c0510552180c61885fe9537135c50986ed12b2263c54d8745058a1d544f48efd8e7a275a77dc66714353be60918e5494271d0c5094ef79256249c5ee892e9a17054c6854ef5848e0712779c01500260f8c03081a29de33bc44e7876313493bc63af876913453bbe4e5875f13993bb632f865904860822775c051001e003400887ec9dd309041044edd890e0f1c2274ed9802e11241054ed580a21114031853d01fe1442766c6df0f593a0e3058e829cab052472a4eb98cce244a593c153164d3aa631685fe9b7f18bc2ff4d018c1624421d0ced9074130361a18aaa969b0c1c28c8b4c95a31adc4894aa98c7e30321d0c3a112111b9e15f88fe8743176c48c87410eaa1d641a186e70d522aa44888ad1121a1d1c12485db12321ce448786190c3e245448286cb0f7612c444483a102a605144818c2105a213e44614ad18d52176c48c874106862b42593c14b0a212aa637386a90bb624641a18b99121e1ce43a3c423122d1b9e2ed89190e821d643aa83430e8e2aa433186e7121a2c9c6808910964f0abc30385db12321d046df87c11d9a245c3af8ea911fe352c15f8267118605b45934ea98c0e17fc1b08ed500dd36fe4ec8ea91a991b9e55485db12321d043aa87590e8e0d0c37389170cfe244c3b38abc8dcf176c48c83430dcd34065cc890f0cfa22dc4894aa98bb624643a087550eb21d1c3038aa9092a340448685591b7e24445cc890f0e72241c48b852b0b05)) (q (ReplayFast.packedGroup 6 0x3e461578f8f80761d5a72ec03b05963972602c03b180939260078e489a271f046894f8d88ca11ac2da4f8b8ce617227b2c25b1e630d7c1dc4c8b84ce18d40f8417194720ccc2a0853b10d60d5c08583b3076e0b740b8403b8076322a796c6c50d8e39026a8c71f0e3208dc10a863b04d133661ea842f08ba0f22595c18f1d652b362588b2a94eb06d47b84a6b8bfa181431881c4941f14845a9487b832e0a423a2cccf1261174e2738920864f18c42ff42c1867610ba06bc52b124100ee3a287250076174c06b8327121223b416086c9141e205c4a88a6b0f4a1ebc3da8995131621ec4c6862d0bfe17f40e1848d1ebe15d453a898890f71d1401d89090ba60b0419386c9102e254406b88ed141e29ac3d287af10f62652535c6c906da0dcc1ba893b1ebe12342fe862d10fa2632507c7450ba60c9c16086c91eae24ec53f899501ae23b401d89090592283c535898c941f1d1406b88ed064e174c16086c90f5a0dcc1ba8f65007624243d187b505923c9c796461d81860bb2160ccd90c3a1d1406b88ed1326174c193803b12121c943a182c10ade3d7c0e183730f4a1ec43dc899512a2283c33186670ce626444c6889f0cb217fc1e38f3085831e8c3d68f570f720d0c160474386ea15c43d6461d8e8a035c47689930c4e0c9c2e987430d521b7436f8d511ebe0dd430e87a719b21ec43dc8995159a254266cc7451326035c476862700762424164872a8c3b174c3a283270dbe1b747af87431aa2035c476803b121215d42b88989131633644ca861d0e7226327c4c14d060a342c10c820a9f0f23c431389ac9f0b14ac4bf4f838f6e1e9a6aac6d11aa93e0639c8e4494eb0c4c53a4f7f836e22ca7bec37306ea00427bdc2df1eed3de62b78e1481af035c3a2897681af1d1401d89090ba61d1406b82c5064e06ec459895081af1d0c3a280d7131d393612d81e899d721b446b4ae786e606dc15640d78ba61d140dd8ae70c6e3c547bc86df1ebe0dd415685d30e8a2b9c0dd86371e2a3de436f8f5f06ea1b244c987431aa202d40a880c5119e180c5a2895119d6265472684ed0e8a1ec406b898a99d71c946754f7983762b9c31b85fe9e2b1b7478a4ae78e8a259427581bb0ba62c1457389929eef0dd47bac0c505552c163648b049ee70b140144f679bbe3d9a7b8c6310c0530ae3038c2a9edf0b243ae4f6d85b62a3a7b5c35705fd3da60dd82db0c6a30c45b8474184761c7a01dc7410e8a00ec4cb4f6782a612441248e49801a004442b4ddf8922054c124800e987b0d8403782d506be39041544ab58dae1b5472042cd8d961b3472041d18e421c64110826882af13b43ae40fb8d3e1c7201dc0fb06ea00ec3a18745119e263c12788ed02ae26540e88571197a0b344c9840f8d923552166c2d3081d074646782d314fe1e9c4c987b10c4e07420abc0fb06ea1d143a1898f049e00ec0ab895115120b540a880c702860a94166832d156a2e8636487b70f512ad63a288cf11da0b4c4c98f510c4e0ee43dc81d0859b0ed41d887b71ea2017410e80af0521055e3a280fb06ea1d0c4c7824f11da00ec4678ba1059a15442b88575197a262c4c4815715692e863a28743131e1aa43648d511326189c56642cd81f60dd43d6424f85ae323a07dc03b0e861d1407d8ac91bbe0d0c1b68373059a233c4c7895112763d7c55c82d10dba15bc4768e15132a0c2c1c586dd05a2093412789930f6a12a439086070c663922166c7430e8a263c6ef837306da0d0c07d8ac900761d14467895113162ae447682cd132630f436487a30aa225dc7af85731312146c5d04f5f802200340078862987b0b443a2893b06861e7c53f8c3d1329377e07d82ad15921d146ef8327038601b436e856f1eae1ea47ae893b0f621ed44c88951132a3bee77d89929bbf03ec15382d7055e0ab4564803b0e861d146ef898f0aa2070c03686dd0ae6233c4768cbd13121e947af87af081e264a7afc98b12a2265428e8ba09bbf03ec15382d7055e0ab4564803b1ebe070c6ef806c9ecb181c315847d12c93d7e3a188d713523d7c3d387ad0f963d8e3678bda9ebf13cc47a8027081e26fa23ac32f02e1103e313875c8817102c23a840e84db07c40f7821d04d93d7636c87ac9eb70b5c6cb4b6193d61de207dc7430e8a263c39380fb0c0e3d6c4b2859f8bfe070c23e40fb81f61d143a1898f0e4e167c1b982a31c821234302459f80761d144678b6112a203ec3a1898f0e4e1c942cf89951eba262c7af87a50e7a1ed44c68bf113253d86549893a9ebf15ac4c4852112ed3d762a88ba11e7314ac4bb459f919e0b443d2873d0f5e1ec44c689930b3e262a5b0c0fb00761d143a1898f119e0d8c5b882d511da1ca41698e410ade074207dc03b0e8a1d0c4c78727119e2d8407d895106c62dc43d488ed0f720b4c0e84b619eb6259479c8b6107ee39027adc61f1ccf1cf44c640fb8076032c00a80fb1eb6121c73383fa9eb71d143a18b61131d3926615896496c31c9c30282a30f5903ee3a28743131e1c9c07d896516c2399c2498e489ccf1d143a1898f07ee392679c8e4096c31d1407d89650e86263c01d88cf05a23ce472084a503a332f43ae40fb8e8a00ec5b088ce81bb12041fd403b8e8a0b642e980fb064e00ec06287270e52376c0e88077038217fc302860707ee12344b280dd12ee3836275875c83a3) (ReplayFast.packedGroup 6 0x1dd42e389b89fb3048c0a5810e93cf17544f34aab8ebe2aaa4f3cfd913ce0cec32f82fb0a293f662ea8fd8a103003401d90809fb3279c7ec9084a10f24a415f88d4a10b0cec7f89083210a22ec28650858676411a841c2490cb1279e2ea89e6a1032aac42b486390be313c431505994aa4164286507f801a1224731507d807641443ab507b939225d44e689c315ee265a3acc97511fa24644cb82c909c61d6283cc03b1ae5393e4a18e4f11c941de4e9856920eb00440068f5f09ba217a839cfeb193332644b1507189c613744b14d9d9b3a2462837c45f078a0f72836c94911f6245c01d8b9e8983248c26088eca0d724ec834c8191211419e4a28667128d41964e486671399418e4c290619c4e265282fc2c51c4d0a8607882a101f141764e787491381416e03e8376997732ec3aa505998a60f1403b50579d26240282ac94512822e344a34ad195a22442829c931122e265437188dca0a324cc15a8918a09f0b2c826c03b0eb1412e4a39013910224527fac09b01953f8e4e386b713813ec621084650965279e7f1833b1fea404c4f38fd90796181c826904b06ae1efc7d8504b8a1a404c3cf8ff10f9215a4825504d9fc60cec7fa90130f76403a58ac03b1629404e809878c9feb279c7ec8ff4a077003400c4ff59fea0d0c81d504b80220034824c85310162e3400c503b8796181c7d2855120213fd619d8ff10796181c50b8011001a212467dc853101619a467d49e79fc60cec80a8fd906860924122835906de090411d83690a2a143408682f7020a01d47fa873b074218144ec8ffb162527664ec89e6a067261c5f189b09feb40541e5903307aa018c11481811fea3ff481d4ff58c663fd2819cffd0aa218147fd90329fff253c15c89209fd7313c27589649fc70cec7f8902307963ffc7f5904906fa3f8c649850d0aa2124482590458ede0d0c822504b8f7a40c41c8878ca0930cec7f890489fd70cec7f883430c0e40dc8258fe319263fac286504b8676412650b90479926145281fce65127d324e008800d19260f8a7f5c5510ad200ec7f550318f7a1c7a7ffc079067614547ff850d20621dbc2a8823b049201f48118343079640fc822476f8ede1dac3b389448edf252c3b789c8a08b00ec821c795208326ec4e48b8d139940fe38f903d8f7615f2818c07906ca1e7c5b4c78d0e760cdc0908b6907c53ffe19d85150a1a3ffc81c903106be40dc1228249202a0d0c1e5903ba0763eca7f6c0991fd940ee2a886051ff61e544dd89cd1f2636f2818c33b0a1a40e403c823b048a09241bc833b0a2a409421390150796181432190310e7d40e62b5900ea06f34a44a4876f138d403e3038fd49fff01e4812823b049201f4811871f0f3e18fc7ff8ff90af93ffe1a1879f00763ffc80750338f2a40ca81acc0b0eed40ce4dd898712ea273c4e18d1b18d140c616b81e903023fd2817c03b205b26145f189aea05726146278994a05325bc2758980a04f00ec6db502587c20f9400a8c92a047108423283e4a043119438f501f989e260280bc05f00c20cf280ac41307860f827fdcffb12661d444e14193832608a2808c03b202d3f96605901513713f667ec80171fca40442ec9019203a003c08581530a1e314c222820707ba196c31786390dd14076122901b840205fa80cc36f06e2003a808cfe51fb2005c1f1833b07c2017c0308425084e104c28681531bbe003c6999010a02f3ff43ca8d10a02b271c33289caa023054c007836906de0d64100806f0026181c808873b016205fc0d281e5019e03d46448f3d0ead404e17b8514a023392c2a883431ffa00ec808863f0f2a288601d89bb12c227345108932a0230d0c725803b1ffa403e2a88795201b00ec80389baa01726cc45b89b49ffb3f1c7fe500991da39bc4a8500791fa39bc4b04fe58baa3f92802ccf10ed625227e6c7950f263f343578fcea0070924120865aa00323f456e89c29fcb005c1f1833b00be3f927ffccf11ffb3f844e74ffb8e921d344954ff3901e3fca7fcc7c10e3d3fde7c989869feb203c3038ff38b9632247a3cf4712f93f967f28ff182a6052c2874fe580263f927f7c37506e6003a7f6c11f021d3fae3ca8fde9fd3248c53689089fcf260c25c899285e70d8c1794fb79f6e25f27f2c10f0a29144e2b985129fc70cec28a4fc39392273c55089ba9a2334444e74c899f8632244cb4fe18ebe1d9c4e34fdf99ce3f4a7eec9b50d6e26ca7edc7b50b553f662ea8607067614347ebc5691fab274c7e9c03b0ea936d61348db49fa3273c4ca8559135d3ee67dc898c9f9f26a42ac898e9f9b27344c98559135932263a48c88901f203c4da85bb13653f2e4e789c71f932e5c4e04fc59f8a265a7e3c75f0ec227227e2c9b1102a261a7e1c74f19113f064dc891711f63efe01d8d7499cf339c4d84fbd807a26a27ddc9cb138e022c4dc4fb98ab2269a7dbc52b134d3ed64e589c7171a26e27d9c97d13022e344c14fb193a6349a7d7c98d13262e344c84fad931625dc4c98e6113213eae7d587530ea2263a7d5c9230e9e24aa7d4c90d122e24544898e61120d3e9e2b9850d09161e8a7d2c33b0a193e8e01d88ff122a243c4ec89f09f4317541f14f9f855e0ad41548e34907f20fc4054f9d80c611146824f9b829e05241824f998292026c0674f978f823b5a7cac03b0c1639fa7c9c4dd132d))))) (q (q (q (ReplayFast.packedGroup 6 0x109c212864302e6181c1f1833b00be143428a8dc51b5a395401d8fd50ad23fcc8228757055e03d469e50bd925200f449750b9807a25727d1c9d91f45426682085cd0f213ef67d98fb5007634445f189a71f7a26b2847c3cb0c0e2ce41f0833b0c6e1434407856b0076423a841c7911a21405e19d850d0ad63f52796c63f07c13c7649a834912353a5e0b28c649c9f00ec26a88e51202252c6dac2c915ad33e679a865a87472ce41d14a2f83fa197a1d1c3a3145e42ec31f805f00c2117c1ef8c598a2a34540098eec945f31641d181731b6a18cc517833b1b5928be67c86a90d8e3c743628bdb1e5a392400780bd111a202c1568a2f1c69187615682a50c3a00d26e2c50d202e14526dacdb90c8a1b0432c4cf98676196262cc17307461b0c3d2833b19f12e9662c8e9696d30a9c1528035037a3902537c2e301ed0e8e5d281730c0e36d459c8fa50aa20f8421284210c6618fc01d83e30676017c28a8e55029a37143dd85b50f1a2da40b683a70e760e8c81882a70d5229bc3b78d4b1c9e1d6c3cc909f1da30d2c4904dc59b6a2ce47d283e10c662e9401d863f02e6181c6e289d30e763b42537c9c311fa24cc7fb82bd14dd371659c833b0a2a0f8c02f8d150026053472a857d00fa371280bc14d1fd936d65d2860719f636d41f084210c7e0f2c59c856d0ad2344401d8c5307c61454030805f0aa21dbc68a8fed1fe6004c0cf90170f82097c8195017a02e415e3ab82af05223532823c8cf09c6232a822c1c3055940b60068ddb00da0ab26daccfb174a05cc30383e1084a109c21086330c7e36d4816803b16720f8c19d805f0a2a345472a875701320abc07a4db596720f8c19d851500be018468a8e55029a004c2be807d0922071c6da82ab05aa415a819cb110e3d40b601d90bc9fb325241a589309c4b109421085aa99f72ce47d243df9b720f7c235850c997725241a3895e974b05cc5d28b391c4a355419d85750ae6411a5d2c3e1084a10847ec8cbb0c7e05cc1e58607174a1edc7128cfb0da2404612f871e99f715cc2ba8cfa9fe700340874fd98ad61ed470bcb390b552e9655786071c4a15d42b98c53174a385a711c5190d592e961e58b3907c61cfc5d2851500be018480b82af1fda043c1488013033d385e47d8931057a426265dc1731c4a15d42b9856b0076181c70b8d55001e003465d4e17955e181c1f0863f00760f2c59c83e30676388c286851500be15ac0878e550026385c157902d174b00ec5d28aa11e8d2e964c08e8f13552abe31983e093cf0d144ab46ada12e1de45b78c6c8b9b173435786ad137917364df86b713890e5e2b4849282e717540b942f78cce25720b9cfd9217205cc1e2865f200627ec17d851702a6420a0b9c9e70c0e05cc29d8fd482e73f6485c904513ce11ac1f28427084a408c0b983c3078a14641a183cb1fca3fcc6eb853d00c640447fe82f700761dd44e089cb155e273a17bc6072022145c17b82fb002a18dc5d2803b019e17341cb873f20660a3c07a90bd9a7a1d5a819c291045202bc1cd80f68b9b00ec1a18a2106fe08ec11481811fca40cc2e68d8a974b0d0c1b48357002200ec5d286a920673ff43c9900ca023181c1b780110076124c36e880f1fca171c7a34ff3a0220dbc2b980109d0324a415a890e82e742e41e28fd913ce3fcc51c8173054307fc32f41739fe63f644f38a390652150429d846b07ca18fc3198427084a408c85c83c3078a005c1e5904502e60d6484980110e7612440d0851705f6430a0b9c329217a181c819837f002e00541b581730e7602c415082ed1d0140ce01d8343048208ec1148181101e40cc2e5900a9fe7279c23583e50c663f6485c83c50786408c85e83cb0c0e42fc6eb85170a7a042c17d82f700c628a486181811fe5430e7a282290e821c0c860c493002142fe7ec90b9078a0f0c81190bd0796054c808900313f61b1400850bd86de0dc400885730d9e124a85dc63b0c7e0f7a822c153208936266c4898ca173279c85bc5d5167142d680181ff0cb6197c22586e8a167313c42f50b1829e3902857c92d0cce24ba856c4dd17753f662ea8fd8a0d74294627906b132d42ae15e8adca1170054226908aa15314f403150679d32419c3ba50a7930a12e44ca50a59272261c40c89069d332dec3acce991229136e01d875909b641ac40c8907214a241226dc939126e1d5426d893aa14b136c3aa509180f64242851cb531289428649d80b9118d0e5e1cb83990b65427e27684dd119d3b5e3dc8ed6a11b3c3c48b5083892200427eccfd913ce4234282908302a62ce400b88bb00211bbe0fe86ef001d42760a7814b013a01ca84dc30d0616240a84cc9c115ba23ea84bc941212b2a4c4ab474184921d0282bc03b09aa25144a0894920ae2ef2848c07d070133ee4248011001e003467d508f9fca1d542e389d4a10b26bc2708994a08b01ec0a58c530a2d3f664f383cb067640548118b39002a3f6484285170c0e423c0a9855114724244008837d09224114849c2652061424629d815300fa15f2847c1530a761e842b980111efa01bc1b286051f561cec1d089d313b21d6a842c9e71672408c80a833b0796421484690118aa20d0c3039010a11b279c19d8b39002a422e7ec8516a1133f943ba5085a06e00547ec85190c0e145c0a9879f0f4215cc03780110c0a08ec407871f1fca) (q (ReplayFast.packedGroup 6 0x1e6c3c6883e9b0305cc1d18d811f4135be0b983a3031a3e8480b828d0c0e3cb46b78173074606347d0828d0c0e3ed280bce4b0a16402a7dacd3908be34e4285803b060a07fc031831f1b6d35be0c683a3051a05cc3038cc11ade3cb685d845f225d35be0c683a3051a05cc303803b1ade117c78c48139a72142c805830503fe0814031812b225a204c83f4f1ba21e360628582fe9adf398c6d68f1b1ade213269cc51505f2197a409c151013906360c685d51e5a204c1d1818d00760a343038d390f1a1ef46db4d3980760c846db4b1191ea1adc47b48138baa0a3439f47c996223fe20f2c1fb05fa0c746db418d87c2175432190170746416414681730c0e06346c08dad1f6a07943c682fd19a2204c80d856913a61f245a28d3883cb0e8c0b9828d07c2175482c9017031a360428a86071b5a3ed419082f90c8600ec7d181b3054a07940bf4fb587963ff47da9035060e0bf41008fd7001d063689481fb05fa0c74321803b0c0e06340d98fa2a0231b443db9010a02f17543039016a26340b47d1cfa30ead41661d1828d02e6181c82c8d81225f398c896c84d007636e43ab512b8ad243a2894c50d0a22117c08280629e57181c0fd911b05fa3cac18e90ca9b7300d401b82af056a0aac42a43e1874605cc1f08c351c2236e4103800f224b042c1824fa18a1a117c7d04db987c217541d18e11186a0a3430391250c6e36e47318dad109a00dc01a803b224f3e7c3ab51258baa0e8c1468607224a0cec7315125909a1fdc557c03b1add0f862ea8aaf07c1412624684910c090f862ea83a3051a0f2c30383e307c20cec03086371cc636b428681a520923f5c80d81bf001d446e0fd817e83b307641254f099e1224ba5c7c7c1171d44364ac834912553eb67d68994a21344044c1509f89ba284a805c20706093c4649489570692402a712c9570cd2256a146d0b7051a10942ea83e08e6714ac4c043ad8076139c5f0428da01e17541f083ad07c601841d1873b02e644347318607224a3c4480b828d06360bf4399807504151cce18d82fd224a33440bd909f20350a3631b863307961f147128569051a1fdc429880b0e660062146c00f037e080480d828d05f93c461d1910d224a398c3038c351c9638447af803b21650eb630383ad1fa906f600781bd2035218e01d8be2907f01d403b80731e210eb62ea83a3221a398c1e5860722120eb440781810b96446a1d6c607074605cc8868e630baa0f8c41f83e10c7e408c7ed910900be218c63287c1063605b471282fd015e15a414883ad1ff2090c37548639fb6449401d8e630c0e446c806850d0ad2218c007901b037a00ec750d127189e263c47689911d42248a893c97f11d626047508920a21300ec7258862907f0e8c88691250baa1cec80a90231cc6190c89191091c96063c2a58397107d4496085856d0a1d20fe80d81b1107d448e2b5850ca243171c88d511f92fe447626e898ea23700ec7a35119937e25fc4de880116a5406e80d800ea22f25b4271898e9fb715ac7ed51158d863e72889ce4b00ee443a888c5cd1ffa1e42887c65921a61ba2886c5d50675442e86f80caa21301d403b8073107d441e01e8940a20b070c1525103900225fa629cc53132944064e5852b1359200640089c0874717541d150ff96a6214a87eccf10ef143ee49c8c4f127543e63ab82cf1ffd43de4a78c4f12a143d63bc909b21e724045ab8934a08b426c8228900a1e3031472050ef8ef21dd46368667128e2a4c4ae4fff91da313c475475d9ffe1d72876c03b219543ae47e8d6f1231411e82384f509ca2592874c9df0ea943760368e4105552dd65ba90dd1289439e4a288191225439604d80349d733ae448a50e3807641aa6c9cd93129543864a4893f0a5624e286fc1510292143a6cacd95130d43765db89469aa3354432d50db9062079c1db4e018896380286cc1f921af095c1144daf889636ba86ac93f0ab224ea866c919058a2582862c44b213f15a42865099931e28ac46b508f94562362108c6f704221bca82ad09f12ee13944665045862624d2821c91f125e24ac4968af712453e9636187a88fbf04843ef4f39858a4132260c93b124625441a284c09e6b247c5b3892a98b324845fb894e98a73ce44c543df87660edc1738caa87472ce41d1807b1b5a314c2228fa087470f7c1d14097812e00d21efcb390676316428643a387be2ce41d1817307963e942a8900f0ad615a462985151e6a2e36321902d00761dbc8209043171a0d2c82a4f358c0e0f8c1f08c9300be18dc72a873b208a41e267dc03b0ede42625c6c929125a2e3449748018a5626a21efd0cd167233ec2b683df0a221094210880099f70e8c84790cd218a33ec2b48f35107e0cec869c6590486197a79acf35211d434611f8604a19f0ad416588c4a18b2ce42b58a1907be14342888425084211142d68141023a3fcc8628062a19b423c62c8dd6a197276c3ab483f801a2124446800f107e392262ccb3907c60cec02f806118b13c460068849111a003c40580190ce63c420c6c18d02fd43263be87790eca395a863c94716f62452862c6db03f2196a084c10900e542fe33988809e6b30d459c83e30676018432f8dad1e6a3bb2847c3a3167242fc8478cfb0aa24312816d0c32059431601d83cb206e0f8431b9098a18706dc15282ad05be3fd285fc3a30c92) (ReplayFast.packedGroup 6 0x39c38986ff0b6605bc4f382d90549279e7508f1081cf039c0e3483f9a3a364a418d0f7152643ea3e4d0f921ed1e6e00790b31ebd1d3e2d183b685ef1de43ba87590e9e0c4c17b474f9392244c61d895a8e27145c0858713072e345c008439789520e5a389c71704b24302249c6cf0f521c4c249458f8432197a283cf290601136e3a78bec81cf08fc073425581c2095412bc53b201d095680787c90796181c01d883104aa3ecc6278fae84ab181c07085190ad600ec418902b08d614f403185910b1e1e6c399817307ae141c12a863109b643e487b82571e860eda12ac607007643ec32387571526095415783b921ed20c6070846b0a7a018c2c6858f0f361ccc3e483cb0c0e096438f86a90baa15ac7fe803b0aa2420a283c0e108d614f4031850702e633523e4c79b01c2141430390d30e663f523cdd0b701c11cce2b4856d0021035e06b892689871ccc4d541d985fa08dc1d941a19e520764031418d84be0eda070c18d078a14340c683c3078a00540b9860701c2068428a8dad07c238ac3c685d50e7640943e488310ae61ecc3cd8c930986181c01d91310c8520c61e58dad0a2a40943e48607106220fc31b8e4e907f0f2c2a88cfa9063154430387bf0ad200ec5c686371b6d1f2630387bd0c7e409a3c1cbe311e1192615e8920834340e40d0442193ce25021ecc9df1fa506860c683c50a2a038400a8d15023a017c1f08dc51b5a15440b983cb0c0e17540d083d90f8a0f9421284210b6a3ecc32486371f79192681b900d00761d542738d65127d0f6600a8d15023a01747158551002e0f2c30383d9033e00ec82090e316ea0b5414843d98c0e0f643e190da87b315a4008803b04b6336c1d841a182e6063407083c50baa145400a8d15023a01746d68e2b1b8a005c30381a107b218fc01d819f20ad0f660c680e1078a145400a8d150baa017c1f241a1834220c43038f9083431f042b483b704be0042070c18d078a145408280e10e7617546d683c302e6181c1ec8573002235540d086df1c72130e30281c30f0506866aa86410c860f54031832904aa1e343cd81a087b306341e280e10baa1cec1f083c3002e05cc3e4806107aa0f6432084c306421924320860700761e0c66d8c8e8f0700ec7d144c385fa082c11f82430c090f660c687c900c20f1407085d520460f846d683c3002e05cc1ec8635098620fc366860504721e0c38f483f86421e0c41f44c38f1a1bfc26186048f9306341e28515020a03846d681730c0e018c19482fd03ee3f5c0084715816a2f2a1ecc18d078a145407085d50e7636b40b9860707b20f54322871506421f2400890c321d91c560c683d900c20f141f080e11b5a005c0b9878d05fa082c03e903c87b300ec0c683c50a2a041407085d50e76181c03183290f1a1ef41f2824b8c7e36da070d03901c1039e11c822881c306341e283e10a2a04146d6855102e63ff407080e70baa0f6438a83d50c921cfc1278a210076092a38ac6070baa3f5c008817300c607dc39f8e4705f90f662ea8cef0c0e0f2c08285d51fae00447d9817307b2018c1ea854b80763d121ecc1f705f90a363e183de84971e5469c8bb71e1107660fb90d681cf03840c683c507c215441e58607051a00ec0c683c507c203842a58515020a36b40b9860707ae0f64323912b00c6004412a81a103ee092c7238f29036e432a070c18d078a0f846d6851502e6181c07086ff0e2a039c31a81d905f22a8418d87c70ad2004401d824b03863ec2550c62d0e7d076607386330c5a1bfc1e1801702e60bf41f2806121a2082a073c7150dfe04142a881730796181c01d80e705f2175439f8e4707aa44ac00881d904962f1c0d38aa11f9517660db824a81cf05cc1e5860701ce344417e80e70076154430385d907aa07645e38ea51e8b3fac3aa4ea592ee258c752897e978f26cc4b5898d10ca25f22ecc03b002e181c03181f720ee1d520ecc96f130226f44c89029178d06860fb81d90451039e01d86070bb20f5c1ec912b00c600440fb8f4481c306341e283e10a2a04146d683c302e6038431a81a101ce391c191831b08ca20fc366871f047218127d8c7571f432794796c2b9057a239a6c0c4e312a120fe00882690e01039e17e80e7046e20fa073c01701ce082a0d0c5d50e7d039e6c0801081c306341e285151b5a0f842ea810502e6038407383d500c6391c17e81f7042a1c0400840e780763ff42a881730796181c32287c90022097441f82fd1c8e3f0c232903281c300ec0c683c50a2a36b42ea810502e6181c07083d50c7e018c07380170342360400881f704b208a26c0c7011adf085417e40e181c200ec0c683c51b5a0f842ea8ffd0aa20f2c30386451a221f240088fb104ba40ca3e4c03b22551c0624184910e3d038601d818d078a14546d685d5020a154400b86070ad2004407083d50c7e018c0d081f704b208a4073cf291b6d038601d818d078a0f847fe8515020a005c00a81730796181c322825d107e0bf47868fc301c243b43e484651e51038612e8607036e092c3808757055e0aac0f4910b01c2039c2da4d3992b61fd4496483f83ee090c810806287c336b470090d300210a367fe8fc30b9a1e4482e8749137a2a844d9418d831a0e8c14681730c0e3e841f08d3908be204a1f0c3e10baa35bc0b983a3031a3e8480b83cb1c023604731910f0cb2))) (q (ReplayFast.packedGroup 6 0x3adc1db48a38d0203844514e6f807639bc3038ffe9cdf00ec3038ca71d42154400386470c8a00ec30384b11cde1d543ab84d705a63a943e08bbd0a7216aa752c94f189e40225dec4b10f8207947cb85b30d8a1b1c0b2883283cb12c43e081e50d062daa0f2c06302d607925b2c1ff00c5228e34084450a7211c218bc31716c9191e01d86070c8e345a37fc2171145191e01d86470c0e1bfa323c7670c8e00ec30386b71d422ef43c887550c3613344764bbd8eae1cec5cb81cd177a40aa750c007007639c63038f469cab1f046bac16d1599191e003803b0c8e35d2715c3210f19191e003803b0c8e38aa727c4f902df050408e816e8c8f00ec30386b70ece2e5c0d38757055e352c32382a49aeb26d44898d7511ed38ae47a89111aea26ca6edcc3d054d375e25780629b930b3c16888c09b8b250c35b89449acb24e460e894e9a2b0abc68a8d3c9a7315b428845358a6a14cc3eb40078e7a001a68ec0c30069345e80f89909a2b02b41484d11a15e0af447c866711ed336e4b989cb184a2612511c1230a2d001e0038a230076181c66d863d0f9133ee48282b5123d33be48382b51241336e30390e285770aec14d42f1861a09c41784bed85920b4c4614a238e7a288a5c6c8e5057a246a249c5d10925288e303863b0c7200ec875803b144624147708754944700ec56b8755059223a427188ec800f173c00348519e523daa426c31d1445204e3e183ba901b114473147ab92c614ac4b446aba0fe2952282c03b1c6a27fc2c544478f56285a17bc5731d810a364b983e91329078e367871e800f1ce4003419586d60da4007400781c2181c3e28007032a111c1468857021a0bdc6d7910f088a078c80181531c91078e2828e4705fd0656725820703c61114225865b032a018c37481052006402a223c73d000e1f1430384471b5e443c22685050686400c0a9800f10921d7c84045059b5e443c2268505088a204c78d44478f8a00ec3038757000e038414682f70bae444c22581e3109a01cc03a8035006e3e7a17bc10d1966295428b90b5200611142258063171a0032146c44d07921964247910e83c7392c103817f0896196c12386e8800f1f1401d8007139e078c39e891883c727244e189cd0d5616ec83286070bde1bcc3ab8755080e0b244ba863d11f9001e39e87c50b9a3ff401d8bed0b7a001a0d0c5110a1a04142208062800f175c0f181a10c7a1f1401d8607000e0414085806305ee111c0bf81b10519111e0828063021600ec3038201051b003c21e828c85ef0414031810b19663ff401d82f705fa0c1c1a080c9088e272c6128972888f20342238074901b111c4288077003220344298af71ebd111e2208cfa85ef0414031803b041601d4220828d8a1a29bc87441e3834218f43e2803b0c0e06647958cd5021a042c1468307063a0bdc0f1803719de3ff466d81b721ba111c67dce030a190bde3038cdb1cea0a9416f80ca851b3354085810d1ffa181c17e81f7042a33bc1468e751bb600d4223850d0a32109c7fa8e0505ed0a36085810d0076336c146912d0eae0044157844707620ecc2d2850c99df27044e389cb12e62bdc4ca4cdb93b62b5a659c10d14aa335417f851714de04bc230854e83431f140d08bed8aa200ec88841a18f8a2fb40d08c938216001e66a800697db17347fe8647807616f20d0c5d703410796537842883431f1432385cd1ffa00ec07086070b7a0684003810500c607945f681bd1ae52fb601d84a1087a11c45378ca683cb17342de800717da0792003c00705fd2fb6086810500ea018c220850d14de3f520f2cbed04162b820d0c6070076191c070806100ba07940d08db6885316c421485ae83cb00ec7fe85cd0b7a335408681e517db071c505888d0022390405e8019055a31c471a4a0b941601da5c6c14f025a02725bac4eb1e9d2a868018cb294df14e48544a21a00628820cecea7033928863638d9093cf112c36286588f8b1cf43e2483186b206323e4d0730ea91f1631c863b0076181c3aa8fff0eae3fac16489068f57111c03b45d5888e0042213c0611ce1109617f83030482082a12bcb6b00c509561678adc82e7088c1a040e182e6124c12a82570f4e038423585d50c0e00ec1f28fd50c6e1ee43e443a38022042c28b425781c2095c249825501c217543d583a308d60f1428b81231caa005408781410076181c81183e51bae109421386330c6e16cc3aa87c520d629bc82a47ab8baa0384235849304aa14641e5860706760f943198dd7007640ac29e8063054234447f28c428dff25fc627898e8927038412b85d501c211ac1f1801507ca1094811833b04aa14643038dd70a2e14f437f803b0926043c0a085b30f7220c4815449382e6038423585d507c609546eb8dc90dfe14f4031833b0a2e0f2c303810b0542124c7f2880f2241124e24987b50f56004237fc0e108d617541f182551bae14f419d8517002a0f94213842520461bfc72a810f028216cc01d860713ce190c3aa87c5165a41524f3c607007618fc3e087c88dff00ec070846b0baa09546eb853d00c60cec28c83cb0c0e0a8437f8fe52056310c68846ff81c211ac2ea82551bae0f9421290230c0e1bfc7cb8713a0aa3f4a37fc0e108d617541f2863f06760f8c12a8dd70a7a018c1508517021600ec00b8425204637240b98607201a36dc72382fd042e) (q (ReplayFast.packedGroup 6 0x44006879a83cf1b6422585a514de14320efc1f5000e12f42e78607201e18f439e8ca90db60bc4832849307fa21dc4ff86570bae00ec3a187a70f720ce411481e703be40e24ffc517145e04223a1c03b06ce0dd486542f180762f6c7209127111107d600384bd0b9e32a439e900f0076181c3d187ad0cb61ee480185db03ea0bc44ff90ca85e3001c3d683430f461ee401d860705e21d0c86542f185e23baa654c6d9195141965378ed50a19416607f850e9747026c5d1851708c21442326c5bb0c993a6674c90a3218d1696225821a85e70bcc3d644bd8c0e420400381750c82169480786430076181c83290590eaa1d5c26b9055055e00fc25e87a7049242cc85a816d06ed12f659787a704923df41ba84bca0b300ec30386d9090a123c34e80e120b1419600385a50f4540ae3d3824920c9388e2258b188b4b00ec30385a5205527fe3a183731091169680781750b4a3f9430380070f72425c50d89fc8b4b001c80787b91c4605d4321803b0c0e169436d879d0eaa1d5c1579055067a27f44ff8921189e248a4fec03b21ed0cf686e80c51ce908663468219067916a64ab8ee512511696003900f1c4605d432186410076181c3d687550eae135c82a82af007e42d42d285a90f0214341ff833b13f942d685980f71cbe0dcc72050b3828a053c07b5097807643ea25eceeb0b1612f450d4e57a12e1dd43bc8e570ce60c2c4ae44bd801a003c25e880aa1530b840c78290940f1114503508d8dca1eb2841c14b0f5941fe1b2836710913d1e13083b09c47001c0ba8641201e12943dc8f470d3a0384321803b0c0e4204711907f0a19420601d902aa0ff121c82cc75513fb135c4fe90549c4740dc7114f4782ea001c36c844b1e8e2c647f9c46f0a193d1e22580070db219623e2c985132a2db448b41758f8a05d2774c371196601ca73bc63920e53546361867d1cee3ba432d8cf91aa22dac808820896df25fc4008e6e9447050408e8ff285e31d941784a1986de35523e4c44b0496288c50c440b8cfe400a1a9c7af1ce1092e5a089e682eb001c0ba900f0ad600ec303840b09621d5426b8ed720a905d601d86071e8e0d4c003900f20b2092c39d86070f9219140ba85191fa62dbc68bc98509ba26521a9c3530076181c68b4f4986da3d247855077801e0044405424b8076181c125840aa0e700ec30390e89fb7130c4e34f0980f601f436783770f5105d6258856b08523f6c27c8f0902e941ae1b987a4a0cb0dd44245059800e1ed480746ada06e1ab48708fb7098619a450d894f1d56255280bc56b0a7a3fd60b585b09f470b9c1dc4f6186de34bc03a4dd9a1363762774ce710ae612ca73bc05f00c24452738c6c30f450f8622683e097c70d9c2ba87a894cf26546298f6112a11fb63f68a9310b10d4e1a9900e94531e7c774851686a7001c361856b06a507960ff8be31452215a003c03b000e079473843cd8b6e299c1e685c683cb07947fa803b0c0e39dc0f29055173139de4888e7711ad13ce48684f3118539ce48082cb118d2f8e0ff8e7294931dac3c841e5800e079432186411f46292401d9059202e26a43038be2a0b3001c0f286430c823e8c524901720af274c5cc5041821a01da80bc2e7007e14ec3df816d09f22cb421485690ada397c7b28e4094933fd40f2803b0c0e405c5248ff50076181c76dcedb1e1e43da524c9591492244280bc607202d40f64ac82c5122140e615290ca97c72f8c4bf503389f20b940568169196d3fd639d8fa380763fd47d15029935213844c75025935e13cc46e5023807a26b2726c1b11c99408615a8b88a03f081c0bf501ba11a257a80bc95d149224527ffc2c511853fd60f2800700763fd44df89b312fe44745f04ff5800e00ec3038f4703ca00ec30387551f9613747e14feb8a7212ac2d54fcb930600f44c24fc3932600f44ca4fbd86420d647dac3df05fd3ece3de878d0776059c53e4fb18596237a0f2c1e500763e8e3038987189e265a6c2c1531b093d3e12082fe9d6f097c3638eb688f3004423c4f458522072400980ae9e830b840cb81e89e570c24162838a9e3724ec1388908906724fc138890c871f0e3c480480384ce0b843e08f4307651f563418832861f19ec18787ce8f9318fc205c03b0c0e1f2200dc7d51006006c2054f118eea22048704f09823a1442201c18108053b863e08ae89d8f0b9c0b683ba9d4f113410d41e58c0e079431f8ea580761f22737c94315262562653c7c102ca2ba2611cc2312f92ef62228e4a96271114096806290b7217c295885a914732cc763800c90670c8c13181ff032e08a23c1ca6f1e8105c651c826502e1191e7258cc103fb1114794419383fa064a12bcf291e31079600386470c8a00ec12b81e4817b003405e4257977a19fc303853b0f7612c439d878d114628ec6db41e5800e00ec7388e6f000e191c322803b0c0e20cc47588fb0f061d7c30390f911ce2c4c15787c10962228c3c887950d520d0c12b81e50a7a05ac2b6856918ca0ee427c825f21ba34f2419c833201d2ef63038ca6906739bc00386470c8a00ec30384b111463b0415782cf05a62ef42b685691d4e3a943e084b10f221e54354834304ae14f40b58c65077213e412f8832977b12c445186070eaa3a9426b8bbc9d8300ec58942579682095a753d0050ebe257c42487c11e523a86363825f06b2) (ReplayFast.packedGroup 6 0x9941cd8a6f0b6145a666e869ea2cf09a410a821f05f9459611281a2944319f451041a194aa08040fb81a100e9458e0ff8d410cbd3f0e7e1898e9c1f09bc707403d91ae236c01e88d485770aec4ac5135926642f44954ebf9d7e042c659900b00e53afe03c807b226935ce61788de9463244448c89171d7e243a458c05f00ba1a9a438cd7312fd21064208871116228c28b0c83910d222a451846a388de1a8a8afc25d22bb06dc0f8460d938226e42db860c9e9f3d3c181515b8e461c6411e8268a2b319a448951578ef21f3c7ed86691f6d455612e81f0a2a726a44d989c11d5626f2306c60d14d112de219843108ca12da74ac5171d2a14428a8c3691b2d2e261588b88a29f06642f041a5844606928a6c2fd2297089c1a043e588da0f92550c223154145068a082a08c1f183c6ff5149889614528a3c36d1829446688c89c09dd33d8400790191dd120ce419897e946f1a9c8518a36a28b017c02e86a2884b391c03181050849450e731885694b329641bf51418a120c0289fcf6102723ba4446513d85ee2122624c06d1c82312471a4a2994521982897ccd5041517b613782b10bda44ba89dc57506e21e9a89cc3711dd13d867b0810d103d3ba6085900b00f215d489a8ee8a26f0dbc1b8858aa26b11341d14f618db608147b0844d0cc144ce21390a2a2630dbc36d8d90a25f1d7c5eb4c3b92a230ec4ca512d969e26d27e1cfc3131942f685e8930906720cc4c350b98eca1dac4e742bba172255a0d4c1a9057544ae0f981ef04720722894c72d06163c0a847d08f1259009605a8024871f0e3c48c4d9986e63d6a515c8d5145624a26a8c6db0f6e097c33e8d991aa1102e2058d548bdb17b455b5127928a32d47754c6b8e4231ac38d4cb586ca32d242fc00d0022003c42f51218cfa400a88ec469096d43e63b986aca1df09840cc8c2e9f3f13e40b185ae9f130f6c0314adf89f212c456f4acf895a2b3a35dc1610771029605284c88047183c011452f8d7614ba0c2c4dd030919d633b867499131e3c644433d9eb60cf2767ce411f3d0e4e3df83929ca716047c44bab82a63b3a5bac03b16e92a2e01d8a8a96bb0c9472947538ea62eaa011cb5d0045061601081848ceb1d9433a4d51a1ee3542451c10d11452b563a58ad49f7b096c7de433d85ca0cf2861c03b21f134a669490ee9f3f01b47cf43938e760e4a709c74b1c252da616a8b68984700ec61141d986b20762804c03b2011424e03c90c2a00f00ec8034f8980762e2a767c0791f1132c63a88cb0947f195451f4eb78f823b3a612c03b1849166e2cd8eb687fb15b41fe47c98ae61f2268acd151a95397627a8e5c95171da45454f8b8c323e2a765c7c11d952f8601d8be093a300ec4e84aff80762bfa5e8c03b17a12d7e01d8b5ea02f1ee480b5021807640827b0c6db1ec1124e2b884929e8309847a0508b8d2e424a7b2d08b0f01309e01d8c269ba700ec6e94d6385b63d92627c03b189d1d363a68d62960700ec5814d0d807634326a4c03b1a9129c601d8a70a22b00ec3ad49f1807627c241fc2ef107d0ade1c182b69c2b15ac70a49d984f2276276cc07d1db140163c790049ecf1e847b34e438282390a716c3c51c5901461138050985f0b9c6175113814a14b4455511192b2443e509895ca217284c48a51079732255a87dc3cb17753b4e5278ed3004d43de33e89e6a1db1eb415386d10d9e43c2875c97b12ee43a64a7849b120d426684c892aa1c7118c35041838cca060a86dc559169d0ade15982b71185435e0c08beaa1a3434c44b865ea04719043d64a3d868a28f2159c2b10566232251ec27314793f2e1ba8f5e93ff00340088e8d13fe017c230810f0a212dbe4d789a71352408c4d848339f9625f208fc8330e6d02be5b789c08133026408f80aea1974304865854ea18311bc86050cb825e04a41dd50c188ce1c8a85dc01513fe145a85bce6513513f364408918991332247e650b5848a0722851c46f0d4d1f163e288dca12b261c4cb8b6d11bd41de007903aa0cf0f3c4ba4b5196a225d282cd0591295419650d8960a0b7003483b5059a20e251a821c3cf14d2100e20184caa07305e401b502d92823edc84a4dcb9b9623b25b4cc3d16d13b4676889389fbb265c35b89909df32b4448c4e3b92de1adc4ba4db79fba26ea6b9c9810d6e261a66dc539087a143265cc03b0e6d31de1ba858a963312bc7a14a2f85e22f8a511c50d1df2145a15dc0b9057510a65038b1883bf05d400381df08521d5c80749ff891611423cdc0a900e51d5e70a853b0f6214342458c770f4d1d0e71389508c8301ec82d45db86e61eb2214c1df0e72077c0ba80070c82403c3d8853b0852385436c86db1446144225ec7b30f450ce649c8e271275077e25e900f03be00ec00386070e7a0ce22ebc2d901950ce66db8607007607d46b941df897a00ec0ba863d19b612f439e863d03be403c01d8175000e181c19c87b903ea1e9c8218cb90bb50ce6303800702ea403c0ef84bd0b9e175c39e90370e8600ec19c90cb05e21d5c2458c770dca40b4121823d0a2208a453747578a1a1464833474380761e8c3d687b90bb61d5c16289fc85e301ec03c86e483eb1ee459741e79286251c49b893b15ee25120efd00f097a001c30381df03ce1cf40fa86db00760bc46db84938f7238ea1fecd410ca214f482c42f18076)))) (q (q (ReplayFast.packedGroup 6 0x70c6df41b1a3e2258a08fc62913a606c408f8a1914cd047e5a381b1023e18a40ba89d315c233a46cb8e27189e0abc6f68b990c2a3d24874c95711ce09740cd81f303d600fc0db91c29e93389c53882b91e9243a40c588e5118e488c48d50e991f6237491189309e9323c44699223124d37b64ac8a7105720b3c46b892b244623d26cbc94f209a2fdc16782d1124223ac91188cc99d318a44e986d121d246f471382af13b6365c8354ae18c52274c50cc6d10f5e1cec83591ba836318a450c8b4713a606c44c7899112a2314c4ca876116ae242439e8425973226320d8c62906de047c5a3817513a61b442ba8f4915c21cf48cc8e27189e0abc722825d19d2470c067803f155247a40f9823f0362109417e805f051637b28ccc97f21d72e644be4f498c52274c2ba857321d246f471382af13b6365c7a450e9a1d225ea7edc9a90c2625a208fc11f168e398e4e9873d1b333f4c611d1e112da203630f89b2823f2d1c01d89d3101a43ac61191dd206e47946cc8fdb100214ac25c85bb023d308e3148b4702ea1b442b987af18d608ec6aa480d8c52274c2b98d99101a308a6ccc9091e722542611c629168e308c4e986d1237a389c4ed8ce9836e33a2611c97712fe219c4b14b47968e1cf49264b478c521544926873b1846489c5a3919915c2274c73186d11b321ab46f3902e9b333ea41f38d9924a6495e4a8925597ee248a929c03b1acd399e4af82b91261398e4a7904d055e0ae4394892095c31b441b7810d15c20bfc11b8e47095a1c7402884631cc5308e3148e6724a623cc4b5862b1845494e4e991b91fa54946167904ca49f3efc472480d802a0dbc0868d55101a3d3a926c9d30c5246f4733c635140918a67338629131e492e4bb898b24932f744c946299cce18a44e99249249626fc30a88f91b3226fc4fc892ea4971844313895911ea36645fb892aa49349246278982a493313c73389d3248f284c4bf524593a6477a733c62913a63f5471f89930c32399a71fd2410aa238fc922873d136d491601d86df0c3e18844b888f91f52490e1f38d669c7f181c31386190e7a1b7c71f88f2a483260c30c923f8e7a25f2314c629135a264c8d8c95d21bb126c48a46298c523f544f48611131e26a424d89588c531b7c31489d321ba36fc0dc91bca1bb3f5490590dd135a264c24d895ca1bb18644d3898d0936255a7d4c637236118a64e992370c521f2c86e8fa913b248f64e9904ca477389c4c24629a01e1ce450286291fa948e639c91dea46f3f4c91ad1ef12da18944df523380f201f48be8cc6a4631edc3d1522f894e1c72916cb99121d48ae0dd8f14a427484c28b522984161f32814cf8f209a27543059028a44f18cc0ba52259c8a3e3a911c2df007e457a910ce45204d176612e85d8a43f00fc6f1521d8c4223e251eca3d12b1486e4dc8ac71381486603d844b1d1945ee8bd87ac8dcf433c37388c2a42f284c4465215833207aa909c487078e3a52908c2e70f2d043e02f844100e6043a907cbe1003147361148fd288b747344a1445788b6115c2c1520d938e16e44dc518587ea0f22210c92908424612905c9150c32243a904c041085d481e489891519da245a902c4d72099480e1b286db0f512b164b98995158a26e2900c61f1fa547fe4e091fd9426272a8fdd1d1125547e639e91e0a3ef1cf44d951f5911a4744696892aa3e70b6415351f18c4a3f4a8f7c6110c2625c2841c2f1210547b650989c4a3d7184c7c749ef84c227ba8f4c263032e07ca8f3c495177d479681b90f523b9478e1b691baa3c3182c309896aa3bf275c7e951dd935e265448b91db8936257a8ecc2c51f1d475e4468b9920b5475613181f3044a1c728e9c9c1173226e28e8cbf712b1473e5be8910a39b244418689c0a397284c4de51c99a9641328e3c2af209947161b38070a3873cf482651c18c4a25aa8dfc7ad204645f28decd4d209918063d691bd06e606ec78984870c0146f650283768453272c30c89b883ab09841d881d5045117462e880e0a2f71e8c1b287ca9a6723cc15e892897ab1edc71b4a058dbe38fa3f3c5730aea01c22ead17b002110de2ea8437140a34cc0da86dd0fcd2816223885317aa1aa482d8a05109130ce0b08c32a377276c82651b98c3e188447451b783720c9a8dacfbf11f146ce1fa842aa36306e430050238dba408a86ec3731e5d365e2b985750f3e365c86e51af8ae615d400851ad801a004401951ab801a004400c4a3d91ae263c4a18a3d125546a62b98abaa34f1b5c71f51a58daa388a8d1cc31191d468636b866099270dc4649519f821646761b891929a67005c00783fb0dbe34ca8cdc36f1e5d466636f807507ea17f28cbc36f1d99465636e83f90bf920364088a5f1019464e03c912ea3232d1c007518f842a082a8c6c95f069224c28c5c48d092217f2897d12f0609462611e82390bfd461e11f82430bfd46164c689290dc623528c1c1ff0d06196a6c5cd8b137546062fd871c9023017c408517f88961b54530517da2ea01bc4fb85fe914704b47a788a2a2f70fe4504517980fa01ec2ea850ca28314fc1958a390a82084c0ff9140a2ef25f44c689bb1f72359a8bac60317b617f28b9c48b090e17f28b8c5ff091e180a71dce3b12d945be354837a807b00f446e464f8b76193a8b6c3070f9d282e50583d700ed45ae25485690e42) (q (ReplayFast.packedGroup 6 0x25740138a4f18ed3bf677e8fd29da740ec24f800903623b4c52789ad0e764372769c009093a45ec7698f7b211945ee4d6847906ea009a87fc37510bd3b4e39d849b1da540ee4e981b10dda48e25eac2170415127e5ea89d3093d39fe4ed8e26893f3164713873b13b506b60d68e7e83631274004849f0f6630243d38abb06ce06c224fc00914fe127c4d689930e7646c22ebc00d00da175a7bdc3751fde3df481d449f93a6127c39c90fe893f1ce424f425393e606ec8948f7b04a544a60dd8326893f274c004923d058a29fc39d920b1fa500c606291f2805b00c4016849f10c1281650291199306264c4ae9109881624ba502c9d3140a43fe5f08956940b274c91e82b9140943ae312862711d140661b89019235543a615c89f09c7f38fc4db5029836a45c27f4cdd5243a26da6eac6271ba933a667489b70c3e25c27d6c97f129e24844be8dbf8c163b92057cdbf015d3d265098c529e0b253c77289209aa335444db8e61930638fe4e889709aa33f4c674c61923812f564a889d324a91d4e15a89e8893b274c0048753093a1b4459985db1747413439e89da94ef24c4205895e893b002424e8ba319d2077c3a989d317aa354403c807d22f62f6c11e91fd1bda26b44a38fd3209a353c30a82af122a29dc47c4ded93a6284a6a8cc530db645ea3a9cba3001233a40ef849d13a635443688b330bb61d4a6dfcb99209a24a46cbc2b912ad35465d1924499d300241b78ce90da21eb2674c49d1ec22e8c4e992451faa4464308861511f21cf448a904d056a0abc8a8892e98a726a44df89c11cc226f25eac6290da22ccc2ed8c589747274c03c80091d9a465c36f836506e63f4c30391be93c70ae44f1449d801212745a3c6d114692b8681e8e268fcf175c5d182ac8baf0a942eb82ac893b1ce424e9244858337a4160449d93a601e403e80091d9a465c36f8a7f1c72091426c8f33093a15ce4ab8be112b9127636f80091d9a091403c919709b2127453f89d30ae601f436f82451e660dcc3f34a7b8c0e313a26cc01509b218123f3c7e7146f24bc502cbe112511f9e15c8c048ae70024766837313a62fdc49344d9878e3a3224ec00913a638e44a78ecd06e6248415c807900fa013640d917c801315d42b9804d001e46bc00684791ebe217c00487e71092127471a8c491dd6062c2c58b6906c622246dc8c04893b223442f84d9001e0034036849d0b162f7400c8175140a416c7e9904d0c2a0ad405e888904ce29e250cd04d056a1cf44444a0589b22e623f3c04d0ae615d423c8e4100da3d7c3f3873b1112126c2c583630559216e4448a7b01791f9e2b9857510be3d7c26c8e350e762df44444009809a15cc2ba800f235e003401c806d113e0024424885b10ea006436487e690eb003400790fe893b13645fb4009a35e15d42b9800d00da39047af885f093a21d42c58b690012222405e82c91c4d21d62ba85731ebe217c39d905f111112762ba857303633d7c0d88e3488170ae471341b190be1cec444811f856a389a026c1b1009a1b6c43a8817093a3d8408f89d3140a102c2958fd313ae1cf44f4850b96f61d72205c04d13a606c4205811f093a21d450286db102e142a502c6db102e27964d48a13135921d624e804d1ec2047c0d8840b06ca274c36d857510ea1edc12f81751aa2339438d822b055e40a243acfd3209a3bdc4eb82b5100b1cf44f4475d928e2f744a1450b93962f744e0449d823e274c4bf849d1426260a24ec04d1ec206c408f897f13a615d46a890ea823f06c45ea804d0816274c36d8551023e12744c5899318a612644b28be1131a36fc39e81c31fd1127608f803b009a274c36d8551093a490c6d5449d809a06c45ea840b13a61b6c2ba85731fa6413430382af22ea469c8c385ff1a9634f432d8661037e113428580390e7a02a47828a36823f01340d88bd513a6260c08f8fd288171ecc65a41b193a601347b085750ae606c4205849d02ea201443a8955126a257c4ac875d1a9e240a43ac40b009a3d8453389d30362102c2b98575009a3d8424e8175100a02bc7e9904d0c2618541628f4923f22412402c04d1ec21d4c1b9897f1fa6184c30a896311d6488c7ad88cd209e241a3a9cc5914ce1d4c4aa891d12b229b4481875d9fa62e64826861523f20abc8744753815e3f4c826861513b63d248fc449d93a61f2c69691f5093a3f4c30889ad132625744a3892f139644a413987650ea512764f0875c8817013420581b11faa1ce44eb41b193a606c402688af0db63f4c82686071e5a17fc0e189e4836301344e985750ae606c43e58e29162a45f21f6ca1b127106c602689d31fa6181c8d3873b2379047e3038627234e23aa026c1b113a6047c1b283ed009a25dc4c581b12492263a026c1b113a6047c1b2804d07db355436887b704be05d4672871b238e08ae1d983b91e523d0c1138127067d01360d8803b13a6047c1c1822b0aa22814200862914322b8445a8875135a44244df8bcb1ace16142c18e2707da04d406987d30fd62014026849c95c32b844d58bdd13792b866278611135239844e04a1993a606c491c4a058362274c2a88629140a25c443289be940b284c612896c8c53491c4c141b1823e2f5471c8fad0362047c36f8bd513a6389c62786071c7e28147588d4a8363047c36f8bd513a6260c0d8904d1fa6490430c8cef12fa) (ReplayFast.packedGroup 6 0x175c0578363052e274c314845b23fa279439e852b13a6284c863445b9382440c4a187650e7a116c3bc40af801212740c180af08f3002424e89d3030612f403887610f0a19d41b384791c6a29b439e870a8ceb274c0c18071097a002424e87610f0a0a5c4f28ef7052e29b44028fd28a6b19dc29a86748f0b217c1b382970c511d8666386d323891ac65fb8930897b274c5d180718306127400480710bae12f41b18297248912f6004849d030601c4057c35305e602bc7b28fef06ea212442f800d08f214ac3f640af8f5a2c8c3d3407186a60bcc4e9849d00e202bc25e836723ad12f60c182f306a601c405789d300120a5c8ef41ad8d6206b214bc7b71f4902be4e980ae80e30d4c01d82f30306274c24e8009198e1b4c03887a306860d9c7b28e91028a1f2c53384bd1af617fc1fd81a723761e1448e893504e6327c4648297055e1d847964785a37641348e182af13c61d860da879b19a512f636986330c6a1c241fd865b113e05f40e2435383060d4c36c800908961e143d143538e720d4a24dccc70da63d9479943538936060c00483531326274c5f0898c89371ce40c1849b0012127425e85d7998e1b4c1ba807089371ce40c1849b0da6002425ec3532489126e39c8183093600241a989d3146e002425e8353081615ca24dc009097a274c62c42f38306127400482f309360a4c1b681391d7e312224dc2f30306002424d86d90f92313224dc49b06e20d7424e89d31c6a2fdc89b449b85e6002465981831d7e12740d8913f02721eb442f8011001e11e43618bdd00310bce39c80090306274c1a9849d23be06c666386d306e21e8c038844b22fe169451441838936274c24e800903060bcc1b18b2f0f5a1edc372848b036241341578a23054d06c624d82f30306002459787b706c61eb417881b11966175c24e86e513a618a48ef8c531fa6284c8f78615141606cc47c45f78076271c4e5861118cd175e1b18e1b1d0d0bce0c1849b13a6127400482f303be175c4bb898b1246263c9258a6d12121cf435d898e8baf060c00482f303be06c424d89d3093a175c2fb87530ec241347e988750c26338c493891b0e7a353c47f4ce38e7a0afc15a82af1a9633ec461826715522ec66178179039121d64d4892b14da1cf44884761a2a61aee3db904d1fa60abc72282670c1647844948b31057e416c46a83670d751d4e4e089311c4e0ad45cc8e7e8bef25fc5cc897d0e7a338a2ebd03713a618a425c91ff0bae477c8808875209a1dd426386631da634422ebc9d31e910bce00489d30362126c0c182f306ba175c2fb87531f0614ac4e2876110ea22fe39e908890eb24bc5be89148ea70d740048f83135917de4e9849b03060bcc2fb873d0dda41347e987531ded17de37691de8baf0d7400489c114263e0c4e542f39242032447582bd2099060e24d81b1093a0024356903b030617dc1b18b2f05e61b7443a8bb1132644044a38b7b122a093c2eb803111f222fc46d4bb18362127424d85f700122cbc35682f30dba21d40c1903b13a62ec42958e9906c6274c127873d1baa3f4a5d8d19f176146565f089a6976324345f0904d134e374c16488d304a623c243ac293232a31222fbc1832076002424d86ad0362274c43a90370bee46ac4d6873d176146ae4e981b1093640ec0c188750bee467c39e903700121ab45d8cfe51761467e5f0873d134d17de00486ad0bee14ac74c4a5192460ad44844875830640ec004849b0d5a06c44e9849d06ba313465986dd233e0c6c52884790022003c29588750031467e00486ad0bee467c4968b7d1225467e295904d16a645ee49782b5122921d600888748bef249c5be890c8307002424d86ad0362274c24e89af138e272c8bd836305e61aa436e8849233e245c16a824f00620a9427e80410bee17ec25b873d12e6060c4dc519fa39a413416582c911ba094c47d519586c6042c528912f038231ea8bdc9d30362002424d86ad22f61cf48e6517b92622df448b503b8012126c35689d3130640ec1b1917b120e093c47586271fa545ee3568983209a2f8416582c912fa233412988eaa077338c00486ad13062f8491f4ce399de4132356c6c92461126e24d903b19c606c44e990370d5a1cf482690f50a562554162890ca1ff0dd401850dd92b2223453883750062235a300c9a91732269a24dc6010362274c4ca89af12be27045cc849b1cff26e450bc73d122d180667181b1207639fc4e9849d0012285c58a90dd0d921eb41ba8f1321fe1464295860112aa494447850ffa06e1ab439e90f4a1bb1f2c55d87a71efa0dd47bd88750a5611e250bc1b11cfe274c24e800912be43743648b150f5a0dd4424919521fe4132300c7ad06ea180450b50ff85a20b1416788dd122e23ec55c90291a3943763e582f3157640aa671c1b12076274c4a790dd209a0b1467150dd8d5a2612846cabb21fe1e9a81dce7f052606c44e9849d00123d5c1b687a70f961b3c624919f02160c140be8fcba38e3a1a769c3cb03361782755ca77130939fe4e98e7f24ad29460858a509cff274c0d88c591cfe3b4c2058931124e24b475589289da725544af8ed312b539fe39e8e7e9da73aac4ab449f92b62fdc49641b193a6127400481b1093e1ecc39c8c7723be1e8c3d38367149e27fa63bc7b31c31127e24f849d001240ec63b8ed31326009c5278fca98ef))) (q (q (ReplayFast.packedGroup 6 0x12d424e8f7d1fde043a25ac4dd17ee21d224fc0090ad61e8c36487a70706217c8468983124231640a5814f028a3b9426b90550c4e12d47f585af11d600fc85d853d01ee03c417280b083cf0f2c85641758ec20914038849f001215ac0ba82f71c3225720bac761048a01c424f81e7001215ac429913b111a3d7c42f8c4900220034007858b09ba00640ba8a190d751d861228071093e00242b5885322761d8417b89832212264a3b0cf5f10be102c624449f83ce00242b58853093e3864376876112a2216684f8958893f00242b581e7093e214e1b687a6893f0e0c3768761086e0ae449184dd093d10de7138f3683cf44ec004856b23521e9c7af885f18920044006800f06ba13745fb885880e300243da8753086e01c44c089c5132213740f391ca8a270044006800f10a5079e00487b50ee640dc4c087b912b631b481a84dd17ee24b40f38f3b059e094c47b41e79c4e2602038c43700121ee43da875300e224ec77d895080e310dc0f380090f72253c26e875300121ed43dc895d0cce24d46768dd90e7a01c2223c8e705a623220f3c7530ee610dc81b80090f6a079c4a3830b088e0b1448a873d2069111e00487b51c4e260a0f3c43700121ee43a9803b048a199c289844705a20b3c5918b4713f200243dc87b50ad6077c66d8a1b1a52231c47281e70a32129427c803f22f21cf45c94b4789ba144c00487b90f6a15ac8118667143633b446388e504a601c2223c753086e111a591c66707d9144e333844705720b441628a1b0a251d5e15c89db0d571cf449445139dd6240446390ff1235111e333904d09ba0fb221bc0090f6a10dc2238981168e2712223c4370eae00243dc87b50ea61aac223898f12a2264c4fa82af0572144c491444780121ee43da84dd12fe260c3b0836d13ea0abc22346ab886e00243dc87b50d56444253bca1312b11aae21b80090f6a1aac82682c51dfa2452355c7530eae10dc82682af0572127c289c36d088f3a1c3b980090ad632cc5a98ced0a320c1c6688446893f284c49544378eae0914004856b0dba3d5c21b86dd00f600243dc87b5093e25dc4918951132613ac15c89651e4e27c44c6449f8dba002403d87b90f6a13742718983129e24844b182b91e4e27c44be44378eae1b74004856b1eae1ee424f87530eae00242b586dd1eae1ee43da84370a3241342898b5312b9144e15c8b53125d10de004856b0eae1b747ab87b90ea61dcc82689db1f42091403d86ab088e1b74004856b0f5a40a40da818f0c6218dc0bf843705f6144a3abc009048a15ac649875693ff260426e89908fcf2fdc4ad475780121ee442f8f5f1892102c2c54753848a1f9c3ab89ff0ea6127489e8a668ea7345c4ca8753130927fe4ca8985001215ac8d487a30f4e40ac83f8a768eaf2c8c12280090ad627fc3ab8e070e72223442f8f5f20b629e626e8b9893ff2c8c0048e15048a15ac8d48a7913fd2c8e004856b0f4e14ec5934a79801215ac53f91a90f4e091489d8c770e7244dc80c8c4921d2416a3f3c0090f6a1ec43f38a668fdb13b47e947e780121ec43da89850f72257c4ca8a770fce1e744c289951a2e47343f688fb059e48ea3f6c253049e23746e989168fcf26144ca8d1714ee272c4af91cd225223ec3e4c2cf15fd0916004856b048a1f241b987a68f9300242b582450fce1f2451481df1646313461a87ed06ca2ccc3d4892f132608f412384dd23be313c7138615056a23e453c89148fdb1dcc3f686d10f5208ec39084b118a613ac26e896498a7495c5d191e1189d31364bb89830da22ccc3d48c590476138c39084b112c530d64bf898f137e24ac26e8b3323a12d1e4c8909f13792c8e12280090ad628a43f387730f921bb43f683650f4d2c16308866714a627d4570cc4f14a1294e49c8881120d1f9e004856b048a28a43f38a5314ce2ccc755899494cf270468b91fc94a701f481585da94531b7c3d147e7801215ac70a8b470dbe1d5a3e4c245001215ac1b787a689b31364490424580121ee43da824500761f243f389f91306264c4ae905f122927e64fc86111db527e64bf8ae1131d1f9e004856b0bb6091c1b9807900fa1f9a3f6c7ed0ec213748ff91fb100a247443ac91b215e286a402c4dd13f11f2612280090f721ed43e487ed932625444918a53131d1f2600482450f721ed43b084dd17461e6e26e91de8ecb254477289228ec324844a784d993c23b92122c0090f621ee43da807900fa15ac8cb86df1d9a176c12284d91e6615cc34984dd132625444c690e912451a4e490894f130643a44be4573a06e15cc8e6467597ee24d22b9d03500e301c418585728b4b0af42bac615222912f60b08fa2893b15d462d44798da241aa22dc5d7089630d47f991a4872b0f1c1fd43538022003c087c00d1d2a3a34006810f08a10bce349871c830718b42fe40af836a2c12038c94717c22502004c2f3030600241a980710db204e43d180af06c61f2c22586d92432145c0818d04815f00240c182f300e202bc36c849d0f4604e41ce8399072a077c22589d308b616943308897113607ac39e91c888b7274c0c182f300e2002405783950db21e8c3db91de872b00240c182f306a601c4057844b0db2274c24e8cc7186a46a435685a50cc23fcc1ca88971136388c03183271a2a4132057c641027101c61a982f303061274004807108f2) (ReplayFast.packedGroup 6 0x216c7dd48758ec218dc173803f16560394402885f03a60eec1d8879d06ce11f242fcf151c82030471e80728ec31d84173873d01ca135c58a91df04ce1edc5988aa915d60d9c037485b93d643223b0c2e701be1cf43b0885b05220cc43ab485b8ec2066c39d87568ec30394173803f04ce18fc5548c2f02f2215c7a1818f0336216c01a873b07aa1d5c01f863f095a1d84217485b83360b9c01f80c30e761d5c31f84ad0ec2063c0cd842f08da1cec3ab82670e3a07c412381c890b327ac28d89a290af20140f883b105460722402c07d00f2096c0f8806f07611f9e173803f196e10cc218816708ca1e5e7a1887b00c51d86173803f0ec207c461781790ae62f2406181b71c820fcc35d4573839201f403c85728ec3099c39d873d0eaf275c3a9c743189e20ca3a1cfc3132d1aee01a8693819e17ae0c781b303dd176e62789928baf11b439192448ae70ffc00a80ce8a270b9c01f8637165615cc1fb83f510ae14142898e488ae71cf44dd82e7007e18dc59586030bfa06ec2b98857188a141426b91750d962f844e6457385ce00fc00a8cd91e860a440cb81d300c6059c07783b1029e033a2b5c14f0701144e0dc8b1e8a0b03040b08cd289b3323c0dd8c30893f121424885b2893b12ec4d2445b9236220447f435384de32e20bac863130d043e7728960817b254426e894e80e3261c83389ba801301c4004856b017a346403880bd021e00242b581751ce200242b59203092609120bac071017a043c0ba80090ad634b424e87a30d8609120bac0090ad630dc738817486171a0c65f871a82eb260c4c989bf100a24ba087c071017a00242b586ed186e05d4185810f196a15cc249849f09ba485a185cd2d0d7505d61c180090ad630dc376810f1a5a12741a9888c82730abc4fa40bd80e200243da87b90f6202f40ba8139128e272c289895c827301c405e80090f621ee43da830b12a2253c26e8a7700fa05d403d80090ad61b6409c837708b644a479390eb0a950c2e03880090f6202f43dc87b50616141426c45139436198c65445058c2205d4004856b03be04e47b28cdb0076284c54d8edb2186415439e83e30a0a152c64c4505894a331226cc071017a00243da87b90f620c2c4c7897f09ba00243dc87b51c4e3bf481e430b80fa05d403d80090ad61b6409c837708b644a479390eb218505d622586d9001215ac53087830a2e3a9c82040bd80121ee43da80710ad602f417b81751326260c4ae8f7b048a389c16282d1122a00c446d4245802241da0bac071017a00242b582450f7205d40048071017a1ee41a9830a89373904036885a86a70d4c004856b05ee27d416282d1213e3d7c48490ff119d0d4e004856b05ee217c1ba89f5058a0b44483803111990c2e004856b05ee09144bf898f1c4e437481e42f78db6176a122ccc706e6175a05ec0090f721ed405e911900121ed43dc810f821e06c6491892b213e2482087c10f02eb254442c894e821f136415c8436817b00243da87b9223200243dc80bd1246247449087b91c4e313c30c8756817b002403887b90f621ed405e856b021e25444a78743055e3cf47968c4f198e181c312923322fa2534748814509f21e5a087c2b9001215ac66383430da600ec087840b12763b943038b011559043e15c80090ad6331c1a1803b12721a4c744849a817b00242b58f6103623ba489c8011001a223400c86110a0901c60ba80090ad601c405e91a903be09144c08991137a043c1a984dd23d909160ba80090ad601c405e91a903be0bdc1a98245001215ac17b81f500e202f48d4898f02ea1d4c3b9903713261f9c58242f780e202f4122817512761d4c4a8830b05ee33b44c9424582ea00242b58071017a46a40ef810f048a0d4e367916b0f510a6e05c829b0bd6134a122c0090ad6043c0fa8071017a46a43a98175048a0d4c28984dd0ec2284c4974761848a1d4c0388175017a043c3b9903723520d4c28980090ad607d471382b50ec21f9e7d387730a3222fa3b0cb051229144e004856b03ea46a40ef8cdb1242260c3338af714a631c44b18f4311d61294170901700c609840cb8ec71e8a07aa1a9c0090ad607d44bf892b137e13748e78be123ed043e0ba80090ad601c405e87530f460bdc08785191a51043e2459123001102f60388245001202f44c88513093a124c496898109ba1f9a05ec071048a043c35d8353017a3d7c4c7892312a216ec5178be30d521d8447686151bfd1d867af800902ca0d9c4bb826715d612f41db8909119e0c1c70740bd82ea00242b5835303be0914038810f0d761e8c24f86e50f4e1d84249806d001e223471a91ad1c4e42ac1578a8101791d862c58959028a389c79e8acd189e184c4a64353848a01c408786bb00120d4c2b946bb801215ac0fa849d0b1515ce7af849312a10d4e0048245093e15ac03887530f461b240ba857309260d4a2b9c4dd0ee62e8c2b9449f90be124c4a7410f8ea605d40388245001215ac087849f093a0d4a25ac2af1c4d127e004856b093e12d44bb893b12460c2c1a282b9071a29c45fb8155119e13ac5668964896b00242b587a7001215ac1c1849f096a37bc205891b001215ac6008510896b217c62c905509c6058c5668962893f1b943d1410f8ea605d403880090ad61e8c364810f1df624ea087c2450ea601c40ba849f001215ac3d387a30d92)) (q (ReplayFast.packedGroup 6 0x39022bcc489042d15ce06b89308a8f263447689651b12188a289c55f1acd14166ca80090827104c2b98976896f364c41f8f1c894334ec498429d955a428414e44659a36273a20fc99b134619a44cf441b92e60f3c4dc4415895e456a209c57319410fc64af8521129d0ebe8c48b3c874733546c182fe86a31d9c3b4899e867b27ac4d189af0a36261219dc2b50583187c706421782a20392001c7d30ffa12e46c384cf0fd2000c1f841d5a1de3e22089c1f103de09840d140eb958227cc1b089f681bf0fd4060c3d7085d00e601f82e710be00dc1338c8b185e01b40b0803900ba089410b8223033207541dd90b3029e03bc0588ef3018217ec20a91d4818310bc3828d2a807300fc01b826705ce322c61781b5007205845a5885f00c6068c060903907ea0f5c21780df097a0eec0a7812b01dd037e3828a6a81830b9c05385048073017c03084ad03460f6c34f9181085d00de173803f01820e8c06f863710be2cac19e80630072099c6458c2f01d601b40b080ef015200dc1fa903881d712b420886cb08da1c7201cc3a3067a018c01f80df0c6e0b9c42f833b01521414006841108d603ac0c080c1007213e41fb873d05821cec26b918b0bfa027428686dd0daa044c20f85131fca03247328fba86770e8c19e806301be0b9c01f8637165600e426b83af0e7a0d441fa833a875f0f6c1ea833a86a3037c173803f0c6e2cac01c84d70e7a0cec01c803f01be18dc27c873d0582461219ec0df0c6e0cf206fc73b01bd0cee907880a859b0f5400883f3067503ae06082e719a60a441d38c2e81bf00e427c84d70182037c1f3841b082a1cf48ef826701d62b243db8c5d051d03ae0758425131d03ae01d80eb2331066e5cc897e81d718048bb8d67173215644e140df8e7a00e41d780eb01520e8c1a880df00fa13e426b80c105ce00fc0cd82cd03e20a3c617817915920a2c01b87c317290ebe1d1835101be01f401c84f909ae0304173803f0e7a1e5c669819b059a1284147842f15120e7c2eb43a381820b9c056816719a50d4639e80c1007e0b9c0b080ef00f200e426b819b059a30bc147828b06c230ca166c26723bd0a3e173803f176207c206fc03909ae0b9c01f80df0152003439e879704b6066c0f88bdb23be12b438e846d085d037e01c84d701be18f40cdc63f23bd037e01f82e7033600e426b8efd006f0b9c01f91e900c60b9c01f8267095a2aa421783d5006d00e606082e7007e2cb406f82cd00720a3c01c82cd018248440b0803f05ce18dc39e885f00223112147c28f1bc610c425b846523d2018a147c63d0c7e491201cc0c1007e2cb480780c1242200fc17380f501520b340b0819b00720fd40088351051d0b3616680df007e18dc1fb84330942018c19ec19704c230ba166c0c1007e0b9c07a80a9165a403c166873d24890b36173803f04ce129c0f88c2f086605e41f980368337063c726800e81cb15e4004857c81bf0b9c0568167196d036e7a0806281830b9c16680c5074602b406d83af018212942558e4106be0392060c0df03360b3439d83af0c7e18f430380c10ea63b5c1b1856f06790ebe807819a8747066c30380df05ce0e8c65b42cd8336181c06f82e7007e0b3472f83a382da3f52003c009000d0b360cd863d1f3218fc30380c101be0b9c01f807b00f2053c0b08151196e027c05680e500c20ebc209841707fe0f1c16683a318fa3b5c3a943a38c521a4c1d18a9d0a8d1a4e4e9851903be15cc264462993a618a2166c14f01ca054403c807b0c0e16b486f847113a61cec166841f0d3a1a4c3c243af829e039430383af012e0f5421684ab1fa90ebe0a780e502a218f43038017075e3f52349c57310b213222b9c4bb0972262220fd19513590ebe255842d167216b2166c83310c62dba0cdc0c101be00fc0cd807b0e7a0b3400b8c50859b037c173819b02c232dc06080c5007e0a3e147912a8337030406f82e7007e066c65b87e70e7a0b347208d4507e6123c35d801301861cec0e481f104ce0ebc1cd87a90ead0b3606f87e701820b9c01f825b185e07c40c781b70ae5066e06080df05ce00fc05480ad01b61a4c04b819b08620fcc72080cf04b645720cdc09707aa3d0c031826110ad030606f82e7007e18dc42f80c11c820fdc3f384330152121456080ce818318dc173803f1656037c060814f02c201cc65b83f5015a10cc218846501cb3d0c7a3806281bf0b9c01f87610c6e2cac06f807b1026216c7a140df807e0b9c3b0863710be066c06f80e509f239041fb82cd1e8621d420f829090eb3d0c31b885f1c820fdc39e8b4b019e005439d83e3077610bc25387c2859b1d8431b803f059a104242fc1b904b607c242dc0c100e60fd466c481381be1d8431b82e7007e2cac0728291100a3904060814f00e60ec41fa841f83a6180a208c3f70677128421742cd81be1d8439e819b0c6e0b9c01f8b2b01ca13e41ea841108da11ac01a85050186026c39d82cd0522201472091710bfa074c3658812859b0cec31b84d7060e0c6c42d81f103720e041dc87c3059a107a42dc2670a2a216a0cdc7610c6e037c27c84d705ce00240cd8291185e0c1c198831b04ce1cf442dc85b2399066e3b0863705ce00fc59584f90302066c43a830706620c6c43d825b03a6217a43dc0090c6e07c40dc88bf06ce05445d08cc710f522fe393847c90f7) (ReplayFast.packedGroup 6 0x641b080c5076a0ee410f8bcd09f2010c077812b1e9a0cfa5e6c16d18ca2f32289c8fb02da12a46a985b50b6223a426b85690ade23b46e588eb11de23f4290803b098e144c2028fd2981b05b46e1803b1bb2006425485b50b62135c2b4856f092223bc47e8769181a2a0434a8b151d952bd61998af49bc31e341c887009bb305b41b08a810a8612bc75e85b09b87097c7984281879e29a414084ca9a2b2cbc2498d149b2b0d8c60484930f4a15bc11e80189b270d8c6c1c8170d9e085c1534d5382da34ee27c85b49027204c46647578eae17f2694c0b5180d346e1988d198f7e1e3268ac56f003134464848d530ab2002448c4ce382a603925c0c343151502ae05580728ae315bc2b84b79816a20b2519c49101c909ae1da83bb047609aa2b8c571003120fe02c897689a712340a88018822718d454e81bb10f20b7c46f8113055a02d401d86030bfe0f9c366814902a2265c27284d3097e484c4d24113822620fc43c82db12c20abc48c8a9d037618d41a186030bfe45c48be8be512961dbc138830916f20a140c0809f213a370c0bf4879837618d48d1483f837618d441f4113837618d4089883f85ae30c412741138c6a06ec301899707ea25d42ff86cd002e26ec48c811312c2138c7b946f985be3dd2089c1bb0c6a099c16d811306c201dc0158f0d1865183e36286c7003116f676a8dac879b05140a182ac86f301ec41f40b78cfa2d0433f86630d521b1c32986c50d821be437e86510d8600640a581451a22338c2de89b913820de468a814507760d0c4dc89c11262245c5c088fb05ce237481080b70c1621e445c8115079a26121bcc5b712620c0c1bc8ae90c1e23ea2dec6c30d8219fc32886c70d8a00646888ce31ff605140a586fd0df2194c33183430b7a270c4998d19055e346c1bc894b04e634a45748a3311f934a67e6894a90db21b44c34d1b8cfe1b1c32986c30d8a00640a586511a220c0a68cc3bb1a2916f636186c10cfe1b1c362801919c616f268ac30306f116f6354875f1ff616f2671c03b06861aa41b58ce31a2a0dac67886a906861e4c4a54d1586d60d0c33186a906c2338c832836b19e21aa42de4ce3939e41748028ce29a231aa43318343060e01447f88ef100761ddc671c793139d336619e8774999b196c245865e998b196c3308463089d32fe3d187a518c232ce0a9801899530b6c5614a4386d2290a0d6c7510359328618182fd02960dfa64fc37106de006264cc2ff109a048c0314a558f0229540394c93994a0e8a63bc20706050d3635f834d149531c63e08ff498db0d9c1b2801898b7050c2d64c598ce63a7a0e2c019038a4122629cab50cb2384421f801897272e4c4cd4b3d88c63b7459e4c5182a2397a626c35b05f9311636a86d78dae006261ac35b003130064e68987184a25d22a4c0630a922f8e1308ec69763237c15f8932974724bc5cac2bf11b52da66668b68972718644d04b6f9b7a2da6843904c80ef18d413381ea80eb30f4127407380e601dc03a8018968f411c7e94b3d8ca217f2087cb3d0cfa26ec08789b1153a24cc5b788a116d22d1c4ba4b6f821e2a745a9c93316a625825b4cce720992cf63608635167a2a744998e5112c2043c5a9cce717ed2cf608789b1153a24cc59e87bd12c20ae46028986968f0afc828803711bd2cf608787c7168e19f44dd89b1167a22844ba4b3d8c6a1b0454e893314c62cf25a3c63504ce2c7c0878a9d12661b0438e85fd090212cc59ec03911be327c4cb4b1f8d821a0438e845d0cb1043e0878a9d12661f0458f4b2381fe1452087ca9d1266043c1338b1f92c20ae458ec9971603389c4c3415f8d0212bc38c410f8c6a1b0438d8ce50e4212a44578019021e1a0c3608661160235ea087c6350d821c84254871b168212c433e89bb115e00644ba868319ca2a7449985ff02be187c0da810f00f20824582cf2906b60eda580ced51db92a7e0b68a9e95ab265c556c4dd22292a7e27c9210953b06ec31a8dd08d9b1b343658018953716c42d784b109fd2a063df8a3b076929de36587b7186e2ddc24490491e7e295a531c3f71a55016e28e805a94a71ee471b4a2f92fa18644c14a19842a09aa4fcc62b1f1d1ff627c803f0ff927de272911493d725840048952917f0dcc1ba922b0031228630f8784911b198c74f487b8f2208d43ca487585ce2a7a42dc4e10b09216600c856f1a31215e1ba801890ab19043d284910f4d20fe03e837e90270f3c46543158ce20c543e7403388ae131a006c033001a00cc826480b857e44523fec4b10c7e10ca00cc03300311fde133863f1939188e3b486228fd30d8c155449b8aa637c2158c2b114c50a1e2628286848b157c58e4033801e41d200cd04d001a126c2c5400d9fa6181c1578011001e0034019806d003222345098615048a2a043fb40198c0e0abc008800f001a00cc720806d0fd21fdc64581ef0032378444482b5151e21523f4c011001e00346a482bd11122da442a449b8022003c006904d17ee0b3c162849b10a91f9e02e81ff1dfd1e162778fd28ec3261c29589ce830f061c2e447579dea180a2c7c09f0992261a1e2c051025e11ac1e2858f00c51d4e24191788e0b0f848a146bb801224944a989a1133e1b0c40b469d9142002445e46298ec618a2349c5590aa618a649980091249188e2af8ad48baf359c4a7457d9e2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x173c4bf89c1216e270a2e7c6111fbe173c30887c30076080c33186f318520d0c33b82e709aa40fc71e46f3a08a1dda33bc663045609346fe45cf8c2240ba2dec9a91a1a235a29bd04b13950b0e53785bc801f1a1433e877d0cc6003c4e589470e7a404a007c00f00761a1433e877d1a82198c161894312fe27044c784dd0eaa1cf444089e88587002410185010c220b0c22cc00907fb261c6278996858718442c090810c22425c33187750d5e184433b88810586116437942c38d5e184408a82c3152e0214627853685871cf44844103820601ca101d0b919e225220dfc2af17e9003e1618203089619441fe800f037e173c2ff43fd84061a2476a42038586004c344877d04060ff4330889b0f0201ec2b48e8c8f03005c79943fd85861b541fe800e8407080c8d042c38d1229bc16180730f021ccc22691a10b9e461a161c68500121a24537877d1a82040c28890c50a2a15442b6865100321cf42e791751d620f9c1618917132a24c408f8984858700ec161884309ba359a421c9871c3217ca161c99712460b0c49d477d91461cf46a0810500121df42b685690032290c421899720a22c02421c8a30efa15b42b48d41020a1a2453780190a2a1a1c7a78f29148600ec39e86850aa23a8c48b89d920c51df6536873d11463504343877d007600242a8923d108617cc828484380761544082800910a217cc866477d9a8204141a188430d0a002453686630eee1f3c3be87610efd3bce8058ddf14c13a8e32a8ea3060929b639e86851a821a1c4d7898514da245a777cb7d126129b60828a6d12622144774c95f058a4182451cd41020a228c63b812f0a21228e6a0810515061a243428a551dd201cc02888a29dd329542258517024604340318b2900e53b6e1eb91b29da705b427c85ac9c87006436a847c8e6b1cd427384c881370d5c70f886b064207641d983b50fbe286410a80631586305404d80730416390c345914107c13b4615282391a293b3623783b5076604a4110806294eb29d45354dd986c63762755cae516e13a5674a89cc9d33272c3b18eef1d2b00244d04c558b6e3152748c52113052fae0c48bea865f0cbc1d84e8982a645f26cdc9a91b3626c2161c34b0be50ace15988c511fe0b0c48e4693924e1a4c4914e7f818a2a3a738c95b0ece2582514c7a7157628a4726c371003138de68f8e37138d0d461a889c90eda2692720c94f16ae261215dc2bb12bd00f601e88de9c7b261c4bf8749214938de3b689a2856f1b6436d801885670adc15989029c6b38a43698c3702a6039442a88bb091a2ea2711c5431475386e4ce84bb12fd386676889869c2b25f4483894f1bdf37bc4754e0f8aae15ea6f8c07b00f21baa6aace071aaa11e442b4def90fa24e26dcc8e504e2238204ec09d00e535566aa8571004d360e3d281530f4532661b383b696ff048c17f4a0b928624dc6348938818f252c1388918806b031c01a48099e0e25143b8899e893b12744c347538f4e0d9c00c45d582da1f041dd451388f234520b8c25f06ca0ee2070c73b11f5030e28988e11a9a352c157803b1416030c47780e111ca13541b188f1101223ec6c18c0881c3144c4788d4b1a9a238416588c111da138406188ef007634a47a640c38a26238416588c11a9a352c157803b00121354472835701c2030c15340e18a2623c400488fd1a96353401d88e109aa23941ab82af11da15642708a0b02e22dfc7b582fd020a042c6f88def11ee383c8828c9904ca07ec00c86cd1b72175407087530e39383e00488fd169e23d26f8c357109a2d0434f88f3193236365cc88f49933441415281c104152dfe28988f1001223f46a6803b09aa2394183832116fe23ea629c71d07521c625e6c8f70cd223ca5bfc75f1e0623aa0b8c513001223f46a58d4d007613544728a0b0a3205c447d875f16fe3534289803b001213544728d4b06ae28e4505817111da23c417e8873179a11ac4758c4b0c0e178439f4bcd9a9a352c289803b0012135447283571ed60414505851911e223f415788ed0ab2138403182651b1a0ec251cc46f00a232620b8c7bd02e1282e28988f111c235346a582af00762f34629800909aa23944768a0b11f60c844358105021a383c6818a391be1383e00488fd11f230fc47b4df1842637be66083e11b71282e28988f1055e352c6a688e105962304629800911fa00ec5e684d511ca23b42ac84e111f2284c47a910517923d34152801901860704505852b11d5282e24c8be111d2282c4794c5391e223bc476803b11c22f346294dd98f6630245e48d5f94661e92629c4e10076357c6034513807623846a682af1a960b2c28987bf11f61f0447c87b911fa20644728bcd118205b46b78307063a3ca418f8bc91e9a0a940618c530222376467688f69bb33764152801917b636426ecca6f2189314e182817d047e071c8978c530cc61f3a6b7c3b11ade30367a882a48a2723040b688e10076144c5e683b9076a087c7a8803b054a2f361b1835711fa20644724513918205b42898af5179a23aa57acaf518f92f36460816d0a26146447088fb179a0ed41ab8b7b11c92f3647d88c102da370c60680190952144c01d8051179a0d0c1b1839111fa45bc7fc4bcd860e23ec460816d179a0ee2606c8c10a2605b41b08dd9076a0ee447d8307179b087c5378f008a2705b46e18c0d0a26) (q (ReplayFast.packedGroup 6 0x3f9415781cd132a2f24366920d0cc6100c8828a89054a006405a81c11a3a0fe44b989b9158a25cc2718f35055e3f9477e843b072e20b420f440392e626542718bc90d9a379c4dc8c3d158a12a47fc8391130a429c20d8a69055e100a562c8a1135d07366f3803b11f626144e08973158a07343064f359e6a23ec167895e9e6b2f3479a82cf12ad3cd65e68669059e256a798cf311e3a0b4c5e64f33a2b2243a798c8fb05a6237278ec8d90cd2235277ec7c11e860ed41d9816b1a5309940314d158ae21ea262bcfe50d921edc77e8ba113722cec4a4920d0012107c71b866316ba39cc2b78635135e26544ef88fb007634542508c5704e2245c6948ac898af00ec62b4efd9fca26e43db86c90cc60d8c83f84a116ba25cc739863511f626142758d149ce71edc364871909061ab268ac2bd10892d7631984a70e312cee3db86c916752b0e5ae82d506ae2b0c50a8c99993205240094c99a1ca05240884b598f722d62575c165193129e67cb90110ae1251e61882a4875b251c1d68a7891cb18c400343ad875a24dc49c84eb1fa62bac82686070c2623941578efc94f324041d68937127213ac5be891a928f0eb449b893909d61cf49008940827b0ad4137813c8ceb1edc36187a50f4619642448c6c8bbb1b046e8830b113511e631a82671ca21c743e08da8846700ec11943ad875a181c84b400d8f1200321d6c93b0cea250c1d689010e7a11e21d6c93b0cea250c1d689490e7211e64a08a7912710eb613c87730e7e19d44a1893b075a11e42ee89351272137413c894b1c4e3f4c73984f91e61177616285dc88f30eb449d86751286345478e84791272427c4a34d158cea250c3059096971b1ee47bf8d1488f31ed423c43ad927624fc1d684e1171a4132798c6110c2a251c47287c10962099c39186630d3e310c0b5851918c93cb60b687c110e9320e7728934971b0ae45c689348ceb320c33a8339171b0a4c15a82bf171a240401b88c69e3b250439e8939023e240233ac93b1272137433a4c83927224ec641891b1276137477b88e515d7352457589009def06ec5b882db18613bae8798948996312246714a0b829e032a304c73b120224e4304893b023e320a304c73912821cec3d88ef7128e282c68a85711dd63c7430487a2941724e44808e39128624ec5058f7f249d282e26e89011962246a405c16d05ba0ee2304c91b090a24ec4058ed7118e1394304480b9282251433284d70c12231c27c8a0a8c1325044a1860910153bde3d88ef69e3b1ec42b88f1598da1e9a775c5711576124c7754f078c7e3172780c939126e250c404c6131c191dbe3b78808948f25241018009199109fe6aa86c30cfe291c8018d8306ed046626e893a809f04641c4827f009d2bae39e89410d2f18847e9447584ce1edc1b18ac90d2e2bac0a184748d2f0d8c16d83b2801b099c258863f0fee1c8c33f868f0d2e29f45588c7102d612446c283b70492003277bc73b1aaa2e94004893d0e7224e44a08f011e0e3bda780c9450d863de46c191269def12ec77ac5b91971320e49c89351236320c71382af058a0b3c48088e50e7a250449c84dd1dee3b3e12781bb0c6a30c2641c935128e24e42ee82c512021cf44a08619189d1776713893888f30eb448d84790ae21e9c3d183750d9e3baa1d6c939075a24fc48d84e71dea177464189431d9e1cf45cc89409d9f139c7674c838bba139c6418ecfa09e2402641c1bb05ae093c618860710c5177678088c70ee609e42ee873e8bbf18c478845dd89ce41347e982c50c0e24d45e48f1112861d743098267126e30bc911803f0bba177c76784a7190610ba788c0eb16e13c0646382df09ce240439e89411fa62e643038efd89b2250a77ac93f11ca3bd416489010e7a250431088629deb301449f43ad927e246c4a487390e7624e44a0890109ce0eb477a8efb91ca18847b7476f80121dba459c81717923d8c4594ef5928e252449c893f09ce1cec480873912823bd416289351ed23bde5cc89429deb24fc6028938875b252449c893f0e720eb44a04eef8ae21e9a42aca7f0c6a2a4442a8e889dab24a430c892e9d471ee46a9475189ba32c22f6c7510bd93a367f091568e0b002438241e580120792721c14d210538f62758fd2869b1dac1a64d6b8c2a35aa718c6d308f9386608391929bfb1b046824b678e96326a0d6c609035904360048ff682031b4c32c4073820201ca083c10700e5029e0538072815302a403940b1821a01ca048c09100e5005600a80b082230054088401380260442065c0130195033e00980ce960323bc29088ea952f0fc44a94a6d858a299e4bf89f51305228e4fa8f8f0c2a23e242cc95f1f1e0b1450b432f85c20cba17bc07d00f2039417b48438d0a19f453347f98f7234b468a47e3930a1d8c4bc415982b21f8c3fc4127824e047463b4781813e335a3aad18d139d0ffe00b83fe89a33eac84c8f3509a22d9c05c88ca8de734b41ba8858801f1cf400746778ec226c22e7d1a71c85003e0048685001e198c2e78919122e243473289068b9f002400786850cfa14dc3be82030d121a1c2e789cf135e261483684e71c623bbc4f98ac1234e123c00c86771ba6237233bc1bb132a2af41a186f88b9f002400786850efa080c3318f108a6f0024342867d001e1df434386630a6e173c65e8a1311ae413c48845cf8cc6) (ReplayFast.packedGroup 6 0x1ed42588c5d0ae2198c38c86cf0032106c21d8e250b66058c564ca711e39210620d884109ba1ca2420c43b1c4a106c5388f1d10720e5c0d08c0b0ee63f4c8268bf70c0e391415782c509423ccc2f58bf3070a1ca22f5c03f0bd612c427c8adf086a0f0c0548d1d01e920e64208401107110ee5ae8ac917e610ec1cb91e10f0910ee3948ac917e613847e98ac90ee62f34232843b16ba182c8964bcd98161edc5648bf30342198c5e68c0b185a1edc2538f14985b2b245f987730012107c28e8c2d092a1ca42a884e10b0530b65648bf318161edc0d08663179b38cc616872897831f041338b62959306843b98f3b18161f045ae866304ce2d8c1cb91e115912d8e2588b6295932b2478e84f51fa52d760d08f3e9593106c0b68c0b0f8206843318ac916ba181c7228e3310ea394424282490f421baa5aecc4f0e512b2660587c1034235d41cb880d1c7920e60d0880d1fa51c1e2728b868a631ed463081bf8ae21e8a0d0c1a1037e38943b984a10a622fda0fbcbf71c4906863838bf319021dcc60581a100f62f340df84a1209a07dc0e682bf072e00e478e41f78e0e2fcc3b98c0b03ee1b2423281a1179a06fc4508fd310721ca2383c773181606845e681bf0942198c3e081650e0e099c39184b1095e0e5c420904d055e0ad41dd8f431e65210627187288e0f1dcc7a4453195921ca21cec1650f821c1c2578b0483ef2f34605866303ee2fcc3e08f370e3107de5e68c0b0cc61dcc64081f708ca1edc72881cd209907de3b981f7083e32042c0904d034201ec5e68773037e12846058663039a0afc1338f1d0e3a00e46d484b308ce36b20fbcc81179a1dcc6058663209a07341338bc083432f340df8c0b0cc61dcc366882717e6068420f851d108211940fb8669190a00643948531187a3ccc1cb831b094e2d7478b871d1e8a0e7472c4c8598161b343318bcd104e2fcc6408773108211940d0841f04be2f0638e849517813206270872890831edc7398f3483ef1dcc0df84a10cc6302c5e6882717e60684707841e8343198c6058bcd104e06fc00481a10cd21ca43b9846517e62c1c25041a18012198c6058bcd104e1b343b981bf094206841ac801908e61ca40fb8397094e329c5ae41a18cc6302c5e68827037e068479987290a631dcc25082b51b490686004866318162f3441386cd0ee606fc250831b142a0bf40828729034201f423981f7072e3c5c2538c571cb107de3b9846508763f1c5f9803b187a14c442041a18032039412f81f703421c742338062908337346428840979b302c3b98635039a3b02585c4e3222919a64a28669128106fe6058773037e3204585846510962f326e6c6790cde26d267bc74b19ed2c2e39481bf16160dd41b9801909c63d7c8264b0b8ee6002420f8e370e5232040df8c0b09c6205c5488e250f6a2fcc28e8b571e66093c585484190f62102640cc810e512f365e681cd1b99320660586cd037e138c6404f5f98161b2c3b9884b03993d463658a62837f06fc1cb4da59b4a2fca0dfc773037e3d260e687291c4e106a653c39d0e3906fe3948c0b0cc608ec16f81bf1e3908ee0dd8f170c66323c547814f00321b3411d915f1f52106438e4c818ee6100482681cd0376320406286f915720d8479982c51c4932063b981cd055e302c78e802b05a2322c71248398c5623cc3b984a11816198c8268bf7055e3a04712883904ce329c3e08c80901b47844064f459816099c331871d1ff2181c31f8bf30f0a0e5a0f1c7b703c53d0638d87d90dd53cfe4d9866913793cee0e692249c67181c7198e449e6f1ca43b98663181612c41cb84e30f823944585c1cd16162f32413c7c10d9a209c79ac6cd0032097c38d4077831e01da798c8af0031320658c872290d31b3438e4839880247844d9862b11e626d43378671115220e4434803b17e61d7c3b9843b187a14c43ca87910fae0d0c4148c81191e128261ec773187a0734271843b0e962fcc3af8c0b0cc61e543c886a90b06216c24a8387164a2284303895718af099c38e4c3d89c62bb25f9cc57134d21065f989b50cf621025f9c6710cd2458221dc5591e7507360e68bcd057a1284798843b187a1ca47f28f3517e62f24157910500321b3454482a503823474531839707f217f43038b24987b3f945f98f31039a2f3415e84a11e6a10ec5e486cd0cc630f479b8b5d072e18ac71e841a9e77315c7dc4f379e6a07345e682bd094210ec5f98c3d1fca3cc45e486cd0cc61f041ce8f370c6648ba79bc9d3179a0e5c3158fd298af19a44d54bf3839a1ca45f98c139c8a3f4a5f9c1cd1593137420d4ac589f23192424c56717e51ca64c88669131910ee0e68bcd05923cca20dc9810cd225f21cbc96f0cd225aa0e6c8fb039a0b2448b41cd91f6073415e84a0839b3cd47f28de7039a1f0481741cd9fca0abc7988f351bce0e5c23281cd132a376c06288491b8605b420d440386be0d8400c41cd839a0e5c7988f351bce26547f284a708ca3ff4157803b0cc610ec5ae871908063f8c00381a7083e0a942af8c12887726542488d750837421464844039fca271c3318b5d1f910e5e7f282af1e623cd401d866300120d8c564841f17920a9405a8995072e01f43678d15135e4214603439797b621243d481712022166410b41cd9e6a3cc415781cd17920e5c4e7872918ae00621cbcf311e6a))) (q (ReplayFast.packedGroup 6 0xb8c2ea41e583a607920fec1fd001e26ec12bcb4908b107f600781e59376273430c83fc816f079433186ef016e08141ac8ccb05f902de0f281fd016e28e412b8a55088a1a0428a8e590e6602c205bc1fd03ca198c377877306b6392422580b70cc20bd417d839f14b502de225835b03ca02dc7b38e590a2e1e0c7b080b083fb079410381fd14c2191c724860f22fe39645ab90c48c8f0d6c89241fd8ca2112c61a8d2e83cb07943238e4b1d5e0d6c2258e4883cb261c0f289b1144239620f2c1e51ebe29bc058870503fa296a377c77319e23f1c7788ec11eb23d8c3778e4b0e0a07945374f638ee63bc47e3800f137633c47608f591682273430c84589ec31134753884d06b23d9c724850d0daa2d5a7accef10a7a3d620f2c31d03c93d7e22683e1054229ba760c9870ee63bc47e38cf1136239647af8a21944226ec5a488628ddf111479480631d5e3b0437781e49443074c87b8a210e0a3924222835b04ad3d7e273800f13762d247e94f59820a0c7c52d4f4984c2018a7a2cdd311bd1c16725870481d7265c27188e5130e09e47e9904d209e309430990cd20a2237c4e689c301d63cca79fc0ef01e613e40214f3b82da175479bc4a90fb21c844f6805115313cd613c82c901860ad4493891d1e5a433a799c2670f82202a78ec035003132d63dc8cb51e393cbe3dc86d31c493c763dc8e2509261b6400c4f17930619cc4be4f15825e12142d84f11a36e3452744c1710ae12cce59986cf09422a62712c7a50f460d942b84df78d86196a6b9c63b1ca132968c58e8898af124c3078cb5037d310631a8e508b1f097c3e0816d0baa0ee40288740893b018402e854c88cb400447e82c912320b3c4b0849d1e861184620851906360c1c77889cf0e7a3bb4232877a893b14644c3849d18ae3e4c2c74c5791fa0abc164819f123131063318ef1073d067e148873d033d2d5e00489c3132e00240e989bb0c16313c4c34a2385be0232504d1eb12e927be29e8a6f22c607fc284844b1c4a0c123b0caff11f9074e004898703a6389c4cb45d1805627ba245cdd3130d077e5ba897483a7002439e905103be1cf40e9812d055e00245da8ca501663d9c8668df70805077e0e9812d00121cf41578bb501664334201873d001224647779129219a0abc0e9812d176a02cc24581de816702cc00a8d1d054d122e004873d12323bbc00381d3025a15a4241848b0d3e315a245c0091cb1077e0e9807b06ae3fb4004873d12323bbc894812d0a2e077c230844b08fe018c130819905e60b2c6b9907a83a7002439e89191dde0abc39c88e5219a414416588df179231042e882671e22074c38e84670a9e04bc09481230762100c23f84830a2d074e39c873d0012433448c8eef0ba2099c15788e520a20b2c46f8bc918823c4486589b10c1e3ff40e98c7b168a0aa43b084031ece122c51141d380121cf448c8eef11ca310415782cb11be1ce48669051179217447888b570bc206445ed84910916123c28b8a09020643940e982a69e23099c53787c1242a39443ec8bda8ba33104004873d12320b2c46f9051219a3bbc47289870e720abc72c8a6f0ba2453a620c0090e72198c0078ffd073f31044e741d380121cf448c8eef055e06640e981d714de018c0778e59073e4302777c2c911f9352649982bd11f917462e8800916ae29bc0cc90ef04c2265c0f58975189e06ec30989c296af0f2c0048fc5139d1d8600489cf130e1d845ab896104f2139c4318c051a923434303905111fa237c1ab800b04ce0bf44e1860b0c2626ec4ba9223185e43bc0c8820a9d83042c52645558c6a001a24bc4970aaa160a72cc9cd1cb218647ef4eaf86b2434c739c44504ad39664dd8ac9139a26c44c38863180a2f743038627138623f439e8f1120a12b264b08ce7159241341628f589593339c56489609c9b18943c24b23825e04ac591844d01392e7e88290f1054d1b1e477890b173e24f20fcc6c70cb607e47ce4e3d848a2482719c4ab07b610d2712ca4306d60062707c165160937360a580129b4b1a3463b4d838cb6197c245844e99d734d43744ca785fa0dac1b48018990b01f403c80e5232d320645f824e987b02a404e4c2d8aa6161a606ceaf0f45302e4a9851d12bd2fce4eb8f8e979b1b0432d4b5d815602725a4c5c31a6e182c08789c295930e0c2e18fd317322fdc8038619138624cc08989cc94b7296c7a785110a2a122400c4a5b8216296a549c637169128a61b182dd02da202c1da821f181927ae2a9855913d51b5e8058d2f22fe042c36b43e987d22532420d1871d761c7241cccbd238507de3d881f6834315c40d0479f849242c2394c7a50f460dbc2b846699ef2360c83580188943059400c443b879e23a220fc5211525106e675897e872f3cbc77741f79452466c2b841a19c9a1e9a0c5c1a10ee63cec5648bf3190210ec712877310821194004841f15922fcc28e8e3716ae3ccc5ae8f1d05ca20e41cb8c0b0c7e198c0fb818b08361ca407285511466129c38c8bf70f3e128438a82a6831710ec712877310821194004841f15922fcc28e8e3716ae3ccc60582e508362fdc0c584a10cd20db487641f7887638943b9884108ca002420f851d1c6e2d5c7998b5d1e3a07dc87f84a096bb10ec5af8e24959320e41cb843b1c4a106c5ae84f915912d763b9884108ca302c41c83970c7e) (q (ReplayFast.packedGroup 6 0xdc47186210d55038607082bd033e249c49084e70d2e1aaa0cfc0e1057a067c3e0892f0c4e1d5a0cfc0e1057a13e439d8931033e24cc3af82e302da00ec2e285510f0224bc6328b4d15c60ed23c0c0e10c4e0af43abc5dd1fa5171607082bd1aea24bc39e89290bba2f820cfc0e1057a13e439d893102da00dc17180090f7212742e28ed7033e16ba2e2c009124a1d8c3dc82e302da15c41b283b5060e3d0c2558e031d4512763dc816d1d1235d2135c4f902da1f046328f970b1e0ed42b8909102a615fa070c03711d6038426e88ec833f12742558f4304d5038601b80e1033e00dc39e88f3109e238c3ab8fd30c3223e42e2878111dd171601b88eb11e6186447c887f0b891e0601b88ed0f0205e402988fd10bb20b414a80588f0300dc47582e30f020a422e2c037001223f462188f311d617146e584c68eaf00dc6c688f2833f00dc39e88f31b1a00dc427873d05c62174148819f043a220c00488fd11e63f4c01b88eb0c0e18643ab88f907ce0bec4768e7b11e1220e01b88f311de2f8447c82fb11e23f4c3038e450eae0f9c61388ec90bb1cf401b884f11d6027c054873b11f6217466b88ee90bb00dc39d88f3001221744418dbd11f1220e27c82fb09623e5c12f873290bb23ec47588f10a5623ac6e584c8909f1cf401b833111f63d0c183884f11ee21747e9487f8a3214ac478886182da2b1242ec8f30c0e186472288f90d8212b43408c52909f2e44479483d917e0a923b8cbc90e2b1b342cf402d90c2217401d802c8e0b1ee42898a288ddf184c3c242198d1a081c10c402d89ba00b234ec633075d177649084dd1245164e26b8a87208d040e081809c891733243b889a288fb41c44b284eb12ed0ea6688890c865b081c0ff810701fa110c031430b80f201ec6538ca085870ab415382df107508be31f8e50835f05847619210834731ac240872083430ea40f881f3036a3c320c7c03b0d522acc54c4171895227b42d540878c7e12c462e85710fee2f0413386cf0032059457580510b6102163da853118c21b3c0d0408184ce0202006c00d1781020e34a8a3a81030b9c554407380e6018a034c2e7109d011e023818f2099019e1528a23055901260b682db09f218f454f803f196e43bc0628e3300c604ac0968805003212946a28ed2808f011c45281af0091012e3b387948093227402480471aba2292024c047114a020c043869d185a2272023c2af007608bc441818f008e222c15a82bf0572221c43f889102da012413387c11e5a0bec1a18f43066212bc45c804b117a019455585b080cb11bc607837a809712bc3e0817106ce15c400c85b108de078a024c22f110600dc45a91f11129011e0c782c310fe0b2c16888871122020402388b5065a021445a4047845e220c034806700ca012c023804906163f4c03a883d0c16068a03ac6cb00e9103631d8aca861708bc1858882810308bc44186a9010222d4185c2670fee22540158fd30c0e184c5a588ac810308bc44186a9061622f4196808086171ee41b18f7f1a290b0e0c782af0586221c1628891061622d41968fd281031aa411788830102021c35788ad0376181456083e70c6e103444a432d845e220c30c86111152177c456430b855e063c1618887058a2244117888304ce1f047968403162a3cea161c899045e220c44e806900ce0194025804700921cf48b082c3189e181c30c85eb11690b0e44a861f164908be117888711320b24713889c84af0ebc23e422f831e0124034804b00ce011c032873d0d2e45820fec6c91c4907e60c58774835f139c44c41a38e7a22a20ccc6211b69065e33e8bcc83271b0433f865b0cb21c6c38c830b046e11fc22e8269003228ec031878d024629342ee418f913a137444c41098c0a2ad415440eb845e06ba05bc25703fa07940c78919016e03ac4dd810d1f1e41f41578e0108063052075c19111ca17844c38e010dde374c6d688df20de30bc87782670586396205bc18f1232065c4cb80b7031e246412b81fd03ca0f8408481930c0e04344dd85e1079607547e280eb12e9064e7e9907d164a339c68e8a9f12e904261f08103065a14442a88108821b2d2430c89cc8213261c38a809c816f07940fe8e01016e063c48c825707c24344222810d139a39640848e492006096c0cc81a300c6040c0c9832d0a22265c0fc88df05ce0ee40758593196e25d20fcc2cb17e9066648c8199044626ec4f890510596381446f410d83fa02dc868844503ca38040c7891904ae099c086805d0332088c0fc89bb00322d245938c331f623e3a086c91903fa07941f0806302060cb424588df021a41348288d1d01390cb605381979e8a261a0c9c16b02ce26c468688de831f095c0fe81e507c202dc3b9818f0326065c86884451e86018c05581030a2204c42a8810d02aa05ac4d886770b09064e0f281fd031e380412b82e107c2064c72c81091c92434c2228f430522436405580628327064c12b418f84ae07f40f2818f0327043c39e89c31376182c22c418f831e39640c990c50ddd064e0c9832d0585064e161826103251bbe67c8d351c91191e0c08f8a8213042469c425791fa095c4e6862707f9095e47e81fd016e252c01d82570d82196c323891909aa2abc3e086070bb9191e22c873d1a6d095e47e89c30c2a11620f2c1d31376095c0f2439f82ca168c3078ff885f7) (ReplayFast.packedGroup 6 0x1b347544c29a30e082a607c2a318612e460c886311d652e2e360871c96f3054462d4b69840a006226dc61309b52d5e36481a2969b0f9c6134b4b92561cf445c4b4992621f9446e4b279abe2cba588cbab179e0ab2575c67f0d8619343d144479b92111a394c7731de2347c3da86c30e51036e25484af0f82200c7a18ae9028a05ac03780da958f27b400c4841832e1b044204ac582da0b6418d8357076a1f046b743918f6a097c37e8d1483c70d941b38019072201440f14ab586ca0d9c00c87b50d9e3892542cb7512d91c3e1738ca28b9b0b5425784a908063bf2025c5cd0d521e3c3de8ab5158a012c0b6870f0a822bd4438880d16220abc542404b956a012c2e687bd0d521e3c6cd8aeb158e3942575cf810f1e366c4318870958b012c2e686a90f1e0cc451d832115a2119c2a18dc52062366c1338e52956b17343de86a915d61adc55a878d14762c9c133871f095e2b1255acaeb0d6e17343de878f14fa0cd456285410e7621c45888ad105922ad2575c78f0b9a1ef45758b2714761e343478db70cc62c444de873b18322b42593c5cd0f7a1e3c34a878d06620c845688dc51ca6366c0b6870f1a252bae2e687bd0d521e3c13382e71f6628ec34a8ce5045e1c7c3038e3b095e1e146cd4ac58b9a1e3c6cd87bd0d522b14588826705ce3ecc51d869519ca2b1e117863b1c7622846db4ac58b9a1e3c01d87bd03962b1434a878d06620c845688b8b1b892b163de8a3b0f1a1a3c6db8fbf0e76244a55ac5cd0d521e3c0b6870f101a2a165ba8e3a901b12c475b8c648e1f1734354870f18fa1674845470f89ae1734354880d0d2a12bc7658d1b2062181c56882670e1d20363c784f91c76135c2e687bd147611dc347880d0e762b442a0870f9ede2c422a0c2671d8d13a61d8870f0769012e2e6878f0d1e29f46db85451b362ad435b84e90096235a274c78f0b9a29f42a28d9b0a821a3c6db8ab50d6e25fc70d85190e7613a4568404b8f1e173453e85451b3615043478db7156a1adc4ce85570252014401d8a851b8a2dfc1a1804a950b1e3c01d87bd0af624ac39d82dd150a135255ac9bd1d06260250cc7c10c76099c8b48e508cbb286432e4aaf92ee311c4b14aa99226028c46c4395a2e60e5220ac06108292a6632d8ebb0e3d2a1e0b180c501ed29368228d5a948f318c47347a78f4e3af46af488b96f2222a511cc751381288608382fe9433112c00c4a0b87ce486a501c36d1a5d28060908c988347099c31a81a30bf927ae1b384bc90af257415c892e8fff355c6a3894a8fdf18fc25684348fa70b7c68e82a887ef0fdc25384328f9f07bc10e81f08ecf182c4c6474985921cf448545eb8c7e17aa0e8c6330d921a740e847298e523bc237acff9095212bc70780188c9f3af4519419d90e60672326c7a51962196230bc07d00f20392017c7e10fde00ba281c1631d8603c223bca3b1a31115634a878c8287050c153443982a63ab21b9cfdd131d08b64b28617131d083e1b988568237185447440018c2200043b386af0e9211dc3c840018e922edc308822d0dea04fc3e987ff11061d9c357864d0c9e1f3c3ba811b041e115428187d1000210e237ac767185108b635786f5045a2e5a456c8ad0031278e7d0904c91cb235c272898e917b391c7a748b997322da245acdbf138122b61b5912e9153244c15a892c914b042c03c8cd505fe44bc5918340913b26ec0868f8e913326ec7ca89c2912b042c17f8cd5088a402c591806291171d246be82a88faf02c428a46718ce219bc3eb435586ce411469241ab8356222c56342b1932a0ac4484404f9e520eca023c047009d00b6016804706a9000e01680470005224601680471be914d60238534905300b40238828803f00b4023801e830b011c01681848047011c01680229117011c5014887808e00b46b047eb805a1faa05fc02d008e02fa002c02d0009220e016804714011f8601680470fc11f76023802d0fb91f4e01680470fa501ae016804700d51f4602387d08faf011c3eb452f808e00b4297487f8c1e3412427c95513d625423c0c4910afd1d3661d89088de746e46b888f28d57278c7c745cf8e3e1d04134458f89f2482224fc2a914160a9224ec6c31a5a1bcc68a448b8c7e10aa232c66109123312145c6370b9d03862458a46819f0384067828b247908de11b8a18851700dc171849d0c5109ae6e08992841b44546ea88f9108a26da067c0cf01c248f2067c0e1006e033c3e08628833f3a444d0417f91da189c4c940cf81c200dc31482e30d561cec42784ab0f0209ac2c78d5308c211bc27c816d1f1a16cc03080cf18a610ac24f84d30afe03cc0bf86c11a42005c776417f851608346f883f50bf605fc05440cf8f020b8c355873b109e12ac6a9816d09f216cc28c8061033e038401b86070c6621fc04f80f3016a054406784650e9a0eb23c0c2e30b1e1cec42784ab02da13e42d98d5308de1464070803706360ed41ad801909221c6430386390f02027c43fc87f11562b5c4c3487f95ae265a427c4f91e861aac0b680e1006e0b8c31484b118ca09ac2a6873d015a1e023abcc5913191aae3ab8e550d551e0614880f30dfe3e64181475785c615a42b680190b1e1aae07080370c5318a44768aff132518a67138f8f11d6189c4c1458f89f205b4258858f18c9067e070819f1f1d17163af8628833f)))) (q (q (ReplayFast.packedGroup 6 0x187c33a42838f82020c35482830c56184c477899d0d921ce436689a5134605943ce904d084613d41a1887511a10a0e33a8cb08467099c206419984de08ca041c08305322684141819914321d244c44199887e268c4cd8543033219d44b34199853226843fb819911dd1b1e3e087a91d4234520ccc283087e268c3ce829913421f040418075121621140cc89a51a2a262412f84e50a920eda2a1c2991342187c31089670fee23ba141c43f13460a644d082830962259c2a186758f3a166663191148a8701d4485829913420a0c2588967010618ac4778f2d11a213d48274283860e10fc4d1879d053226843e085430cc60144141899b0d3e05ac90285b485070a644d0843f13461e743e08083050623bc79682670fee23443908c2b12cd0a0e21f89a30f3a01d44858621050515260b688d08a870a644d0843f13461e743e080830e321c7c303825f1a2a30d221fc43f0e72266a21fc0830532268425a87c10a86152421f85990e220eda2a4c543053226843e080831d6e1e3453e816b076a0edc2da82af04ce135c42288ee8a870a644d087c100ea242c51d8543095e1a54629871f0c0e099c1d388ef0b6a0b2458744b58f8212d451d8543095e1a542d883a70e3d12d63e08351087e29f43888cdc887f12bc3e08ecb08ee1c5c3a743518f823adc3c68c7114f90a6663089a30f7e0a6439c8e2513360d444f88c6113461efc2a4807512160ad416482cb124a23bc468816d0666358c33a432d93ea267214ccc6113461efc376808300ea242c01d8739172638944d2832d0d8e289c540805f00c23bfc44d8b4505322492196cc6113461efc4bc808306421f9c17f8c7d0f1a084c3ef84b5131101ce10281ff065a006421f8ed900e515262a48a5398c2268a2a4c7bf1c4a2694376854900ea242c49282b50e72294a2a4c7bf00ea242c2a488d105962bdc47786270cd230d656b89a495ef1524468808305b62bdc540c7bf14762a041d9816b1e912bde03a890b059612ac73c89668a931efc376808300ea242c01d82dd02da202c1da8a811b2a0c8425184ab08d211744d2893d12ce206412d80190cb21be44cf81bb133a2bdc4c4408380ea242c6358413056a0b2416589a3124a23bc46887bf06c60d5c1af840302da1ffc04189a1066619d424184a50b5e259c26b91f086671efc2a28c7d0a860ccc2a4467582da19d42d840838f7e099c2548ff901061502607c35918692b763dc8e2494a72e4c56b49f795fe23ba0fec9f711a101d6665879d14a623bc03a8add133901d667889a10f8201d40fe89a494a701d44d28a5309262672529ccf113421f0403a89a5010e259c665879d23d501d6665879d14a6249456b8c0f19e226841338cf900ea30ea68dc99b0c162672529ccf113421f0466587291a361aa45258a11068624f418d8d1f181e294a68fc26705c20eca607c8ef0c42303a68dcccb0f3a346c56b46798cf21f4268dc29319e22684665879d19f2099c477862b12ce34660678cfda0aa413267cc60719e226843e0872119ca32747a1896705f618ac01580db11dd294e665879d15ad124e3dc8a530926389436e801899e3303c665879d13e1332e39d89a299931e748264c6198d61e763ce8978907312ac6a9479d88261e7449282b9057e254c46880cf1072259c39e920113352ae661289668f3b104c174879d181d14d634d87dd0a691e763ce8a7b08262ae416988ef17c226843e082670b9a3f4c303860b0e4201d44ce4ab995721a5c4774ab991a21e742098037157226223ceca7b08260abc4a982cf05a223bc46889890e7a266c3ce89a10bd62ae64b3861f189d29ee4cc8ab911de31844cd862114f5318639e84129573104c55c8c0f8e7a266a55cc413055e3184303861f0c16259c4ce8cc9124a093c6078ab899930ae415f8953006e2342630c99914f7218c4bc44138826242a35dc625164919d601d85510ae226943c8879506863cb44d086af16e22672209c979056a249416488ef058a254c33a8999082626740058d4f127919d64c484dd0596234415a8925059223bc1628953055e19d44d08fd314262e4c2ef899c8ceb3ccc13387c1080629ec79d45e784ce1752209c413131225e43b9833d0bce267c71b85bb1991179e4c484dd056a0b143b9864b0bce3bc450986ba8bcf262426e82c512a600ec6648b991fa6284c4cd85e71342133c630867519f9332601d873704fa22aa630c7730cc619f471b87748e9323bc3a48c6099631ce44d14ca58ae21f2a651ca0105f9316e3138c5b11dd31d61628c6b864e4132631c4e313113186713897898b71bb43088b93133a094c62cc9791ba62342623c73b1215293e0138a4f041d2c461b686cf1466085c0a68b108e531ca46644c3b933a1cf4305899a907313ac2768967019e23423cec619189e26221aacfd3064f25e4174c4dd13110ace4e1800913390a764cd8009137509b679490ef00e60c0a078c2e7014e03ba047c73d0c5e3294193808f06e20d9c0a2879d04921b241a180f110720ba414e81a71ee209b420e84190b650a7601d82b3053a248447f8dd3118903c63178327011e0d9c0a2814f0f3a3294004803f13b648f43178f9f09f238cc078812d0e721532193c73d064e18bc2fe91b71e4e053c1b3873913b6052c1fa8c3b013e0dc45d283a106aa0a1261dc1b5013930c63668f26985b) (q (ReplayFast.packedGroup 6 0x948a48515181e39ca012c9850012080c28c8369023e303c1ab835b0896009449880cd0a2e26544e585510ad2389c4d782b50932245c0678972823f00241018a15122e374c46e8d1d023e26521b4c0090406113454183e502a2303c2aa801081db0da4076809f0a321cbc26489848aab0814869846f0a0d047e08f893081db0da44ca800904061cbc01d809d15060f9460782ff078a03b21f2ca83001200942b48daf001e44ca1ccc985132a027c45543698012080c28a844514b63ca4723895f1e72245a076c551099e0f9c43b809c804b3bc44e78fe10d8a43dc22580250a2e379c7eb4025939e3f84778844b0a2e15a44d789952292281c4c2802501d9092e5cc89c081db261477889cf1fc245241258129025a04bc4f380ed1262155403e844b0a2e080c4ca90f71e3202745538d2304ce0f944f68e2707320afc66988dc81db3bc410180ed0c1e0da400c844b0bb21ba42b485168dd3080c77880ed0c1e0da400c8a9d138243dc82b89b88bb3041412540ed953a270401d836b02163afc4c282ff201633542a8856d02a2274c44a8b23132a36b4031846b08ce359c2aa83e7051a21dc245842f013a03b427e4369840a0da42ec46df91ba257c1688bf51329162e368801886fb00fc31f8009096213e42b885b30b5610d4094846b0a990a8e364884a84a7232479e87068183181c30a88e724460d0c27c858b018224d41b6895512a2258402c8abd00ea43dc73840c18e7a240c303922309f225544a784d705de0df40608c0482b7254427c895500f6056c1a1820f06d625846c7893482b70b7c15340b3807e488c39e82530dbe06cc151812501ee03d40ad80b28547031415146df807e07bc15586f903220a8e2c58c971a39094e911803f2166162c09284a7111e0a8c21983c303de064468e40c1858a0abc4ec8d4d04a640f430589570012255439c895f18160302129c60704a606ec4ab861f107a2532060c9d9001201d430382c51a9a0abc509860b0c2625744ab894d007e488c5fe8307208a0db455f914721da053415380e509a6120c0608d1c8db70d8c3d34699801201d233ac17b17a908b611688ec8c0b3be460f890c8a87062c2a14599840a384459e91a08b2f124424285ac85630ac44a84593856e208a2bbd12f193201740909228868304bc1a0454982fa07f46684543999e1ddc486831312a90cce03a876319b101d6199890b00ea31d44a943558f5e2baa03ac07514a50c9e1ae8cc680eb01d44c4413f84ce18d44f64075864e0d544ce8333121601d44cc84e10aee04fc2a1432786aa2674199890b0a8a26944c4832718d60b244778355133a002c6a380751d562662193c3270666150c48545458f6638e455d87528a872df449240278f7a0c841ae80270f4a28cc0a68a4086ab150c4cd860b06a9150e6308cb0882719646d4871c86671cec529432d85aa0a92174c1210025093e0a6919c827f01d44e9832d00ea274c82682e900ea0abc19988ef0376104c4a982d1049e234410787a1091a04fc5d487d288270d8c3d987e902a22c9a199c075059e0b4c4a98dd911a10ba603a82e9037623bc6358a7b059e268c604895285d30ba44d08a7f14a50ba6174895318123a2c4d1890b0f3a316c7c742e980ea31d44858c6b14f6332a09fcf7d07f2181209dc13b027e2f2a03ac97905d2332403a41d19be63e52041c4b10f6a074203ac07512a6268c0418c6a865b33244d1424f85720b3c162892511de093c48542838e36165c38e423d994e07f65008304831f187c5854083858a311a03ac083050610fc03a89a501060a0c2a886a900761e040a687910ffe2a9477840758506063c4d080830ae2262436f899d0c2201d40fe8083050615c436f899d0db6267c2dd818f1342184411e87a10f721aa40b6880b077224941738dff11dd01d604182830ae208f43d087b900ea242c15782cb0a920ee2141c07512160a0c4d2832d08260ad44d18c0912490cb60c789a1065a0a0c24989a4858f0b745cf429996ca360a141ca5300ea242c141816d18b10a0e0c789a1050627dc03a890b05320ccc62c429985061efc90285ae85071efc141878f031e020c03a890b056a0b24165892511de23446b1833308ee16c4251801908061ba40dd86f88507063c4d08075121631844d187bf05060b2416588ef11a205b419985af12f213e455c428398c2268c0c78ad7209a2e4c26b8b210d31063e04187c105061bec27a89a30f3a0b1c28c818f166616c44d2829915ad063e041818f134a1b442b8418f81060a0c27a89a3058e1464394879d031e0a647c744f58df61bf43e0869514fa28ec2a2816b076e16c421fc24902a6124400c42c78e522d6c14142998506020c0b581650d3e1b3468d42838f82020c03a890b0506259c5e088ef05920b1c30a899d0d9a059414c8d750b26413214cc2991346020c1418967178223bc1638615133a1b244d287290d5200ec55942c780ea242c1418967178223bc16484b115ae44544d284d714f225e427688d0853301d4485828312ce2f0447784b10f820a643c68d53060e0c84468893d058e25e214cc07512160a0c4b38bc111de0b2425887c118fa25e413287230c0e0ba488a428385060a644d1843f0f8201d448582b505920b2c49288ef11a23ccc0b6833308063784206443f9336187c2cc440d8f82341c23b42999336) (ReplayFast.packedGroup 6 0x154408182f71a163c9c08fc11f12e5040e0078ef100ea1d8c012884301c202dc249877f002244c4081411f867a1262081ca6b169a265205bc00f1de201d43b18025108619f474c80e1016e027430386250c4e16644b988fb011e03b205bc00f00ea1d8c42c8024813b0db40814025801e03847788025013a0db405b81039b2203b205bc00f1de2038403a87630e4a1fe4561877f1f8232a4057c0b5016d027600780750ec6009411480e11de224c4057811f013a00640818f8f056a245c546814d0f59027600780750ec6009449880af04523bc43d287ad0c2e1ee404e411f80fa009400780750ec624c40578ef10206047c3dc8d14823f003c03a876304523f52081c00f00ea1d8c012893104520272076c7a5194a1eb2066ce29194a331a057c00f00ea1d8c11480e11de20d7404e40258d02003c03a87631372038477880af06da14c43d28709004a003c77880e11eae0a4c03a87631d62212c8c58fc11892391c68540af801e01d43b180e11de224c405780851676257c15c9085209902be00780750ec602bc4dc40b7932a274c60340af801e01d43b189c10c1624c45a080e11de242ac47d809d0f6e0d7418f82670d8e3ed204ecee512bd004600780750ec6038477882071406298402a8d2f1262118c1ae895f002231dc3468e47013a26e44588fc1015e22d204ec00f002e03841038cc514c23bc4697835d002231dc03a876300aa118c723891712be121c1a18a0312621c944218ba7113d004600780750ec603847788a03126234bc1ae895f0572298400b8207198a121c1b7846500aa004433e88431d3229d457f88fa802311fc0078ef101c20d746e68123024e01d43b1895f137222c4008809d0e122cf445a409d801e01d43b18ef1186e00964e9824a80231ed42d8400f8012080c008810b013a02c4103800f0cc2325402a8a3f0896303c0ca837e801f00241018011013a02c410380250a12003c32f40258012080c008810b0c1e3a640668501013a02c43af80b7004a396439690c50032191c69a40b7821604140e980b6819b00440048203013a02c408581050206033405bc77d016d033600881030012080c085860f1d32027405881050a021cb401280b70cc619442868ddf09221b5c6758181144902de5de8e0100c600645508d34801f003c00482030022042c30786a9013a02c4081805121461d7c6608225016e164c80f81a70382226204ec009019a14041018011023e027401240cd8ebe0044081801701d900964dc875f05390046004802500221d7c22681e50a2902760868458804b00241018285019a0bfc1818c7703fe296c537809d13a60864012409d82a6053c28b8b13013908660048203019a0c0c0ff8a5b14de1dfc3af81d3130e26ec273810d1fa503361428009040603343af8301043200241018285019a1d7c48c82f500aa0e6400785c51376043458642f58012080c14280cd0ebe0c0440882f514aa45241918a430032054c0a888a48647452452a80090ebe24644b087250b8a0c8c031812b013a02d40a88019040a0c141a18b88864707fc113865a85eb03343af82f507890c0600480b685eb0024066875f05ea02dc86642f580120a14101831b0433391c19284450432281c3eb40cd850a002410180cd12be0bd416882c50572237448b893107320f8461e42f580120334142820305ea0c8c7238325088a08643eb830120990336142800904060c74794844514c21f5c18080cc85eb0a14004820306d2290c1cc83e1013a04ac1d1914b05ea0dac32e43e18012080c14283991486347401a88dd003226548a484e500490e66530900b089606521b4c95f122e0c1c142800904061d5449883690732086409790d70012080c805901d14b10e66392883701390da609583a322960bd432d42858012080c3988369088a112c32b8651060a0c0c8018c0f0f3e10fc1838e4700320dac4ed8511025e0d040b98399013a027c1e2875f050a245a1e2c00903a622721ccc0090406446c1cc875f03a61cfa1ccc1a713b61cc44e7895f156e24c21b4c5170012080c1b484911de61f5c28c8a6f087e0bfc4e98217013a0e643af80b714be258482680a906f30b4446f436983fe0c0c113865e80230024101844d150614541b4830100223a9a180ca6f2109004624881ff0542089c1808e0904920042081c0090406041428481030162047c1bc8d0508510de60048203020602c4284810b06f2004412490d308de014478c43798012080c08180b1023e042c307822913721424082872d091e21dc1e5846b00c62f7c15041038a120024101810b020a273c1038a610cbe183c2378051001e272c0318f191372089488d81a700de45fc511402586d2002410180250162142453040258012080c1b483c500be04bc29e812d1e9e3c6463b89af0206009400c837912be34745af88dc878b002410183c5040e36921e2c3690a321cbc01d83c50896145c4ca8551073235e404e43c5819a257c00482030032290c35843698012080c2268369020a042c43f800904060da408f91cc86d32654226800904061cbc01d8a830aa20da40a982ff078a28721b4ca83002e002410183691d4e29bc1f280e486d328cc53787331ebe07fc11382490601047e0858105089a1df48b190d300c62ca400c40ed8012080c058810507c22d04007822921010336004820301da))) (q (q (ReplayFast.packedGroup 6 0x328a00bc36d00220a9c16b8ca9055a06cc06581db1cea021405b8bab1622005c07240cb9bca33fc8a640b7995202141b682a705ae0ab40dd8011001201d40078f570a8626e40e889c0815f2cec8b3871c802f120c38e401180221f341b68017055a08fc66882a7055e02dc04280e905be02ba05bc0110f9a0db400b82ad19a208fc105805d00c219d467f8abf054e0abc00480b71c86039c08880191cea32a40f085e101da0f742478485240a10ca05bc36d002e0ab40dd80b680230db400b82a7055e032c1b68017002202de05b82a68023038400840e9838e1b240c1862d1eae12345d58f1281c30214183800f00122d8200bc36d0012005c0fe82fc802f005c1b68009008a090c7ab80e10a62185a070c00906da005c022823f1d0e0abc05b80cb85be33f205bc2af0c5102460cf8b010f922a5a022d12f0416017464c401786da00240228201002d01167cd80e0802f1cf4048857103ea3d5c0fd800906da15247438017018a038c07480b70031005e04880850ae207d40228f5702f607ec065800906da152474382ed002e1c9c36e8f710c6202241fd81ed0682106420e8b7881970bc406540af997a4132048c9d300af00241b685491f9500461b6800900ea00ec00880571eae0244070820102fa15c415680af135d02461b68091055a040c897823f0609040e1b68091055a069c02b8f570076271c0818ae7038623ec4e086150c2e021451689ca82070db404882a700ae0a7c7ab8011003215c4246848302060bf409083a501da060c34f81e48207015c7ab8571135e004400c8483091a0db40488551053e002467f81e503063c9c08f89ca81230db4004857706da002403e823d047e3a1c157906280af00441b680910206041c02b912e820f002464c805d024231fc3e641038d520db415681a717b61b3c36e85f713810246008836d001203840be80910559038617e82e90609024600887271382090c00c86cf012102de2cb834116fe004c55f4091939600241b6854902723a1a008c36d001201ec03c801102a205240628f57205622b417f854918f61b7a008c36d055a00447ab8bab029a2f3a008c36d055a069c01d89c70d52004470c81b3190e23ec4e0861518cd00461b682ad00221b242fd89f3139623ec3139080804b178439e819c802301ec00b824f20560db415382ad00f21b940e387b705be1b7a007c00f1c6e00247fe400f801e01d43b18ef100221b4c4e086c31d321844354872d0e4a2e1400780750ec63bc407080251d0e0abc68b8af2804b003c03a8763004a26e439e800f00ea1d8c48b8ef100221b4c49889c10d86049a012c5c3001e01d43b18ef100221b4c4e086c31d32184407082b706e2009432988b105fa3e6c1828051044e050403181d108d224c405b91150206135c2da89d2804b003c0708ef100220adc1b8802519822884012800f1de2004404880e1056e0dc417e81ff0cae0652012c091004a041c0078ef100221b0c4f88e98820f003c77880110d861b4c2e1864301c20adc1b880750ec602dc4988e750292074a048c5c3001e01d43b18ef100221b4c4e086c31d3218443548725141500960078ef101c2004415b8371004a02446608a20812300940d6800f01c201d43b18ef100221b4c4e082b706e202440e88931016f0ae415a895f0636245a048c025001e038403a87631de2004436989c10db20adc1018091020e03f472582991c5a117405b828d0856135c5c34091801e03847788011056e0dc48058091001e01d43b18ef100221b4c4e086c31d32184415b81330d52211c39281ab132906b600780e100ea1d8c77880110da6270415b8f9b0292081c0e98ec311ba1c1c4ca41ab835a06aa012c00f01c2009432f82a1032a0be40e9800f00ea1d8c77880110da6270436189f51d31080e00780750ec63bc400886d31382038415b8371126207440078ef100ea1d8c4988011056e1b640a881032055074e00780750ec63bc400886d313821b0c74c861101c21aa439282af03a624c46be8e86832b003c778801101c20adc1b882ff01fa065403141d18d5207420cac00f00ea1d8c77880110da6270405b828d07aa0f2205bc00f00ea1d8c2e18ef100221b4c4e086c31d3218443548725243500960078ef10022038415b83710cae0bf42218011001e01d43b18ef10da627043618e9901c23ca4723901a8023009432c800f1de203840ca8011103e15c424480e506e2080c0ca800f1de201d43b1857113a603843bf80b7137200947e98b99020622846f3822913820abc4b98b770476399a101c7a51de1004600780250022038432d80730cb1079615382ad038e32a473a81db0e3a1f2a0e9c2b9056a257c5468916832b003c0ca87ad1de1065600780e11de201d43b18f5712620d744af82b9016e26e43d1810380ea1d8c77889f1209a3a643da9084816f003c03a8763132a02dc4af8ef101c2040c7ab89310572389c3f14103801e3bc407080250cb608142b880750ec602dc50b80750ec6265407091db0efd02de081800f00ea1d8c77880e1004a196432d801100e602dc4988a8d122e0d7419382971382049e6018e988207003c03a876301c23bc4012865b002219640398a8d122e081405b8931056a15c491e40b79eae0a7c3fc85791545009600780750ec6038477880251a8219f44218e99016e0c7c24983270efe) (ReplayFast.packedGroup 6 0x2a1c2588adf0f762224093c48f091a1c646b691d50b5619fc55840d79206002481e8caf01ad040e48184d701af1ce408040099206035c0038053219a002427c81268013001c02990cd1206040c4808009068e01d402c89088207001c02990cd1206035c0818127921a24241c289068207001c02990cd13b6353431f9223007e0abc54384b115be040c484888923aa0fcc2468127068601643c180748013001c00489db1a9a18fc911803f00760abc1c7855107522a1c2588adf111210d41f98cdb21ee0f8a0cec1bb15261f3c4128c8e828f1aec482412793b60abc6978d1d192603d2081c1030243001c48182d11186276c15782b706ea31ca081c6a913b6240c0038909001e00ec86687930f2230745b383430aa2240403a8ebf1112183c2258a310a6e27bc7258a54800f0484003807501ae003c01d89db02061814866410380ea040c007801121e904860038909207a240c16888c31a9a276c0908ef916860474070c8671209001e48980d7207a002400380e121990486484890301ae40f46a689db00ea2d9c48c8011208a0b444618b671232244c26d8905240e047631f92230f6a0df2070c9151d720002003c91312060b44461903d1a9a0abc00490cd1df22424070800709b62412003c909000e00fc56f84b109f2378c21a8569090e123c8ea8a6f0a1e16b408e8063120e0f6c26e922c81c3242486d890c81af245c162895e8197277c6a84089801e24c406b877480af22e48268b4b057e235a029c08900ae0384065805313a6002419e800f00ea474c4e98601024e161482683890ef1047e4e98c128207245c28e890c820341345cc82c5121d024e60884bf01261cda057cfa12449014e361811f0202014c0ca86070205014e08f81211c221b0c02a810101960e0c07080570012298c02986331a5638c41fa8c9f1c5a3b7451087ad163e204422e80af09a6051c0ee81db0fde13f40548cd2832b0e542fe4121823e0404361865b00ae0024090889b00c23b746bd8d2b20e5048602b805320e6374208fc0cb0706015c0048683023e048471a8709167a374444d8a5682f7286c667893e82832fdc4948139973224aa08fc11f0243015c33180e100120ccc070805713a602248e9411f8d86002402b8c85023e17f41f3866301c2003c03a8cd9135e309c4ca411f8d8618d4384829f0f4632fc3d28153091229840e240cb8196038633f87af00ae1b0c3268a3481970484065805716ee2552065c089001e00ec02b86c3001201d40658817023e04844d489271316269c070893e8243032c08f805713a60224004807523a60484093cd590aa634fa090c11f00ae274c36187b70112002403a851d1fa6181c72282671ad1047e3db80570d861ab453b8f4b01c9032e081808900ae032c4ac800912aa1b0c03a86070bfa0f9c61389508207015c7ea40cb92ae182c4aa8fd309ce253a02bc6c30f6a032c02b87a4819702dc3da808504fd015e04280cb016e1ed402b86c30c82039c4ac80cb0d861ed405b80570c82039c49581030ae200640a28bf711ca2b3488b410381961b0c3da80b700ae1904073892b0572032c4e0800f2006198c826877511ca445c28c811e81cf002461b81530ae201bc120889f23420f1c66240cb8d86022402b87b5016e032c64f827f01ce12c408186070c161c844dc89411252255c12682b91a85040e02b80b70196327c0818c831235040e02b80b70eca022402b87b5016e0d0c0658c9f04fe040c073411f89621ed427c85b50b5605a42b88b410e81040e25885e3020609cc772895704a613e40838fa1148d041e31f921e820712c448e8f8f0d563cf4074c63f007e13e46f140e781ce47847c740e781ce247c49191e11649039e007803b001201d415c893512ae2544070c27317a5032e36183aa816f1ed462b408981121ed436180b7224206fa05bc0890f6a2912044c6c30cfa1964044800913a602dc1aa805500e62ddc065873d01c21eb417f8489042e204476e8183058646ea070c9d323c5032e361867d016e0d5432c800f13a6002439e833d019612240728d0b060e1de43e240cb9eae470a05bc0b70d86002439e8739075a1eb43d1800f067a0e843db8e4116f63ba205bc6c30cfa196404480090912185c71688971cee1782048c00f0ef1022633e8df680af1ed424e40178c2a2f42008c011002e1cfa022c57103e9005e004836d002e022402285491d0e0abc00880571fca2b0c16b80b7001e02443ba4089802e0db4004807d047a08fc743808900221cfa02bc01700220db400480e100ae032c03e823d047e039c74340cb86da002402285491d0e022616c82890111015e00b808500220db4004800f01d2032c02281030d9e00640628cbd00ad040e004800f002203a40428075102e150a065c085001201d406587b70a8503a6008801701c226e448b89c10c1603a406587b723b2257a074c0111372005c07089c10c160db400480450a923e4474340e1810a0db400486c91eae054430b80e5008a1524824401786da0a9c1578017010a48f200bc01706da0ab40dd82a7055e0044070401786da0a9c15782ad0022005c0d99224802f03a4008836d054e0abc15681c7002e2fca074c01106da0a9c156823f05fa0a2439f40e7855e0b5c91240e19fd23e3a065c07900fa0db4004829f1e16090c11e40b784523e3a022d12f008a)) (q (ReplayFast.packedGroup 6 0x1ce404e8906844747ac482409d800a245c8228d5b0d31001e04e80068243184c585409d800a02140048222808b0e8c48b40079222001448a8739008a001c4fa4045800a2454488804504da240439c8005122a244404e812113e909b639c8917000a1a6484d81e39ab6241a022c9db13e90016022890d195a00120eecfe920f10016022890d03c62454726890503ba1a648268a131fa60abc3738d4b1222482c01f8b911212241c28d835f04da244c3b6800484db0a2c0b08ec3178a334a002c04503ba078c48689151c9a241450989111fa6181c905904d0dce352c01f835f0f1e14144838909055e217c0478b91038623fc34c891318520014136890086bf0f5c06f8de9230909b601f826d1c320f6c05dc4110031001601d835f0b7e170400280bb180d001628d881d000a1fec613849707810d7e1398cb883c701140f18223995e41320f1c35f03c61edc0ee82af0dce352c133803f0c7e2cc46178c170e16088c1d9435f83c618e40ee804506be32bc82686e71a960e2413386d1051d0e2631c87b703ba0abc6a582671ae62cc4672868f0e1608aa1afc1e30c721edc02286c91ea22424483870b1c4e0d7c3d441e38f6e0774022890d120a13bc377904d12222d5c6a541dd808a0e2448a89d31fa64134303835f008a0e240ee8914808b078c1b18395122a01145b8821911c2189c5f68f8e808b078c1ca8909008a27a47e943a38a42241a1cac1c503c71ee40f1839507363e3c1d188e1010e241430f8613121e24443648f108747078c1ca839b1f1e1ee43158615120a2444258869d0ae22e821cdc6e71e5a352a1cac3a3122a1a644f4920b1e5e1ce44898917141e241a0f1c36506ce1c2c0f186e71f1e0e5448a89e92416189436e8f2712090e5630383650ae21c2c1b387b900a61b3c25487210e320e6c13382650b622384558862b0c2a2414618891083c70d942b8870b0f7205b41ca8905074a12a42d881e30a82352c4fc88e0874b1c2c1b28571072a241448a8625074724241cccc4f120d0e5625284f91dad096e6a587b906ca096c1b740458f721394461816d0432358c022438993a61bb47e9904d0c0e189c4f482af06fb1364470436f855e382c373435f8012185c15787b71b261b9c6a5826713d62b1a128c06f1859056e319894681af07044a340c192a200244ed8d4d0182256448182cb1192056c128803b055e0d7c4a6863f007e1ff427c84b11bc6123c1f98d2101ae475408e896106de02f42eb436f919212c427c803f0c7e10d42af80bd06d2018c7e983db0c16255a1b4c16905d216b21afc0c110ce2562128c3e70ffa0fa44a8415b818225444ac895d0c22056a075c0eb04a10d5616a8ed0852f18b414b4289833e0a22142c03b050900063338000840746dc101405d80ba458a1a0c5010afd0cf6280854c8027140400941118a020442199c501089d01d628a8074864b143403a43238a2201d2058c0b100e90c2e284807481ff03fc03a4105820a01d2085c10b00e90c06220807485f314fc03a42f78ada01d217ac56900e90ba629e8074858f14ec03a42c38a7201d2155c44b00e90aa621e8074854f113403a4299888a01d2048c77301210196233806483330ad40cc42978cfa21020d0c3a503410a363a5884885131ed442a428593aa45da13fc7731d19094e0078eea849f0d8c593424b8f823cea121c6330ee104be0978b7e848300ec646423f858a3cd211ecc4d061508ee2c7842a84331ee4514404785b217aa00ec01d008d080e8948a748403071423a41fd8f7e2bd20eac63d03a900e631b80388043008444841fb86be3ad2047c1c7011d009e042802683eb100c16341ed8c660fda0f2c6371901078631b8ef683bb1edc59740878f6e021a0edc2d51bb5074e0288ecc83a318bc76d400d8f7e00320e3c637117d07163db8512838718f487741bf85c21e5a06fc62f01bd06de31f922280e7081c03941ad8d923aa20d5c7b10cd1067e3d78d54821f014c087419d87ae37720adcc4f129d030648182cb119200246a689db055e01b4060894c80db00fc27c8a8700d9030615789db1a9a240c16588c91cfe276c6a689510182049e366884a81831aec4ae406d837600fc0d640099a9a276c1578009058a0b2c4aa88c900da2564060895d024a39344a64125807e18dc0ce40c193b6353400482c500da25640dd82cb119200ec54e884b0d921b3442790cd1ce22b8c37c406d80120b14036894d0c261e144aa40b38a1e01d2036c9d3162a0024162812700120b144e9910f00da00246a689db058a0b2c46482af00f600fc09289d317323f4c4ab80c1054d01b60cf8d4d13b606dc0368009058a274c8878d4d13b6002416282cb11920abc4e98b9912ae056c059419f80120b1415789db0552049e4e9803b016a213c4a88d87129d00266a689db055e240c16888c313a60ea40cf81270356241401f81ad001240f20d6c637151e06748af857c8357067c48689031a9a276c1d481270dde24444508e4d121e24543669128833f274c6a689db037640f40cf8b1b1209067e6a689db037640f448182d11186274c004c0092215049e4ed82c505a2230c06282af1eee0aac162803b13b60dac1c741038a2e01d206bc63f01ae274c059910681af18fc911803f150e12c456f87bb024e0062004c9db1a9a18fc911803f207a0abc004810301ae) (ReplayFast.packedGroup 6 0x7c66778015056a276c48687390dce414405d917b0076192c8a28e9d03e2018c35184a31da607ba0f8c6e71a96276c0e181ef984a33ea0d8c3350e1d02ee00a8d4b0c761a3c34f8691011202ec6a589db04ce005415786e7056a092c48640bb801e352c4ed8267002a1b9c15a89db02ce414400a82af12122af4583834312023ca41d84089856a001a00ac9db1a960abc37380bb036224bc133863b002a24cc34c87b713d60224331868f0d2208ac1b280190e8a092c49340898f6e099c72887d90b1500566a580bb036224bc31d89db04ce005441088ff03de24c40f885810112096c354871d048e24ac1018f31096604cc58f852f1151080e0448d4b017606c4497863b13b6099c12d86a90e3a1204101425b83e207bc4988b9d14a1091e00a8cfb0dde07c211fc2ab0cb102260f881ef0cc6160404441f183de24c46a580bb036224bc4ed826711fe1b9c1578927047e1f042ea823306863ca421186a91ae6198c22d41ef8e7202ea0eac42903930aac17a83248363005467d8c25124106be14c832483231f0451d8335064229f471184af21221d04659840c82f30d0c56c40f99c9a45ea07bc8a119f502ee740801513ba00549008cfa80df03dc62885ae802b03e437380150d2629444e980bb22f6249c037905111fe0b2c01d89db070633bc39c800f126215cc74d858522261ad435981370fd504e64318cee81f31b9c00a89d3017645ec0378dbd1d0102ee37380151a9602ec47f82af13b603e43478663011103e60e1812b0c7e020401f826703e605e46b9871d0f7a129c25689310ae600e403190b502ce0ec418f8b7b123502ee4ed8d4b0dce04ac15780150c7e00fc13380bb1d0203e460b412b810218fc1338247051e1b2c01c40f9807e18fc8ea84a7007204e205dc5d3124d027631f826700fa129c434828e80df1b9c6a5803f13b60abc04e82670c7e02043db89eb166207cc5ed8ce500de05e4728822b0d1e459204ec6e7002a249c2e986e713b602740b3816122f6352c01f82af17c23a040e1863d03aa018c7e986111256217c05d409d802a249c34c809d013e33bc25d85a6813b00544938d4b055e334c05a809d14a100566a5803f13b60abc0b684f9002a03e421684ab1502064449987b906de0ed4130812b1e520cfa0c8c78f03620f4c6a589db055e10b400a84ab150213e401f816d01f22cb40d78e2f226a18f40ce81ef0322025a0d7cd4b007e13e415789db02da397c52883d322f6005420b81ef19de313c76a8611032224ac1fa81ae8363352c4ed82af002a129427c816d03e206c421f83ff039106c66a5803f13b613e400a84a5055e05b41e981f1003206c431b81b5086206bc1eb85dd146d06c61e981b122f507c601f8440802b1b9c1e9842d1a9600fc4ed84f902da0abc12d905103e20054220c0791cbd005601f84f9165a05b462884f9007e05b407c80151da604b421f8bb5039110fe27c816d007e06d41fa81af1cbd07c627c803f02da03e459681f1125618dc3e784351cbe10e45bc812d08d60cf4214425b8dce276c12d85711dad07c627c803f02da03e40f88261087242f431e8e33086607bc21a806303220f0c05344398f7e31f42da41f183e20ee431e87bf217910b627c82af1a9600fc4ed816d165a053c72f401589f200fc7698433085a04b431e801516710f4e3738d4b13b60e6c72a87fd087202021dfc10500e9056601f83d701e2075209ac03f01a20e0c1e585c308020efc6c38d6707ce10bc24a84570b06161c1e9852d026a056213cc2790592030a176cfd313d2413c17688d6887b0b2c46742ed8596284c46d42a5859627d211cc523098d038e3dd84b10e8208e45b1871f048e038a11cc7bb09621d0412e823901c712c43dd873b055a0a9417680e31a7505260a482ac885700643668daa84d301f425486cb0e3e1c6410f863504d1087603e807b0d9618b4793818322521c741fc8269043a2cfc2f0442985860ba4031441da1f608ea1fdc433091e378a1fbc1650d990fce3e0878d18fa16442c68eb704ca124420183b687d702d460843e98952124438c43e585520c92119c7c104650f8616182e91a521f043ec8723181e1d3a1eec10b05ee0c8a1edc4a905ea16c21d1c3a30031085610a825919410e763df83210f1a31f41328ecb0e461f641ce85a3079320c400c43c78c761f04133816515962c121e2c3431e590f061e38db0874b00648c89187074903c60b380f0875718ec7a0871b04922b6a131c26305e50e96058830482230d5c17e8f2303b20ecc668918e8027044400980a8847b01e433a823c8747042c17f43958f7a38aa1c4c3eb1acd0d16713897e838f1ed468a41ad9fd23f4a022c7b1072d001e003835f121a011448a808512021ed43648005120606b4041863309620a241518721122e276c47f824d1a8506b648281ad11c218ac0029026835b001c1af890d008a2454042890100a6001448182890546245c4ed88ff174a0d140d6818b143506b601d8b09035901163768389121e0e541d18045120a18947c781c71fa5011648b80070c62001434c808f008a1d64066d1a701990e8e1c48d7e872b23840028d4d15fd0e265f089f1038f001c00282af13b6353464781c71dc5039e36987b11ef2039c714435f800a1604004923c84db0024826409d80762f0a003c911000e3b9c4874007800e))))) (q (q (q (ReplayFast.packedGroup 6 0x110e2dc8a248883186421043ff87fe243a21fc5db130510e64ae8957017a2f8220bc417180110c623e8d50885b0bdc00c44178e72105a1e8c4bb07a2147a20bc417085a33a42a5442d92c611f473e442186ca3e3a20bc9830e7238fa1ffc3651c4d0f5e379911487a710845c38a3c8753269c30f8968833b0674085860e8747240c48489010abe2be21cdc4bf1e3d063e4ba818f13750e3e01d89090abe0e3a1b7c0c105a23ffa092c2df02490d9616280c0866b3fa40f289d6863b2d9c3c8855713150c2e30589ba856b160c150c5530aae265a14aca8b00b2262a147c9bb1732270a13dc8cb05a22532125c961059e23f2123c1b3093d08fe42782b90d25089e01d87370b9209ec7c741ff8382127a0f9c19f139107be55484ca83d70aac19241e983d207ac31f802a83ab0a6432f419d820a04e469880b083230d2c58b414b88f2196209cc2a70cb104ae0c88f2c81f31efc09c8e231aa612ac51d40f783fe0a84607830b0a0d02ee0b68089181e02ec18e8f46817705b421480bb05323ca409880628177434c00c809d85ee0c92044c2ab00ba075201cce1100aa196415582a70532303c00c8f291441005600a82b5007233ec05d890d01f2005415a809d120204ac07b83071a961b9c4ed82670112303c6198f308113352c095863513b6099c00a82b501760ea401c8cfb121a13bc07b830701120abc365871d092a052c66f83b08297005415a80bb121224340038919033a003c57241358daa08fa05dc0f7060e352c37389db055e179c677814b0073005415a8d4b0256022437389db055e00e448480bb121a025c9058c4f19dd02ee6778015056a1b9c6a5812b1212138468889db011200e48bd8637033a245c01d852b17c23a0409a8bba813b02748bd8cef1a96005415a8007123204ac37389db055e02ec67d890909ba2f847408097160e243204bc16d09f2025a05dc09d017645ea04ec12b13b6005437382b51a96001c0ce891719de03dc18382af04ce17540448635121a139c295809d1e620e84619409d8baa243417786cb21221c741d884950b1100e601c807b013906764ed8d4b01ee0c1c00a82b5055e07bc0ce891483df1bb400a82b513b6352c373808901ee0c1c09c890d19de07cc43141398f7e3b1c3c6826118f904ae00a82b5025645ec4888cef17ba07bc486412b802a0ad448880f7060e02243738d4b13b60abc13381390c0e184c3058cfb1d0200fc09581c3051e201438e8167095a018a09ccd4b002a0ad407b8307055e1b9c4ed82670baa04e448642258cb2460c14c8062836304ac11740f7802a0ad467780f70362245c57081f3802a0ad439c920a83e31efc163878c8363005415a81b1121a03dc0f7c6e713b605b46a58015056a45ec67782af184a33ec27c8909189e27a404b920a8363005415a800712321d7c7818cee81ef33bc6a58015056a1b9c4ed82af04ce03dc2ea890d033a003c7818916833b0e8457840f799de005415a80071232276c07b890d09ce067448b832112020d2c3b58b1513b61ef46a58015056a001c48c808917f239420ceccef002a0ad407b890d000e24643af8f02825b1e448f3858281ef005415a89db07420e6a044c6e7002a352c4ed82af0cc604b413381a1056a001c48c8917011224348b685d48113352c4ed86e7025a022474082af04ce067407b41a184ce29f43de81b0833b00fc31f8c17044a07ca037c16d0f7e1e1c037412d81123a0400a89db1a960abc15a917b000e04b40ce8a310342274c6de41a1807e05b427c8a9f1cbe42cc0a881a100a23d1c85141a18c6e16bc2d681a109563d1c353419d825a022400a82b51a9645ec4ed819d115207bc486816d09f21efc0f886a108d210e20f7c015056a001c1238918833b352c00a82b50112482c4ed82af0d1633bc0ce8863121904c60828c770262029c1538074833b0e84540412da2f633ec05dcc2519dd02266a58015056a001c48c80bb025a19f46cf917b13b61b9c6a08089055e33bc0ce81ef0c6200fc27c885f1722447400c80df1d8603c20cecd4b13b61b9c0b382af0296025e01f8cb724222e4404b83f50339052e0f7917a825b02ec00a82b5000e2464373803b0112198c4ed82af1b3a2b44347869f122e33bc113812d0736096c480834b075217ca096c167000e2464128814f0296054c079812d1d3e0c8a113c9db1a96005404486e7056a001c05d8d9d12322b4401c83a113b60e6c27d40bb99de005415a8d4b000e2464373808913b60abc05d867d0d0e3504342917b02ce003c6128cfb007e18f448484dd044e0d0c14a834b105a240479488050745089e0038a4b123102ee05d8d4b049633ec31e82268497005415a800712320abc4ed86e706860d2c480824b04b71a7c0b3831f09d1092e612917a844f005415a8d4b000e24641a589010dce02244ed82af0496089c528424b807e099c34f8039051e059c18f8804844f276c6a586e7038600fc00a82b5000e2464454917b187e243427c8e331c4102ee00a82b5000e22a448c803b01760c648bd40bb800e246434787468113005404480ba83e309841138ec68177005415a81f120a2198c67780bb0d0a3b2205dc1f1017645ec00a82b520a222a4123cc3f121107c615789db1a96005415a890d0dce05b405d917b19de07c44548d4103de080e01f863d094a13e465b8d4519e5) (q (ReplayFast.packedGroup 6 0x388c63e8be311b5022e22e873b209a06ac143808a83570abc16380450f7e06ac62281eb04f2030c1d08bed10164414661428788ba4134163873b17c20a0615789831fce24544e28279059616e40dd88db01ce33a4140897081cf01143df8637107200fc07c87cf0d41022e4db890f058e01143df803b1b1626d461c834301ce2dc404540e7808a0c8407341eb85b606ec7b68b7103f6042420184d303d509b648384b9121109a60869114835706ac022421389763422107cbad1375039e073878c83ef0114190835b0f1a0bfc07e821283570bdc089832308ee03fc10940e7976e0c642a88343064a2134871408b8076206487389411d26022a022c7390089038e22f833280cf29744d64045808a274c071804580ce1cec003836501ce067c02289d7222a02f453684dd131e3c3c4c940e781ce06ac107873b09ae019c003836508fa41540fb84b104d2041c70a84dd098109a67038066841f1cec033800706ca02140fbca6709ba263c4fa89928357039c39d8067000e0d943d881ab010a0f4c88a86071c8a308c01f84f9096231741fd8107038e01ec1bb41ab86ca275c88a40e7841e1cec03381f7035613740738609000e0d9405e85dd131a0c2460d8beb098a23b41448fae8357019c0fb873b000e0d9423e81ab0512020a107c067041e039c0fb873b000e0d94134828901060f5a134c00706ca09a44ab8bad12b909a6003836508561a645d282c509761dbc77a89c4841f25f403381f70e76001c1b281ab108a0a2447541af8ade15c41078f5a835725f44f88982808b06ac02286dd041d00ce294803282bf00ec2ab815e830f111c826416f8b7219b40c3415f8a361da43ca83870b0904564d390571351044e17c81ae8203253c273895480cf019c4e980e38e7609b2060c2870b95019e1ff816f00ce030407184eb0202137439c873b0cfe1eec4848365088104061ff80670e721cec0b787bb02be2a740c98633075a24144b5894d10fa23a2071c7390e76038c13480e30e721cec08040e387fe05bc033873b0f762a740c98d4d1035030639c873b120e0d944be80c117ce25fa060c73912fa1cec483894f02be2a746f740678e72019c4c38f9300ce26ec06089c30e7643345c340c180ce261c0b783ff022634dc1258ad48043198c53e85c7022a0082033c73900cd027630586b7170e0abc445406780ce1cec060873b01c6019c04e8365207a244c484855f169d0276033873b013a2b5c080833789ba0cae4c6860b131d029625d852301490ca623e8aaf12fd0696722911481c71cec03380e30183255c4ac80c1017a2e1a071c0e307fe1cec03381a52442040482a847d09ba1ff44c68991131e09761f3860b0c35040682681012079069601d88711ac9038e16383ff0e76019c0b787bb017e1e3419580e3034a0972134c95712b203045c3425d8c8a1052071c2c70f7602fc3c6832b095e119c23282f501c600620d2c4af034a11f42208365037b102c7e941a58c7e2d8c232871904ba0bd4375409d92fa25fc483860b0841019e1ff816f013a019c3b7873b034a253c4ad8957120624d425d85b904e232e20d2c09d00ce06943b781bd06ca0e8a0dec4bb0ede00ec7138d891e361cda0d2c93915f625da04ec7bb00ce1cec1638337013a35340d288e712ae02f442241a58e761eec03382c7066e02740d2873b1a9a06f42158fbf065106f6487890911c21884627409d858e18d40dd884b0c061b341e0809c834b1cec01d897d1272241c1848bef1aca23ac354884a80cf1cec0d281bd04d20d0c1808067079a10ae713898c879b2c0c194ce2711d9019e3dd8635109606ec45786cd0c060ab437c8067079a134c66a8c7d153509a61348301855e0dbc6a68a8f018a049a134c7691c4e11fc5fc884a837b069439d897d120e0d9441f834312ee06f458188ea837b212c0dd86cd055a1be405a90551059069639d87bb058e119c366884b017e1e34194832b04d206942578415037a10ac2e785f9202a18741808470817f119c1638a7d0f1204147a7844b0645028605080be866f0cdc22a440b9a02243a0b7c73907fe05bc39d80150cfe1eec2058441a09a48947c784d720aa11f430384b1007e0fec38c440b87fe05bc39d80150f7641347c7847d08d2181c0c9415f8d8219fc3dd8e11230631f43c6832b095e057c31a8a9886e711f4826416f8e7205bc4b08987132e102c499416f8e7600540b7803b1f5a11047138372888311047d644658b5616c4727832282df11941ff8475096e11e40b7805908ff40244c6416f8c6612c43dd82c71ea20ebc00c82f71f3e16c40b7832288f311941ff873b002a4134234c63309621eec26b905508d200fc3fe86cd086a0fd438c869507c511d623283ff0c661cec00a84b10f763d441d78019209a1eec26b905502c630842da878b1a1511a631984b109ae415401f87fd02c610d41fa8b390b69119e16383dc88833e3c71387670881119623e845d8e760054826445b857224ca22cc2b9123e187c49443ff8e720ffa22bcbd111bd113e4fa8aff11e911361b28ede888b04943144437886e299a220c9bd221a30e221cc63709b1105e205892887ff10e420b873b08820b141ff898c858b186462789f1058a2422220c97d0882241a20bc9931306105c2ed844513ad112e17a8018888b3fa4713895d055e215c168806d11b5) (ReplayFast.packedGroup 6 0x1ef439d8053045e261c48c89bb0c1e04341b084bd08ad00a608b831d05f2006c34c873b053a0acc4a589190a0a00a43b78c548053011416d82670f7a08bc30783611d7a0ecc0898a3a8037045c022878f00360274006812b208e1cec00a802909fe012c0b88213017e26345c3898e82e3011413387bd0c6a22bc1ce81430f0e05c205fc55f208e1342025c045064202fc0f840298036045c04e8045001a1e3c095873b002a411c025898d00522592025c1790abe12fc025876f022e011404e800d0f1e006c0959047174a1cdc84785b9145505e608b878f003602740958045001a099c3de873b058e005427f81790c6a22bc0b8801901ff0bdc07f412b808a1ef409541f78c3e247a0bcc47d05d905d63658f510345050e022832103ee303c6878018813b006c39d80152479012e00d873b002a012c08b817500df0d144c7404b8036011408b873b002a05d4025800d00de0bb2025c1170036011439d89d3002a05d433f87bd009606c445c404b93a60bb200dc045022e099c16d82f902861dbc18e880f013a16040068c2308fa0bc4109832902f226cc4c7896d0abe0cc4199804b00350cc6198804482f3050c08b831d008a027400682f10652084c23e8c23101e0b6c3c783531b6e012c35b8e3b066205e21a9c143022e0c74022809d001a0bc4194821308fa308c40782f90ede0b6c1a9898d1276259462a890906630cc482143538286045c18e8045013a003417882f90ede0b6c2af873b06670ca42c0826700360f143cc42f1808a1ef413382db0512003416381fb003212a417a8b8e813b045c18e8143008a0b6c13387bd05e202744d989a912fe27444b6863f159e28ec5c08af0813b045c0a1831d0f1e02746cd8db71d0621c218ecf6900890bc64e9878f008a3da418e8d98813b050c08b82f10286045c17c85e301390bc62f1878f063a0bc44b2898d13a225da178c5e31846203c4e982f1141a25a2178c5e30ab20bc45e3431d808a07ec16d82670f7a18fc5678f411476068457883bb080632ac4f68319966a040a0a1c117008a0b6c13387bd045e183c1b08143077108be162867f008a099c3de871f045e36a46fc42f9808a0b6c190835715e10bc63058c90813b274c212878f013a2e646db409d8abe0bc404e8a4912810bc65cc89b4825705b4095854085db308c88a41cb8c162f5c49540a5808a0c84088401b9846203c823911514e607ac00d89b311aa243c72e896a80371bb40e5801b120a24445348b970302069c0f4401ba08e0f4437080a505961f444658813003507ae0f58912858b011433f82670f7a0b6c0fd82890c1e00642549030851305941b083b8843312ec1a9420d858225d20fbc045064207be60783b681ff01140b282c70646103407f8a7c82f325bc1e781ee82eb01143de86c10cfe310208bc73b00e31ce40388045000e05e413c811702ea086482a820c82eb05d402280710f6607dc08b83630f4a0bc45198c0883ef0114038800702f209e424981f682eb01c4003817904f23fa40ba41f793a608320bcc04500e2045c5c680450f660b6c36d417580e205e43954117822e05d20bcccb5008905d64eb80151f1d045e00a8071008a124c91e40718e7601c408b89cd123209e43b04071822e27340228071136205d40fb85df13862f744c34175822e01c44d889cd137618640ba41178e7205e207bc1170fd5017607b82ab00b9086e3b4831c82f301c4022821b136e26b414481791306139c4e88971006e06b20bcc21b136e24548da804502f20a2403889d323be0b7421c8d5085131cec038821b11b626b46868914850f100c5cf421b8e76086a140c04506ae387a10dc04502f2086c16e807100760a044d38287128213544be84e70512477a143c07102f2011414389d700163fa2144c43901950a1e4e98aee850301c44e98be08437086c46a890f1ba625f210dc071041f32f45f041eb859623620eec8cd0596241a0bcc071008a05e40ee89b7135a07dc06788a112e107760f5892903ba25040388fb90af507760bc804503ba26dc0fb80cf1cc107de00a80712479077639d81dd03d6083c00a81f6841f01c40bc8185008907de03889a7008a301406441eb808a05e403889f1002a061606780ca82133f4c5b78109209905e60388cbd02f224bc3f288da82f301c465e8b6e82132e5476a409b854e040a038c09b1fee01c204dc739013503e64c184eb12e1026e08480710136011426b905502da11f407c87870309026e03880450f7e00ec82a82dd0e76026c0bc41ab97da030a0c2c04505b61efc2d785b50956120c2018a8082f342941d684dd20d104260848fe90e76005456b410980de01c2045c0450f7e303c6818e1f18fa022a037c04509ae11f482a803f01f20b9c03740718e7201c2073ce7d142641344b6804905d9025e1738096811707dc5b44071a3be01143df873b08ba022c4e68997123201c410782af1dde0b2c0dd843916e2237c1b0840302da3114084848d0902371c2d8821b18f901c64e689bb0c3224644c389c90b72199488a82af1dde0b2c0dd88df0b8e01c422180e70a320612045c45d0e7601140458769209a06ac0f58be1131a243c2af827902f22dc20f5c2af0076260c4c989150abe09e40dd8b7106c2490c08441ab811606ac4c68d8b16cd06ae39d845d209a2f8402287bf136e245414082790596))) (q (ReplayFast.packedGroup 6 0x18cc27c84b10d3a1c8438c857104422ac42d540298c3e258a013c00d0e7d008618f81ee803f1f0413382db0512049a00dc10b07ba3354214400f801e003601d87390e76045c022801b0f7e003400f80b70cfe00a4025804d00e223cc47088eb004214647118c7d004e2f4413288c1073e0edc80183811b0a23b472a843b21590086010801a80e3011400d87bf003e013405b804b160625f4556898c80432c3c010404d801a181c0c98e448097003413c804b1231009e0228c7d04ca388c3df867f073e0edc01383f306c2167430783508053011433f8395011631f436287e6804f01143df83f30b6612a420140218cfe01143df878d08ee12bc68985ab02ca166c1d387010031007e022801b0f7e003400f802701fe013401080c32229008600d801f004e1a64006804500520a7401089c904f23064039866303e101363038e450de61b3425882568053006c00f804b01fe009c16380450f7e00a44da807303e201c453e892902d635ac1ed89b30032097c02683b680e7006c07f800d008a1e2488a86071c8a1b347654071858e01143df81f109ea29f40b583db08060edc25a825f0859012e0068045055e09e41c9402980362114013c2c7008a01fc82a401f80360034022801f004209e4025802711fa23ac249802911d9012e006801f004209e400d804512fa26ec249898d005313740254027801a007c01082790036011401380291392124c4ff804a805309bc0068279003601143b685b90052261c249850518be25fa013c00d004209e400d8071004e07cc4964071808a261c0e28920804f188400d911509da13740138073010a265a013c8c5033e237a010c0071231007e0068769003e008447988f711c223ac2dc82188043007c149801500360034013890f136a25f40388941014a263426e804b00420f5a052c01b008a0c8414980150f7e003417588d503b213b4025809d09521b2c1a88551131a02e426f409d981e00640b283b480e3006c006834b1ad626cc03880210de638344b5402189f20082038c8d50dc62632013c01f0c420a4c0069078804301140b687bf10c212c4319880d18fa13d46d3401f80360034022802702da007c47988e3018623ac16e81fd10c20b04474401f80360114013816d001a007c487892912fa09e416e81fd10c22dd44b5401f8036011401387bf001a188400f8321004209e403885dd222901c616e81108043011447f82dd0725007e00d8045004e05b4006801f1302244c496827905ba07f443082c112dd007e310801b008a009c0b687bf001a01cc157801504f2370c0fe8907120201c443084bb120a0f3c11c8a65079e011400d886102da1efc13a82771792006425485b1091216e4022816f0cd6172c010801f08ee0ef46f54073803601140b6884500e201cc49082dd03fa01fe430847c80e700a426e8f1a80e301140b688ff120e0b7427581fd10c22412013c7690036003402281ab004e23cc47b88e311d623042dc84bb09da32e46dc886b05022e1c47a80710c0e1bcc1ce91871ea229f407e801880e300340ab88c0804f00340d58027136a260403f88d8804f006c013800d035601c446688c311aa231c138802880e3006c00681ab008201c4487897d097613b4051804b17a21bcc4c68cf707ce2ecc4374027801a06ac039802711a901ce00681ab00e624a4490807f8c42055a039c00d008a1efc1ab886b050201c4487897d00e612c45e886071c8a0ebc1ce8cff011a321a039c97d001a1bcc5e84071801a06ac013d0551089006e39d873900e2009c00a800d008a274c00d804b0a8a103c364836701ca123440d85fc809739143ad401b8036009c00a800d0096274c039401b93a6009c00a800d0035012e69b804a80e7009c00a8aec80973a3c4c34029831218842dc80c12229009e39d8739008a045c3de802700520c841ab886b0502029416e808d19560ab441883b702fa0994105402993a6011408b87bd001a00a41b18007152209e40d2402993a6003426a89411df62402013c045022e0034029867f004e0c841ab886b05020e546608073024637e46fe860f10760522013c00d09aa240449d893904f2389a00dc9a7108a23c2006c03b0e72045c022801b004e0034014873b002a01fc025899680ff00a408b8045004e003400d801500fe012e249847d009501fe00a818e8053045c013801b063a067c162880f05e21cec05f8996804f006c02281170f7a00a439d8027132e262c4c6892312121a644bb8d770676233c0638964804f045c01480450f7a00544e9807f004e012c2a2840f027e338a025cc230eb5009e08b801b0052012c04e804500fe009c3b7800713a6005425f82670f7a18fc5678b311476043409581131c7215146c280188227203c089412b934e25f4494849b11a9044e0e59114821b01143de80c7834206c203fc029022e006c025809d097e26ec49989c9123209bc03f409d808a1ef439d8053021e19fc4c389191362270c28d82a1212a21940d88974809700a400d8045022e099c3de86990e760a7449980151232261c282804b013a3ef40a1875102ea270a04ec9c90b7224cc137876f1971012e34c8ce704d100a600d8045022e099c16d809d132e006c08b804504ce0b6c04e831d0052012c407873b017f045c17c876f097e031c39b409d808a1ef4527836319c2093a025c04504ce) (q (ReplayFast.packedGroup 6 0x1fdc794869f0d5203fc1bd405981920222010c01b012203ec1d18091003641140f1815501220084099801b247a2bb456b806b222e0444309834700b22592035caed208a160420080d502e601ac2af8db3017905ce8228d5b12fd01ae576834d114e01ac4038d5b09ed0556048815500350246010801b247a02444e189191412067c4e1807b0962261c4cb852109ba2db488a88df0c2a13e408388fc812336ec010923d0036009c19c8091034606c4116809102ca0cec0c981b10346065428c8173175e2db433e809f03962f0427c8e5502ae05442d280f305ba07ca0cac86103290246576830d15ae024488b86131ab6258a048c4d7061a024474b4021832e08bc0cb8223032e06e401042159286184c49b41b98a322dec7804197832e0e8a0b9c14904e205cc0cf41979b762c7491e80270c7212c40108519003606a431c87c1032a39541a08ec507d1035606884ed01a900860108387032d00866dd81b9247a2c7467e84f9004e18e425881a9004205220dcd23d10c203f607e8195832a067c4a5886d11bd065682a8aec82e7068c0c981b1047216ec02540d584e2253c466834701a905560a489390a42094a07dc19f149a261a010c6390962068c0f882c506123cac1c6824d02aa16b42a88b4f047219f430782828037009c010923d01f6006c67e41138372455200dc01b0c5a044c17b810b032a0f7408182e91b8e41bc34f85e102e635ec11e419582c6042c17b807b0c5a12c427c81d106d216b434f82c3085233541b582151716114408141138c5a1b34128821d0032044c17484290d3e096438d85a10e39044e366862d00320654089862d0d3e4624141421d803618b425482f5032a0ba4214869f05e6087410ac21f042906560ca832484a312c427c81d11ea2094200dc3a506b6006a1d2c7c10c5a1b341d2816b07550e963e0862d0d9a0e941d5c69f0e321c6c2578d28874b1f04174831f07b60f22131c7c104663ca42a042518c5a09441d2424f8a6619bc0b741a98672413405e83471e56307412686a91cb6220208dc26f0351008658e923d004e0084037824f209a03a426b9055023611f2127c94f12ee413412a84d720aa23ac838811b896218e402e87fd007e0bd42478e3306d2098c03140e995ae389c30a88ec80bb12c40744021804e48f407d805d0042093c08d438b8aea055a127c027049e48f2044cda311d5017633e8089181e041430783dd058601742144021846618ec0108f2905d21a7c1f040fb81f62c72072c7c10c76099c14480e481f703ec1c3c47d15d903ee91e8027096218e41c383a3208a009c19c904d09ae415405e83471b6630741c585510d5209341b480fa870f009c127c7c10962413482a8e5510c215441748429049e1a7c3548b6a8447088c488422f834606c4116c8090339066630a861311d1065e50489c282373e3c826822d222e138c08d402184ce08cc3e08f2907561a7c0b583db004104f63e083db08060ee2072c67d01c9038e0cc813d10521f742b0824e807318b436081970cfa00e432c887322e617844fd80e282730e1c1c182930272155c117813786e200b409b8584860b253c12a88ea827f14ac08e41398cfa0d5c0388105060a1aa432b813f049d0416038900b0cb619641128139040a0aac18f8104878b30140d843c183460c845a782388123146404843bf80fa1b1437a43bd86ae0bf21d7c563162d0eb634c851d074f014c0fc400f801e39aa113c00f18dd04b60078226823b003c096400d801a0472066c00d01990cf6006833c8747003483143a1801a47fa1cfc00f15b1024e0078092873b00348124011801a0042076c00d01d9094e0068252856300341584199801e06621cac00d169107e600781f8872700343a640eb801e03aa09ec00f0279073600681cc870f003c35e428d801e0a321c0c00d0ced00f6006803c8577003415d4371801e21ea1b3c00d07e10d4e00690a686a300343a1422b801a08aa1a5c00d1f850d16006860c84530034114433f801a20ca19dc00d1a2d0cce0078e5682e700340b94331801a4202194c00d084d0c860068fd0863b00348174317801a438217cc00d1fc90bc60068fd885db003440042eb801e3222163c00d20a50b160068cba858300346f342ad801e156a14ec00f15f904de00781368503003c709427d801a379213bc00f1b410906007824084eb003c5f84269801e2af212bc00f0fe9093e0078790847300344e3422f801e1e5210cc00d0f8507f600687c683e7003449841f1801a257a0f7c00d122d076600687ca8397003446e41b1801a26120d2c00d1395068e00689c0834300344d7419f801a273a0cec00d12e5064e0068994831f00342a74189801a0cfa0bec00d0d4905e600689b882eb003c3ba4171801e1dda0b7c00f0ef5055e00688fa829300344a441438cf619e206acdfb01aa2b4a09fc551020504ae1b69093103d049e25887f71772122a072c7c10c1e1c6438d84a901c9045e006863705160dc40664113832a0efa088cd811299029633180a50315043631a866303161b045cd41059442006207fc34319b903f64848bf51185039612f8018818f12c4319871881833c5437240bf8d921edc0d140b78a5609f439a40a58d8200e2045c6a90cb101fe007873680e7003c18b4071820a2d040ce404d8a422d52025c00f1ea501163da86c900a6) (ReplayFast.packedGroup 6 0x8ac5e0404f86ae013a016c7c104ce005c00a8f2d0a8205b42018f370c76009a00dc03b0036244448c8909121a34440f789d304da3f4c5ce85e9099d006e4e98017001200ec16580270036233c46988df11ae005c01690db03d500b62ac80170596072c13c863b04ce19f409f81dc8037005c4e98009002a00b4039801b13862c6c4ba401b84f20b2c1c1829300b2032400d805b0642064c0d1819d06a639b200dc9d30035016e4e9805b131e25b46258815080a39ea02dc05b1fa501ce013867d005a005c00a800904f218ec13380a7082500b600b80150012009c01d802d00e6067c4e189b1130e14144e480b7044d01ce00b80150012009c01683c1002e09e400a81b7001202040d98027038600b4105803f0c76099c4e9803b055e01cc1ab825b012a028c6cd821a812b0bf48978f2902160b34058407380e625fc449894280e7025441a898b127e26ac4bd8277061a22dc0398315049e221a04ac0950142436c2618b7a8143353c4bb40959276436c4a2402d84f202040d9863b007e274c01d802d1362261c1c08997012a02e41508d871ace0ad405a83e7092a05642174095833e353c4a5402d8cfa09e431d8267185e00fc04081c313a600ec01683210342068c0d8809505de02e428d8138812b06c40d982671136028428d811c805b19f413c863b04ce274c01d802d135225fc7e7813e805b09e41c189d30526025417780c90172148409c88a704360a544c586bf027600b205cc3570cfa0414053cbc90c1d025633e8279010206cc31d8267185e00fc0e189d311363f4c04a82710142086c05185e51316012c4bd40a38542147408e40a183aa434403182a71a3a03c204ac67d04f218ec4e9893f21aa0c5c08e4059807601644e98fd31fb608542ae805b131e25b47e789bd173a0dc435c87e10fb6025420483ef01ee161a02dc61312ca436c4b740598326068c433819c80430c4429390fc80373f6c7e940178076008400b801b0f6a1b24013862d181a0e5a01cc6c90f6a020c258808f0d3a345200bc3a319fa0dcc00d8021010a008427c84b100b2006c3da80170d3200e4083856f1e11016601080170036014c34c8027002200e407483728073411406a904d223e09546ad88ea80430084012c3c50341008600b801b000e1a6401083131ab6016c4bd40218202413200bc0210036001c91e8017032607cc01c8025034500e6090819d010e02840ab811b0395005e91e801b002e00963648adc802f48f4010801b000e014c34c80250072415400b898f12fe24ac46b88f504de028c05c8bd117b2073c06c40178426029c2dd80591242231400b88e2814f260446c801711ed00e601c8ab512fe23d4542816d0f6e12c427c886114f201441c883b68073028423e8038814305b43db84b109f2218472a8a7900a215bc2b88c6d0319009691e80210036001c34c8087010a0224012841b1e01022655a8f2c8073066488a4025974a009425f89651cba233a012d047222a184c4b2891f0536232a010c01b038a48f200dc03b00360084012819f01122462012c021004a006c1d180390a42413426e8392807325dc71e894e8043006c01c819f1232261c29090950072006c4c389970142009c010862d247a098c47e80a70aa239540ef40a791fa067c26e852119ea2dd41f389750962107201cccfd0142009400d8021247a009c1318039004e18b40538193067606c40ab80dd16ea067206ec4b110c2146407d8cf6814f41340b687c109ae11f42ee89ff18ca146405384dd105e242403980e30ce22fea053c97716ce1aa4063866317f50286012801b19fa034405384b7163a2e9406e8aed0abe158c2b085dd127624244bb82b101422842053c027247a0084012801b0c5a029c06f819f132e261c47e84dd0a422dd44ba84b11caa154467a80fb87ce107206fc3871caa154406ecaed0bba037426e8191127503760c88938814f48f40108027012f025c1b9402599fa029c0128021004e18b491e80dd01be11f48de40df8c5a037425884f9052e074438a80c506d6321c70c40dd958227cc16f8be5191d029e58e8387004a2c7491e84b1004e0084316801b071e06a41d14025804e0084316801b247a1f0400f8091014e05941b080df09fe037407d812f067a28e4257846b0b6600940a88c8681f705943e08d131536053442840df804e48f401087c10122029c1b0801f008218b425880df01ba00e470c8c8701ae02347b58dcf10a1037691e80270042024407e40a78c5a1b342cf8eb1030613fc00c83f9091a03742d585b30e3204a434f4091803e1f040b682dd1b86024403d81f4812318b436680190bfe060c25481c107f21c6468e869f014e3cfa010c3730042006c91e80271b7602440cf808981122582048c3a301aa024406a80fb1d0a0c1207dce85042617b44908cfd01d318e425884f900ba1ff401f82df091e38cc8ea806302d2080a06ac0bd20990246742897e81133a144c3406b836229c40e5405984de01fa010c021003648f40138059138624644cb806b078e23f430a8aad130d01ae4cb89c300d604844ba406b833e261c2909095033e261c29086390962265c72a8263068212340f3823a80b30dcc91e802100b2009c19d81a307161f041198bc104c6099c794869f02d60eec1db82db06860b1a02cd23d004e0084037805901d21f041198bc104ce)))) (q (q (ReplayFast.packedGroup 6 0xddc0a28ab1153501e603980790cc6413405e8a1b014d01e6016923d00e6028c03c84b10c66009c25b803b209a02f42ee80a71f1e350c69b824d177e0dea053c1191271028e91e802d0c66028c0538cfd0163000425884f90e7a0b9401f91e9086a11b40be40a78002028c91e8b41206633f2051d23d005a025467e40a186ce14841f64095800212c431984f905ca00fc3fe8b2b03da0fd404a80a90a05025e1838170812b1b347aa801880f333f4000802d00e648f4258863309f20b6438a80d700f2058c01880c518f203cc2d680a90a320fd40e88d7b03f1024600081bb05ae056a039c00100e63462047c6330d9a209c64e827d04be0994031801908da1042040c0010fee0fdc7704073805a090c67e406f831605ec667895480d30004033824309fa18cc0fc818b0a32003c77b804103da076c04682170645019e000863305aa035c6bd8f510e2a0fd401a81da80bf03e47e9405b800205b417187b906c60d545ac40598002033c01b8704809f1ed4258863f09f21ff401f8f07086a0f0c2b88e16809300043e082d500be05ac1748efd07b6100a017c19912da18ac47a402d803e009e39e8000803f007c4c68e2712f9007e5f3806e802f00042e687c105aa0a24331818b0c1e1c7a00ac9a91f0a39ba003c30b1385000600f80070002009c48a802d002a35341b78125002d00b66dd802780020d941d1800106ca009c00f8007009e0c4c016802f0092181c58e904d0c5211f404780cd19da27fa017c02f1d2900b602c804f00020d940168049209a17741a484230de21fca02cc00106ca007c003904d19fa111423e402d80020d94016404f80020d9406a404980021082017ce851305007e0038001089a001c21b802c800b2fa40e94001800a0054003802f122a242400080c30c4e0e62000c01f000100be0028015000209e400fc5df004d006e1a783ae800b00140038628800b001467e4017828e2422002c001004e025c002400f999e05d4290897a800b001c0028915247a005415789d300023f4c303862706f9001691e8015000209e44e98fd30c0e3bda000c007000206940d181ef000a0a940e54005800e00040d281ef000a09e42274005800e00040d281a3000a009c007819300921aec0ce400f802a27d2000c005000e013c15780150002244413c82cb11ae05b400789c30f721fe41b18b5900b201a46b182610ae234540608188801f0004002804f002a244413c800f000e005c01340018002003c4848611073100060078611009e005400282790596000400d801f00b2265c25f805b005e26ea02dc6110b6e19cc09640598ff2004200fc04f002a09e40078611000a007c02c80491d49016682a8a12803f003c00086af000e2d9c1a5401b809e0b2c13c800f0c220054002801b003e2e34017c8df132e01245928974803f0014007804f002a006c13c8b8d129642fc4dd401b8002013c1648279001e184400a8293000a00ec1c186af004e3f4c14e8623114e158c21e893b00920d344b287dd0fe2006c20380588037084407586f68003013c1658279002a001400386990036000446f8027003e012483d4001809e006c13c800f000a0004013802f14261374064402f887a007c4c8401b8d32003c30883fd0d32013c164800f0c22005414980050076001c357801b00b6019c2b385651fa613342fa85ef084608c401740678d5e0a7202dc279002a10f40248965184a25da00dc6af0c2200ec82c83511fa60a741a6801b0502133402cc5f50bde00be0bb802e802f005c073404f801e27d40374017a22e0124472400f800e26fc48a8017001d012e1ee81c90031005e00b8007122a001401680150596236c0258049246d012e003801723bd00b600b904c803f0b9c0b680bb0d123504214831f0261006e2b3834f162d005e003826a800b00140038017122213cc8854017800e001400b82cb11b6235c65e8a12802f005c00289f50b79005e0028007135a343446d400f84f2228a002c005000e48f413c801a800b001400a800700ce0054826800709ce299a002c2e7002e1a640028363182a007c00891511e9a2f2468e82b70032112432c8663004e03240078842803f274c00383a113a6001c4f2851d000e3f4c28589e0802f001c00b801b922237b448a4017800e274c4f2801b002e48f40038e590526274c177800700760e0c064852b016e3f4c00f89bf1f9e0bac1568136803f274c0038a1313262e742f2804a8037001c4e983a0802f001c4e989e513a63f4c4f08d4f0eb9002691a83d8800f005c00480150602001a004c009000e005c00a801f01862fb400b8015000e002404880268013005c0048007002e00547b48279121a0d7c00b8007002a3da413c890d035600ec15784d5120207d47918f4d0d96070468e83f90486060c48288a1121d001e00b801b000e0d94016801b002e071400a402d802e002400b801500361edc15786da8037006c00b8015055e016448c8911005a06ac1b782670f82016c07282330c7607ac02788b706860ee41d9822b02d606245e085d080b700b402c8909118613940de402d80b22424488801b002e00540168d4d004e03a4070402d80b22424488801b002e00b406186150731016600d8017059609e41b2802d11ae237c00b82cb04f20d9401688cf0f82099c00a82af004e039411981eb0d6e136c45b88cb0686) (q (ReplayFast.packedGroup 6 0x59c19780f3234e15aa047c19f05e202ea020c001000a009c01a802d055e033c27e808f0d820102047c02d006a031c03480d50a5607e2020c635011e01041fa8d7a808300041338635163e3d0c0208d2b1ba210640eb871d052202ac5a0408f8002099c31a8b1f1e86009c645811323d207b444d801900c60574574808f07ea196c1f1870d0869023e219870d179901ee5ae800080ef0c1c13f406983e60afc0e54067834205e4450819c808300040da8076806b000439e802d006a0abc00288790082111c0458043049600ec06c8001055e18cc27c8f510e2a035c5cf8163018a0d0c07980a907ea45bc2fe404180021cf44e9802d006a0abc002887900863c84125802f059e1a5c4ab403580021cf4002802d055e01a47b480e103fe415402080d90002019c047807b06c2076c77e803507aa0fd443740e1800a3da412180dd8de63a92034c027000a3da44e9806902ae1a5c0bc4069800a3da406e80690de62d1a06ec0051ed2274c12180d98de63f4a00ac15705a6072a002c001000a005439e802d018605044ac89570c1627f2061c5dd057202f205ac23f0481028e0f882b903e5024e22d8960802b001401680150186022e79084dd017a01fe16788ea802b0004002802d002a0144389860b0e7a019200ac001002a011c013804880cb2354168895680c30de44b0405191ae0b444ac404383e20b3c0ab402f91ce23c41c288ea802b001400a819f03420b141348192802b000400289d31fa61cf400a40238c1617a41424015802a182c8164005800200b415780050346008c0e582d3057e055c0f9873d02f2182c021802f00021cf40d1819f033a06c413387c1051217340bc805104722e5c0d381e903020d12028c7c10c1e39a438f4043800200140d1802d0046072c16981570e7a05e43058267055e00ec0178bc10fee198c35485b701b100be00080050346008c39e81790c160e747e94023800200140a481a30076008c0f982730e7a05e42db835300fd008e00281a3005a0abc011819d033e00bc06e839b032500be00281a3005a0abc011819d0c260c72011c001033e033c01b8027004605b443080dd0362064c19d83530a3220b405a8a1f1e7d008e00080371c8a0c72002c001005a00140118d3d019e00ba011c00501c20014011802f805e3a92011c04300c205b400287c1005a0abc01d8acd004e21842a885190116270c4a588fd132e26ec4c385b709ba0e24028806508a605bc188809300450196000816d067a02b41f58f3e80a3000401682af00a21374430816d0f822b342a884f9004e173401d8663039a01947c684611ace0f9c11d87030cb10146430816d0f822b346e182890baa006402887008117218428c802702da1f045668551005a00ec62182af0cc60734032846101163a6a032c0011e863bf419e8403015a333437f82908087000400280610f8200b4157803b01c634f46a480cf02da010c05185d507723d0c1a18065095e2e0c1cf40a38002097c13280bf0852028c58c8b8e81c700b400282af00c20374070c02720aa304a06fc8f305a6235206ec0010b9a1f040b68dc3017e16c416184291e86099417d40bf85ea10b2002c001005a1cf400280bf20aa034c5cc908681a7235c15f892a802f00047a188031dc2424412484a0800b000439e826700c200b4157803b002e001405f80d3138626ec2db860b130e31a44ba87f70d5203662f881a717fe07a2069c0010e7a099c01d90551fa6181c6118c9d0d52034c5cc8c9b1319034e64d898e817f000439e80370093308c752400580021cf40308267002e00144e189bb0b6e182c4c38b51000200b4157806101b2099c02487c10c7e2f0405f82c300a2074c0df8ee1080602642c88318817f0004030800504ce00b41578bc10e7a270c4dd80d90c1616dc01d813d017e11b423181270b2a0c92002c001005a0abc06c873d04ce005c01d80dd0f821fdc5e086a9000a000406c87c122da347c20182f501a502fe0008049100602fc17a840281bb308c5a340d98002099c0b685e7027a0b0c7a140d592420afc46640d380920f9405fc001037e02641914061800201844e9873d00ae033c6118d2680c30184013811e80c300044e9873d051e0004030873d01aa274c01681150542147406f80bf105a034c42d4061804e047c00089d30e7a1804000873d13a60a3c000873d01aa00b415789d301b2037414c80610d02091c77640df931e263427888ce81b3000439e80d5005a0abc4e980d901bb062c0fc8e6503363eda06cc0d9054e0aac00081fb048e3c740ed40d98002091c06c8075064a023445d81da81b307ec194818f02460824081864f0cc1035600089d3006e3662066c8f1057a249a02bc0570001031e49382bf11a5030e0138c12818323c416988d2817f235c46f88d51d06233205dc321073d00b601683a2814302840ba40b9892602fa05bc94d0c3e255a051c0010f820b8c17d816d04be09941ed83b50032053c17b80ef171e02b46eb409b9f6e187c3d54083910a25f2016c02d06e501e6360814a8073000416a8039026a0a1a016c0010e7a00b4039d04d1f1e09ac51789f109ba2632022c00105ae10e201cc00105aa04d420181db065a441404681c1003200d40a8809a805b00040168633247a12c4039807900a61b243da808300721a74063872103ca01142b881c70442) (ReplayFast.packedGroup 6 0x6a001c013001a000c5a9800d0072008c4aa898b048a249a011c9d3209a057c4a8885d1239000e009840101a20a4c4e9803d23323f4c1958007042600ec14a821b0abe0a3423d82350046000a009c005002605e4021802b036208e402d819f00821ff412e81a28087068400681b10086028c6024043834206c4273803d1732068a009c00d0086004c02589bb130e024c106404b801a012c02cc08f06e500a6014897c809700347e9804981862b5a015c0010faa01c4214807500960a6445e40138002010c00982e5007e18fc02084f9206647a4031805d00563e6407a809f0c7e00fc27c84b1086a0f2c0208049002a013c54a832a809f010419b801480933f4c00680c31f1d010e0008013008e00de23e8036807b00041728ece80270034009803d13be3f4c047904c807b004c4ef80379fa6005e00082e50c0e13646114013801a005c5a98001002e18fc172803f23d200340fe80051faa00e4009802102262cac10580771941008601081f8802700040028071006e0014038801306063d3c17f8aa706fe040c0a78657054e195403d8224807300344a7897b12422cdc12b4037840e31dc723868103a900b60068f04802f003431f89d3012206dc8cc8fd30042005c18582b2802f07f400b81f880433edc30582ec802f001401d807100260bfc1a1836b00320aac5558102802700040028e47095a001401d80710d020a6438c81030d52154474d400d80021cf4002800d002e008400082e306361a64546835d1c3a1bfc11b8291076202b40b080128043000400680171fd200140108ac5019e017c0168d5109d601f44f8896a805b25f401c89f0804300040068017000a08640c2800105c60c6c1ab83b3046e0ef200bc001002e003600680dd0002001400680cf04862b1408f400d80020014171831b006e179c0338001000a0c6c17185e7006e03241ec809b184600340fc810f111a01e2006c001000a0c6c01b82e30bce0f64611809b014a05d2004c00104ce0c6c546835d0f6e0f7a002c0010e7a00b4004800d00ca4154002920104f5001600080050012003482a802d00ca3cf422381e517320142006c0010e7a00240028699005a0034021802100c214841994021805a0024006808b01b200b4004800d00c200147d082af1e42313c3038e450e2a3d441ba8b9e801b00b400680090042023c0618fd2804300b4004800d0146001434c80210152215c2d48673014100860168009001a028c002869900a6013c037400d801a11f46a8800d000a0a8c024400d8002008400281e5001a275c1988001000a008400681e513ae3f4c0028021001a002434c80bd04d6029c20f8082804300840658021000a274c1518d988043000400289d300420cd47e94021800200140f28021006b05e40d1860b066100860028053001243e200ac97f0c1625f2004c0010e7a0014004802d006a34f400a81c51fd21c4a00ac02d001200d406f8005002a03041d6820f004100d60138009000a00b401e870500b200e403e84eb00d200d45f08d3280d300b40048005007a1c1401c80590de6014c0e68c4f0a8d00f60008009005a00f406780cd00721bcc431403d8012274c0d6800506c600b415787b70f4d002601380050d3200b4004803d00d20354290908700fe09d45d1407f800a01fc016803d0012421c03480d500a6124c043818b01a631a405588ca80ff00b401e8009210e001434c806901aa148465e8be1074e2e8a01ec0270079016e4e8819c807b000401b8431000200dc00280b90112398a00dc9df1b310026000873d0002002482a800516e608048ef4009800200145b980371166016c0044005804e00b4002801b007a3fa40458fd280c301fc4a7403d80021cf404b802d0036025479e8005007a0abc21c403d80c20aec168803c812b000439e802d0036025400280c31fa602a642b8ed50c32365a04ac0010036001404a873d024a10c204bc001000a1cf4218409580021cf4002833f0f360d4200dc0010e7a006a03ec8e9057a247a01cc64911d500d649782bd11f100ae16182f5055202ca00dc02b000a3fa400d87128043236c16988f880370004002801b019e10c200dc02b000a3fa41fe802b000a3fa4198800500563fa47e98097005a0abc143803508fa1294053800504d6135c239807d02da00ec01c80211056006a010c4dd0ead006e010869b003614d4441897d0286025201cc0bf0b5a14640fc8c430cc600e204bc02b000a0d4419f8fe9189d00d6002802b1fd23f52015c005005600d482a8027021102561878c43004214943e8402b800200ac002873d006a41540f08d50806b000439e8005002d00ae000873d000a275c015803d0fda0cfa015c001002f00dc218400580021cf40168017006a00140158fa11e7a030c0208fd3011f116405b4041800218d48198095168202c2015c02d006a005c05a8092802f000439e8001006a00b400b8d3d019e037200bc001006a001401682af0c6a099c02087c1011e01a404b802b01b61c8439186cd002e11bc0b284ff1a25025e013810d012e0202047c0010f82099c31a80371e5a179c7a184af19ca43043668153171d01060028027005a00d4020808f01522ec406380d50a5607e4621866300f102ae15f891e81530014020802d055e00d427d80a9004e023c4e981f901363f4a054c00104ce18d403c8b41015a))) (q (q (ReplayFast.packedGroup 5 0x248268007001e000484382bf03ed0026002800300160324015800120aa0204004852103f2148425d800300020014177810f209a031c2ab85850066335c6ad801d18850026002802b0006020405281750002000c002800b0192415429580c72099001e007800111aa187c4654003804e000c009801e8007003c6118e4513ae001400180870011000e0078e4513ae099c002802b006a308c3038003002a1f0464e80470d520d0c2118007001d0056007803500420052001c00f1c8a275c0008005000632f402b8005005600041ab8f6b011a00ea009c00f000201943058050801b0b4446d40038f82000c01580250019004600080051ed60ef401c80990dfe00ba007c0010e25003601e8267013a05ac5a083be80070d6410280428003000c000800d004e08a2006c3310003000c000800d004e3fa2006c027001e0004627800d08fd003e000800d000601843144001801a000c0138001009200040078c4f001a1d92007c02d0003000400780270026003403680368003009c01180170002009c008804b004e006a008c003001a001400c801106da04ac01882b701d90066013801880371a6400cc0170006006200bc003004e275a000c0270cc6000c00282f90002013c00d80171d0e0db401882b700aa20ea00dc001003500661a88c4f067d000600680031e2e000400c867312ae105c4c64019800610fa000c0030026001417c804f06da04ac0008f5d009a0062027c0031e2e313c1a8404b82ea00342908fac809302a40394013804e004c00680031409004e006800303b20014024804b1592004c7ea8f870c4e05fc4ae8385130501361b58030809301240068003004e04940654049804e0122025c36d10a60a7c0188a328093274c00191de800306bc00040479a3e0002021ce1d000101065468000806300c4000403fa152000201ecae9000100ee544800080730b54000402f85220002015c31b000100961708000802f0b64000400f85ca0002001c0270006001404280050006014c008800d001e028c012400f8006014c34c818b001d000e013801700060372011ce45001a3f4c0459224802f000c006802313c6008c0028003002e304a011c003001a008c806800d1f422b5c01584dd1e4900ae475862112f9008e0028003001a022c9128017802e000200dc00d015d005e319871506d600c2009c02f11d9000e00981790362016c00080030026003402380a30745004e009800d1d4a005c02c40138006004c011801b07f9008e31f84b109f200fc21a83cb00820054027804c80373f4c0008047001a0122001c01b00060034011808f07523014014402380060f6200dc003007a) (ReplayFast.packedGroup 2 0x3c303800100560094020835d092602646558043007e3d1c61440138006001408b828b0056342c1934009804e0022006d04d001e00040328619001a2572004c007001e33a40018001008a41540844007804e00240078013016e00a4538800680270024000800320aa02448e140098002000c82a80050016)) (q (ReplayFast.packedGroup 1 0xb0400590550729001e0138007000241540c38007000241540048d3d20990026002802b0021001e0138009000e003c0008ce920aa004c0068003000a) (ReplayFast.packedGroup 0 0x1c00181f1000201aa001c027000e00140018001001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437894 : (runProg 6 (evenMask 217) (s2437894,get4 s2437894 0) p2437894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h60 h64 h106 h107 h122 h173
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u60 Z3052 60)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2437894 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1041,Z1799,(R Z2643 u113 113)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3980,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1283,(R u71 Z1991 71),Z2782⟩,⟨⟨Z612,Z4049,Z612,Z612⟩,(R Z1478 u125 125),Z2276,Z2891⟩,⟨⟨Z845,(R Z4118 u106 106),Z845,Z845⟩,Z1586,Z2435,(R u122 Z3196 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3909,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1099 70),Z1837,(R u60 Z2662 60)⟩,⟨⟨Z431,Z3997,Z431,Z431⟩,Z1354,Z2038,Z2802⟩,⟨⟨(R u70 Z667 70),(R Z4066 u106 106),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1511,Z2335,Z2910⟩,⟨⟨Z895,Z4136,Z895,Z895⟩,Z1624,Z2475,Z3257⟩⟩,⟨⟨⟨Z188,Z3929,Z188,Z188⟩,(R u71 Z1150 71),Z1883,(R Z2694 u124 124)⟩,⟨⟨Z501,Z4015,Z501,Z501⟩,Z1386,(R u57 Z2078 57),Z2833⟩,⟨⟨(R u71 Z714 71),Z4083,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1533,Z2365,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z939,Z4156,Z939,Z939⟩,(R u1 Z1656 1),(R u57 Z2506 57),Z3310⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3959 u107 107),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1200,(R u70 Z1940 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z558,Z4032,Z558,Z558⟩,Z1412,(R u60 Z2229 60),Z2853⟩,⟨⟨Z771,Z4101,Z771,Z771⟩,Z1566,Z2396,(R u57 Z3110 57)⟩,⟨Z985,(R Z1743 u106 106),(R Z2590 u113 113),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3746,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1051 u69 69),Z1805,Z2648⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3984,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u122 Z1308 122),(R u71 Z1999 71),Z2786⟩,⟨⟨Z619,(R Z4053 u107 107),Z619,Z619⟩,Z1482,Z2311,Z2896⟩,⟨⟨Z860,(R Z4123 u107 107),Z860,Z860⟩,Z1599,(R (R Z2461 u64 64) u176 176),(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3916,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1105,Z1842,Z2666⟩,⟨⟨Z450,Z4001,Z450,Z450⟩,(R (R Z1372 u89 89) u123 123),Z2045,Z2806⟩,⟨⟨(R u70 Z674 70),Z4070,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1516,Z2340,(R u57 Z2921 57)⟩,⟨⟨Z907,Z4141,Z907,Z907⟩,Z1628,Z2481,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3936,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1156 71),Z1890,(R Z2699 u124 124)⟩,⟨⟨Z521,Z4019,Z521,Z521⟩,(R u60 Z1390 60),(R (R Z2140 u58 58) u170 170),Z2837⟩,⟨⟨(R u71 Z723 71),Z4088,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1541,(R Z2377 u106 106),(R u57 Z3010 57)⟩,⟨⟨Z950,Z4161,Z950,Z950⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2563 u58 58) u178 178),(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3965,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1210,(R u70 Z1947 70),Z2758⟩,⟨⟨Z563,Z4036,Z563,Z563⟩,(R Z1424 u124 124),Z2236,Z2857⟩,⟨⟨Z778,Z4105,Z778,Z778⟩,Z1571,Z2410,(R u57 Z3117 57)⟩,⟨Z998,Z1754,Z2600,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1073 6),Z1827,(R u60 Z2652 60)⟩,⟨⟨Z368,Z3989,Z368,Z368⟩,(R Z1316 u89 89),(R u71 Z2004 71),Z2791⟩,⟨⟨(R Z628 u69 69),Z4057,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1491,(R (R Z2325 u105 105) u125 125),Z2901⟩,⟨⟨Z875,(R Z4127 u107 107),Z875,Z875⟩,Z1615,Z2465,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3920 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1127 7),Z1849,Z2677⟩,⟨⟨(R Z472 u106 106),Z4005,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1376,Z2054,Z2813⟩,⟨⟨Z682,Z4075,Z682,Z682⟩,Z1520,Z2345,(R u57 Z2925 57)⟩,⟨⟨Z925,Z4146,Z925,Z925⟩,Z1634,Z2485,Z3293⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3946,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1184,(R Z1901 u69 69),Z2729⟩,⟨⟨Z527,Z4023,Z527,Z527⟩,(R u60 Z1394 60),(R Z2193 u171 171),Z2841⟩,⟨⟨(R u71 Z730 71),(R Z4092 u107 107),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1552,Z2382,(R u57 Z3014 57)⟩,⟨(R Z976 u148 148),Z1710,Z2579,Z3320⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3969,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1223 57),Z1952,Z2762⟩,⟨⟨Z575,Z4040,Z575,Z575⟩,(R Z1450 u157 157),Z2241,Z2866⟩,⟨⟨Z787,Z4109,Z787,Z787⟩,Z1576,Z2418,(R u57 Z3124 57)⟩,⟨Z1002,Z1769,(R Z2616 u179 179),Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3905,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1091 70),Z1832,(R u60 Z2658 60)⟩,⟨⟨(R u65 Z399 65),(R Z3993 u106 106),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1345 u155 155),Z2028,Z2796⟩,⟨⟨(R u6 Z650 6),Z4062,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1502,Z2329,Z2906⟩,⟨⟨Z884,Z4132,Z884,Z884⟩,Z1620,Z2470,(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3925,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1142 71),(R Z1874 u5 5),Z2685⟩,⟨⟨Z484,Z4011,Z484,Z484⟩,(R u60 Z1382 60),(R u57 Z2067 57),Z2820⟩,⟨⟨(R u7 Z695 7),(R Z4079 u106 106),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1529,Z2357,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z931,Z4151,Z931,Z931⟩,Z1638,(R u57 Z2493 57),Z3300⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3954,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1193,(R u6 Z1920 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z551 u140 140),Z4027,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1404,Z2224,Z2846⟩,⟨⟨Z760,Z4096,Z760,Z760⟩,Z1562,Z2388,(R (R (R u60 (R Z3075 u58 58) 60) u64 64) u188 188)⟩,⟨Z981,Z1725,Z2583,Z3373⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3975,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1269,(R u7 Z1976 7),Z2770⟩,⟨⟨Z579,Z4044,Z579,Z579⟩,Z1462,Z2267,Z2887⟩,⟨⟨(R u65 Z821 65),(R Z4114 u106 106),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1582,(R Z2430 u107 107),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z1034,Z1784,Z2630,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1043,Z1800,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3981,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1993 71),Z2783⟩,⟨⟨Z613,Z4050,Z613,Z613⟩,(R (R Z1479 u89 89) u125 125),Z2278,Z2892⟩,⟨⟨Z849,(R Z4119 u106 106),Z849,Z849⟩,Z1587,(R (R Z2456 u64 64) u176 176),(R u122 Z3197 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3910,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1100 70),Z1838,Z2663⟩,⟨⟨Z437,Z3998,Z437,Z437⟩,Z1365,Z2039,Z2803⟩,⟨⟨(R u70 Z668 70),(R Z4067 u107 107),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1512,Z2336,Z2911⟩,⟨⟨Z896,Z4138,Z896,Z896⟩,Z1625,Z2476,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z189,Z3930,Z189,Z189⟩,(R u71 Z1152 71),Z1884,(R Z2695 u124 124)⟩,⟨⟨Z503,Z4016,Z503,Z503⟩,Z1387,Z2130,Z2834⟩,⟨⟨(R u71 Z717 71),Z4084,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1534,Z2369,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z942,Z4157,Z942,Z942⟩,(R u65 Z1670 65),Z2541,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3960 u107 107),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1202,(R u70 Z1941 70),Z2753⟩,⟨⟨Z559,Z4033,Z559,Z559⟩,Z1413,(R u60 Z2231 60),Z2854⟩,⟨⟨Z772,(R Z4102 u106 106),Z772,Z772⟩,Z1567,Z2398,(R u57 Z3111 57)⟩,⟨Z986,(R Z1744 u106 106),Z2594,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1053 u69 69),(R Z1823 u164 164),(R u60 Z2649 60)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3985,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1312,(R u71 Z2000 71),Z2787⟩,⟨⟨Z622,Z4054,Z622,Z622⟩,Z1485,Z2317,Z2897⟩,⟨⟨Z863,(R Z4124 u107 107),Z863,Z863⟩,(R (R Z1609 u64 64) u160 160),Z2462,(R u122 Z3203 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3917 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1110,Z1846,(R u60 Z2667 60)⟩,⟨⟨Z453,Z4002,Z453,Z453⟩,(R Z1373 u123 123),Z2048,Z2807⟩,⟨⟨(R u70 Z676 70),Z4071,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1517,Z2341,(R u57 Z2922 57)⟩,⟨⟨Z913,Z4142,Z913,Z913⟩,Z1629,Z2482,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3938,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1158,Z1892,Z2700⟩,⟨⟨(R Z522 u107 107),Z4020,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u60 Z1391 60),(R (R Z2141 u58 58) u170 170),Z2838⟩,⟨⟨(R u71 Z726 71),Z4089,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1547,(R Z2378 u106 106),(R u57 Z3011 57)⟩,⟨⟨Z951,Z4163,Z951,Z951⟩,Z1693,(R (R Z2565 u58 58) u178 178),(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3966,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1212,(R u70 Z1949 70),Z2759⟩,⟨⟨Z566,(R Z4037 u106 106),Z566,Z566⟩,(R Z1425 u124 124),(R u60 Z2237 60),Z2858⟩,⟨⟨Z781,Z4106,Z781,Z781⟩,Z1572,Z2411,(R u57 Z3118 57)⟩,⟨Z999,Z1760,Z2604,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3898,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1077 6),Z1828,(R u60 Z2655 60)⟩,⟨⟨(R u1 Z382 1),Z3990,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1322,Z2005,Z2792⟩,⟨⟨(R Z630 u69 69),Z4058,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1494,(R Z2326 u125 125),Z2902⟩,⟨⟨Z876,(R Z4128 u107 107),Z876,Z876⟩,Z1616,Z2467,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3922,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1129 7),Z1850,Z2679⟩,⟨⟨(R Z473 u106 106),Z4006,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1378,Z2059,Z2814⟩,⟨⟨Z686,Z4076,Z686,Z686⟩,Z1522,Z2346,(R u57 Z2927 57)⟩,⟨⟨Z926,Z4147,Z926,Z926⟩,Z1635,Z2486,Z3294⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3948,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1189,Z1905,Z2730⟩,⟨⟨Z533,Z4024,Z533,Z533⟩,(R u60 Z1395 60),(R Z2194 u171 171),Z2843⟩,⟨⟨(R u71 Z732 71),Z4093,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1553,Z2383,(R u57 Z3015 57)⟩,⟨Z978,Z1716,Z2580,Z3328⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3970,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1229 57),Z1958,Z2764⟩,⟨⟨Z576,Z4041,Z576,Z576⟩,(R Z1451 u157 157),(R u60 Z2242 60),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z789,Z4111,Z789,Z789⟩,Z1578,Z2422,Z3158⟩,⟨Z1003,Z1773,(R Z2618 u179 179),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3906,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1093 70),Z1833,Z2659⟩,⟨⟨(R u65 Z405 65),(R Z3994 u106 106),(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1346 u155 155),Z2033,Z2797⟩,⟨⟨(R u6 Z653 6),Z4063,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1508,Z2330,Z2907⟩,⟨⟨Z886,Z4133,Z886,Z886⟩,Z1621,Z2471,Z3245⟩⟩,⟨⟨⟨Z141,Z3926,Z141,Z141⟩,(R u71 Z1144 71),Z1879,Z2686⟩,⟨⟨Z490,Z4012,Z490,Z490⟩,Z1383,(R u57 Z2070 57),Z2821⟩,⟨⟨(R u7 Z703 7),(R Z4080 u107 107),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1530,Z2358,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z933,Z4152,Z933,Z933⟩,Z1639,(R u57 Z2499 57),Z3304⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3956,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1194,(R u6 Z1923 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z554,Z4028,Z554,Z554⟩,Z1406,Z2225,Z2847⟩,⟨⟨Z766,Z4097,Z766,Z766⟩,Z1563,Z2390,(R (R u60 (R Z3076 u58 58) 60) u188 188)⟩,⟨Z982,Z1731,(R u122 Z2584 122),Z3376⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3976,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1271,(R u7 Z1977 7),Z2771⟩,⟨⟨Z580,Z4046,Z580,Z580⟩,Z1468,(R (R (R Z2270 u106 106) u107 107) u124 124),Z2888⟩,⟨⟨(R u65 Z824 65),(R Z4115 u106 106),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1583,(R Z2431 u107 107),(R (R Z3183 u58 58) u190 190)⟩,⟨Z1035,(R Z1794 u107 107),Z2639,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3696,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1045,Z1802,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3982,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1994 71),Z2784⟩,⟨⟨Z616,Z4051,Z616,Z616⟩,(R (R Z1480 u89 89) u125 125),Z2304,Z2893⟩,⟨⟨Z854,(R Z4121 u106 106),Z854,Z854⟩,Z1588,(R (R Z2458 u64 64) u176 176),Z3198⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3912,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1102 70),Z1839,(R u60 Z2664 60)⟩,⟨⟨Z440,Z3999,Z440,Z440⟩,(R (R Z1370 u89 89) u123 123),Z2042,Z2804⟩,⟨⟨(R u70 Z670 70),Z4068,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1513,Z2337,(R u57 Z2919 57)⟩,⟨⟨Z897,Z4139,Z897,Z897⟩,Z1626,Z2477,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z190,Z3932,Z190,Z190⟩,(R u71 Z1153 71),Z1886,(R Z2697 u124 124)⟩,⟨⟨Z506,Z4017,Z506,Z506⟩,(R u60 Z1388 60),Z2132,Z2835⟩,⟨⟨(R u71 Z720 71),Z4085,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1535,Z2371,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z945,Z4158,Z945,Z945⟩,(R u65 Z1673 65),Z2553,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3962,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1204,(R u70 Z1944 70),Z2754⟩,⟨⟨Z560,Z4034,Z560,Z560⟩,Z1415,(R u60 Z2233 60),Z2855⟩,⟨⟨Z775,(R Z4103 u107 107),Z775,Z775⟩,Z1569,Z2399,(R u57 Z3112 57)⟩,⟨Z992,(R Z1745 u106 106),Z2595,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1054 u69 69),(R Z1824 u164 164),Z2650⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3986,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u122 Z1313 122),(R u71 Z2002 71),Z2788⟩,⟨⟨Z625,Z4055,Z625,Z625⟩,Z1488,(R (R Z2323 u105 105) u125 125),Z2899⟩,⟨⟨Z872,(R Z4125 u107 107),Z872,Z872⟩,(R (R Z1610 u64 64) u160 160),Z2463,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3918 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1116 7),Z1847,Z2674⟩,⟨⟨Z459,Z4003,Z459,Z459⟩,(R (R Z1374 u89 89) u123 123),Z2049,Z2808⟩,⟨⟨(R u70 Z677 70),Z4072,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1518,Z2342,(R u57 Z2923 57)⟩,⟨⟨Z916,Z4143,Z916,Z916⟩,Z1630,Z2483,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3944,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1163,Z1895,(R Z2721 u181 181)⟩,⟨⟨(R Z525 u107 107),(R Z4021 u106 106),(R Z525 u107 107),(R Z525 u107 107)⟩,Z1392,Z2175,Z2839⟩,⟨⟨(R u71 Z727 71),Z4090,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1549,(R Z2380 u106 106),(R u57 Z3012 57)⟩,⟨⟨Z953,Z4164,Z953,Z953⟩,Z1701,(R (R Z2567 u58 58) u178 178),Z3317⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3967,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1213,(R u70 Z1950 70),Z2760⟩,⟨⟨Z568,(R Z4038 u107 107),Z568,Z568⟩,(R Z1427 u124 124),(R u60 Z2239 60),Z2859⟩,⟨⟨Z784,Z4107,Z784,Z784⟩,Z1573,Z2412,(R u57 Z3122 57)⟩,⟨Z1000,Z1763,Z2607,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3902,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1086 70),Z1830,(R u60 Z2656 60)⟩,⟨⟨(R u1 Z383 1),Z3991,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1328,Z2011,Z2793⟩,⟨⟨Z633,Z4059,Z633,Z633⟩,Z1499,(R (R Z2327 u105 105) u125 125),Z2903⟩,⟨⟨Z878,(R Z4130 u107 107),Z878,Z878⟩,Z1617,Z2468,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3923,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1130 7),Z1851,Z2680⟩,⟨⟨Z474,Z4007,Z474,Z474⟩,(R u60 Z1379 60),Z2060,Z2815⟩,⟨⟨(R u7 Z691 7),Z4077,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1523,Z2348,(R u57 Z2928 57)⟩,⟨⟨Z928,Z4148,Z928,Z928⟩,Z1636,Z2487,Z3298⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3950,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1190,(R u6 Z1914 6),Z2736⟩,⟨⟨Z540,Z4025,Z540,Z540⟩,Z1402,(R Z2195 u171 171),Z2844⟩,⟨⟨Z739,Z4094,Z739,Z739⟩,Z1555,Z2384,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩,⟨Z979,Z1720,(R u122 Z2581 122),Z3352⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3971,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1234 57),(R u7 Z1965 7),Z2767⟩,⟨⟨Z577,Z4042,Z577,Z577⟩,Z1456,(R u60 Z2243 60),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z791,Z4112,Z791,Z791⟩,Z1579,Z2424,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z1004,Z1775,(R Z2619 u179 179),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3907,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1095 70),Z1834,Z2660⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z3995 u107 107),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1347 u155 155),Z2034,Z2800⟩,⟨⟨(R u70 Z661 70),Z4064,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1509,Z2332,Z2908⟩,⟨⟨Z892,Z4134,Z892,Z892⟩,Z1622,Z2472,Z3246⟩⟩,⟨⟨⟨Z162,Z3927,Z162,Z162⟩,(R u71 Z1146 71),Z1880,Z2689⟩,⟨⟨Z495,Z4013,Z495,Z495⟩,(R u60 Z1384 60),(R u57 Z2074 57),Z2823⟩,⟨⟨(R u7 Z704 7),Z4081,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1531,Z2359,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z935,Z4153,Z935,Z935⟩,Z1640,(R u57 Z2503 57),Z3305⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3957 u106 106),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1196,(R u70 Z1935 70),(R Z2750 u125 125)⟩,⟨⟨Z555,Z4030,Z555,Z555⟩,Z1407,(R u60 Z2226 60),Z2849⟩,⟨⟨Z768,Z4098,Z768,Z768⟩,Z1564,Z2392,(R (R (R u60 (R Z3078 u58 58) 60) u64 64) u188 188)⟩,⟨Z983,(R Z1741 u106 106),(R u122 Z2585 122),Z3382⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3978,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1272,(R u7 Z1978 7),Z2780⟩,⟨⟨Z609,Z4047,Z609,Z609⟩,(R (R Z1476 u89 89) u125 125),(R (R (R Z2272 u106 106) u107 107) u124 124),Z2889⟩,⟨⟨(R u65 Z830 65),(R Z4116 u106 106),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1584,(R Z2433 u107 107),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z1037,(R Z1797 u107 107),(R (R Z2641 u113 113) u123 123),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1048,Z1804,Z2647⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3983,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1997 71),Z2785⟩,⟨⟨Z618,(R Z4052 u106 106),Z618,Z618⟩,Z1481,Z2306,Z2895⟩,⟨⟨Z858,(R Z4122 u106 106),Z858,Z858⟩,Z1593,(R (R Z2460 u64 64) u176 176),(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3914,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1103 70),Z1841,(R u60 Z2665 60)⟩,⟨⟨Z448,Z4000,Z448,Z448⟩,(R (R Z1371 u89 89) u123 123),Z2043,Z2805⟩,⟨⟨(R u70 Z673 70),Z4069,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1514,Z2339,(R u57 Z2920 57)⟩,⟨⟨Z898,Z4140,Z898,Z898⟩,Z1627,Z2480,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3935,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1155 71),Z1889,(R Z2698 u124 124)⟩,⟨⟨Z512,Z4018,Z512,Z512⟩,Z1389,(R (R Z2138 u58 58) u170 170),Z2836⟩,⟨⟨(R u71 Z721 71),Z4086,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1538,(R Z2376 u106 106),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z947,Z4160,Z947,Z947⟩,(R u65 Z1679 65),(R (R Z2562 u58 58) u178 178),(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3964,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1207,(R u70 Z1946 70),Z2755⟩,⟨⟨Z562,Z4035,Z562,Z562⟩,Z1418,(R u60 Z2235 60),Z2856⟩,⟨⟨Z777,Z4104,Z777,Z777⟩,Z1570,Z2401,(R u57 Z3116 57)⟩,⟨Z995,Z1746,Z2597,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1065 6),(R Z1825 u164 164),Z2651⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3988,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u122 Z1315 122),(R u71 Z2003 71),Z2790⟩,⟨⟨(R Z627 u69 69),Z4056,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1490,(R Z2324 u105 105),Z2900⟩,⟨⟨Z873,(R Z4126 u107 107),Z873,Z873⟩,(R (R Z1612 u64 64) u160 160),Z2464,Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3919 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1118 7),Z1848,Z2676⟩,⟨⟨(R Z469 u106 106),Z4004,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1375,Z2051,Z2811⟩,⟨⟨(R u70 Z679 70),Z4073,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1519,Z2343,(R u57 Z2924 57)⟩,⟨⟨Z919,Z4145,Z919,Z919⟩,Z1633,Z2484,Z3292⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3945,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1181,(R Z1900 u69 69),(R Z2722 u181 181)⟩,⟨⟨(R Z526 u107 107),(R Z4022 u107 107),(R Z526 u107 107),(R Z526 u107 107)⟩,(R u60 Z1393 60),(R Z2191 u171 171),Z2840⟩,⟨⟨(R u71 Z729 71),(R Z4091 u106 106),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1550,(R Z2381 u106 106),(R u57 Z3013 57)⟩,⟨⟨Z967,Z4167,Z967,Z967⟩,Z1707,(R u122 Z2578 122),Z3319⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3968,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1220 57),(R u70 Z1951 70),Z2761⟩,⟨⟨Z574,Z4039,Z574,Z574⟩,Z1428,(R u60 Z2240 60),Z2860⟩,⟨⟨Z786,Z4108,Z786,Z786⟩,Z1575,Z2416,(R u57 Z3123 57)⟩,⟨Z1001,Z1768,(R Z2615 u179 179),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3904,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1089 70),Z1831,Z2657⟩,⟨⟨(R u65 Z396 65),Z3992,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1344 u155 155),Z2019,Z2794⟩,⟨⟨(R u6 Z648 6),Z4061,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1500,(R (R Z2328 u105 105) u125 125),Z2904⟩,⟨⟨Z882,(R Z4131 u107 107),Z882,Z882⟩,Z1619,Z2469,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3924,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1139 71),Z1852,Z2683⟩,⟨⟨Z477,Z4008,Z477,Z477⟩,Z1381,Z2061,Z2817⟩,⟨⟨(R u7 Z694 7),Z4078,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1528,Z2351,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z929,Z4149,Z929,Z929⟩,Z1637,(R u57 Z2490 57),Z3299⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3952,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1191,(R u6 Z1918 6),Z2742⟩,⟨⟨(R Z550 u140 140),Z4026,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1403,Z2223,Z2845⟩,⟨⟨Z758,Z4095,Z758,Z758⟩,Z1561,Z2385,(R (R (R u60 (R Z3074 u58 58) 60) u64 64) u188 188)⟩,⟨Z980,Z1722,(R u122 Z2582 122),Z3372⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3972,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1235 57),(R u7 Z1967 7),Z2768⟩,⟨⟨Z578,Z4043,Z578,Z578⟩,Z1457,Z2245,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u1 Z808 1),(R (R Z4113 u106 106) u107 107),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1581,(R Z2429 u107 107),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z1032,Z1778,Z2627,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3908,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1097 70),Z1836,(R u60 Z2661 60)⟩,⟨⟨Z421,(R Z3996 u107 107),Z421,Z421⟩,Z1353,Z2035,Z2801⟩,⟨⟨(R u70 Z664 70),Z4065,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1510,Z2334,Z2909⟩,⟨⟨Z894,Z4135,Z894,Z894⟩,Z1623,Z2473,Z3247⟩⟩,⟨⟨⟨Z187,Z3928,Z187,Z187⟩,(R u71 Z1148 71),Z1881,Z2692⟩,⟨⟨Z496,Z4014,Z496,Z496⟩,(R u60 Z1385 60),(R u57 Z2076 57),Z2824⟩,⟨⟨(R u7 Z706 7),Z4082,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1532,Z2363,(R (R u122 (R Z2998 u106 106) 122) u124 124)⟩,⟨⟨Z937,Z4154,Z937,Z937⟩,(R u1 Z1644 1),(R u57 Z2505 57),Z3306⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3958 u106 106),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1198,(R u70 Z1938 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z557,Z4031,Z557,Z557⟩,Z1409,Z2227,Z2850⟩,⟨⟨Z769,Z4100,Z769,Z769⟩,Z1565,Z2394,(R u57 Z3106 57)⟩,⟨Z984,Z1742,(R u122 Z2587 122),Z3384⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3979,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1281,(R u71 Z1988 71),Z2781⟩,⟨⟨Z610,Z4048,Z610,Z610⟩,(R (R Z1477 u89 89) u125 125),(R (R (R Z2273 u106 106) u107 107) u124 124),Z2890⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4117 u106 106),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1585,(R Z2434 u107 107),(R u122 Z3195 122)⟩,⟨Z1039,(R Z1798 u107 107),(R (R Z2642 u113 113) u123 123),Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437894 ok2437894)
