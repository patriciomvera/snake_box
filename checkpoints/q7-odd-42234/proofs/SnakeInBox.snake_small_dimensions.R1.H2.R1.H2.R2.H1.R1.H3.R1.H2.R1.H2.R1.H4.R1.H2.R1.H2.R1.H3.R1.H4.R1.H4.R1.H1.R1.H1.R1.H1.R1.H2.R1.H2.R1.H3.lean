import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2474016 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1974441) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 3309863) (lf 1351717) (lf 1351717)) (node (lf 35738222026797) (lf 116559507521576) (lf 35738222026797) (lf 35738222026797)) (lf 14430150867)) (node (node (lf 1695919) (lf 9298240007368016167116) (lf 1695919) (lf 1695919)) (node (lf 129204361732267) (lf 3391829) (lf 129204361732267) (lf 129204361732267)) (node (lf 1581121) (lf 125357748158536) (lf 1581121) (lf 1581121)) (lf 66526963769369)) (node (node (lf 118209782210711) (lf 17249018073) (lf 118209782210711) (lf 118209782210711)) (node (lf 132503030849709) (lf 3539327) (lf 132503030849709) (lf 132503030849709)) (lf 125908377215173) (lf 68725718605853)) (node (node (lf 10805813397) (lf 141304224751809) (lf 10805813397) (lf 10805813397)) (node (lf 31339772715033) (lf 15704580202) (lf 31339772715033) (lf 31339772715033)) (lf 5167996997) (lf 106390194929471084095537232))) (node (node (node (lf 172037) (lf 61030076604459) (lf 172037) (lf 172037)) (node (lf 125906229469349) (lf 3391797) (lf 125906229469349) (lf 125906229469349)) (node (lf 95509714830349899919622172) (lf 119858847760436) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 12544200349672429617172)) (node (node (lf 10134659219) (lf 132507192090799) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 3473761) (lf 3288703013) (lf 3288703013)) (node (lf 141300197744817) (lf 123159664394326) (lf 141300197744817) (lf 141300197744817)) (lf 119311307448473)) (node (node (lf 119307817394325) (lf 1711438235534458940) (lf 119307817394325) (lf 119307817394325)) (node (lf 12148170899) (lf 13422362629) (lf 12148170899) (lf 12148170899)) (lf 118211393151171) (lf 139103053766869)) (node (node (lf 10805829787) (lf 3219847) (lf 10805829787) (lf 10805829787)) (node (lf 136901614297269) (lf 12215001142) (lf 136901614297269) (lf 136901614297269)) (lf 14832738501) (lf 123709890961569))) (node (node (node (lf 110512261243017) (lf 1941613) (lf 110512261243017) (lf 110512261243017)) (node (lf 12282306727) (lf 3375425) (lf 12282306727) (lf 12282306727)) (node (lf 139100905971885) (lf 128655075131446) (lf 139100905971885) (lf 139100905971885)) (lf 119311441748167)) (node (node (lf 46731190542357) (lf 13577380161132323012656) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906349229) (lf 3342701) (lf 15906349229) (lf 15906349229)) (node (lf 4765294659) (lf 131956428636256) (lf 4765294659) (lf 4765294659)) (lf 1558297154291458074)) (node (node (lf 50031738740763) (lf 1139548160517701820) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916265447573) (lf 16912449541) (lf 103916265447573) (lf 103916265447573)) (lf 14564270279) (lf 9298167940976408625308)) (node (node (lf 53330676293661) (lf 3162383) (lf 53330676293661) (lf 53330676293661)) (node (lf 136901614182553) (lf 15302008932) (lf 136901614182553) (lf 136901614182553)) (lf 14027448519) (lf 1925347))) (node (node (node (lf 1679533) (lf 110016824868412175078228012) (lf 1679533) (lf 1679533)) (node (lf 12416524455) (lf 3375433) (lf 12416524455) (lf 12416524455)) (node (lf 69823216705591) (lf 12483280954) (lf 69823216705591) (lf 69823216705591)) (lf 48934106603593)) (node (node (lf 7822230218758660702340) (lf 2056403) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226791) (lf 3539321) (lf 12819226791) (lf 12819226791)) (node (lf 46734412128323) (lf 138555109113976) (lf 46734412128323) (lf 46734412128323)) (lf 120410684874907)) (node (node (lf 981886983818403986) (lf 70927023808577) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015642841239) (lf 12483354682) (lf 105015642841239) (lf 105015642841239)) (lf 120410416455883) (lf 123710025162911)) (node (node (lf 8265006124671624741008) (lf 3473689) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 103916399648939) (lf 109961363914776) (lf 103916399648939) (lf 103916399648939)) (lf 62128917192777) (lf 130307497435301)))) (node (node (node (node (lf 1204357) (lf 16712081637) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 3457321) (lf 29140078370853) (lf 29140078370853)) (node (lf 33539064504349) (lf 125355600674856) (lf 33539064504349) (lf 33539064504349)) (lf 14698602707)) (node (node (lf 270353) (lf 9298240007367613317292) (lf 270353) (lf 270353)) (node (lf 102816082649251) (lf 3539285) (lf 102816082649251) (lf 102816082649251)) (node (lf 96716463925156082222497824) (lf 138551887888456) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 136903762043093)) (node (node (lf 7896026205551422750854) (lf 140754200232120) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106114751766697) (lf 1187973) (lf 106114751766697) (lf 106114751766697)) (lf 8412670170696942895236) (lf 68725987057741)) (node (node (lf 14832345237) (lf 141303956250849) (lf 14832345237) (lf 14832345237)) (node (lf 35737953542169) (lf 16644104312) (lf 35737953542169) (lf 35737953542169)) (lf 6241787981) (lf 106390194929471083827036192))) (node (node (node (lf 1220741) (lf 131407546245323) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 3522869) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557187741) (lf 131953475846196) (lf 106115557187741) (lf 106115557187741)) (lf 121510599237829)) (node (node (lf 10403111059) (lf 16040943791) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 3375461) (lf 7315234853) (lf 7315234853)) (node (lf 141300197728441) (lf 136353804124246) (lf 141300197728441) (lf 141300197728441)) (lf 136904298930329)) (node (node (lf 6789122479188201341064) (lf 141304224768221) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824099) (lf 14362386518) (lf 12550824099) (lf 12550824099)) (lf 7896134315035445444742) (lf 123709890928845)) (node (node (lf 10671579287) (lf 3416479) (lf 10671579287) (lf 10671579287)) (node (lf 101717107875993) (lf 12886089792) (lf 101717107875993) (lf 101717107875993)) (lf 1695823) (lf 141302345441489))) (node (node (node (lf 237585) (lf 62129722712109) (lf 237585) (lf 237585)) (node (lf 12282355879) (lf 3506497) (lf 12282355879) (lf 12282355879)) (node (lf 9298023808194401697948) (lf 12214845494) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 119311441649815)) (node (node (lf 83418980840616371454885892) (lf 16175194321) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288719399) (lf 3408241) (lf 3288719399) (lf 3288719399)) (node (lf 13356277955) (lf 128658162139236) (lf 13356277955) (lf 13356277955)) (lf 122610379350227)) (node (node (lf 102815008792731) (lf 8523735135) (lf 102815008792731) (lf 102815008792731)) (node (lf 846777897163571348) (lf 1187847) (lf 846777897163571348) (lf 846777897163571348)) (lf 14564270277) (lf 53332690034719)) (node (node (lf 87046201075363972919820304) (lf 3293455) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9150449853405299277976) (lf 16107315312) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 14966972619) (lf 15772442787))) (node (node (node (lf 647185) (lf 132507057873101) (lf 647185) (lf 647185)) (node (lf 11342749833) (lf 3490121) (lf 11342749833) (lf 11342749833)) (node (lf 106115691405495) (lf 119859653066816) (lf 106115691405495) (lf 106115691405495)) (lf 66526963769431)) (node (node (lf 17044108140563) (lf 1728691) (lf 17044108140563) (lf 17044108140563)) (node (lf 1450033) (lf 3391869) (lf 1450033) (lf 1450033)) (lf 55530505183301) (lf 9224371956933029609626)) (node (node (lf 6241361947) (lf 70926889590897) (lf 6241361947) (lf 6241361947)) (node (lf 855785096552530070) (lf 13422878792) (lf 855785096552530070) (lf 855785096552530070)) (lf 129207314784459) (lf 1008928926708973726)) (node (node (lf 2886000675) (lf 3277083) (lf 2886000675) (lf 2886000675)) (node (lf 105015911276699) (lf 123155503644696) (lf 105015911276699) (lf 105015911276699)) (lf 123709085573325) (lf 1958087)))) (node (node (node (node (lf 1335431) (lf 16712081609) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 3195179) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738221977645) (lf 138549740404776) (lf 35738221977645) (lf 35738221977645)) (lf 14698569875)) (node (node (lf 1319057) (lf 62129856929839) (lf 1319057) (lf 1319057)) (node (lf 837765199746654370) (lf 3490139) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 96718788228421268019740704) (lf 123159530176596) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 123709622509721)) (node (node (lf 84628054252200188107210772) (lf 16846250203) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 7084346957107568115856) (lf 12080021509) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 43435608825923) (lf 105180088500219139439820828)) (node (node (lf 2214846487) (lf 1157563659344281824) (lf 2214846487) (lf 2214846487)) (node (lf 66524279119897) (lf 1106046) (lf 66524279119897) (lf 66524279119897)) (lf 7315628109) (lf 141302345490653))) (node (node (node (lf 188423) (lf 130307900137643) (lf 188423) (lf 188423)) (node (lf 25841275035683) (lf 3473723) (lf 25841275035683) (lf 25841275035683)) (node (lf 139100906021045) (lf 102266795671606) (lf 139100906021045) (lf 139100906021045)) (lf 990910679573217476)) (node (node (lf 14161240211) (lf 62129856946225) (lf 14161240211) (lf 14161240211)) (node (lf 11611234469) (lf 3506533) (lf 11611234469) (lf 11611234469)) (node (lf 141300197695649) (lf 125358956118106) (lf 141300197695649) (lf 141300197695649)) (lf 9150593986187843141784)) (node (node (lf 7969822190145161576584) (lf 139105067049149) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661720085) (lf 15301640197) (lf 33538661720085) (lf 33538661720085)) (lf 48933703852041) (lf 139103322218653)) (node (node (lf 14966579351) (lf 3547567) (lf 14966579351) (lf 14966579351)) (node (lf 106115288703129) (lf 14228267092) (lf 106115288703129) (lf 106115288703129)) (lf 5302214727) (lf 9445746397716005191840))) (node (node (node (lf 1286289) (lf 68727060930661) (lf 1286289) (lf 1286289)) (node (lf 26940786647049) (lf 3424579) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356244535) (lf 117660227125306) (lf 35738356244535) (lf 35738356244535)) (lf 122609976533143)) (node (node (lf 117108525670547) (lf 16175177905) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 3506545) (lf 7449468967) (lf 7449468967)) (node (lf 13624729795) (lf 15301853284) (lf 13624729795) (lf 13624729795)) (lf 121510733439179)) (node (node (lf 120409073885339) (lf 14093889002892771967038) (lf 120409073885339) (lf 120409073885339)) (node (lf 1499191) (lf 10201653272) (lf 1499191) (lf 1499191)) (lf 50032947060803) (lf 69825498701855)) (node (node (lf 123708011454623) (lf 3227925) (lf 123708011454623) (lf 123708011454623)) (node (lf 34638576050203) (lf 16912621692) (lf 34638576050203) (lf 34638576050203)) (lf 16040845519) (lf 195720318328868))) (node (node (node (lf 1302673) (lf 130307900350637) (lf 1302673) (lf 1302673)) (node (lf 32438747504683) (lf 3342667) (lf 32438747504683) (lf 32438747504683)) (node (lf 106115691372703) (lf 131954281152576) (lf 106115691372703) (lf 106115691372703)) (lf 53332287332425)) (node (node (lf 84023517546408279781031942) (lf 991287) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35737416605737) (lf 3506557) (lf 35737416605737) (lf 35737416605737)) (lf 97926681115943859833552900) (lf 53332555817045)) (node (node (lf 4093878293) (lf 70926889525313) (lf 4093878293) (lf 4093878293)) (node (lf 1515577) (lf 14362402902) (lf 1515577) (lf 1515577)) (lf 129207314768067) (lf 1843297)) (node (node (lf 12013838499) (lf 3211553) (lf 12013838499) (lf 12013838499)) (node (lf 7010609527555859234970) (lf 136349643374616) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 132505178579145) (lf 16040648871)))) (node (node (node (node (lf 1597603) (lf 1925227) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 3178801) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723839311901) (lf 105565196386356) (lf 68723839311901) (lf 68723839311901)) (lf 1531274456747122756)) (node (node (lf 1543675923) (lf 69826438324271) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 3318163) (lf 1417261) (lf 1417261)) (node (lf 141300197744829) (lf 136353669906516) (lf 141300197744829) (lf 141300197744829)) (lf 123709622493385)) (node (node (lf 101715094462613) (lf 2072701) (lf 101715094462613) (lf 101715094462613)) (node (lf 8855301943827363070096) (lf 12482723845) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 13490512067) (lf 123709890977997)) (node (node (lf 6375596059) (lf 1157561459784024256) (lf 6375596059) (lf 6375596059)) (node (lf 66524279021593) (lf 11275477032) (lf 66524279021593) (lf 66524279021593)) (lf 15906480331) (lf 123710025179297))) (node (node (node (lf 1237127) (lf 8781713157805590528170) (lf 1237127) (lf 1237127)) (node (lf 96218610196643) (lf 3277117) (lf 96218610196643) (lf 96218610196643)) (node (lf 106115557138589) (lf 117659958689846) (lf 106115557138589) (lf 106115557138589)) (lf 990909030104334484)) (node (node (lf 46730922074131) (lf 70926083956785) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685025453) (lf 3441003) (lf 12685025453) (lf 12685025453)) (node (lf 9445602264933595480224) (lf 138553095848026) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 52233044189211)) (node (node (lf 32437539397651) (lf 139104127525053) (lf 32437539397651) (lf 32437539397651)) (node (lf 1387141674136010772) (lf 16107044869) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 12101460473106039095304) (lf 8265136760400524181660)) (node (node (lf 53328528793625) (lf 3244301) (lf 53328528793625) (lf 53328528793625)) (node (lf 136901614280857) (lf 14630920282) (lf 136901614280857) (lf 136901614280857)) (lf 7449731143) (lf 1876195))) (node (node (node (lf 1417349) (lf 68727060930605) (lf 1417349) (lf 1417349)) (node (lf 10920724715757726105608) (lf 3162439) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 35738356211743) (lf 128655343566906) (lf 35738356211743) (lf 35738356211743)) (lf 999917878962077846)) (node (node (lf 117110136316053) (lf 17248952497) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 3424633) (lf 16040468655) (lf 16040468655)) (node (lf 8338874188302428700867) (lf 15704506474) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 122610245066955)) (node (node (lf 120409073868947) (lf 70927023841377) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015777091751) (lf 12080701492) (lf 105015777091751) (lf 105015777091751)) (lf 12175256455500821782594) (lf 123710025195735)) (node (node (lf 123708011454617) (lf 3277079) (lf 123708011454617) (lf 123708011454617)) (node (lf 1414163272302936090) (lf 98966247473176) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 62128917192783) (lf 130307497681093))) (node (node (node (lf 1433735) (lf 139104396091597) (lf 1433735) (lf 1433735)) (node (lf 10994520702001000833058) (lf 3178833) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 864796144299327646) (lf 116561655005256) (lf 864796144299327646) (lf 864796144299327646)) (lf 48933972287513)) (node (node (lf 118208171548823) (lf 2039929) (lf 118208171548823) (lf 118208171548823)) (node (lf 91880723694654925561987088) (lf 3408255) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 117111747289283) (lf 51133398294605)) (node (node (lf 10805813403) (lf 70926620958785) (lf 10805813403) (lf 10805813403)) (node (lf 66524279136309) (lf 15033491552) (lf 66524279136309) (lf 66524279136309)) (lf 1053962173263995074) (lf 53332689952801)) (node (node (lf 15235080355) (lf 3227941) (lf 15235080355) (lf 15235080355)) (node (lf 9224218816401005428890) (lf 100066832859176) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 8855378520966094717072) (lf 1876169))))) (node (node (node (node (node (lf 548883) (lf 2040009) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 3375401) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738222026781) (lf 117659019165736) (lf 35738222026781) (lf 35738222026781)) (lf 14698586323)) (node (node (lf 927837191354318982) (lf 9298240007368016167084) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 3424597) (lf 102815948431523) (lf 102815948431523)) (node (lf 35738221944865) (lf 128656283091016) (lf 35738221944865) (lf 35738221944865)) (lf 66526426767385)) (node (node (lf 6715326495144419672198) (lf 17249018041) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106114751783081) (lf 1105925) (lf 106114751783081) (lf 106114751783081)) (lf 125908377247941) (lf 53332555767885)) (node (node (lf 12684894365) (lf 141304224686305) (lf 12684894365) (lf 12684894365)) (node (lf 66524279136297) (lf 16107044871) (lf 66524279136297) (lf 66524279136297)) (lf 6241755211) (lf 106389051217826615441096736))) (node (node (node (lf 303109) (lf 1630363545496281162) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 3424565) (lf 125906229502117) (lf 125906229502117)) (node (lf 95509714816837451367415836) (lf 123157382692916) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 119311307530437)) (node (node (lf 10403094675) (lf 16175194319) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 3490145) (lf 4094042157) (lf 4094042157)) (node (lf 141300197744801) (lf 125358687682646) (lf 141300197744801) (lf 141300197744801)) (lf 136903762026649)) (node (node (lf 119309428007061) (lf 1711438235534327868) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550856883) (lf 13422862408) (lf 12550856883) (lf 12550856883)) (lf 13893165251) (lf 121510733455517)) (node (node (lf 10805829783) (lf 3227907) (lf 10805829783) (lf 10805829783)) (node (lf 106115288719529) (lf 12482723857) (lf 106115288719529) (lf 106115288719529)) (lf 15906480325) (lf 141302345474257))) (node (node (node (lf 6198790635083801870468) (lf 62129722712165) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059360931) (lf 3408193) (lf 100617059360931) (lf 100617059360931)) (node (lf 139100905971869) (lf 131953610063926) (lf 139100905971869) (lf 139100905971869)) (lf 119311441748119)) (node (node (lf 46732801155093) (lf 13577380161132188794928) (lf 46732801155093) (lf 46732801155093)) (node (lf 8707709976289488486564) (lf 3162479) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5033730115) (lf 136354475212896) (lf 5033730115) (lf 5033730115)) (lf 12765570287955624935450)) (node (node (lf 50031738707987) (lf 1153060608667254972) (lf 50031738707987) (lf 50031738707987)) (node (lf 101716973625493) (lf 16912523388) (lf 101716973625493) (lf 101716973625493)) (lf 13490512009) (lf 1826911)) (node (node (lf 53330676293657) (lf 3211535) (lf 53330676293657) (lf 53330676293657)) (node (lf 7084382990303170461848) (lf 15704342545) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 14966989007) (lf 1859779))) (node (node (node (lf 918828892453732484) (lf 110016824881924623227781164) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11342766217) (lf 3408201) (lf 11342766217) (lf 11342766217)) (node (lf 69823216705583) (lf 109964048269376) (lf 69823216705583) (lf 69823216705583)) (lf 66526426882133)) (node (node (lf 7822230220957683957892) (lf 2056371) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 3187075) (lf 16040452263) (lf 16040452263)) (node (lf 55530505150531) (lf 16644030584) (lf 55530505150531) (lf 55530505150531)) (lf 9224371956933029675210)) (node (node (lf 1286173) (lf 70927023743073) (lf 1286173) (lf 1286173)) (node (lf 100617327796375) (lf 12885426183) (lf 100617327796375) (lf 100617327796375)) (lf 129206509478091) (lf 122610245099727)) (node (node (lf 1335331) (lf 3490073) (lf 1335331) (lf 1335331)) (node (lf 103916399648923) (lf 116558433779736) (lf 103916399648923) (lf 103916399648923)) (lf 101553310987325458780586000) (lf 1062975421309026468)))) (node (node (node (node (lf 1335429) (lf 16175112361) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 3506473) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570860085) (lf 128654135607336) (lf 68723570860085) (lf 68723570860085)) (lf 14430134467)) (node (node (lf 401425) (lf 1957999) (lf 401425) (lf 401425)) (node (lf 129204361715875) (lf 3359067) (lf 129204361715875) (lf 129204361715875)) (node (lf 96718788228421268288241712) (lf 13422805064) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 119311441764505)) (node (node (lf 1253401) (lf 16980599019) (lf 1253401) (lf 1253401)) (node (lf 132503030833321) (lf 10201636888) (lf 132503030833321) (lf 132503030833321)) (lf 8412670172895966150788) (lf 68725987057693)) (node (node (lf 14832607389) (lf 141303956250817) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023605) (lf 16912449543) (lf 66524816023605) (lf 66524816023605)) (lf 7315529805) (lf 106390194929469984315408416))) (node (node (node (lf 1351813) (lf 131407546245291) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 3359035) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139101174472891) (lf 136351522422836) (lf 139101174472891) (lf 139101174472891)) (lf 121510599237781)) (node (node (lf 12013723795) (lf 1080995317913600174) (lf 12013723795) (lf 12013723795)) (node (lf 7315365933) (lf 3391845) (lf 7315365933) (lf 7315365933)) (node (lf 106115557105825) (lf 138552827412566) (lf 106115557105825) (lf 106115557105825)) (lf 9150593986187843240136)) (node (node (lf 7969714099905612644488) (lf 141304224768189) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550824083) (lf 14630469637) (lf 12550824083) (lf 12550824083)) (lf 1646665) (lf 139103322218709)) (node (node (lf 12819095707) (lf 3449251) (lf 12819095707) (lf 12819095707)) (node (lf 136901614297257) (lf 13422362641) (lf 136901614297257) (lf 136901614297257)) (lf 5436465227) (lf 123709622460577))) (node (node (node (lf 368657) (lf 68726792478821) (lf 368657) (lf 368657)) (node (lf 6715398561535624495238) (lf 3522881) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9298023808194401632412) (lf 105565599039546) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 122609976631495)) (node (node (lf 99516071190675) (lf 16175194289) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228259887) (lf 3441009) (lf 4228259887) (lf 4228259887)) (node (lf 13624713411) (lf 131956697071716) (lf 13624713411) (lf 13624713411)) (lf 122610379350219)) (node (node (lf 120407194837147) (lf 8523735103) (lf 120407194837147) (lf 120407194837147)) (node (lf 828761849185206420) (lf 1105937) (lf 828761849185206420) (lf 828761849185206420)) (lf 13490495625) (lf 69825498701911)) (node (node (lf 123705863954589) (lf 3326223) (lf 123705863954589) (lf 123705863954589)) (node (lf 1531963) (lf 16643981329) (lf 1531963) (lf 1531963)) (lf 16040714443) (lf 1876069))) (node (node (node (lf 385055) (lf 132507057873069) (lf 385055) (lf 385055)) (node (lf 12416589993) (lf 3539273) (lf 12416589993) (lf 12416589993)) (node (lf 106115691405487) (lf 123158187999296) (lf 106115691405487) (lf 106115691405487)) (lf 53332287348761)) (node (node (lf 47830433718291) (lf 137454121795762) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737416622121) (lf 3416479) (lf 35737416622121) (lf 35737416622121)) (lf 55531042054213) (lf 9224362949183415074970)) (node (node (lf 2214830101) (lf 70926889590881) (lf 2214830101) (lf 2214830101)) (node (lf 828762948696850582) (lf 14227767303) (lf 828762948696850582) (lf 828762948696850582)) (lf 120410416439491) (lf 1008928926708908190)) (node (node (lf 1306066984232058915) (lf 3490077) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 105015911211163) (lf 125354526933016) (lf 105015911211163) (lf 105015911211163)) (lf 123709085573321) (lf 1958055)))) (node (node (node (node (lf 1597575) (lf 16712081577) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 3309867) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738221977629) (lf 11275321384) (lf 35738221977629) (lf 35738221977629)) (lf 8043744303020015894674)) (node (node (lf 1450129) (lf 69826572574799) (lf 1450129) (lf 1450129)) (node (lf 1053937981860438178) (lf 3539291) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 96718788228420168508112928) (lf 125358553464916) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 136903762043081)) (node (node (lf 84628054252196339615170568) (lf 16846250171) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8855234388183685070992) (lf 12080685108) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 47833655337027) (lf 105181121531399715726917660)) (node (node (lf 6375612447) (lf 1157563659344281792) (lf 6375612447) (lf 6375612447)) (node (lf 35737953443865) (lf 10200743953) (lf 35737953443865) (lf 35737953443865)) (lf 14027432139) (lf 123710025212065))) (node (node (node (lf 319495) (lf 129207851638955) (lf 319495) (lf 319495)) (node (lf 30239321546787) (lf 3506491) (lf 30239321546787) (lf 30239321546787)) (node (lf 139100906021037) (lf 105565330604086) (lf 139100906021037) (lf 139100906021037)) (lf 8117540287063797563540)) (node (node (lf 7748434236364146507923) (lf 70926084202577) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992683) (lf 3539301) (lf 12684992683) (lf 12684992683)) (node (lf 7121298999747529801888) (lf 128657491050586) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 9150593986187708924056)) (node (node (lf 7969822190145161560200) (lf 141304224653533) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1387141674337476644) (lf 15301910628) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 12101460473106039095364) (lf 139103053717709)) (node (node (lf 14966841503) (lf 3383707) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184565) (lf 14362001425) (lf 136902151184565) (lf 136902151184565)) (lf 6375989323) (lf 9445746397716005126304))) (node (node (node (lf 1417361) (lf 62129722662989) (lf 1417361) (lf 1417361)) (node (lf 31339370061833) (lf 3178821) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738356244527) (lf 119859250413626) (lf 35738356244527) (lf 35738356244527)) (lf 999917878962176198)) (node (node (lf 117110136283283) (lf 141303419347153) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 3539313) (lf 11879702699) (lf 11879702699)) (node (lf 15235342531) (lf 131957099724906) (lf 15235342531) (lf 15235342531)) (lf 121510733439131)) (node (node (lf 102815008776339) (lf 2105473) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091763) (lf 11274616839) (lf 105015777091763) (lf 105015777091763)) (lf 58829979623499) (lf 69825364451415)) (node (node (lf 106113677893785) (lf 3277077) (lf 106113677893785) (lf 106113677893785)) (node (lf 1414164371881812010) (lf 1032209) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 8781650092566125297862) (lf 195719848296484))) (node (node (node (lf 1433745) (lf 139104127639757) (lf 1433745) (lf 1433745)) (node (lf 58827831877675) (lf 3408207) (lf 58827831877675) (lf 58827831877675)) (node (lf 105015911309487) (lf 136352327729216) (lf 105015911309487) (lf 105015911309487)) (lf 66526963769429)) (node (node (lf 100615582834835) (lf 1040471) (lf 100615582834835) (lf 100615582834835)) (node (lf 62125695672361) (lf 3539325) (lf 62125695672361) (lf 62125695672361)) (lf 112713432342723) (lf 53332555817037)) (node (node (lf 6241361941) (lf 70926889394241) (lf 6241361941) (lf 6241361941)) (node (lf 35737953558581) (lf 14630469639) (lf 35737953558581) (lf 35737953558581)) (lf 981897982156300482) (lf 53332690051161)) (node (node (lf 15235063971) (lf 3277089) (lf 15235063971) (lf 15235063971)) (node (lf 9224227824150620029098) (lf 138548666662936) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 132506252353741) (lf 130857051930790)))) (node (node (node (node (lf 873787397950718084) (lf 61030211084363) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 3211569) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723570810925) (lf 109963242962996) (lf 68723570810925) (lf 68723570810925)) (lf 1531274456747122708)) (node (node (lf 1812111379) (lf 13503521126143666798638) (lf 1812111379) (lf 1812111379)) (node (lf 3288703019) (lf 3375457) (lf 3288703019) (lf 3288703019)) (node (lf 106115691389105) (lf 138552693194836) (lf 106115691389105) (lf 106115691389105)) (lf 136904298930389)) (node (node (lf 119307280507029) (lf 70926889492541) (lf 119307280507029) (lf 119307280507029)) (node (lf 12282405043) (lf 12483338298) (lf 12282405043) (lf 12282405043)) (lf 118211393167559) (lf 139103322218715)) (node (node (lf 6375596055) (lf 3162371) (lf 6375596055) (lf 6375596055)) (node (lf 106115288719541) (lf 12080021521) (lf 106115288719541) (lf 106115288719541)) (lf 14027432133) (lf 123710025113761))) (node (node (node (lf 1368199) (lf 9224444023324234301610) (lf 1368199) (lf 1368199)) (node (lf 100616656707747) (lf 3309885) (lf 100616656707747) (lf 100616656707747)) (node (lf 139101174472885) (lf 119858981978166) (lf 139101174472885) (lf 139101174472885)) (lf 990910679573102740)) (node (node (lf 46731190509587) (lf 13577380161132323242064) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906250925) (lf 3457387) (lf 15906250925) (lf 15906250925)) (node (lf 9445602264933327044768) (lf 14630764634) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 51133398212635)) (node (node (lf 50029725442067) (lf 1153060609606910172) (lf 50029725442067) (lf 50029725442067)) (node (lf 11363464596172608667668) (lf 16107217008) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 12101460473106039078920) (lf 9298167940976811344028)) (node (node (lf 53330676293663) (lf 3260685) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288604825) (lf 15033171985) (lf 106115288604825) (lf 106115288604825)) (lf 7449862223) (lf 15772459235))) (node (node (node (lf 1679493) (lf 68726792429645) (lf 1679493) (lf 1679493)) (node (lf 10920724719606218145800) (lf 3211591) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 69823350956087) (lf 131953878499386) (lf 69823350956087) (lf 69823350956087)) (lf 999917328870719638)) (node (node (lf 117110136348821) (lf 16174948529) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 3449251) (lf 11745452199) (lf 11745452199)) (node (lf 1613893) (lf 136355548954736) (lf 1613893) (lf 1613893)) (lf 122610245066907)) (node (node (lf 837756402579759250) (lf 70927023841345) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015777091735) (lf 12214255623) (lf 105015777091735) (lf 105015777091735)) (lf 12175328513094859710530) (lf 123710025195727)) (node (node (lf 7084274890716363292816) (lf 3375385) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1414164371814563866) (lf 100065759117336) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 53331750395977) (lf 15906676933))) (node (node (node (lf 1695879) (lf 139104396091565) (lf 1695879) (lf 1695879)) (node (lf 10994736874783114616866) (lf 3211601) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 864796144299262110) (lf 117661166649416) (lf 864796144299262110) (lf 864796144299262110)) (lf 66526426865689)) (node (node (lf 118209782161559) (lf 8658034777) (lf 118209782161559) (lf 118209782161559)) (node (lf 91882494582086001678942224) (lf 3441023) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 125907840311491) (lf 68725718605909)) (node (node (lf 10537361557) (lf 70926084087873) (lf 10537361557) (lf 10537361557)) (node (lf 35737953558569) (lf 15301640199) (lf 35737953558569) (lf 35737953558569)) (lf 1053962173398212802) (lf 53332555800609)) (node (node (lf 12013887651) (lf 3309861) (lf 12013887651) (lf 12013887651)) (node (lf 9224227823600260169882) (lf 102265856147496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8855446076609906966672) (lf 1876137))))) (node (node (node (node (node (lf 548899) (lf 2039977) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 3408169) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723839311931) (lf 119858042454056) (lf 68723839311931) (lf 68723839311931)) (lf 14295916739)) (node (node (lf 1187857) (lf 8855504637150434525356) (lf 1187857) (lf 1187857)) (node (lf 129204227498147) (lf 3473749) (lf 129204227498147) (lf 129204227498147)) (node (lf 70922862567457) (lf 131954818023496) (lf 70922862567457) (lf 70922862567457)) (lf 123709622509781)) (node (node (lf 7895918115861830975622) (lf 141303956054201) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849705) (lf 1187845) (lf 132503030849705) (lf 132503030849705)) (lf 7822338331541218279556) (lf 68725987057749)) (node (node (lf 14832378013) (lf 141304224686273) (lf 14832378013) (lf 14832378013)) (node (lf 66524279136281) (lf 16107233392) (lf 66524279136281) (lf 66524279136281)) (lf 7315497035) (lf 106390194929471084095537184))) (node (node (node (lf 565253) (lf 1630363545496281130) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 3473717) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557187765) (lf 125356405981236) (lf 106115557187765) (lf 106115557187765)) (lf 121510330785941)) (node (node (lf 12013707411) (lf 16175194287) (lf 12013707411) (lf 12013707411)) (node (lf 7315267629) (lf 3514795) (lf 7315267629) (lf 7315267629)) (node (lf 106115557171377) (lf 128657222615126) (lf 106115557171377) (lf 106115557171377)) (lf 136904298930377)) (node (node (lf 119309428072601) (lf 1711436585126035516) (lf 119309428072601) (lf 119309428072601)) (node (lf 12282388643) (lf 14227767301) (lf 12282388643) (lf 12282388643)) (lf 14430036163) (lf 139103053766861)) (node (node (lf 12819112095) (lf 3326211) (lf 12819112095) (lf 12819112095)) (node (lf 106115288719513) (lf 12483436602) (lf 106115288719513) (lf 106115288719513)) (lf 15906611405) (lf 123709890896033))) (node (node (node (lf 7379382255801213173892) (lf 68727060930667) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745419427) (lf 3440961) (lf 11745419427) (lf 11745419427)) (node (lf 7084401006900703232156) (lf 136351656640566) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 122610110881991)) (node (node (lf 46732801187861) (lf 16175194349) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 3285391) (lf 1433647) (lf 1433647)) (node (lf 5033746499) (lf 138553498501216) (lf 5033746499) (lf 5033746499)) (lf 1558296054712582170)) (node (node (lf 10404224882845128286226) (lf 8658083951) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103915996881045) (lf 1032197) (lf 103915996881045) (lf 103915996881045)) (lf 119311039013061) (lf 53332690034775)) (node (node (lf 87045020344130017658339344) (lf 3244303) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9150418326558640242840) (lf 15704662122) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 16040730831) (lf 1859747))) (node (node (node (lf 253969) (lf 132507057873125) (lf 253969) (lf 253969)) (node (lf 11879653541) (lf 3424585) (lf 11879653541) (lf 11879653541)) (node (lf 69823216705567) (lf 116561118134336) (lf 69823216705567) (lf 69823216705567)) (lf 48934106603545)) (node (node (lf 7822230220957885309060) (lf 1859795) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040583343) (lf 3219847) (lf 16040583343) (lf 16040583343)) (node (lf 55531042021443) (lf 16912466044) (lf 55531042021443) (lf 55531042021443)) (lf 8191345281055680184474)) (node (node (lf 1946378261) (lf 70927023743041) (lf 1946378261) (lf 1946378261)) (node (lf 105015642742935) (lf 12886007872) (lf 105015642742935) (lf 105015642742935)) (lf 120410282221763) (lf 122610245099679)) (node (node (lf 2617548835) (lf 3522841) (lf 2617548835) (lf 2617548835)) (node (lf 103916399583387) (lf 117657945423896) (lf 103916399583387) (lf 103916399583387)) (lf 101553901283135817486237712) (lf 1859783)))) (node (node (node (node (lf 1597573) (lf 16711983305) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 3522857) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570860077) (lf 131952670539816) (lf 68723570860077) (lf 68723570860077)) (lf 14430134419)) (node (node (lf 663569) (lf 69826572574827) (lf 663569) (lf 663569)) (node (lf 129205167055019) (lf 3391835) (lf 129205167055019) (lf 129205167055019)) (node (lf 96718788228421268288241696) (lf 117661971955796) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 123709622509769)) (node (node (lf 48929945329673) (lf 16980599003) (lf 48929945329673) (lf 48929945329673)) (node (lf 132504104607917) (lf 11274616837) (lf 132504104607917) (lf 132504104607917)) (lf 8412670172896167501956) (lf 68725718556749)) (node (node (lf 1302559) (lf 141303956119745) (lf 1302559) (lf 1302559)) (node (lf 31339638497305) (lf 16912539772) (lf 31339638497305) (lf 31339638497305)) (lf 6241755205) (lf 123710025212121))) (node (node (node (lf 1613957) (lf 130307900334251) (lf 1613957) (lf 1613957)) (node (lf 8412526040113757855876) (lf 3391803) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 103916399665325) (lf 138550545711156) (lf 103916399665325) (lf 103916399665325)) (lf 119311307415701)) (node (node (lf 14161207443) (lf 1974385) (lf 14161207443) (lf 14161207443)) (node (lf 90673421238059478307651620) (lf 3424613) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 141300197728417) (lf 14362329174) (lf 141300197728417) (lf 141300197728417)) (lf 8265118743802991411352)) (node (node (lf 7969822190145161576596) (lf 139105067180253) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 6863008549520194945170) (lf 14630821978) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 48933703852101) (lf 123709890928797)) (node (node (lf 14966579355) (lf 3482023) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297241) (lf 13422960712) (lf 136901614297241) (lf 136901614297241)) (lf 5436465223) (lf 9445746397716005191888))) (node (node (node (lf 630801) (lf 59930565189709) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 3547567) (lf 1384489) (lf 1384489)) (node (lf 9298023808193998979228) (lf 109963645616186) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 122609976631447)) (node (node (lf 117108257235091) (lf 17248952557) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 3457393) (lf 4228243499) (lf 4228243499)) (node (lf 14161584323) (lf 136354743648356) (lf 14161584323) (lf 14161584323)) (lf 138003676373211)) (node (node (lf 102814874558611) (lf 8523604031) (lf 102814874558611) (lf 102814874558611)) (node (lf 846776247694688404) (lf 1187975) (lf 846776247694688404) (lf 846776247694688404)) (lf 7969930299079227113608) (lf 53332690001951)) (node (node (lf 106113677910169) (lf 3358995) (lf 106113677910169) (lf 106113677910169)) (node (lf 34638710399019) (lf 16644186232) (lf 34638710399019) (lf 34638710399019)) (lf 14966972615) (lf 59930162274341))) (node (node (node (lf 647199) (lf 139104127639781) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 3162443) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691405471) (lf 125357211287616) (lf 106115691405471) (lf 106115691405471)) (lf 48934106505241)) (node (node (lf 47830836387863) (lf 1040505) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695688745) (lf 3441021) (lf 62125695688745) (lf 62125695688745)) (lf 55531042086981) (lf 9224371956382669815962)) (node (node (lf 4093911069) (lf 70926889590849) (lf 4093911069) (lf 4093911069)) (node (lf 855785096552431766) (lf 14228185172) (lf 855785096552431766) (lf 855785096552431766)) (lf 129206509461699) (lf 1008928926440472734)) (node (node (lf 11208532131) (lf 3522847) (lf 11208532131) (lf 11208532131)) (node (lf 138001528610971) (lf 128653061865496) (lf 138001528610971) (lf 138001528610971)) (lf 132506252353743) (lf 1630375)))) (node (node (node (node (lf 1335443) (lf 16711753897) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 3457325) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723839311925) (lf 100067638165556) (lf 68723839311925) (lf 68723839311925)) (lf 1744981)) (node (node (lf 1712273) (lf 69826572574767) (lf 1712273) (lf 1712273)) (node (lf 1053944579064430763) (lf 3277149) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 106115691421881) (lf 128657088397396) (lf 106115691421881) (lf 106115691421881)) (lf 119311441666201)) (node (node (lf 84628054252200188107210760) (lf 16846119099) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8855301943827497320592) (lf 12214255621) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 12027664485213765386246) (lf 105181121517887267174711324)) (node (node (lf 2080595991) (lf 1157563659344150720) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023593) (lf 10201735192) (lf 66524816023593) (lf 66524816023593)) (lf 13758980293) (lf 123710025179345))) (node (node (node (lf 581639) (lf 9224444023324234498250) (lf 581639) (lf 581639)) (node (lf 10846928735012546469894) (lf 3522875) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 139100906021021) (lf 109963377180726) (lf 139100906021021) (lf 139100906021021)) (lf 990910679573217428)) (node (node (lf 1220629) (lf 70926084202545) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 3359083) (lf 15906218155) (lf 15906218155)) (node (lf 9445602264933595545776) (lf 131956025983066) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1794139)) (node (node (lf 1269787) (lf 141304224653501) (lf 1269787) (lf 1269787)) (node (lf 1387141674337476628) (lf 15704342533) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 12101424440460528091144) (lf 139103053717661)) (node (node (lf 1318945) (lf 3178765) (lf 1318945) (lf 1318945)) (node (lf 101716973658265) (lf 14362484822) (lf 101716973658265) (lf 101716973658265)) (lf 7449731147) (lf 9445746397715736690848))) (node (node (node (lf 1679505) (lf 62129722662957) (lf 1679505) (lf 1679505)) (node (lf 10920724719606218145828) (lf 3227973) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 35738356244511) (lf 123157785346106) (lf 35738356244511) (lf 35738356244511)) (lf 999917878962176150)) (node (node (lf 99516339658901) (lf 132507057660081) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 3252619) (lf 11879702695) (lf 11879702695)) (node (lf 14161633475) (lf 136355146301546) (lf 14161633475) (lf 14161633475)) (lf 138003542139083)) (node (node (lf 120407194820755) (lf 70927023841401) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107957927) (lf 11275395112) (lf 101717107957927) (lf 101717107957927)) (lf 58829979639883) (lf 69825364451407)) (node (node (lf 123705863938201) (lf 3162391) (lf 123705863938201) (lf 123705863938201)) (node (lf 1414164371881811994) (lf 1187966) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 1712209) (lf 1603340847750348836))) (node (node (node (lf 1695889) (lf 139104127639725) (lf 1695889) (lf 1695889)) (node (lf 58827831894059) (lf 3440975) (lf 58827831894059) (lf 58827831894059)) (node (lf 105015911309471) (lf 138551351017536) (lf 105015911309471) (lf 105015911309471)) (lf 53332287332377)) (node (node (lf 118207768879251) (lf 1040439) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446957) (lf 3359103) (lf 62126769446957) (lf 62126769446957)) (lf 117111478853827) (lf 68725987057755)) (node (node (lf 6241624093) (lf 70926621089889) (lf 6241624093) (lf 6241624093)) (node (lf 31339772813353) (lf 14630838362) (lf 31339772813353) (lf 31339772813353)) (lf 1053955576194228418) (lf 53332690051153)) (node (node (lf 11476983971) (lf 3391779) (lf 11476983971) (lf 11476983971)) (node (lf 9224227824150620029082) (lf 10201579544) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 132506252353737) (lf 1974501)))) (node (node (node (node (lf 1089541) (lf 61030211084331) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 3309873) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723570810909) (lf 116560312827956) (lf 68723570810909) (lf 68723570810909)) (lf 1531272257522401300)) (node (node (lf 1812127763) (lf 16175194347) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 3408225) (lf 3020251173) (lf 3020251173)) (node (lf 106115691389089) (lf 14228111444) (lf 106115691389089) (lf 106115691389089)) (lf 123709622493337)) (node (node (lf 119307817394327) (lf 68726792364093) (lf 119307817394327) (lf 119307817394327)) (node (lf 12550840499) (lf 12885426181) (lf 12550840499) (lf 12550840499)) (lf 13893181639) (lf 123709890977949)) (node (node (lf 6375858207) (lf 3187075) (lf 6375858207) (lf 6375858207)) (node (lf 101717107974313) (lf 12080783412) (lf 101717107974313) (lf 101717107974313)) (lf 14832771277) (lf 141302345490593))) (node (node (node (lf 1630343) (lf 9224435015574619766954) (lf 1630343) (lf 1630343)) (node (lf 11342766243) (lf 3162431) (lf 11342766243) (lf 11342766243)) (node (lf 139101174472877) (lf 123157516910646) (lf 139101174472877) (lf 139101174472877)) (lf 1761367)) (node (node (lf 46732801122323) (lf 13577380161132323242032) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992677) (lf 3506539) (lf 12684992677) (lf 12684992677)) (node (lf 9445602263833815416992) (lf 125359358771296) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 52232909840411)) (node (node (lf 50031738724379) (lf 1153060609606910140) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996995749) (lf 16643981317) (lf 103915996995749) (lf 103915996995749)) (lf 114912455614661) (lf 9298167940976811278492)) (node (node (lf 35736342732825) (lf 3293453) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184553) (lf 15033573472) (lf 136902151184553) (lf 136902151184553)) (lf 100949364644900102929465414) (lf 15369789635))) (node (node (node (lf 1417373) (lf 68726792429613) (lf 1417373) (lf 1417373)) (node (lf 10920724719606218129416) (lf 3227975) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 69823350956079) (lf 136351925076026) (lf 69823350956079) (lf 69823350956079)) (lf 1777753)) (node (node (lf 6641530511650192507012) (lf 9445818464107209818288) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 3473785) (lf 12819226795) (lf 12819226795)) (node (lf 46734143692867) (lf 138554572243056) (lf 46734143692867) (lf 46734143692867)) (lf 122610245001371)) (node (node (lf 981871590655615122) (lf 70927023808625) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101717107859607) (lf 12214919222) (lf 101717107859607) (lf 101717107859607)) (lf 12175328519691929477186) (lf 123710025195679)) (node (node (lf 8264866511433774596240) (lf 3408153) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 105016045559963) (lf 102264782405656) (lf 105016045559963) (lf 105016045559963)) (lf 62127843418185) (lf 15906676901))) (node (node (node (lf 1433759) (lf 139104127590605) (lf 1433759) (lf 1433759)) (node (lf 96218878664867) (lf 3342673) (lf 96218878664867) (lf 96218878664867)) (node (lf 864796144030826654) (lf 119860189937736) (lf 864796144030826654) (lf 864796144030826654)) (lf 66526963769417)) (node (node (lf 100615985488019) (lf 8658034745) (lf 100615985488019) (lf 100615985488019)) (node (lf 91882494649641645491191824) (lf 3473791) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 125908377182403) (lf 51133398294557)) (node (node (lf 12684861595) (lf 141304224751857) (lf 12684861595) (lf 12684861595)) (node (lf 35737953558553) (lf 15301927012) (lf 35737953558553) (lf 35737953558553)) (lf 1679437) (lf 70925010313297)) (node (node (lf 15235113123) (lf 3162407) (lf 15235113123) (lf 15235113123)) (node (lf 1548349) (lf 105564391079976) (lf 1548349) (lf 1548349)) (lf 8855446076609906933904) (lf 2040049))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1646761) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 3424553) (lf 55528894275619) (lf 55528894275619)) (node (lf 33539064504365) (lf 123156577386536) (lf 33539064504365) (lf 33539064504365)) (lf 14295916691)) (node (node (lf 139273) (lf 9298226494919463764140) (lf 139273) (lf 139273)) (node (lf 129205167038635) (lf 3490133) (lf 129205167038635) (lf 129205167038635)) (node (lf 70922862469153) (lf 136352864600136) (lf 70922862469153) (lf 70922862469153)) (lf 119311441764553)) (node (node (lf 7896026205551489900678) (lf 16711884985) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132504104607919) (lf 1089553) (lf 132504104607919) (lf 132504104607919)) (lf 8412634141899923931268) (lf 53332555767837)) (node (node (lf 12684861589) (lf 141304224555201) (lf 12684861589) (lf 12684861589)) (node (lf 35737953542185) (lf 16643981319) (lf 35737953542185) (lf 35737953542185)) (lf 5436448837) (lf 106390194929471084095471648))) (node (node (node (lf 1122437) (lf 1630363545428901930) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 3506485) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557187757) (lf 128654940913716) (lf 106115557187757) (lf 106115557187757)) (lf 117112149942421)) (node (node (lf 14161191059) (lf 16040943823) (lf 14161191059) (lf 14161191059)) (node (lf 4094009381) (lf 3539297) (lf 4094009381) (lf 4094009381)) (node (lf 106115557171361) (lf 131955757547606) (lf 106115557171361) (lf 106115557171361)) (lf 123709622395033)) (node (node (lf 119309428007049) (lf 141304224768237) (lf 119309428007049) (lf 119309428007049)) (node (lf 12282388627) (lf 14228168788) (lf 12282388627) (lf 12282388627)) (lf 14430101703) (lf 139103053766813)) (node (node (lf 14966595743) (lf 3350935) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184567) (lf 12885426193) (lf 136902151184567) (lf 136902151184567)) (lf 8707854109071898132676) (lf 141302345474209))) (node (node (node (lf 7379454313395251101828) (lf 62129722712141) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12282290339) (lf 3473729) (lf 12282290339) (lf 12282290339)) (node (lf 9298023808194401697964) (lf 138550679928886) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 122610110881943)) (node (node (lf 83418980732527781374738436) (lf 17248952559) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719403) (lf 3375473) (lf 3288719403) (lf 3288719403)) (node (lf 1450199766641705027) (lf 15033417824) (lf 1450199766641705027) (lf 1450199766641705027)) (lf 1558297154224209946)) (node (node (lf 10404368998033204142098) (lf 8658083935) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 846777897163571364) (lf 1089662) (lf 846777897163571364) (lf 846777897163571364)) (lf 14027399365) (lf 69825498701915)) (node (node (lf 87046200935750735069642768) (lf 3260687) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9150449853405433495704) (lf 16107044881) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 13893198023) (lf 15772442819))) (node (node (node (lf 385041) (lf 139104396091627) (lf 385041) (lf 385041)) (node (lf 12416524453) (lf 3457353) (lf 12416524453) (lf 12416524453)) (node (lf 96111964126363120197550110) (lf 117660629778496) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 53332287348809)) (node (node (lf 1237015) (lf 1859763) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 3375485) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 46734412161093) (lf 9224371956933029675162)) (node (node (lf 4093878299) (lf 70927023611969) (lf 4093878299) (lf 4093878299)) (node (lf 855785096552530086) (lf 13422362631) (lf 855785096552530086) (lf 855785096552530086)) (lf 129206375243971) (lf 1008928926708973774)) (node (node (lf 2885984291) (lf 3162395) (lf 2885984291) (lf 2885984291)) (node (lf 105015911276715) (lf 119856968712216) (lf 105015911276715) (lf 105015911276715)) (lf 101553901350691461298487312) (lf 1859751)))) (node (node (node (node (lf 1204359) (lf 16711983273) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 3162411) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570860061) (lf 136350717116456) (lf 68723570860061) (lf 68723570860061)) (lf 14698569923)) (node (node (lf 1187977) (lf 62129856929871) (lf 1187977) (lf 1187977)) (node (lf 129205167022243) (lf 3440987) (lf 129205167022243) (lf 129205167022243)) (node (lf 96718788228421268288176160) (lf 119860995244116) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 136904298930391)) (node (node (lf 31338296188937) (lf 16980598971) (lf 31338296188937) (lf 31338296188937)) (node (lf 132504104607913) (lf 11275378728) (lf 132504104607913) (lf 132504104607913)) (lf 1630279) (lf 68725718556701)) (node (node (lf 2214846491) (lf 141303419248833) (lf 2214846491) (lf 2214846491)) (node (lf 66524279119913) (lf 1032199) (lf 66524279119913) (lf 66524279119913)) (lf 7315497029) (lf 123710025212113))) (node (node (node (lf 73735) (lf 138004616011947) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 3440955) (lf 1368103) (lf 1368103)) (node (lf 103916399665309) (lf 12080627764) (lf 103916399665309) (lf 103916399665309)) (lf 121510330671253)) (node (node (lf 12013756563) (lf 62129856946257) (lf 12013756563) (lf 12013756563)) (node (lf 11879686315) (lf 3457381) (lf 11879686315) (lf 11879686315)) (node (lf 106115288670369) (lf 123159932829786) (lf 106115288670369) (lf 106115288670369)) (lf 9150562459341049888920)) (node (node (lf 7969822186296669536392) (lf 139105067180221) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1482805) (lf 15033475168) (lf 1482805) (lf 1482805)) (lf 44535120437257) (lf 139103322218701)) (node (node (lf 12819095703) (lf 3514795) (lf 12819095703) (lf 12819095703)) (node (lf 106115288703145) (lf 14227767313) (lf 106115288703145) (lf 106115288703145)) (lf 6376005711) (lf 8302034753247350751392))) (node (node (node (lf 9887797121271134814212) (lf 59930565189677) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 31339370061861) (lf 3391811) (lf 31339370061861) (lf 31339370061861)) (node (lf 1564735) (lf 116560715481146) (lf 1564735) (lf 1564735)) (lf 118211661586583)) (node (node (lf 99516339626131) (lf 16175177937) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 3482023) (lf 4228243495) (lf 4228243495)) (node (lf 15235326147) (lf 138553766936676) (lf 15235326147) (lf 15235326147)) (lf 122610379350171)) (node (node (lf 120407060603027) (lf 69826438225983) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163456660) (lf 10200743943) (lf 846777897163456660) (lf 846777897163456660)) (lf 1663051) (lf 69825498701903)) (node (node (lf 123705863954585) (lf 3391763) (lf 123705863954585) (lf 123705863954585)) (node (lf 33539064422427) (lf 16912449553) (lf 33539064422427) (lf 33539064422427)) (lf 16040714439) (lf 195720318328900))) (node (node (node (lf 9961593105864873607174) (lf 130307900350669) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 3195211) (lf 1400875) (lf 1400875)) (node (lf 106115691372719) (lf 128655746220096) (lf 106115691372719) (lf 106115691372719)) (lf 66526426882073)) (node (node (lf 84023517546404981246148614) (lf 991319) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 62126769446959) (lf 3473789) (lf 62126769446959) (lf 62126769446959)) (lf 97926681079912863791333380) (lf 1810525)) (node (node (lf 6241394717) (lf 70926889525345) (lf 6241394717) (lf 6241394717)) (node (lf 855784546461073558) (lf 14362001415) (lf 855784546461073558) (lf 855784546461073558)) (lf 129207314800843) (lf 1004422578034032798)) (node (node (lf 11476967587) (lf 3178785) (lf 11476967587) (lf 11476967587)) (node (lf 102816351084699) (lf 131951596797976) (lf 102816351084699) (lf 102816351084699)) (lf 123709085556937) (lf 15235342503)))) (node (node (node (node (lf 1597587) (lf 1117024664285675688) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 3522861) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723839311917) (lf 102266661453876) (lf 68723839311917) (lf 68723839311917)) (lf 51132995510293)) (node (node (lf 1204243) (lf 69826438324303) (lf 1204243) (lf 1204243)) (node (lf 1053944579064422562) (lf 3342685) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 106115691421857) (lf 131955623329876) (lf 106115691421857) (lf 106115691421857)) (lf 136903762043033)) (node (node (lf 84628054252200188107194376) (lf 1135045110511911098) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8855301943827497287824) (lf 12214902838) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 12027664488512300269574) (lf 123709890978005)) (node (node (lf 4228112411) (lf 1157563658807279808) (lf 4228112411) (lf 4228112411)) (node (lf 66524816023577) (lf 11274616849) (lf 66524816023577) (lf 66524816023577)) (lf 14832738507) (lf 141302345490649))) (node (node (node (lf 1122439) (lf 9224444023324234498218) (lf 1122439) (lf 1122439)) (node (lf 10846928735012479320070) (lf 3178813) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115557138605) (lf 116560447045686) (lf 106115557138605) (lf 106115557138605)) (lf 972894631594852500)) (node (node (lf 29138736029715) (lf 62129856716849) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686309) (lf 3391851) (lf 11879686309) (lf 11879686309)) (node (lf 9445602264933595545760) (lf 136354072559706) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 52233044189259)) (node (node (lf 50029859676187) (lf 141304224522429) (lf 50029859676187) (lf 50029859676187)) (node (lf 1387139475112755220) (lf 15704563818) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 12101460469257547055112) (lf 9298167940976811344076)) (node (node (lf 35736342749209) (lf 3195149) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614280873) (lf 14630469649) (lf 136901614280873) (lf 136901614280873)) (lf 6375989319) (lf 9445746396616225063072))) (node (node (node (lf 1286277) (lf 68727060930637) (lf 1286277) (lf 1286277)) (node (lf 10920688686960707141640) (lf 3342661) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 69823350956091) (lf 125356808634426) (lf 69823350956091) (lf 69823350956091)) (lf 972895731106496662)) (node (node (lf 117108525703317) (lf 17248952529) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 3408249) (lf 12819243183) (lf 12819243183)) (node (lf 15235375299) (lf 138554169589866) (lf 15235375299) (lf 15235375299)) (lf 121510733373595)) (node (node (lf 120409073901723) (lf 70927023841393) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107957911) (lf 12080021511) (lf 101717107957911) (lf 101717107957911)) (lf 58829979607107) (lf 69825364451359)) (node (node (lf 123708011454621) (lf 3211543) (lf 123708011454621) (lf 123708011454621)) (node (lf 11584834534455803985946) (lf 92369177608216) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 53331750412361) (lf 15369789637))) (node (node (node (lf 1302663) (lf 139104396091621) (lf 1302663) (lf 1302663)) (node (lf 58827831861283) (lf 3539279) (lf 58827831861283) (lf 58827831861283)) (node (lf 864796144299327662) (lf 12885934144) (lf 864796144299327662) (lf 864796144299327662)) (lf 66526426865737)) (node (node (lf 100615985504407) (lf 712759) (lf 100615985504407) (lf 100615985504407)) (node (lf 62126769446953) (lf 3383707) (lf 62126769446953) (lf 62126769446953)) (lf 125907571876035) (lf 53332555816989)) (node (node (lf 85837127663781805736280084) (lf 70926621089857) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 31339772813337) (lf 15033171975) (lf 31339772813337) (lf 31339772813337)) (lf 1053962173398221003) (lf 53332690018385)) (node (node (lf 12013854883) (lf 3424547) (lf 12013854883) (lf 12013854883)) (node (lf 9224227824150619963546) (lf 98967321215016) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 8265082710607389065360) (lf 2040037)))) (node (node (node (node (lf 73733) (lf 59930564976683) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 3375413) (lf 99517413531813) (lf 99517413531813)) (node (lf 95507501207548606221221916) (lf 117659824472116) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1531274456545656852)) (node (node (lf 1234000593027235859) (lf 132507192090831) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 7315234859) (lf 3440993) (lf 7315234859) (lf 7315234859)) (node (lf 141300197744825) (lf 119861129461846) (lf 141300197744825) (lf 141300197744825)) (lf 136903762026697)) (node (node (lf 101715631349909) (lf 1711438235534458972) (lf 101715631349909) (lf 101715631349909)) (node (lf 12148170915) (lf 12885991488) (lf 12148170915) (lf 12148170915)) (lf 14430052551) (lf 121510733455565)) (node (node (lf 86441664369572614550798358) (lf 3195139) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 101717107974297) (lf 12214255633) (lf 101717107974297) (lf 101717107974297)) (lf 15906513101) (lf 141302345474265))) (node (node (node (lf 40134926082057) (lf 9224444022773874507946) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059377319) (lf 3350935) (lf 100617059377319) (lf 100617059377319)) (node (lf 139101174472861) (lf 125356540198966) (lf 139101174472861) (lf 139101174472861)) (lf 52232641372183)) (node (node (lf 29139004497941) (lf 13577312605488510795824) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218149) (lf 3309933) (lf 15906218149) (lf 15906218149)) (node (lf 1597507) (lf 128657893703776) (lf 1597507) (lf 1597507)) (lf 1558297154291458122)) (node (node (lf 32437673615379) (lf 1153060609606779068) (lf 32437673615379) (lf 32437673615379)) (node (lf 103915996995733) (lf 16644087928) (lf 103915996995733) (lf 103915996995733)) (lf 13490512069) (lf 9298154428528259072156)) (node (node (lf 53328528777241) (lf 3326221) (lf 53328528777241) (lf 53328528777241)) (node (lf 136902151184537) (lf 15301640209) (lf 136902151184537) (lf 136902151184537)) (lf 14027448523) (lf 15369789603))) (node (node (node (lf 1679517) (lf 110016382146554406048989228) (lf 1679517) (lf 1679517)) (node (lf 11342766245) (lf 3342663) (lf 11342766245) (lf 11342766245)) (node (lf 69823350956063) (lf 138550948364346) (lf 69823350956063) (lf 69823350956063)) (lf 53332287348821)) (node (node (lf 7822122132367603810436) (lf 2056419) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 3506553) (lf 16040452267) (lf 16040452267)) (node (lf 55530236715075) (lf 16107159664) (lf 55530236715075) (lf 55530236715075)) (lf 138003676356763)) (node (node (lf 981886983952629915) (lf 70927023808609) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015642841255) (lf 12482723847) (lf 105015642841255) (lf 105015642841255)) (lf 113813212455107) (lf 123710025162959)) (node (node (lf 8265006124671624773776) (lf 3424537) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 138001528627387) (lf 105563317338136) (lf 138001528627387) (lf 138001528627387)) (lf 62128917192781) (lf 15369543845))) (node (node (node (lf 1695903) (lf 139104127590573) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 3375445) (lf 102816082665643) (lf 102816082665643)) (node (lf 860289795624386718) (lf 123158724870216) (lf 860289795624386718) (lf 860289795624386718)) (lf 53332287234073)) (node (node (lf 118209782145171) (lf 1693423836756377656) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751783085) (lf 3506559) (lf 106114751783085) (lf 106114751783085)) (lf 117111747322053) (lf 68725718605901)) (node (node (lf 14832345243) (lf 141304224751841) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023607) (lf 15704342535) (lf 66524816023607) (lf 66524816023607)) (lf 5436448843) (lf 53332555735073)) (node (node (lf 8338730055520019054755) (lf 3211559) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738222026805) (lf 109962437656616) (lf 35738222026805) (lf 35738222026805)) (lf 8855446076609772716176) (lf 1974473))))))
set_option maxRecDepth 524288 in
private def p2474016 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b86058815c9dbf0bdc45e4edd89d6186276dc6ef0f653b664b7891e9daf18440ad4df59bea1f4276ac3ab06d53b4e1fe89409da306e43c44ecf9d2e2ed43448ebe9d9b237c765c2470fe53b264798bb49d8f35f43104ec5921a1c6c49f4ec38386382a6f0cde11cb93b062ba86e29d7f23b45e64ebd8aea1bb275dcb01091a26c64d88a4a9d7317844b788c299ef33dc5564eb787fa3ad61d0831b068d3ace4028b989d63178445d4eaf92f617844614ead91ea2e82755c4e90f9d3aa64c189429d4f1c1c30d4ea58dde136c31c4ea390962482750c84d09da1f3a74fc4eb0c393a763fe8bc89d3702d41a54e99976a3a5e4798bd49d2b25645ea4e919d222e82749c6930d122eb42758bb09d2323d45ea4e8f921e0fca746c8430f9d3a2e0de80bf02213a2600389ff133f2b944cf4e878382270e4e1806e9d0b0a9c15084929d0706ec22c84909d0302fc19a4e7f8186187273ec38b07fe0cca73dc24106dd26d64da804e9cf3248c4d5caed1356288c19a4e778186186a73ac4eb0f9d39ce061899d9afe1f3a4cdc99d133539c65e68e6f91da2f52736c95517a939ae20a896d124539a606183349ccf1f3c732cd7d0c3136be48886091b5d398e13982770d821afc09e81430aae154c6884e61841a396c72fcd710fa139764b2845712a1396e061820d071a0cda536cae314d9112626585950a15111e224805d088d396630186e69b43261472b8d8910f2368272bc93f127a1cd46f540ab8156040a6c4c43f1b1139561d183669c9f393c729c72f10fa24ea727cdab1c9d39460eb87310f61393e49d893d0e623622726cd350ae5221e2d280630e62221a725c5a10a09392665e868f1945391e7238c7f0d1e31ea723c6930d4a3282722c5a10a15390e0488095176a2ef434787b49c7b38e443e887f1c7939065e4896317a938fe71c887b10f238f668f80631c7710fc49f4e39927624f421e8d1e9c6f0e3401f81169c6b32b43448c9c9c6724346718747196d38c630486ed0dc6196c054872702b5347e3938d1e9c5f258c6714e2d88760d226d9cdb3066d38ae3458d989c531d7c3d64dcd830a16946e64e27861e12d2712c23b06d5299e5678a669c471d7c28d86589c4308bc3f94e1f93522a0430e4e1d848e0daa70dcd7315ad386655789ad144a0cda70bc3b91211385617b825c9c2717a42d34e118f7623aa6c7c3af1b1d36a601280211b51383e18e8425068d272e1d7830f0965269e03789a71395383620583d49c1717843c44dd38c12374a704cdd10a75381e1b889089bbb37743104e0595022bac54e4e039bb62992700c91111d537fe28f86569bfb05641fd4dfb887624fa6fccae104b228364d88a0c9bef2b6c5034df59ade2aa26f9c1b31be30b8423d4def9bd2248a6f6cd7f1aa137ae43c8dcc9bd333dc5114de799ee2a0a6dec4691b7937963e98de39b9e28126f0cd6f1535377e17080829bbb2a0c3c58ddb93562a7a6ecc3a11211375e5108a429bab0ecc4844a2195d628826e9c7590ca937465318dcf95d62aaa6e6c87b00c5372e56f89e3954a278a6e4c9ab15b1279e57189e69b8f2b6456d8a449b8b0c8c21583f49b87358429d4dc188760e6c25b4dbf88620fd26dec32306d136ee1a287e29413282424589ad148d36e628180629b6f0c6c1d083689b6b10144914db3944a09646d8c9ad141136be3b1856f0dd936b627c86309b5721fc0314da98e0a18826d3c1ef052536961d1836c9b47149432d4da18e6624ea6cfcaeb15d1367634489089b370094010861c9b33180432b4d97921a1b9a6cac7430ca9364e18d839b06d136463b2865a9b1f0c3c25e4d8d8d0a19526c5c5710dd928a64d88a289b1310f40314d8786360e741b54d85935e2a1a6c1c981121136064bf89089aff18746becaaf159e2a126bdc3371af32a1c6bbcaa5144d35d65318d7395d62a026b8cd27144935be57b8af49adb1bd44914d6b864e359e192801a9457359c58849b3936628aa6b4c39b06d5359e0118021066d35961d389089ac7147c6ad4d61941629a64d78a689abf21b4485893c9abb271452ecad514b9356e30086870cad356621d84bc9aaf0c6c1d0836a9aab102c1994d538b42018a6a8c4eb0fa534d62cb8d349a9f180434486549a9b0b1c13c4d4b94da2b8c5294d3f8b9e34fa6a4c28f107d351e42188249a8b212c4114d43909634ec4118d4195ce2ad657b8ab49a7f0b940414d3d8f8a006a69dc41512b6248269cc28907f534de2cc86ea9a6b166449d4d3391d20f8c3734d3184fe0fda697c7bf11d534b65f480c3184533fe67f80069a5702d430d4d2982b21b9a693c9ad155d349632e865319cd20b641688ea9a471f044754d2193522a0430d4d0f800e083c6874d1f8e4a018a68ec4351a19346e194832b0035346641b883f058216640314d1785c207fa68ac20103fd270e4e189b7809e26864d089b69337266c0034d138f8e15c441e4d11800e343e027899b15c626d2686c87510e6018a685c31d084a0fd2684c8511a0f10544904d058a3e194a681c4eb18fd34062b584d899ff01bc4cf8ae5138533f64e1806e99f704d405a80b299f3247c67bc9ab15d933d626784cb106933ce07d865699e31fbc1b74cef842a0d2a676c0d90c6d33ae6198ce9872a2fe2673cce719d232343348c9099d319cc3318ca099cf3264654865f1985) (ReplayFast.packedGroup 6 0x2b0a7a5c6191afa1f4a7a4c40b1e5f2bb44924ebd9096247a74ac2f7118533e63e78aad99f22ab2749c85109d63a4648f8e419bce1862541cadb1505281e45d8a07159138c619188ea9aef25bc48f8d6b99ee1f4269ecadb1559346e74b8ae9810a26a40388b09169a2ed43048e6f179a2ba44868e410d2e346c32d8d3d11d602ac71887fd1aed34f65da89a9010a182468d865b15d2243403a80551a7a1f0475e4d1b976a39bc5e68e410d262eb432e808515d21c6c5de850f1ad6346c3e087b917922f145e085e11d26210c2998e439ba21f3a6b5c9a9010a2ed43048ae9121a23ac6b58e909c8302145da86091352194c32a8ae9121a3a4407f8d6b1e91277e56d89de9ad739046b584d10dd92ba67378bcd13522f4457489531d2a390a777c98b1ba920ce41986ec95d33a445da8e6f179a021430489a90dde2ba43b887170d1e390c5d886551e2a263407f8eef172a2ea45e8805300a23cbc5ce83a106360d2422589151e9334f44754f2f882a030c1c489ab1e812ba65e88bb51cde2f3404286091352014402a86ef177a1d043448d4f0ca603fc7a48bd517a21a2478a8b95177a2ea40e18ba90c1201cc0388b09169a149469e8d6b003623ac1238915174a11ec6da840508ae0d9c574837115d63cba7a4c6891e2a2e5428783a71212262c5e488031e9219fc5d64f4990061fdc4028bad17822e642f08851007e247c799c53915da299656d8a649dff1a1c7994d1b810a243430489a900e6014c5848b4d00ea015429287e511d6346c77f86ed0aea219c44e883703f60a4275ec01701523af27a1c88d1e7f1f045e24eff80e20144771c0af02b535ae5848b4d1ad53906038805106460c9c0ad4e318c12196c07f890d06460c947188571003535de039807511d60d8c45587f29acf1ee45824b49802e1494081865a960b0c6c4754a4b89d61882503caeb1e8520b605483f4810b26a404a809100a201546bb80850e721cfc79d8e70810b0214738410d841a0cda042cbd51e921cac5de8f3f17822ee45a48085160a1bbc3a3810d121e242c5d28bc50ffa2f247208843111a200c5d685e111762b245758a8d156e0cee7318824821b3d243958bbd1ace3cfc6bb86ef1d3a04345d48909074e3ab2086c96317721d1c5e0882d07fa3ab46ec8909173a0dc41d683ab172a2e640e182f7041a124c5228a4b15b629345038a23154e097419d810d0f0920b6456805300aa24f442088851e96113c22d84571dfe2e845d28ee3064620b41f94f4b92c624241b88803100a2eb45cc82f71d5e2b345678a4711e623d42488bb51742070c78a8b949acf3d246bb89a912522f5474b8d6717692aae3338aaa9acf2c245a686011a9e194c47a8ba10a4a1f9407f8d669e933a6430089a9012a35dc048805100aa1cf43da895317a23cfc5e086ef1cde2f344c4898d1a9e2f245ea865310a2247c5768adb155a1804029805116122d3447a87d10f9e2e8410084db0a4a03ec07f8637003634f406e8325048e23ac1d0834706ce0f7c2254f478f76244c4754f458d0623fa7a1cae9123d3d0620a89229dff113c22d84571dfd3cfe3fb8e709e7b2b3c5664f3b92fe1ed279cc5e10a653cde18e88ea9c37386c30c4f35864223aa767c6010ca535de4d48ecf0ee21e7c74b8e431ce12a1e5438d7706693566049809107663562309c0150032184a4e2c9c500dd3b3e02880550e723b3c5ea4ad9838625e43c28ad911fd2a8e5528aa29e6718046824f31908a247a797ca4309193cb600b81591d793cae42187d09a8335044124f2991d215c468983ef0dd93c9e048808f07721a8c7884f25869a3c8e10087d0935b102c49149a9935226b403a80710eda1c5c3b74f219082237278fcaf314520cca57acaf515ee2b1a78ec31d07e93c6e4018bac9e23036409949a99e222f445ea89ad0e861bbc47688f5179a2e843448803175a3c545ca89a90f2237644848b9d06e20e9c1d587fd0fee2ea45cc8bc91782256c17b803f1a1208345798f19941a09724d4cbbd0cfe1ff44d44f179b3e2a724d4cbd517a22ef44ac8bc90bc21e0454e89a915d2247c4288efa9e2b024404780fb1e270eb40984f11935a01d403887210e561daa6b3cd6711d53c3e4ba85e10cfa1e02786c32307e53c1605a8f04935f26bc5514f0b81ce195a784c0d306993c1e07d8e2a9e0b136c31b4efd841a1f424d6cbd5135a3bf45e44f03841a1f4a780c6971c2d3bfe5d28ba106460fd277ec8ed15031ff45e649ad935a2ef45ea8bb10e861bbc5408bad10063afa540c9630ce23b1c54e89a9150223b45e6861909d63bee3fb8bc09df321043e74d5d9aba01ba77bc6751deb070c3c24eed81860cda763c671155717843c049ad97aa3bb45d886ef0f1a1e447378bcd1212200c5d687fd179220145cc87f7178226b44208843178a242c49e83fd06e22aac557c20d066635c46a849ad86e23b1c5d4896505ee26b41068aab973a376475649ad89d61f545558aaf135226b45028ac9150a097446185310c313b1e27583b3077e2e745ca820d018619e476387d49de703ec1d281309de303ec0984eef80a22c2407d80ff01bd3bb674c805500a21d043ac873e935f3abc4d78ad09bb72a743c24d3d969a2c243e18d3c95b3376c56c4eeb841a0cea774c03f041a3852773c2f704b53b9605a80c306922e72771c07100a2)) (q (ReplayFast.packedGroup 6 0x2d461c38b4d841a0cca5a5c45106f6122a5a4c57109b12d0e41a82b5107d2cb60e1839309252c6e1588224960f261c7274b038c162d2257bc9151e592bae4868e3e95cb25c4684401b9676006a571cb2915c52b6e5938ada95ab2c7c56a4acf962e2b3a562cb4315892a965978aa495332cfc54c4a91968e2a42546cb3715192a2e5918a8a94ef2c4c53b4a75961629d2539cb3314e529be5878a6e94a32c6c5284a4f965a293a526c90f1b7d28fe2348dc4947b2c245264315960e28fa01bc027006d007600e8a3c845700ac115408385a60c52023c027008d010e0138042808b009c02240138026020a008c0110105003e007808280372e1400d4ae396e2006a56dcb6d00352b565b2801a959f2d7400d4ac5971a006a552cb7900352a665c4801a95232e4400d4a8d9702006a545cb69003529de5ac801a94eb2d4400d4a7396fa006a537cb55003529465b0801a949f2dd400d4a4d969a006a51fcb4b003501e603c801a80ef01dc00d403d807a006a01dc03b003500de01b801a947b2c0c00d407b80f6006a01cc0390035013e51f804e800f28fc003406f953201ba4ddcac51375269656289a493472b544d149f995aa27e24e8cad513a128d65728a6e94232b945084a2d95c628f2507cae3141d27f657189fc93ab2b8c4ea49cd95b627324e3cadb138d131e57584c683d72bac0f5409f95d6027a50bcaeb151928565758a2c937f2bdc4df49f795ee2a2a156ca4d0559067e526819e93eb293451a49e5949a27920bbcaa502ed27b65528a9093932b3c4e445bd94ee16f24f5ca730b79273e53a85bc898f293c26349cd94a2131a156ca170559272650a82ac83d727d40f549c793ee07aa0cfc9ed033d05de4f58176813f273c04f49bf939a027a037c9c900dd26ee4e3806e809f26fc02749b99372013a4d2c9bb009d001e4d280069347268c0034d498f92244c6a448839226220a6bbc8511aed37360488dcc9693004c5a44f2d8c223cb271fc9851c7d3e560c38f949e5324447944e8b87123a2a7bbc03d1eed3e161928f849ecf0e947b34dbf863a36fa728c9871ca137164878dc481df00c407742fd81160bf217dc08b05f5071604481c4839302240e441c78112071a063c021018d032601080c88427008c109421180460842078c03101e108d60198234846f00cc11b4517806a145a28ac0350a2913be01284ee89e3009427845e3811a178a2f3c08d0bcd179604685e49a67238c699422b856208aa7f9c9811f713fc61d98e0e862b024c18a4d599302356278ac6971e29392e0168e4a9c8b00b47224e2f92ea38ba055c039015517f604a85fc8a5300f42944509805a1422023c037008d17fe04a85fe8bef02542fb45fb812a17ea2fcc0950bf1037601480dc81c300a407040df8052037a071c02901c50c4e04983128623024c188431781260c5a18cc0930631076e04881da83c302440f04043806e010a022c0370089353614d8d4c83bb02440ee4d3f807a34fa081c0390205041601c8104820f00e4083424b8076092a084c03902111416016850481cb00a4072422d805608b20efc09103bd344e4888d128a1700b42854507805a141a286c02d0a19089e0158226845300ac1144225805608927d2c0911f493ed60148fb49ea316547a84fef9eca32ea224c02d08910c5615783149fdb070c1c4848c9fd7062c3a08fe980c211327f3c56f0dc53f9629387f29fc707643db4fe18f661eb40ec86ae9f73243c7dc4fdf8ade1f0445388349fbb1f043f94abb959e2aea7edc8310dd5288e56d8a22956f2bac55b4fd982f212da7ebc8f5186d3f560d683f49fa717cc3d94dcd927a373449f486b90d221ac0314fd1850e0fca7e7c5270ba527064e0806e9f9b0ad41494fcb89663f260da878a9f8f14e429d84c109e13f16385841d12453f0e05f841d066926f60278a9913793f0642289209f7f1bd46474fbd8f122b365668acf15413e667cc88ba9343075c25c499f933e001a17cc2f9009e268450d4a5595aa29527ddc0b506693ee6215893c9f6f210c64a4fb5814605ec071422b83de08aa0fbc1f703ea0fca7d9c6f5123d3ec615883f29f5f30dc47a8c9c9f5b238432a4fab9ba61954306815c9f530a3c1f9482d865620b27d3c60911d53e960d0817903b93e8e3778f309f430c8c7c84f9f8a42194a7cec56d09b13e6e45e8f9992423e5e6cf8ac891070fec1f9817d1a312206440806111053e564708189128224fc4668f8294b32b8c52c4f93922220da7c8c24106cd3e3e23083d49f1b3e2c47a88f719593e2e61c88f318913e2661888f718a13e1e47788f118713e16123836e9f07017c02e88849f03180c390893f1cb23dfe37182c102fa34d40314479835e06cc6a7447788f201f423b4f7d95da2a7c385892302da1e127bdc2f708ae122a7bcc1130222070c603803f18fd3b8619188eb07e60fe423a8ee09eef11d469f4f758e6a1ccc0314f738e5e1cc40314f71895212641b34f6f80be01842224f6d836611ea7b5c65f0c313da61a58347030e037a7b3c47101ee0da27b2c91518c13d8e62c840518dd3d864b98f409ccf19c47334f5f9aea14da6efc03b1bbd3d76014802d0c6d3d6e3388edc9eb3180434486349eaf06bc32d4f5582fa1baa4e0cae313813d4e6b883329ea3132c2ba4f4f8052061c6f54f4d805200b431c4ac395c6) (ReplayFast.packedGroup 6 0x16243c2515984921fca8abc4db219d45560bd80a301b9454e50a8a42a16700fc29c90b30a7541a601a802f20d22d9a8a8c86d1281453e2878538a29b080c19b514b90da1f8a740c4091d0145262068921053e0f4a8a3c89520f1451622b913ea287164c2fb51418c12440a89fc405227b070c246513b973a003c009801114ed3efe3828fbea2730e9484a513787aa0cd45118a2e8e231c444d28a94a26b0044537513380222a62894cc4522522fc2898ca1507a944be5788aa30f0942663849098a25b33dc490512b8bae1e22894c7430e9642a465451278d121a8c5f2512581f604ba891ca2713c6044a890c5010c61447e1018d10a23b13f4318511b818a0ce288cc6090d2e429a88bc0bd0c354456613888d1851444e0608116a2231bbc1fe893ea21f243449f893d10fe347a4e2ccc1111a32fa04ec09d01e11dfe51389e31b0a289453380c30cea00fc2758edd1c6e1dfc29d44e1938233f44e289a3136a430c270510d83ea0a426cac0e71b29442e8718d0d1c7143761ff90dca21331dc2288c48a20f2a1c30d5105864a0c9c548510381f637fa880c60921fe091c32d876321a537fe34a8dfea1ff091c29390d2a1fb021c045825ca1f7270467e89b5218613b431044e189c2186287cc4db0fc538e64868e38a1ef2a7476350f597422e5478a8bb4a1e7197c30d50f189d61f52877cca721db223465250eb966621b443b8b37111a2cea874cccb111a3322873cc6f111a31c2870c90d127a24ec870843d0dde289c68f8d850012002c0068b29162e0e9c484865d0d2e1a4c5858a8b0186292a872c6971615438e48687271c754386486893d12760ff421e8d1b066a347c06190df96522c2c862c3bf218943760618fed21b7375c19a50d987fe06ec24650d7881243560628334a1a7004c007803a8b0b20942c28826a1a31eec43887e2a19f00fc29d50cd90a6177c45d50cb841a1f527c0c04f152e1c527bfc90d127e24ec7bf86e69eab343449e4f4d921a1c8449f893b0582180c7a68f811eaa21b443e806302fa061c3758639219317247a84f55921a1c8449f893b0582180c7a68f811eaa061c0318d350dd6028c8044f558582180c3908f4d121a18d431c869f0b46141c03184cb1ea9431e15e8224a18b1a5c48450c38e0e1c0c4db50c1818635ec85a50bf8e06426285ecec717dd42ee3fb8c6ca173178433f8780a16f03ec09650b58cea39da859c4c10a2d42c642190af8bc2223445d50ad9b9e28843e98f05066d42ae05a8636a153180434590a781f61952852c5d511b9428e0dc89c114a542863458630a13f080473e509d8de6426284dc0fb01b942662ed8780a12f0bdc245509581f60da2203c40721270824199509184ba096c0f28236a11f0bdc5964e4d921621b47268f751275423663183a71869422e66985e11905393643f87bb121624f415e82b30fc620dc41e84fd0b963932844ce050c31421e5178a8f1cc60f4a842d0851922198463f50858cbe199c63c508393622c02840c2f7070e122a83fc2f71d5d41f630284fd09b141ee2e085f6a0f30bb4460507788ca118c4e149c9841610041788273139141d63519073875a2422838c1431a2141be3519060a0db27444dc506b968e2f5466c906518ed41a62f08538a0cf02340448788a0cb242c82987350e663434831cd8912792ee65dc8013001e00445275061877e242219dc9f7156a0cea82fc8f3183d417664e905b91e6323282cc8f3193d415e668905591e6328a4e4c84f1391414e485893b127e10fc6865051845e096a827cd3509b2168c2d0893aa09b210449d504b838a26944f950498e0613b430c504795062a3a1bcc37907060e3c60a437997ee0de45fc504587fe2d423a9d045208e32bc3a98ca0a08f1d1c3a58c9ea08b331c6568745197538ce7198cc2a0870a0441d504199861bd465b503fa032134c32b503d88a21014245503b851e220a81cc5df0bb2270a81bca9911e22b3a81ac0db08720d22819cc41109630fa818c8ed205f23c4624502d873200fc12e502b998e1bd465d5029834e0772813c5030fc5409616f82e303fd408e12287f2a0430a3c4358836a03f02042e4901d907e2d0c148501b8b9a172426c5019807a00e432b50178362041a80ac8f517b5404e2e185fca023070c3c3500f997e1bd4659500d88ae11846195007a00e402e66c884b19a140260d6815aa00f1f3c668500590961f3a801c8f5186140063e78a729c7f38fc669884b19953ffe2f0803f0a711d9e3b385d10ed606c43f486569ffb01f43b647698f920c7c47547678ed201fc3b34ffb80f601dc3b64ff98c0a1f1c4754ff7836204127facff51fee19f43418be89fef31fc3408be09feb330c5f8867f190d2e0627a854c8cd319a45c04f2d863e23ac0f983469c9f0d241a7831f044d011e04780469c7f21144288cc89b8b30fc5b28c148cd319a4650866f17d136fe31b81890c613426190860711d52e4607f83688cd319a43408be4971b2a943348ae29713132c27c8b6c96c300541908b60970b26b448f8851184915063f98541102d2e066618ca90cd62fc25bec40b10a22d946f4892096f30cb401c803b06d92dd602f815a96e300f401d87f296db20d45a18888963707bc58d4b6997b20eb460a4b65841a35525b0c0d316bb0d2c1a482bd044d2d6630185710ad21b2c5aac5070c61))) (q (q (ReplayFast.packedGroup 6 0x210449d893d0e7249a41a890e08a632c7c8728531255f1ff459d50e5a4e20dc41c490e5121114c64018b2324e2499c59384eb0012002c0068b17158a238c29892a914ea030c33c92ad0f9e210449d893d0dde0ff4543ca870c414ab64718ab115663614514833522221882955c6ef127d4aa634b92a187822422298cb1f10062c8c9389267164e13ac004800b001a2c5c56288e314de083417b927915622acc6e78d85141a28a4564825d06660ff449f893d0dde210430c853111864a6e4b28b46a4f308346a84b17801a002c0048b172353200c5454b17a5422c5c9389267164e015c0148027001a002c00487f7166649e44a98903254e2cbc38286712536030c5858133025e06d40d181df1316006c42885e12352247a953c953001a002c004898d13122c7c00d88511a0e4a9657692a3900a48f45375279a4e2499c59387f7166613ac9508b170c7a00340058009121249e420a8ad521be0ef4061867914de4a6c106891d1c321f5293cd27124ce2c9c3fb8b3309d62c5c006800b001249e400d8851100a29bc7a9c20d1ea6432a950cb1724e2499c593800d0016002432e86930d2e1a3c5918a75165e030c382929b253f1fdc599529b89d618845448a29066e083494c4b17a53e0dc4938929b1616449458b837525314496014802722494a7e938800d0016002434b929d94ea4a6e1c69299900a2c3a94bc7b312021eba891d123066d4a56404927916654a4e17b8b4aa52313ac4ce528f841a0bdc8e88a4509154a36099812f0346077a945c1c31cee4a267028784a50f13ac942c20d1e954a0e1af87f2a5031fcc93fc8030a5149f62758f4aa4f7214400d5279801a002c0048813102229bc5578b22a4ef13b42728d10a4eb2c5c47a8b46a4e723cc5945271965249be4798b46a4db1724375526b863a2942934c00b001210ec215832ca4cf23a43448f5ca4cb04a4931c1a703bd49864bd8aaaa3af1a148eb525f841e1f4292ec87110de018a92dc3b924b303641a452578882110c0314d53927a24ec22084431aa5495621984351eea018c2d1893aa4a73d34390893f127610cc21a85a300c5494637890b4a49f0544375524d950e1872925c2b507f149261068c12a48f0fd415983faa48b18dc64e524383421eba920cf1d07f20b747e6523f85ee230291ec20d23a148ee44687cf24733b7c91bcdcf159148d620c81bd09251626490891f0832105c2c491ca96b3244430191f10e2e45543738b590dd548ce4b28e5d15ea3b7a8fdc72b127624fc16091fb00c6167c3d687b7094e48c60d381daa3f7060c0c391faa45f2ef4008800f1549343e1038d0e8837106c42e8920a45b0e841b3419d806a26dc0ce522b88161bec8834d799af2186a914c3b11c1d489e0d481028b6f1f0c3e28a8c833b16dc0ce8cfca44b02dc19a522389be34426dcc6350c6e062c6dc52218fba1f7c2d3501d91c6239c80e521f8022004c01c521d83b204ca90dc029005a18ea714c5ed1c51486634d8d64a42f0234043853b1755485626d91a2a42717cc3db521183b20e94099520f81420372906c983127d482e0f3829d04f548264c6906ea40f26346b2520590a222ea85bc1d9216d480e57389f70d7d48064fa8af2a3ff050c09e80c6a16f0e9485b51fd871239a28fdc97f0e5618ec3db87b10b86166c2a385f8a3f30b0422251f79eb218dc39491f58a7e47ce2648506a3e3180c38b8634a3df1cc449f51ed8f621edc2e185f89e57083479551eb871a3bb28e9d0530e62474a8f4c7610ebe434a8f3c02f00662dec8f2c20d04b1478e046808b118136ae43e8daaa3c343f41068bbea3bf06440e451dd83021eda8e8cd3d0fa1471e8e387bb10da00ac01687e2935326a48e851db805200b4593872b0c7526a6048809513521eda8ecc72b23af180431a4ef383b21a4477951d5959222ea8e9d0531eaa10f47b951d1812202543da4f5592163d528e7c90d1c79473612e825905920bf28e5c5e3009e29f28e4c6c70d7e050c09e86f91a21446e204911aa38f242c6af843f160d47164708634a3870e3c1c38c72a3830ffc84b51bf8c024482682c68d1a0942ce33f90b2a2fb1c2c2078922a133178433f90b921321e24385917ca37b13c452a89b8a3770bcc46151b9953e3df484c89b4a36f103442c8920a36b1e0478b891ea3671bbc76951b18726070c24851af8c6246b626591ab8b2a141a89ec457227946a678b878aa34f177c2c788baa1f3080487c51a5838205cc3c251a3816a18e28d0c6010d0e18c28cfc9b914aa3f1a8cec68b0c69466e30187210c6945464859150a333215c45d51978fc6203428251959bd226b28c9c38d1cd1464630086030ea5463e2808636a31b0bcc42c88bca2f7353c7ac80a122f5462e37a9189935a3c5c3c05039811a40e286ec38921b9461e01f91869e2703ec34b8f12a30f433c29c84dd0a2d46164fb8a9aa3070e347408407136d460622b908187fe42028bfc789213a45f60dc89c2a2f71a243018f590c62455406e84c91cb21b9402f89110b8e15d28aed15d0dc545e63f18b1b107945de3089175864e23aa8b9c5e1219d458e37b9162a2e3115c8b7c3ff1fd945b62e6876aa2d7199c2f08aab02de1e228b4c5dd108e22ea8b3c32522cb1f244755163827a1b028b0c03f0a6d457e8aa86eaa2bb06b437549f3838a26ec4f9515b8f12) (ReplayFast.packedGroup 6 0x20043fe83c8a66300340058009149649d456a83a721d52c3e98b8b3314964a7493a800d001600245878ad5074e0e8c54c8a6f1af723fc56b8a211cb52c3e061931716664a74587820d1af6030c998861ca66713ac6bf9278a6634c5c5998b0f0902292c197810b049a0f240068009001613ac8d44b0f961e0034005800924ea292c1d590eaa65b00b401486ef0c714cae3b286549cd7003400580090dde1cac735532785e2082c12a530b95ba4b1e79e8edea1cb04041b74a4b949643944018b3e9497292c99548d9896e12cc46c8990a43b1a7490e4a4b9646292c94e800d0016002494c92a5265a2b6a952cb2f262e2ccc0058009001a00ac53b84eb100a29bc10692a515622acc6c28a290c321bbc3788705149e2b144868981261624fa952d31724f22cca94cd3171666002c004800d005629dc5919275258e263453a9219164e13ac0618d7f001a0024005802b14ee49d44c69219164e4c5c599927925314a563828e92a4e7137c3e9511191de2a62826c1c30221292e006800b001243ac98b8b33265e2c9c58f929d001a002c004802b14ee292c597904d158a25fc48486a90d4a29d459180c309d618745428db10ffa006c7749298a09b4a7458f932f164e002c004800d005629dc20a904d252a2cea826d31716660034005800910a24a945724a4b968e002c004800d005629dc93a932f164e2c7c0879331158a49cc484932714ea41341b4844f23520024006800b262e2ccc86e8a51121e070c0618a4b1c6e4a62525c0c313ba277c6b98a45149644447f6504d8386030c98b8b33253a0034005800901ce04444ee89df1b9e35cc52288f322e22b8c5288693121e2c8c2758a4b0dde41343e7405780ae00a4013928ca4e749cc006800b00124cc4562897d003600ac53b9275265e2c9c58f929d021e4c9453a80c303864ccc54f8aa713be26c408880e706d2113c24882f725314cce58f800d0012002c9928a7503864cc4562897d00364cd499b93330f114cde0878009001600349988ac5265e2c9c3788a4f0c122434475874312021f943295335801a002c004878b266717848d4533180160024006802b14ee4cbc5938b1f253a23cc571932525c229d2997d32b265b2d1c96e9272a657002c004800d21d539ae7358ac4a65349d46b2898125a94c969929274a53b0dc4006800b0012439459f802b14ee4a745a390e5167e0dc4993d275001a002c00488f315c64c9634b91248057043c014802b06954c8e37193218ba220d298fc3a501f636f298ec0fb0d22374a98dc955168d4c6603e8104a62f43943fb8b3ea62b0bdc20a8f9aa627122c49093119b3e290a987c8ef16514c361d281d909654c2e1fe8332a61334ec5a3514b8f76452a2d6c5ad0bcd4c1e26e8d10a60b10c41a6530392ce2d1a980c6fb12454bfe37d861aa1270bdc2f088c08823104484952fd88220ccc97dc2a109154be64b987051359498e09592630ca94bde14683fa93af26dc4eb52f59486367c7a052f385ca11f2978c6ef0f614bbe4858d22a5db10544ad848aa5d70a4c1fc511f8412447a86ac41321a94ba64878940a5cf068c08452e5963e25845a352e383ca3442970c41501861c1433a9106a5bf278c52452dd8d123d7296dc90f127d3a7e33c8e9e949719e452552d9841a397c19b477f81861dfa96bc20d1aed4b5602b802d0052016c31b921b0c061cf2963c6a9258d26ae4d58920a5a722346a352d184961fca967c89713814b3604d8144a59700b401487212593180c31c4a39934a28e2713c9851c4d476e004800d00162b6c34e91da9ebb18047ae52c7877e4872962c00d0016002456d869b23b54b0e386891ea43b00a4013921ca5831aa490e52bf869612541a6441f934a28e420f52bd818648aa95dc10f005200ac21d834ca57310941f952b785b20c4a86cc45521b14ad63a28aaaa56712440b6848aa5630f8414852618e8a4982956c987127d4a7e11f846f06d949c64ae8b468f3b1e740955269959e115c1918a50a4cf0a3441b410f801a002c004810f21d72a64872c8ed168d3be60d981ad07ed2c5e3478b09931a3752087c10f16260c6c93a410fa4e200340058009162e2b14087898112fe2c2458586971206015c0148027026604bc6cac0f903bd2c2608789010012002c00691a91b2a0024005800d162e2b14087897f165e49c49338b270cea260458f81c301860e245a3897d0036254c473805b005613ac2f08b331612465c568884121d622ea6cac0090016003458b8ac5021e25fc597927124ce2c9c33a8981163e070c0618389168e25f400d895311ce016c0158803164617846ca8b33232e2104875890111762c245684d95821e24046ca477f841a1dfc19b4d95a4e2499c59380090016003458b8ac5021e25fc59786750186260458f81c312a625f400d838910062c8c2f08ddd0dde238c5848ab1144e0cd41fe8ef912812c2647489e3154604446ca8788821f043c94f45318dde186a087c80316460024005800d162e2b149389267164e18f447184eb0a62437c061867916120dc41c68909161e1a3c4098b2f0036043c377893b10822672087c5e10cf218845428d7314ce2a7429d810f0f1643864b18b469613200c591927124ce2c9c31e853121be19e406184eb0012002c0068b17158a238c584805700b64ab46a8820d161e0ef4484868f0f9e)) (q (ReplayFast.packedGroup 6 0x3ba64718187120224fa5bcc2c111d222147c184ff0c6218e4350833f867e0372527c009007200f45278a8b1ab62b8c88891a9149f00242548a3d1266238c49c8e5700361cac5528721149e1bbc4208b7915c61d14774906392c62a42774c0090cce1784473803b007a1e045508f3d21c222ea5bccb79165d12a659784a90e562a9439990df003628f48318ad516f225ec7748ae296f300244748b789dd30024254873500ee1cac51e873320c6077c56a8aa500f6437c2fd8721149e1bbc00d8039007a00dc3a290eb15163ba434f881514de0bdc0958a75038619ac3c28aa7136246c48ca8a90a0c70024471898120c543ae00484a90e42293c3958aa50e8a1bbc86f801b11ce00ec01e8a3d0bc22aac5508f3d0fe61fdc402888b118222ec5398a6f10860bdc5468ad513024192254c00921be238c4748039007a24ec4a084a9165e25fc54890eb2249476e15992b0a1d70024474807700f626643b68b798d124062254c00908761264254842b16f1437e47190df21d624ea8e9c17d02b5465622d9268a1bf002403d872121be23a403b8039007a2a443b591258cb623cc57150eb92fa2cba870c88b0fe5437e4718f5d8e56260c49d4ee983121ce4317862b0a9934461588290964f00245934d0f830212ca5c6c43b093a06140c0893f168f238c1a44b3f830a077259dc17f02b92cce0c0834896272c4c597ca99165323b45484b2791162dc2591c349069a0edc1134b1f91ee2b8a589c009152200e401d8d5711ea2b3a016c00900592c2e1ce822694ef1d2c3c0405989da1394687402d930e474a015c20b040a3442013c3a308d23e82006c9630035002693780088017030c9994009804e0034005800915c600b4597802b158a25645a3402b801200340058ae3005a2cbc013802b26062c7a015c009001a002c571802d165e009c0158a9912be2d1a015c00b0012003495d8a7715c6016459d802d0056009c4a9927525ba0e9c593881121be204c59192a5071a29ba02cc02d165e4384013402d801600240069275004e254c02c801b16162cfc3478d65005a2c7a585d271004d292e080836880b30034004800b21d60034004800b24ea016456a802b10220e9c94c4059804e2d1c4b087fd167d015e1068e188057009c93a800d0016002432e802b1616015c54c805915c644941d292e480b30034005800900ae2a640158b0b004e18f43318b8d15b6476c562896d12d22b547748b3a80af00ac585865d004e254c839927480571974013895324ea0034005800900562c9c33c867b15162cfc408802d1aca2b52016c00d0016002400d929b004d00ae013895324ea0034005800900ae292c562802b167e4b7490c8b29163e19b44b88a8b10222cea015c0090016003402b8ac52636009e93a800d0016002402c865d004e2c4c01583a1073e2a6453a867b0cde2b6c7ae8ae28057009c0158b128053263490c402780b2197493a802d0052009c006800b001246545998a990cee19ec339866315162c2c5978ae301f604ac28f86590f361532599d19500b2486c5998b2ea43749d4006800b001219d432f8b0b15c60eb49924b3380b2197490d9317166600340058009121225fc9538ac4a437465402c9275001a002c00483ad14ea19e48d451958012002c006932f15b53ba65259275001a002c004898f24322a643378b0b074a4872525c0570cba4b5202bc65d2436003400580090e563d745c68b291496015c59f4e6ba32a3552525c65d001a002c0048b8d26522cfa02bc65d24ea2cbc3358b0b075a015a02cd275001a002c0048a4b00b22c2c1d690ea961f244c3e088a924cd0166525927500b22c4c006800b00120e84875452f94f6043e01f90cf0b5a14da02dc85d082e248202cc009001a002c94e933100b237dc6e4805b11fe2a6202dc009001a002c98b8b33100a29bc3fe801b1dd246a202cd33100b22914004800d00162c3c56d810b25462b1493a810f0f82242c4758601165214bc02d8e6b06de113c7f68b2f258a4442735c009001600340858b0f25462b14240832f149649d412083c9266e4aba02dc009001a002c5878adb021e042c9518ac512161f04475860116524b2c02d810500fe15cc4778b3f266e2cec433889d106914be004800d00162c3c56d810f02164a8c562890b0f8223ac3008b29153e0ff42979110966f06a4082452f801200340058adb021e242c3e088eb0c022ca49658a4f14964b1459b4059953e0024006800b161e2b6c085933125462b149658a4f149614bc1fe83ff14a2243c02c92dd258a2ca459bcb2f0e8a070c3c286ef2436241449f40598012002c006810b161e2b6c9518ac5121e2bb4240832f14964c5c02c805b15320f2459b8801110a266449e4b37a62e016402d8e6b128224fc4c188848a5f4c5c5998b3715da2914004800d00162c3c56d810b26624a8c5628481065e292c94e80292612006c99b8a99079223fc56b8adf1b9e278c746852f165e39ac8eb930e8a5f49d41208a9f148a0024006800b161e2b6c94e810f03863fb4227836f01ce23bc403811515c62c8c2978601265a1e2a99bc00d0016002440292c514de423c5975309a6621ff40858481065e292c40083c8a54712041978a4b266e4a8c5769308a547292c1978481266e0034005800921d64c5c599800d001600249515337a62e2ccc4288b3b266b) (ReplayFast.packedGroup 6 0x212c75187d107fa08041a34ba1810a2ef4039807100ea244c48a8bc517721bd475e4ae983da089a4d4c85513690b4630688ea812b219c49d4085810a2eb47378803179902167388bd51d5a3a5c5d08ba526f24d545ea84570122021404a8ae917621a6c3d7874313122f249ad8bd1080a26a41a8880521ea2e64759803f05ee122c5228a43148237dc50a8d6f04b609744a882d1111a42441e989ff1422482a5d0cba117a93a6634e8f1097433a645748bb111da2f3404292a309b618049aa898917924d6c5e893791352023c47a8ba11c6220144898b99178a211491d8efaa6f34d545d4898d1ce12e2627e8b889cdb00540ad49a995d22ec49ad8bd112a626a434d8e6c810b2ba45d8871701094dde38684e70c312ba65ea8ebf17aa2ba408588f51d2e43d26a9c9131e390bbe1778d52a6eb216417a88bc9cdb39b45e6537393ca044a9b8c47d03ea0fea9b7cd5708f92ba674b8ae8a6db183c4754eb387263aca9b5c3a31f214da63088159122a1b9a9b3c21d06994cfe01f83931c292ba65ca935b17a20254048807300e201d45da8ae91cde2f3434787af0eb22ee437d933f1df54d967a08de79bce4bfa99fd35b17a24cfc4c48bc912a6200c5d686791d254d8e2028920a6c323a4306935f81be0d329aec417091516be2d785bb11754d6e9aa897f1ce14d662b886e2a6ab4d547385357852220fa9aac9a90d1e3a62130c7f304c2205a9a9c34b014237aa9a8c1b90f094d3e0ac83f89e87212c3e8408f811e39c2748ca7b0bc933e64288cf8978321147484a818df6247a047cbc11d3a3a640478a810d261a243478bad17622ef43e08bc510863d0a047cd1b11ca01540478bb10c62133c3dc934d9006141a5e0c7b917814d0e40885069e7f1dac32a408f9d3a1ee45e08a811e7e023c5d69343177a3d0e9a28f4317a94d2e3828f30a6874d0c3dc8bc11e7e023c5d687c1178a13ac540898d17522f5491d8eb2811f015430a87b9011e4d26267850a811f025404787e50a993cfe3dc8bc110863cfa9a3c1590dd54d0e3dc87fd1a36237c9a18bd11276014c02a87c111094d162f084eb117648dc3e7534397aa1ff45e48f43178226a45de8d1b1502239402a88510f821f0c4018bc50a0e2eb431885e1176222ec91b92a6a67b133c2834a818f82254c99e8bd111be346c49d805300aa2a043dc8884a683133c5944a819cde2a0299fc68f13514cf65ea895312aa25645e68bbd13521a3c764533b83ee092a99cc41513554cde099813101420422998c0d90c69369e43784fb106a173c26c4d0b88d20e6c02e932f02f6060468583f10966244c1698da7068d4cbe1cd8348a65b0c7418d8c332653101461852538ff6494a72fc20d1cbe4112992c431063a0fca98dc843104546ae67a91aaa62f26c4245530f8312392c984c01701bd2d2e2288b4b2607454c1e952e592260a3c41e52cb86960d1c0c392caa5bb0c741a392d5885a10bc03152cb8582018a68bc7c910520afc68b8882a58b0ca41958acea577247c4918857081e26d2958c2e508fe01fc45552af92e23e6a953c8431ce94a8e30092a2a54b1efc3f152a38d1218c294ec5a50316018a94dc31d24b14a664b78b7ca4eb1b8c3728915034205e40ad527191461d7c2e9526da4da243c3988e571b1249be219893ca4db243c49f893b086a3622935c90b149e110c49f5269927e250c47088e30c721f841a64eab9a7a1f4a516c85b1d55119e2338a2d1369499e5d08011001e004c567525d9dfe358c0d88102a4af1c5c8eb525592da31d44b08ce492db25544b68c76a4a72004444521f8bea263c3db521d804a008c3ea485f809e2b0442f4e219116388290dc0d301b6057290cc60324da3962056c0ad1fed47ee5ca80110026003c53a51e983821c1c3c251cf91d20d9c1b581af020946a60c380dca32b152472551258696029c6f54d5385ea270a004c0091aa544460049252a21f002492a510b8012495a880c00923d143fe004921e9b5700246d550eb801249727aac0091ea9419600490649b7300246dc50e1801247ea7bfc0091efd437e004910ea1a700248854e39801238e2829c00921fd40fe00490d2a077002488050218012414a726c0091c99406600490209ff7002481d4079801201e27bac0091ff501de00480768073002401c407b801201ea01dc00900753dce0049018807b002401e4b7180122dc27b4c009207d37360048dcc9dd300247ba4e5780123dca441c009110538f600491ce90d700244354deb80123da26d0c0091cad221e00488869b1300246f54d1f8012368268ec0091c792c1e0048b069a3300246c44aeb80122baa686c0091a3d018e004806296f3002468c4a4f8012343251ec0091a3912a60c5817f07ed0cfe51e8ee9149e12a447188e9165e1a7c3518901165224fc31c8187067d2ca62d18506947b00247748a4f0952210447188e9147a18d431885a30a0e2ca46f58d0d00362de449f8b2f001223a480c8ae311ce01dc01c8037130225fc40a890315aa077c5488aa514de04c4593874b246649ac06e4b29895223a452786310b463ba428384db0c6a29cc42088e301ae061c53a893f12a6233400d87cf156626c45948a99130225fc40a8ad515222a9453782f7232a46c2774ca4f095223a477487db0c613ba60048a4f11d22ca454c84a9147a36ac77487db0c71)))) (q (q (q (ReplayFast.packedGroup 6 0x44007801314a14f7e41a883b0f920b7414853dd80a21c94393910b1ea94f6e028926b12754f6692a8ce0a7af312c4b08c5ca7ab171c2688572a7a700642b68292a7a303fc1b753cf80fa020429493cd802e04129cdc1a92735234e3d888d30f5d49c629385ed24e14f2e0c081daa79305441fc53c7850e20da9e2cc2b11da30ba17ac41705ea122a9e1c5dd09d214ca966c9f904251b160ec87b483331b1435f819925994f063c984b8a77f1d7c3b0913aa77b06bc05951438b7e450a9ddc6611d254ee62fc87aca76f30549dac8f5185d4ece1578310a76323d460a4f5f80a21e6c0eb886b11b93a8611f8e549a9b06ec81c4779807e3d7a163c95719f10a76137882482ef1a3c32940bb92de1c1475e8aef1576351c6a28ae713ee3cf45768d3d15e2212c67c8ea10fa222ec45e84e503ce0a742ec82c7207233f45088a35133e35342ac81430176458c207877902ed4ebe2e68ddea75b09241d38366a7571d2c61753a98b2e15d29d3c65f0e8a1e029d2cc57041a2fea6e2cdc517f14e8e1b9838717f14e8602e8740a73f316c4288c56a73b030c738539b8152056a79cc4eb0ce23ce29ccc051001e43fa9cbc20d1e353efe7df8c910df632ba9cac5bf0b2617ea9c9c4490dda1b8c0bf85a10e814e4607c8654a51719d4945538f847e0d9a826c0c3071241320f0c1df03c20604020812ea71b061c226538b80a20044009800f15894e26171903ea70f040432a503f80a240fa76ccfbf1db101c64b780708eff0e343bf523b908648ea6d3c7c71b4d4d86300936095b31a0456c525f909e497a5c8c32717211cee028817b00c51cde39b805f0e75461e33c9186a51f0e1c947537590a24aba015c02300554c564b8931480b3008c02c523b92ca48ea6d3c55f1b4d44f64b3913ca28b25cc8a2513f92e644fa4f9c08913e52e262678b8895b30e5c56c4e1992e238629a0c97126e910461c38410a47f25dc91f517192ce45c285fc671217d407e2e8901e9ed323947b4532592b63d02811c7c520454b964879324a53f1f249724fdf92223f7a8edc3a3253d476634291d8813b065404e507d8f7a41f2886c2db22191f663ec934083f707ec8ed4d1183de3442913c0a9244d16de3e085b6a70b0144008800f00262b5259bc0a9166d4e0e028800f002600445b8538183620dba9bfc241181d4df606680b29bbf01446ef503f802240fa9bdc6730e0a4d6e70d88fea5b733948abc8f3195544ae11287e2a1eb2794544501d88564b6a7a9c3fd016a0d22793c90d1f4d3c7e00a821d1bd53c6e1b98332899b133430085049e2b0ca44754e8783763a1a77dc60111d53b963a386f50f013b2601f839304b93afe18d80fb073e0daa756c01501b93a764ac891e9ce3102c4d54e6f81860ddc19a4e19880a4a4a6acc6971f19346e06c83b506952f5620a8f1e97a3102c490405180a239c25e6c0b513c6045a5e4ca6522ae4a8a028cefb00a22f525dec4d120392ed61ba8f52976307bc1134a3988622502211ca3908452eb61478836975303641a64b99882a48f45aacaed12410b2e6b98618812308ec1b34085802a038a03ac48d09260b2c17d4073802a07b46f5407189d61c1467c4055934a274c06440538d0225d447f40519d7e200c0488bb11a36014c5d487cb00a201545e68b5500e62ee44c0808517a239bc479807080e718ec31a86050a0d01c603a807300e244ec02a87cb1a362d540288bb51eb24a8c05a80dd09b6042c87a8805173208348658b9586ea3862042c803175a014c5d4898b179202145de85e113022f4473780550f96346c0488bb1179a3c9c5ca88050cfe2e6401f88f3176a18047ac92a3016a136c28390cf0a4a298c5358a650cae373c4f28acb01ce1f5475c824f02252f360488bb10d123b225dcd06f1baa03725aac0170c0e2d52049c01701b902460428bbd01222f444ac8e6f0e0a247c5768a831e3602147ad8bbc8123014c5d48981100a2e6403a807300e2356489d809301222ee425d84bd07fa10ac401847f175a0d444798aaf071a43d25dcc085177a0dc41df8b950efe3c6a5d2c705123d2e8601f839303860bdc2f08789153e2a846fb8a651e7a097486787cd1d5d2e7615282ab0925023e3a7912a80a73ab41a88085177a259c240807300e201d447688f3179a346c5da90f5100a200c0e18b99175a0e4c33f8ba500a611ec78a8b9d07424d6c5d8808f1d3a182454f8bb915061bc476e408f811e01cc038807511d62e84759891507be2bb45e88bb91dca2a0c97f535b810a023c30086891d6637643fe89969e2b02145de867f007e08343bf8bb10c023d6434490ad016a277408b4ba59e2a02145de896700e601c4028807506460c9c18d8ba52276037422b90dd1eb22ec2029c085177a3ab41a890f5176a200c5d6867f100a2e6401f83930386259c3e5805326f6039c08a89dd13be367c5228a9f1d3a2e845d2935b22e244f41ae8247173a0ff41138346a6f700fc0428bbd00e601c403a8db706de44ec117820d0efe09645d88a050c021a248565379845a07fa74ec085177a259c5da90f503863a72970c38925c12e860478eb31c622e845e8535b810a2ef44b3848100e601c45d2847b22e22e749aac31b24593ace4878e309d3b02145de807300e201d4304860117722ec43a386750de21e1274bc6091c6139be4288e9c978b) (ReplayFast.packedGroup 6 0x331c64e87af0f6a13ac494899329371fd4668548b97ea52c447094ab18260c6c117949d06ba092412380ff20a6194c32e949b29162d741a587f9040237e4645548b8cba039c6098bf5016a372c64586870ff2522c9a9549b91c22fd4a58949d04924e6446f9053048e03fc548949b0ca60d7411794ab18260e6418d88f912a652cc66f897712d238bc63b8ce5198e2cce21d8e2d0d0a2ccc06f54b38ca619740738c1317ea1ffc3fa8c8b16ba00fc05a9415022616fc4f08db104b60964174820125962372a58c8e106360404a57c36f13f31fb432d4213842627e44dc54ad8ae24f8298bd31715e552ae18d839d1f2152a617b92aea94f1494293800f007952960c181daa947004c007801115c5528618d839d28f1527e9c187e511ca196aa4ec24920a6196aa4dc55f0ba6166c26c54998d02371ca2a5457880a44fca2b8a42a92f062406f45ad8a6e16b429d549592ee0e5c7a28ae113622b746d8803f05ee372c12e848b016a08041fe834ea927018c2818630a923017c0c085f90f5d523e3e287c3007152366f5948b81be522602e82269b970e6401f88ff1b96044a6fcc399007e37e447f5487856e0c4aa42c5c10a51520e10e834aa9030d2c1a48b5d244251d26e3cdc711fd4996932839f063623b44778cad18c2425475f80fb04920904123935b0076183406591030166011c0d58129207611ec0e9c1d302bd4d6e4768241182609244778cad01f62e3c5e984bf0f8614943058e2b2206195c32d8c9d1916197434887430366331c6ef903b203632ec26d86f10c3229fc5428d7313ee349c54e86c122c63c3c0a18cdf0fea334428687d30afa00aa932c39f063623b44778cad212a3afc07d82490482091c23484751bbe40ec829948118ee32ec7158c9d24ca2a443e1860b0cae196c32e86912036331c26d89790de24d6a932cebf073e0c6c84a84750492414c234824101f6183406591030cae196c05980470d220534932548186e232b46099095072a11a463b547f86420c7c548547d85aa0c4a496c5a5125a2604a3e84b9096a06141df8063056a0fdc1f98fa503420cac38d815ca8fb169449682bb00c605fc25483f505a60ca4189886705254b3e44c92cea8f70e946de4b3391c637041cd8b32a8f309041b554778d4e0c6c75f80fb212a3d9c7118ddea8eb10e421b8062a8e7035c031546fa8de1b9aa38c6031cb251be37181510ad2018a978c1b525e151b6219890f11d224f415a942701620fe2a35c48b1bae0ccaa34c6891d9d3f4648984331fa10e161c28bdf06fe2f6a1c2c397070a30ca918c7b724621eb2a33cda1289e519649e893b0e66442a9d3c6f109d642249d35463921e23aaa30cf2b28bf35c45b2545d85660a52a2dceaf1f2e4d8aa2ac97b28a951664c09064a8af367c6b6545585ee46c2a29c215068d514649f893b289f21e4885544d843a1f8aa25c28b0021512651783d2a88f23a410c944588820d32a21c7f30ff214a2a18d4430882110ca18544391d223841a6943d0c4a51066d5894091af235c3d8543f87f206ac0ae543d91d2036c1a6543b8852109c0315439928250de21a843300c550d649f893b086a36aaa19c553138550c64728063204f36ac813542f91c223946a48837147a0b042cc8888a4db260c9364d419d46212c6a0542d8c0223b4656542b88d20d9a97dc2a725f550a60ae8063035610cc68bc28307e501460288d16a53b014494e52cb80a24b2a96ec05125b949ae028926aa4db0144936402d80a200b2004c051001144460289110a21f0144887510b80a2442a880c051220143fe02890fe9b5701446d550eb80a243aa7aac0511ea941960289064a38f01448e34db980a236e2870c05121c13dfe0288f7ea1bf014486f4f4d80a23d32869c05121a538e60288e38a0a70144829503b80a240ea810c051204139360288e4ca033014480c4ffb80a23fea008c0510021003e028800e802701440094ee980a23ba27bbc0511eed395e0288e56910701444414e3d80a238f2435c05110d53d3e0288f4e9b4301446d0488780a2221a6c4c0511b11347e0288d1e9a3b014468e4b0780a22c1a68cc0511a312bae0288aea9a1b0144686404380a2010a022c051008934fe0288d3e80c701440314b7980a22de2527c051149d28f60288a3ca84f0fe41f98b3b83562ceaa12c333066e1f4c0b8858f13713bc61d48ef0a847242c433883aa8430144391871f00c5507e300868b0c6d507606c8183030a49644748634a837243465d541991e208daa0ac0a1020a505401c541788760d2405081051626505632984d90c5a143402f80dea82701441368807008950460be815ca81f0ea484a540d8f8a1f0c54c540b80a2442c49e9409857e0d32899c051002644caa03c5cd0ba23b32a02c9111069405e32890168b3b1ec43da859d0bf14b5602892d4a8070af4a00c18b08954ffe16082bf069d4ff68a293fba6224d8a9fcc0d50762393a9fbc7051d794fd60288a4f106d4fce028890f086a10cc1ee80631a1a15a43744ba592b22e9289ac051002644d29f8c17f27354fbe9f7896912d633029f7ccc312de336a9f6d3eb0caa180430680dea7d702840814fd583663f52851cfc721461e229f4c6350c721a6428353e780a21ca43968062a7cb0c9c00a8d57074202845ae53e38e3e1baa9f0c83d106a0b7c1484a5180a2)) (q (ReplayFast.packedGroup 6 0xa9c97140f185ee0bc44da804f13aa29f4078806d0bcd150601f860d171e2f4c5a2868501a6331c31c81c32362175c3778115022e1e1424682f105d6066c0b889c28427131c168844f11da23bc656926517ea505c2a08c77072e084c54887c30c16196c32980e7035e0d6c1b28e150cba1fcc66f82e5297223149cc8cd911fe3344464c5cb15ae13646e784db1d19084e476926517ea150463b8397098e0b442278bd3168a23bc656832f03c6091c3e287f311164e24a50865b0cb2304c300865d11fe2b745708f3d1b6226c446487cb0ff21fd46458cdf007e0bdc91f825d117a4acc2c582a9042523264768bf5072e197447f8ad71ae63274172844f11de32b447c8cd1292a337c46387ff1146232464586b3002213ac0d28edb0c315256609839711f222b4a4c94bf102d4e2647687c5048e1fcc445926517ea150463b8397098e0b4422788ef195a0c6c07381af06b63854a5c8cdf19b22314668941510862b2456b8edf1e8a304c4038c8a918b1fec3fc8c1319161a0ca4a454191de23b46569417098e0b449328bf5063611a41cd847108de35a446285410f721fe464593891522091c10e836b0fe607fc1a394b9086e0a529c4c6830f720c6c305865b01ce0d946e587f3016a172c1a587df09b115064768cd1063623bc65682d1073611c49c48cdf118a49945fa8399049a35a4a0b84c711f2205c77f8c9d0cf623fc56b941500f61f0c305865b0ca60d942a085490b961362a0bc0ff0c1a196aa0acab71b9e091c3e2836b0fe6222ca5c8cd91086351c3e8826f1a292316476831b11de32b4168839b08e24e2466f846918c235a423784c7089e49946098241294203fca4788070fe61fec44594b90b963364462807b042a504c0ff8309052923164768cd11086322c2408bd3168a23bc65680190c161364a0a84db1c5a3a346728aa91a4e373c55a89b315de2b246a39149124245a445e8275081e0be2263c2d111da23bc6569265063652d42638c13073a0904a5081af01fe523c40387fb1002337c4bb8c77087635a41a38527042a1fcc54885cb0c16505a263c8ed11de32b41689265098e23142938d6918ee52f64bb948b8fea337a462c7b9296a0c6c47c88c50cb6194c75981af01fe0d6c1b28e150fe6337c1728e2f273211ec66385cb08761a141a38f1f0fbe136454848c586361804306860b15223c7c3fa839b2965131e12688ed11de32b416894b512a6499447c84c729822394470860d0c162a4412387f3297a37ec49d8c77118a522aa5ec8f9063632b4a5a94c111ca18343058a91048e1fcc02194bd1c8a530c1b5839b18ee25e466387311cae037ca2354c385ca06bc70a86432732205c2e2854ca983196c32981af1c2a337c40b8e2f297f1a3466354bd863650b47678ee90cb618ac220835b0691131e4768cd111de32b416894b511f6254c9328bf50a4e506c64e84c70e56331c4bc8c771ad311c4a5e44c791de23b49328bf512a623ec65682d1296a3344a0d8c9d285a147c645803f0a4a143c2278b8f17a63dfc65d8d6909b62ca429b894314c651941ef890b18c2131c66c4d698a4a0c6c31886390c921a140698cc7152225e41238d6918ed131e50a8dcf0fa61f3c420884d12860ff41ea83d3027a050c40f84c70055506e47688ef195a147c645803f0a1e2e3c5e984eb0a6e298c6e78d731cea354430c861d10821bbc0b98591017224ec015941b1216131c2ab8cd89b1b50b46c654bd9bbe0c6c1cd846f27320daaa5ac31b19ca49544b4839b08e211bc66f93890a4e52c600894a6a713385432d836b0c1a182c978c2471521385607f8365296e2ccea4787f285a323b44778cad24ca2fd418d8b3305a2385407f948f25e223aa985cce52956304c18d83670fe60e6c44594b7297231dc92a8cdf1c7e4c2c47f52f181fe523c08080e72956304c1cc831b065e18043058c9d152219ec12383670fe60e6c44594b7297231dc66f8cd912ee0bdc47f8add1e7a48fc45e858b296938567c2865b0fdf18343058a9085a30c6c2928e1506de3e143f782d11521385618d80ff0c9e523c4754b3391da49945fa94ab18260e644778cad0636237c47094b125e22ccc9c485270a4a147c3f88c8b06de4f441b3803f1e8a52dc9cc8a9107362b7466f902518ee36c41008e14a713222c5fa94ab18260e64197865b0ca6039c07f94b70cba337c47f8add1e7a4e241cd8c7705ee48fc45e858b2972336442194b519a232743fc8685191652ee2f08cc6a97322a44539398a96b0bdc1cc88ff15ba36c45e98b451092210c66887f9191600fc6e58ec904b603040f28212a7132fd4a558c13073252dc66f88ff15ae373c18d8367045e4e24123807b114e172c66c84d909b63a3466884f720fa322c9a982011bf12ccea5888e1063623e44a994b50cb6194c07f94b719be25dc4b48e2f18ee3394663839b166552de45188a5273152d618d85270fe20dbc1b3939907362294a59cc77291725dc66f52f191da49945fa88ef195a52c446f94ab18260e6418d948b06de0d9c3f980e70736143c324851f18ee322c341803f2966254c92a897912ee331c66f87f519a24bc464e91d90e560d049e588d312854bc6275853714c629ac6b989e50c324bc408a54b3807e1a0c63b88e1073223e447f8dcb15ba2b7c05a8a6713c614e429b81150baa136c0da81c30c6e) (ReplayFast.packedGroup 6 0x1fbc02a850f0a4e191432885250a3e3dcca508c8b18261a0c01f83990542113c0d98d69294e31dc23985d7198e1d64078895312ee495466f81bd016647640af8c9d02fe05f4a0d894310ee33420dec8ed11de32b428f8c8b0d06034c64e941b293503c64768cbb18c20e6401f8683012e2e3c5e98b4511e223bc7a28ad715ba2b7c5708a15142e36c453389e3136214dc29c84830b0e185c05980b501a6372c08b8c9d037a137407846178b0e04d40af83db0d8e058c26185ab136a29b44cd82770ab5175e341897903862b647a286ef15ba2b7c53389e30a6e045c26d80b50c2e18cc64e42a18ca2528460983990a3e322c01f86830a4a1fbc3228f7306360dbc6c98249220231dc8298cc712f2070c0d68f4501662f3456f405591da23bc65683970fde02743a1926517ea0c6c19785d72956304c1508a9101fe4f4432b8d93045e0924880865d18ee331c4bc81c300aa358c64e88c5001e06b43b280b3197602d437892890c3523163a1876319761bc456c42a191da23bc65683970fde175ca558c13013a49945fa831b11e21f0c15080e70362231464589d727321d7c2e485d120361fcc1ae8a0116ba331c5fa8683016a372c4a9897912d631dc6728dc103020772500d07d0fbe4d4a4ebd4ab182600fc34180e707322f4c5a2831b058a09241b387f30736222ca5b94b918ee337c66c82f712ee3d1456e8adf1e7a36c44f19169117a424408a884913fa06f44da48c5813a0a840d888ed0f8623bc65683970fde175ca558c13063623143af801304920d9c3f9839b111652dca5c87f918ee337c66c8cd112ee210c76f8acb159234f455b8e8d2636275626d854f09b1231604e88ef11da32b4150864703621f0c9328bf5072e1fbc2eb94ab18260e64021831b198e1a043c680130ed609243fc8f2726151e3634088ed0f8623bc65685c30ec6406c5c08cbb0ffe136c64e8cdf0de2386c02942a191da23bc65683970fde175ca558c13013a499418d832f06de195c6c9824918ee4404150405597ea331c0e189790cba0e64645803f1e8a37e456f8ae113c626c408b81151d0a0152150cbf5198e070c4bc865d045e0e643a187eb15b223fc56e8adf1b62278c3c68c8b007e37e412d8117022a0a8402ac09900a91e363e18d630a92327480d86f127061d9465d45d791da49944778cad013a06cc2eb8ddf06ca092481d8cbb04820d641cb831b0cae23b45fa88ef195a1d7c663868118260e642d4822f0e8623e43f3878d19be25d447f8ad715ba2b7c6b98a171b62299c55188c51ac6152464e901b0de22a4430d8cfb0d81231666f8cc718262e3c5e98b4517ea322c40b86b3007e178484e87cb0c2a096c17690a28f1b1fd43ff86b316c22d74548862d2035175e476809d072e15040d9844f0e8623bc656926517ea0c6c19787f311be23943e187b91522334404b80ff2942195c1b58c1306e20e6c63b88c519be1ffc2eb8c8b1e8a00fc56b8add15c2373c6d889b1090601543af878d05ae003a02acc8b17ea3d1456f8aa313c619745e98b4511f2331c35981c315b2185408b915b02e60152462c97729291e5663b865d182633443a18bd3168a2fd447c8c8b102e00fc2eb8f4515ae2b7456f8ae11b9e27244f18aa313621e34663876b0d66070c89f8ad90d6a185408b915b02e63e023c6c6850f2e1e5464e88dd108239d22ebcc7712a649544bc8cc70f1a24eca27920c8a8306cc2e882e5098f003c0098a90872f027447688ef195a091c3e28397294252ac32883ed84261fca1cbc8ed0f8a091c04e88ef195a49945fa831b11f2304c1cb8c8b0d0600fc1f6850f0a4e1914328864b06de0dac0d9801105ba07fc100821d068633442638ab114d214dc26d84eb2489131e3e98d5109b649121f6c7c5048e0c6c3f985d104263e140d89399296e409410e8816872f23b44778cad0f8a091c04e831b0a3e1fcc3fc87ff111617446688cdf04263e141b381b1273252e41cd902519b231dc100884312ee0b4691c87d0842717440d982e50021027647688ef195a084c28f8c8b24ca2fd4168852707da2314609803f0f8a091c0f18d6918ee0e5c341850f098e113c5e98b45063623c447f8ad715ba2b846e78a151b62299c4d885410a6e14e424180e70b0e17541b589d5031a11d463085d703fe09bc1ed83d3013a059c4eb45d78d0623fc56e8db1007e078c4768b8f17a623bc6568201043a37e412e8cd1059250642758a01193a01bc6c685d7198d275626d88ed0f8a23bc656851f1916149c47c8d3f00220b5c16e81ff0402087410c834319a2205c27587d1193a2104a168d8d0c7223747748994918b091c1ce94a1042a06bc9cc82d7282515061cb868311fe2b844d88adf13c62b745338db1171e2f4c5a28cad065e00fc6e585370a72045405a84db0b0e06f40e18cc7090626d44d289d30a8202e464e942d0d0a18da2a0c99b09ba0322241d2fb05e209721f6c8ed24ca2fd416888ef195a084c2938d6918ee0e5c28f8c8b0d06149428784c7089e2e3c5e98b45063623c447c8a91012e03fc30694a10caa304c01f88ff15ae2b7456f8ae1142a36c453389e3154626c429b853909b6161c2a08c9d0d6613ac26e877119a2359c2f380f11b96045405a80b3026a06ac1f694a718c20b141ea8401090626d44fe90908bcf06f488940f1807e03c4245825b1d92))) (q (q (ReplayFast.packedGroup 6 0x2316420887725b233423edc1890c56037400a80ff27a2195c238846f294d18ce68f88df11c61e6c1d28bf51002304c5759065016a30bc11782470c660d746b18c8b007e1f6c0688d89118a250c3158ee90caa0c3481484b8918b0ff419a87f5144a33446d891e48fb72fd46b18c8b007e30bc06e8a9100be14942eb865b09b2406c2bb479b9002304c05a8c2f03d618cc84a8b91235203740c084b68c670924117836508e2358c8298c8b1c561fd45fa8cd1007e08346d941eb86d60d9c080846f1c2a149c9cc41bd91da23bc65681bd01f6440c71583a51de61494023910528f106f647788ed195a1a1404e895300aa06f40f58241074618cc882858f26d60dac00a81af08de0374008818103121d7c3d84633802e149406e865300be06040c4875f100217e43db458fa20a163a30bc8e70f8a1f0c2c7c36b01fe2a420f5c8ed17ea01544778cad12a602740de8c8b182600fc34280b511fa23ec61781eb0fea33441068337224642b451280e7140a298c6938657205a1f4428787e905d22104852853887db477c08941eb91da01544778cad12a602740de868511f2337c4b48ce50e5618c440b87db0a0634644a141bd8a3e358c77f810101fe1d7c9cc948f23520374124846f100e1fcc02e818109721ffc95b409d91da23bc656809d182606f41f68ce512d207aa242cd6301fe523a1f6d1d9198e25d40f541bd91da0274609824111fa015461788ef195a32740de910506be2a4407f80b327a251e409a844f07520e8c5fa8c7724aa030c4bb897919be331c9368c6107fe44da1afc8ed220a32741af87fb19a10d7e47688ef195a09043e28807191623f447d895300aa30bc275835f01ce03ec0808bf5018618745428a891a4e279451487d302220cd410081b507fa12140ff8c770746009c9b584bd08de0c3c184939919be0a5429381711fb90d7e4769479074631dc4bb81eb9002337a0dec8ed048223ec02a8c2f11de32b400c87c30a4a201c3f98c8b0ff620046688cdf12ee31dc0b8865b0a8236920b8c4eb01f60404a5c8bf519b2030c6bf92a6813b23f447d805511da30bc4778cad049a027407380fb020203fca478bf500860d7c117836506ba0924123903f20a62a440b88cd103d6327406183ed0379121e4b48cde87db136c27b861d19162a2401f9372837b23b45c78bd300aa30bc5a284d90ff21fd42b58c8b19be32ec4b481bd19ca3acc63041eb89fa18dc3fa868519be25d46634171897e2e3c5e98b45041a0fb46e78a210fa61f44199833709b6163c48d82ab02e202dc26c89b519ca15b44cd8cd903d63acc13b8c6087db254c4ee8a0504b2095401f82e919160e5c64e80c3022206d424384bb18ed0e5e77f86870b862e021afc8ed11de32b404e80fb17ea03fca47810101ce23f447d8b8f00aa30bc5a2835f19be52dc3f987ff0a1e149c29286490fea322c9cc8a9119a200fc16281e3041a002c64e9123016e42b45028a6304b214dca0c84df1d110d7e47688ef195a027407d8bf501fe523c08080e711f60154617897512ee25a46638c7719ca476464e80c306be334499981271916336428f94b91fb90d7e4a988ed171e2f4c02a8c2f168a38f47598cbb18c206f4150c7f9191506f606188fd11f600fc08989dd1ae6288430d861d1d02101c8a686f909ba26d44cd8143013d049e4218e60813b093447e88fb00aa23b461788ef195a23e404e88e711c60c9c1928323220a3184292865b0cae0d7c3f9854106da0a841e4812703790a862e8895311f20e945fa82a10eb21d8434287990d1a32ec0098c9d114a0b6495e88170972339421f8b06854323e4663897512d6337c1508ce486bf4414292832511c6239c4a9835506be09248808cc712f225d44b58c7719be33948278d191b9a12da04ec24d11da23bc656805511f202741cb83ed18ee0f244bc836b198e092412391011b462a421f6c8ed11de32b430b82470f8a3e14238846f0022149c1f6865a8c2f23b4126809d072e015461788ef195a2a44292865b0cae185c1b7822f04924404663897519be1ffc4768cc712d633944ba8cdf11de32b429287c317ea23f44a988f919161acc01f8d1f20ca24342eb901b09b218e42cb85768baf136c27e85d68c2f23bc4768cad0a4a1f0c5fa88fd00aa30bc47c847108de150400987f320361d7c2e4822f09b615243598c8b20fa00fc2ebccd1041a379412c439791da23bc6569103008e06f4a3d83a518c20da41b581d5a6b64bc20dec95318ee49544bb897919be331c34886550cae04ac3af87610a4a07543cd8a911b123e14008821301e30b5c46e409d849a23b44778cad002a02cc04e9103008e03c463b8979198e1a4498e86550cae04ac0d694a703aa09240af847327a103c61d280f106d5027600a824d12a623b44778cad00aa02740de93d106d606ac234849508de003ca5394170a821d7c3b187f3198e057c46f896b02fe24fc67241bd91da01544778cad049a005404e80f106b227e4124801512a623e40d691012076414c6638fa50cae25d44b58cdf19ca06f40af890f0543347c3ff86b2837b05fc0be894311a212e2078c24912a60da46de81ab207652740af910100ba05fc0be8179198e12f44b5947d19ca23444a1409d91f231dc1e4897906d20dac66381ab04924404a4e405591da23bc18d926517ea32b404e8743072e) (ReplayFast.packedGroup 6 0x304c47c8c8b102e1a0c6e584c189fa42aa0e9c8ef11da32b402991050a4a239c3f9888b064631841928055185e027c0de8bf50722185466f809d17a62d1447c8d630cae196c645865d0d0a15047a28cc71b4a2b5c56e85e11826205c5108f3d14ce433c01f87cb1d02101c8d3919e80a701544768c2f11de32b404f81bd17ea0e4430a8cdf013a2e3c5e98b4503a6014c6b186570cb62314645865d0d0a1d0c6098f45007e331c56b8add15be17845108db114ce2a8c86785390f121e0426081bf0b1a080c6fc8333066e40b411782a3016e0dbc4da82a703c6266a153ca910f8615043f94203841208348cf405383a601544768c2f11de32b404f81bd17ea0e4466f809d171e2f4c5a280e70202014c54884bf054e08bc1248241207e304c02185a9072e322c3418dcb1e8a00fc6fc80bf016e2b7410182091336267c53389b514b6177428b8538854f523c08080e7037a2fd466f87f329720a9c021858f1dfe1a1c27a8397170213649ca85930eb215da2c7cc1311f2322c40b86831b9613f483e80b511d618e42cb86d50b9615da153c101291e1fcca5c8cd926d6201c3fd846f1916334487f88c91e89014e47688ef195a04040e98055185e027c0de8bf50722337c04e824700a60e8c40387fb191633447a2941515ad014e476948f0fe652e466c888b01ce30bc1c88cdf17a62d144778cad1826014c81281ff21fe09bc2d485d10ca63bfc32e8685191623fc6638dcb15ae2b742f080bf156e3cf453388c1104a161485982a503ab29744dc405391da304c617839119be2f4c5a2820103aa14ac3fc8cd1045a3cac421829915522acc6938dcf156a28a456e8ac926360cdc02988bb0b5602fc2bf91ca83ab304c66f88f91916205c3418dcb1e8a086c3ef80b515ae18e46cf86ef1dd23cc467241d380aa23b461788ef195a027c0de8bf50722027428785270a4a147c5488c8b048e1f1434188ff15ba299c0e98e5506de304c0738649007e372c782853683a711c42378d3f270506f607d8e2b074a18ca04fc8ed19be027402a8c2f11de32b464e809f037a0644882852503a62fd407d9103074a195c32d8c8b0cba1a443a18617198e304c02385e1071e04a447f81b515be2a8c3c441d391de23b465691050a4a12fc1918c6111c6327404e8bd300aa30bc5a288f902160e44061867b03a6304c47f8ad71ae6288430d861d2326396c86b84070dde16341fe840b19a226e46728a550ff224fc27789871b961acc78541d38cf601544768c2f01860e444038c8b0ff63d140e4ccd115ae13ac70f4191890201544768c2f11de32b40e480fb0202523c5fa867b0322304c120936b100e11bc64590ff0ff6149c66881710fe5072624088ed11de32b44628c1303222fd41d2947b06d642540ea8c60832301544768c2f071e2f4c5a288ef195a030c33d88ff15ae2b7c6b98a2113c6186c30e91931cb63bb42c68175054e33444db87b913e2074c6458dcb1c6e06440e487050de233947938cba83a71fe466841bd813a23b45c78bd300aa30bc5a288ef195a025c07f8327118a304c1c781bd17ea030c33d88ff15ae35cc510861b0c3a464c72d8eed229a16340ba82a719a226d44cd84dd054106f607f8327118a23f40598017002a440c1d2947b1ece011c2c781292076074a070cb8f17a6038204fc8ed193a337c04e8b8f17a6015461788ef195a02d40de8cc70ce6027c04b80ff064e2314609838f11fe2b5c6b98a2101c3186c30e8337066a1c140ba86f100b2339465d8cd10f723c9a04fc0b511da327404e88ef195a015407080e301f6440c1d281631916178404f865b0c6714948828e1d1521027e47688ef195a03eca3d8c61021619cc2408b8f17a601546178b450e86185c609838f11fe2b5c56f8d7314422a8c30d861d229a101c85f8789218613744da89f1133607140c8818f013d185e1d280fb048251e46d28617064a44142a084958a4a1fca0dec8ed013a23bc656805511f6261c67281bd01c203ec88186911de6195432b80470ebe1d848ed94b0837b3ed405a8c9d185e03fc1938633118a2fd40728c13072219ec0c488ff15ae35cc51092ff232632ec20587591fde1b9a04ec8ed11de32b402a8953013a06f424a8cdf12ea25dc6638c7711f723ec00a80ff064e18cc46280e500ba06040c388fd062612e4238800f294e1d7ca0b48fd864e092423793d091f7038407180fb22061a440ec805f031219543edc7b70ebe17e224ac1bd013a23ec4a988ed11de32b402a849519ca49544b58cc70fb603840719103074a07647798187097a0c3c02347db816a03fc19388c50ffe1f6a462c3a328f11f6e6458c9d185e304c999949a8f3711a41fa4633864e03fc88183a51de651e4023449591da06f464e809d016a23f447d8055185e23bc65684950dde062430d80e301ca2a2407f832714520cdc3fa8cd1041a304c1d49478892b23b40de8c9d013a02d447e895300aa30bc4778cad1002304c462894307fa061c19a80e5144a440c6938c8b24f2526a0dec09d11fa015447688ef195a06f463b925512ee25e466f8cc70d0a1cac936863109b612544008c12892b30bc05a8c7718c20ffc19a8a251a4e1fd47818cd0837b027405a88fd12a601544768c2f11de32b40de8cc712ea25ac66f8ce51a3e238c4008c130f360e9431987db118a250c8d4849527a1)) (q (ReplayFast.packedGroup 6 0x30bc0298c77071602745c78b4511de32b432b86550a4e149428f9105191603841b5836f089e06cc1508a25143e288469389b314862b5c47f8f450cee19f45fa8c9d198e0ea498e8c13197615040668a9103c61f14008847305ba31840ff83ff238208041ea848d19be04f40c781430fea071c66889ef24e6266a2a0c39123b206d4672849b882a1232150c8ef11da32b40de86550cae149488280e106de06cc227836b0a3e322c2938055185e014c63b838b013a0a9ca538a9108e60a846308a2f142a0ffc6e48a43066a123405a81b507223d145fa43918752011c09542a78f8a004423982dd18c2427c0ff42a1889e003c2398c6107fe0cd467d83d481c323b44778cad037a195c28f8c8b0a4a441432a8055185e014c63b838b013a23e41248241048e414c8808a91036606b4663809706d202cc33e88ff079202d456b80cd1ae628840708c9c837b01544768053013a23bc65681bd05421fb432e8c2f18ee0e2c60988ff15c226c456b8a210a4a4414322864906de113c0f58c61208a4204a458cd0854323b44778cad037a149488286450c92197402a8c2f00a631dc1c5809d048251e41b783a9089e2fd40f58c6107fe0a848b78cc70d0a3274061833514422b5c47f42a18716371a0f5c5271eee11cc23a949e837b197402a88ed185e014c63b838b013a23bc65681bd01ce03ec08080ff0c8e2fd4a4781eb1826090440387fb0fe6322c6688801111652e447f8cdf19b22b740b888431e7a327445d8685297507ae32e838b11de23b465681eb191600fc47f8dcb15be030c4f18c9d022a1a140e18cc683d719741c588ed11de32b477f868d193a331c82689e315be23fa0dec65d00aa23b4617805318ee0e2c04e88ef195a06f466881eb19161a546b18bf5193a201c6bd8c1283d723b40de8cd111de32b432d865d00aa30bc0298c77071602745c78bd3168a23fc56b8add14423cf40f58c130482200466f82a111ce0c9c1928323220a1fcc1538c61097e222c1b683ff1cfa0ea419a8207041e2fd405f80c3016e266c64e89b50d0a433466342a191da19740de8cd103d6304c4778cad0cb6200466f824100aa30bc0298c770716027447f8ae113622b5c5108dcf0e862e3c5e98b4506d60dbc1d4844f17ea4bf411a8fdd0fe633643e288431d1a4a9c15387d109be13a464e8097040e1a144cd8cc7136a2b640ba8fec846b084c2a041eb80aa23b4617805318ee0e2c04e88ff15ae28846e788ef195a23e4126820d208a08d46a88c61045e32741918e2b07920daa0dec8ef11da32b432d87430cba0154617805318ee0e2c04e8b8f17a62d143e587fb182606f48818e2b0d22322c64e8cc711fe2b5c56e8adf14423cf4551841121aa42fc4da89bd157e522c85f82f70bc23c3c757923f0f121c14430888f112206ec4e041bd91da1fec3dc88ef195a196c32e8055185e014c63b838b013a23e43fa8cdf11fe2b746d882a117ea31dc60983c905ee00fc12d822f06d61fcc1b683250a81014e47681eb0482304c117809d00a606f44778cad0ffe1fd46458cd1046a1974341865701f62fd211ac05511da30bc106838f11de32b447f8df915ae2fd46e780fb1c56354464e41eb813a014c0de805511da30bc4778cad11f207ac47388e3064a1fcc3ff88010fea232c45188a5113a231c6098cd1098e33641c7810108e2195c32d836d0cba1d840d383a511fe1acc25c8ad71a3e0ff46cf8ea319c907ae0de88ed11de32b40e9820303d6131c23788a511fa2ccc1b741eb91da06f44778cad03a6080c0f583a517ea0e8c609837100aa30bc45187ff0fe6322c3fa87c31e8a334403d8ad7041a4f44a0b8dcf0936127c2e18f210fa1080e3e287f31146229400841d3820211c41b741bd91da2e3c5e98055185e2d144778cad0a4e149428f91051916027c9b58c13071e1fb40f5836f27a20e94073810121fe2a445fa94b7060e078c3418f4505ce1fd46e58ad70516334405b8dcf14423364106927324be1f444d19424813f149c238846f2961014e47688ef195a027c029801501fe0c9c47e88c5037a529c23887ed06dd06f602a88ed185e304c1c78cdf11de32b407f8d631916185404e8bd3168a505c71586570e862fd432e86851e8a00fc6638ad715ba2b7c2f08a2114ce2a8c29d87890f02136c0df86ef0b1a080c8d1833680a7027c30a88ed19be02745e98055185e2d144778cad037a2fd41c88053064644146308525046a0b246b186570cb6074c645865d0d0a1d0c1208f45198e304c56b8add15be178401f8df91442299c551853b1d021e042c68202859323bc4768cad220a149425f832318c2239c02a8c2f17ea0e4430a8cdf013a2f4c5a2810106c60d5c3f9858f111652e43298eff19b219743428c8b11fe331c56b8add0bc2288479e8a6711763a048b48849108626e46688a550ff613c48678c12846b23bc4768cad00a64414292832318c2239c02a8c2f013e06f45fa83910c2a337c04e8bd3168a23c411787f31116074c0808357297233642c786531dfe19743428c8b11fe331c56b8add0bc2288479e8a671176230474091691092210c16489b5137227f452a82350c2f00fc7e3458f81ce23b44778cad0a4a1fcc5fa83910c8e174487f82d90b1e201c3fd9413191633441008f45215a2b5a2c7cbf50086163c27a8b81234213643c793948b1f) (q (ReplayFast.packedGroup 6 0x7fa2c4c5890c06245490c83eb1f6a171c36e80190ac2141c2a486530b963c827ffcca90e96330a7dac9150b1248641f586030dc61d8c2e685d11e41162600c84490a1214fc7da88e50c1216242e88e1a9d0b250449d842b1331386e78787f28b13136c22480190a12142c2a4853f1f6a1824295929f0b3624542d48e851c36222c2c487ad0f5e128c4c945899cd24b6c6738e3f1d163ffc816858911e63272816c8f3200d16262c4901988d23e326cdc74b197916265588d271b9e36145778ac90c32366c45d91e30e0a16246354fff91e6337a7dac9150dc61bac3b185d107d63c827c0c70519793dde66f8f4591e6329a790c7c51e4207b43f94f218f8a0ca40ff8f0f848e3e32785cc9d11da3262782cbc119a93c0e4b8896f18d53b6e76d8f0317c619ac6484f038cbe19945f44edb9942323433a8be49d1732846468ca7194a3a263828bc09d0b2454742856128713a1648a86e907ba250273ec7df0f7e0ca448a80190a0a16542cd86e90ba60fac3f681fe9cd34fbc66e8ce112ea331272ac05319c138f6683891f18ca1c146354e1f80a6311447b8ca89c371b8c301850b0a12166c29f85d29bf310d403145458a8a166c2824b27964e22342db4de580a644ca151c8bd1176248448f85dd02ea0a8c3884dcda5aa4f226e5c1af03520fea41dc7231eb120e641d88df10713726099880f008d371e48990189b6708341c382588d8b263c3624d8d9222183c9ac4d298c2234a2583c98723de2c1a6bdc1b90f0a066c08a4d4d8ec21d7c263c011098d33ee4c79212979b166c2d087b695d711bc25d4ae1888221ec49e4adf863a4c1256ec60324323d443754ad9a8fe0d3256bc05319c52afe390860321be24ec4368dab02fa061c90c86eb1ea218e24b6c96d18e6256c6714a5d91d60c7c190803c94031ee43f987fb0495275e37d8bc093ab0c8418f809c92ef1a2c99849698d1623fc06c86350b423ba4885891b843e0d3a47fc0d9283d23ee6a6849091e31fcc3dc881691df04f4838405391da23c40298c4891930b8412548618f8a1f0c567478d81ea02ca33ec4eb1c810cfe1938325067d190e42293148c673cac42192388baf06b419183fb1faa0acc149458fa62242022a0cc1117e633747ff8cc488230c9c007824927a10e2e2058bd124020f521afc32500ed0b2607d82a7874a0db2150c6371b7e0372145c23f06d908d631c811b0c61071e3cb81c683931bbc31841c78f2218c20dec84526710646328836e82e303dc1b640e18186312c9158c74813b149401e40558cf619dc5f0405380aa23b44778cad168a30bc5e98b8f00a623a430086090c161fbc64e8cbb03c6091c04e836b06de0dc422780e10c96147c04f81eb191631dc630867707fe05c4609835f07522fd40618335143e289c51089b313ee361452183d307aa186c30e848b05361ae435d84dd239105c602a88ed185e23bc65680530fde091c474809d06de038404f8c770c9607ac63083ff0a3e322c227836b06e2180464e8aaf19a252f464e8c8b0cee23fc57089b12382522a070c8ed11de32b402987ef048e23a404e836b06e20dbc0f186091976180464e88e5171e2f4c02a8c2f168a1fcc11a86590cba03845fa8695074a0ea43488c8b18ee304c66389790de223fc56b8d731442186488b841121aa139c98340e191de23b4656809d00a61fbc12388e906de23943f982350cb219741b583710c0232743058055185e042c06180e1191605c41af87fb039223fa0b8c8f9021623bc4768cad013a014c3f7824711d20dbc47287f3046a196430080e10d66322c02a8c2f193a030c32e82e506d60dc43048cbb11c2304c1e4933303a611a424e849f19a2004463085c5257a1ecc6728731160d038647788ed195a027402987ef048e23a41b788e50fe608d432c836b0c023274306805511f21a3440387ff198e0f2466f89750321027647688ef195a014c3f782470c0232744728055185e03ec080864f17ea1fcc10194b919be336404e8c8b100e1fe4609812719a1027647688ef195a040402987ef048e193c1018cdf11ca01546178601193a03ec5fa80c30cf61fcc321864d01ce23840b88cd10ff6304c6e5897512ee25a46638c7719ca3944583405380aa23b461788ef195a014c63b838b037a038407d810101fe2fd4a47809d045e0924120824720a640fc60980431522194c3b1875f20361d0c65d8cc715b21e343788c8b193a00fc2eb409d81c223b44778cad01fe523c07d8bf5037a014c02a88f9013a322c28f88070ca61fcc15083c90ffe08d433d83670592327204ec0e111da23bc65680ff01f62fd408080e7037a0154617805318ee0e2c04e88f90d06071c15085270a4a4e648828a9106ce0f244008cdf11fe2b5c56e8adf1b9e288453389e31d16078c287868307162e3c5e98b450fd209ac3fd82e719a20a2414593c318c233641ff925f1d1a489491142a191da23bc6568055185e02740298c77037a03840e380ff291e03ec5fa810107161fcca5b88ff15ae373c5108ab705420c8c1648c61193a0ffc73442a191da23bc65680e1020203fca4787f3296e337c0de86530ba24e64a5c8cd9111603ec029805511f20d9c1e487fb04ce33448128e8d2636275454841c781fe523c080838b06c223fc56b8a21038e194c11a87f2838f149c29282a7152103860de805511da) (ReplayFast.packedGroup 6 0x539634294b4a9c717dc46e890113293c0e7818c7112e63302a12ce3f19a6316c6658c71284a3d0a947c415251d538671f838aa9bf0ed41a445f78a8e166c2fb54dd8a123dd42a48f72a9b352fc00954d384520b0aa64cf731ee951fea64947f08924794a6994d929ba3ed400987631f194b4640292d0a9bb534c48a83231f6a183c26788eaa9b719c465054d9922a1124371860f1f69535e3048f8ca9a711248f294d7122a534aa6bd4bf29ab003c6f254d38dc6534630494b4a99351fc48a84490b120b94170948b0dd6056403c84cf241a1fcaa60c7591f1951fe2c4947f29825322a67c95f1981533618d8e2c92eb337c663897519c5532622491e508fe11eca64940716ea531c37194cb900652faa64d3ef08921bac37288e90c1e1824308850900723dd401d8549093a0daaa60c90d2981531e307861100f5530690694c10356501c2a4880311c21b7ca62c65329692dd6009800f16ea142aa60d47f0892162437294c1100651fc22486e5036611ec23f85892982483426d850900261d8c3ad87fd289e530c96d94c50cba3a2aa62c6e50ec61d6c96d94c3289e17441d388df1aca20143f984a3008e0d940988edb1d1723cc74554c399a232746458ce519be01c466354c1836652fc009800f165d52fe3b194b4a977261446e547fa8fe11242c4948b0dd601f4a038803297552f68e98940a97701f4a3f84490b12522c375940705c20b942a4920d166652d602994b119c5121e2438ce312ae336a24ec49f0939477e05191de9667195c0548b32a96323cc654549f899e1fcaa4dccdd18ea25ec662549999ce39a4744ce8919c15256054810523be04caa45c60f0c2201e2a3fc2e105ca4834a3dc8df0fe5127624e87b6a89f3c846728cdd12c63312a16cccf19ae3a3466e500b9c7e24827b2c90d1eca339463b900b282a509667b9362a8370b84a0cc2e50fe550568038ce4a80f1424286801716e94fbe2a3859b0a194f6693a87aea793017c030844aa41b14fc26485088b13162490689150c064f0e194902ca72b339466e896518e94e2669e87cea3df31b420a8c24a14b33446178cdf18ee401c67b8ae48b131624906935b00220b741728ddf0c06006485287bf0fbe14047c990cd23de3d4437193732045121e4aa8486a6e71914294535b836606ac72c86e512223d42852d0a50f92244491c535985ee31b28f7c603002a43348f78adca19b237c86652f1908a2f42852c2e5214a14fc81150a58f8a16247a882e105ca01f490686030032005426d850700be01842cd90a502b6080456e86e5121a408c29487590ca2191431a92f10ffa20141168d5701b20d0c484895325f64ce4922ce3f248a333a99cd3050faa4c2e47a8c3ea60b373c56488f5186a310461e90af18854bee6688cd9191633946638c1317ea337c7a185e1007e382633f8e08a5e324340f882e125e2205c133836b25c540be8178ce2a5e30b5c17288dd132a11bc971cad725b3014c911c8f5188948362c48019241a488c3df87df25b200440ab81b30dca3d442b491c0a5b30ca41709265851207fa911d20d0b12006422485090a7e488c0d982132046004292ac9571c35491666b884319b948fe66d8ccd181e3354915d23b18e5488e3728157244548362c4920d0ff248aa91cc2e505ba20da915c589241a14fc22491e5244700441729022a427263c46e520d8032142428287bf0fbe017c2ca90a5a14a47960d981ab0dcb1b9447086e8a14b00446ef90a505ba433647181fea14b00540088ddf02b60b7437588e903fd16262c490cd214a152429f807f010211fc301801523ca48648f7d1df0c694796301807f002a18d48ef88df1d96501c2e586e4a3bf05ec0ad50a580fe1624040847f219a180c85287bf0fbe472a8bdd17b28d125ae8558ce312d633928e5c325010201fc00a8fdf048e23ac0ff9407052a01740ad86e50b8e172c76550a580fe1624040847f219a180c00c80150a0e017c2ca815b214a48628e4ccd318b6332c66e8c0d1886212c5dac40b176947063fc8504a34f1eb425187aea3471824329519f908a3e6a8b7c12f02620604071511398b631c46148cc121ba2fba866c589219a01fc040911308fd4536a3a913f87360d1a87fc325003243fa89bc019002a1824372815b00be141488bc5490a7e194a889c3250fbe1efc04080191fbe1fe487fc2470a0a07fc030829492d725ac6634f819f02324a866c589010201fc22480150032142c02f815b08fe142429f90cd0dd21bac2e888e51d95437e4a084991275433647090a5a80e1b922c4c915065243343018d2f0b121ff42c48801122a433490c83dd21fe16243b1875b0b86174480c894101020064852806121bd42ae88990ab19c1444e4aa895f198944161d89258a1ff162486689150c060064371856121bf1ffc28350d792da4f62866c5890fea00642c487ff0a1142ae4ac8cc2a14b0c444ca88dc8b13245419485890c0640b2851c3b728a5427e1db83469b37366c651507199be329c3a58cc0a05b1f1447545898b121fdc2c480191f6b200c2844f219e42337c4ac8cc09e43255c4b78cc69c37337c4ad8c708b130ca448a85890f7e386c73ec60311d5386e2c48e7d0ec617342e887bf1c353a267448cda9cfb16243fc8e7c9d13335464c8e89198539f63ef87bf0652245400c85051cfa165437483eb0fd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22ac9c1550788de1d8ca6a5255a9a24954a5a54eb86a63272243c48719ca33844ae8cdca22b445461752558f2a06f42c4846f24a951fe2ca84cb0a094dce07d80ff00721acc26491a2a4af4e6c37252558ff2539c3ef87d7089e1fd4a5394170cb6468c3cb939906ca0d6c07d86e524ea1fcca7986b3026a17143d989531caa014c1c5c38b19aa211466d5175a8ea0d320ded4e70f2a1f5c2c4847708f60204a458f51037a24344a086eb02fa45d40ad4f6387aa31720ded25729ce11ec040858929160b5c16e82e105ca1e543ef87d7037a13f4280850300f2386c31a93730fe5386e06980d1088e23c61618062837b1e543fb81bc8dbf386c92a897118ed0d4e6458661195906f6a5a94eb24ae1624a73847b29160b5c172808108ee1e543ac85f7132a23741a981bd1ca90d4e2a4853f09ee3d8c32b41bd8eb2539c23d948b05c20b9423b87d709b606f4a3f80fb06d60c9c47841bda1ae11dc3eb837106a60d6c47586df0fe6027405980b500a633546398c2b037a336aa75d2570b12539c23d948b05ae0b8417280810f2a1f7ca5a84770eb23afc2fb899511ba53aca79c31b26a60daaa75c47709b60d6ca3f85490a7e195aa3fd0d71fea3a2292bd4e708f602047a8858929160b5c16e82e108ee1e543ef844f0dc61b94471890d026a477ca3f863509fa140ca7580790152053c1b5806306e20b0c1fe8447073e52d492b94f28a831504644550599b2211466f54f380a640c467154e780fe3d448f2547f91c611dc3ca87d70b1211ec04082e505c23d4437291df28fe005c054836b29e6539c3f9550187fe0f52a79c8e30fbe136c32d86550a7e1974483850521ae4f243fa87fb069a0f2498e8e8980a63a22a3fc47b05c20b943eb88f180f213243f947958b1251fc301935b0f2a245456e81590f2e1b8c478846b08d23e343b1937d898e4bee47a926691e351fc3018795122a162456e81590f2e1b8c1f4935b11e211f403c84cf1cf923c648a847311e21d6c3ac91a7898e454e47994a291e3180c47888eb099e3dd43448f7291e352d43b18de48f2f3d44265807a8f2b51fc9ad8603089e23c4486894115ba24ec1fe813523be05f424c919b02b64e6c2a48901002e02bc8d685070dc63dbc3cb847b08ee020417282e105ae1db43458d8706d60dc43ca903180a631746398cc317e238561ea915322791e566308cd90f2a338a478d47f26b616244788e15234e11fc81894c126b6469c23f80810c061db4a808f5923be2b7446f88e329e611fc040876d05c24ac426d8f5923be1a24a279245100a1fcca7b8651013a4df497d93052a0723d43e78c3ea5f7334460992fb041a30baa80d1a725c553de998863527d6034ca70c09d0cad469e9ad846f234e5384014875b29a953868d3935b09b65384a7b8549296a53fe35188051c1153f618d834aa9ef469c9ad94e10eda17342e8860309b652d41d386351aca477c2518add11be200c40287f3008e0d940988e08a74b4e9460b54e99902332465e90af19953826a7488f318f6328c6018cab194e32845f2803f1c7e1f3c2f08e08a9d332b46638c8b17ea337c60994150bc2199c6e8cdd1219d5386237860329ee538a8d3c46f26b6180ca70802929fa469c2a4869d102e46b437186e511c653a446251a7a6b653e47a885bf234d53f6342947aa9c3513c237935b0c065384a5a8803235a1b8c37294f911c6477ca75903f0fda1fac2e9859b0bfd53e630194fd0dc95386237935b0c06113ca3d8eff294e1a2440b91ad0cb60e8c3728361273604d481a805318ba3384a708c2a9c2b51fc9ad94f91c2a11fca609030a9fb477c31a54fb87362d72a7cc8f128fe4d6c70a847f01020b9416b85f711ba262c97154f38a7e13d46ad80a100f13856478947f26b616242378e1529e653dc3fe94b4a9ef11bc3b1868929a953ce30194f2a9eb262c6b254f38ffa52d4a71c763294e4e6432b4e158ffa4d6c30194b508de3852a3dc6551d9e4e6407f852100793856a538e150cb523c6a3f935b0c061624227847b08ee020417282e12062538c478875929ce52d434d863523be51ec56e54e78a7e53b2478c08111e21db27b1c0ff00f123c6a2789970e86136c4788f590d1224246ec8805016a0dc47b18ccf19ae31d46728c11247633727b1d0a51c7e2ccc7b187cf18ae39c46124f639552349c6b78aef12a2402c4468f629667316c7388c2891e3513c72a8e3f16661524322864711e21fcca5088df15ba04d41c54b339caa38fca27860329e62b74599853f0fca539aa79c8df11c61fcc31a84c9007a194405a80d306d60dc402994f198ba39c461554e38ffa51fc9ad847b05ca0b5c818808129c653be3ac94b4a9c717dc46e87fd13294d6e03f935aa06351fc3018589089e020403e82e505c23d4437186e511be238c8ef86350a92538ca78846f29de180c7a886e523be1b8c31a90311eb23e32818d44f0a9204d447184db102e395471f838b075e0d241a583fd040238fc8058aed1a7a1f548188ccca9e315248ef844f08ee53aca7394ef8fe61a14a76c4c90a5153ae7ac86a3120e0daca74c0a90209539e09a88170fe6132401e80a929423954a278e3f0717014c62e838b1855538ea3f860300fa477c31a82d705ca0204a71846f29ce17dc46e890125c5538ea3f860300fa477c31a82d705ca0204a7194e78d36) (ReplayFast.packedGroup 6 0x11d48d187630022538a92ac31d24a954e60de9535a692391252ec1af27310d660de83590fae29744889239203e1fdca9a501f92220064a83901f0366004aa9ad4d12a6946563149194aa6b29741ac87d7037a4d2431792e3122248e4a9a553791e63142a9acfdf2a6a5352a92cc5d135a30aaa83c60f2a0d547e4758769064201daa83c911002e15c4a8f4a5d86b21fdc52e4d1d93023472a16d42d2a0e33044b28c6aaa0f258c4b38c70a85b331c66f897b18ed2a1e4b0895d18e129761ac8a5d09922a1c3eb942ca8331c74031539583661d8c6ef9419002529761ac87f7296a0d643fa81bd2a4a1c84a108a8703661b3436487df0fae1d8c6ef950905ca0b7416b87f305862974223950725c54afe18f83211ee52a1e1ac81bd2a72005c00c860f0996132427b84fd2a6e1fdc5434b758dbe4e52543cb750dda243447187df0b424afc54352b185ae09b2543c7d70ff652d432d81af150e4ac4a9193739bbe1fca543c6ef296a39549b984db0ca64c7432e805318ba30ac2058a86a6e752d49b9865aa57f54f43a0953f257e11daa9fd4b5263a196c1ad8deaa57f4afca3a80df07620d1a543cc99181e2fc461580c3071a2a1aa9ec18903160d32a9cc359037a54943fb9538aa4701fca91553b873a53f2a9cd2e30c52180c3ef87d7296a194c32a85270fda06bc1b080ff00724e6447582dd219954de3fa8358aa4b0d640de93498ff2392a8a6c31b2299198e33d866317c9356e64b8c9112f63192321cc0f19b630ac3218c728f2b0e7ca7e45898ba2004a1acc359122206f42c486cb0f2a06cc9a487171ab63f7c3b653498b4239149a48019203e004a2c4cd5b06b224440de95250b1154d648891672a6154ce18d94faaa6306bc0d58077064e02caa97c40b080a3062a94cc571b6a31b22c4c5a10a1a46b428386030e461bb400b85889ab70d6448881bd0b4247d4a9481b30d961d8c3ca80132732142c6ad8506aa5318240de85a123ea527ea4f85490ca5527e30485a10a1a18a43294359837a16848fa935b0c061c5c1ac86cd036654a4a4f876d0102174423f8803267a4a0c475549faa520d640d981bd26b618a430185a123ea1d8c6ef865727320b9440191f5293d54a60de935b0e421c5c37784db12d654b4a9494b4aa5b014ca8d552986b206cc3b18ddf037a4d6c31486030b4252de8fa86570ffe52dca4fd33d0fe503c617280f086b354a440183588943265c6ec4359aa52527c0de85a123ea4d6c30186290e4250843178717235a4cf4283801700322dd437688e30ffa0d6414b880509424ac496844a19aca53ec250849929a50d6623d8477132e01fc48488ab06b21fcaa95d52b198a259c63a552b92b625646355529837a16848fa935b2a4f180c31494c4a93f06f42d091f505ca0b84a4f81bd26b616848fa86030c52194c2839525900652d2a91c08108fd5486192832700f537969228de4aa3f2dd4376551d80fe06ac7a886ecaa3733346708cf919b553664c08d64a9972604862542d8366506ca6c53df861a52ea9adc1bd0b4214349a48e45241a4d6c0d9941b2996004a9adc1bd0b424834722850d0a92200c7f3c60f298937966e78d9f123e50b25bac17f0b1306ac0ad41bd8b1206f44888b751bca1f5c91c8fe709fa4d6c9ef934700f6546a9efc603122239641f48f469fcf37943fc8fe703662dd40de89111bca1f5c91c947f2a3a1744a8d4fe7837a37945ba8fe70ff251fa92ad2d5069937966f2935b16ea49549ef93470c0606f42c4951f0a9213d457193471ee5547e3018911235a1bac1f587c1107949566f2860316ea06f448885891b1a34a43718039007a46b42a4865915c72b8c4798a909bcb2dd40de89110b1211248f290df1fce4954a8e85d10026142403d88031bc954764889405107223941f586eaa4ab0b9467a80789fcf244437186e511ca0fac41e4b7596ea495427e858926b606f448887d724723f9c80f951b8fee53527f3c91124723f9c54888ed0fee2a6292ac1bd12222dd43eb92390b1249540d9901f002623c440681b329a9545630494e2a4ab06f44888b750fae48e42c48d8d11e220348d58b2f1fcf24443088fe7001d46ae0d580770c221b9a478d47f11e214125bad3df0b1206f45ba935b0c062444a8c9255002e003c90c85d123be54548d55255a7be16240de8b7526b6180c92a854909ea538c03d9153a2a62a4292ac911235a1bac0ad805f00ba4cf49f051aba356495428355198c061b8c37391ad23be54562a48634a7bf06f448887c124712dd6488844923ca1e545ba94c70dc6407c2e8934924ab01849ef4b75889224445ba80130dd6142c47288f180c24f823cac2e520864f7a0dec7950fee16243ca87df037a23c492a950b88d24b8aa73c9151a521e5c3715255a9ce495423e48f1922a020416e82d729163d4486f86eb00f20f740a884fb11e14d1e00785c921bd49563eb8e972969437e48a8611268d3a5e48a8e96837b06f492a890d21bd49563ca87f70f2a49540de85892a2a542c97152f198ba33546708cdb25e230aaa85d4e72a1611bc27e94e70fae542403d94b5294e505aa8bd4751e130c8478455158fea1e5292ac7950fee4952a89c9230e0a32547e08c96aa23196c3298697244d495692a92e2aa1f3184672950d985e54145e852558f2a1fdc0de94e724aa542ea8394b4aa13)) (q (ReplayFast.packedGroup 6 0x6c4ab5415591e212c487f8155062e4b8a4fcc2b303fd0c5e03f8f510c06457447194b503a61d9408089f882ab12c40de88f121fe140403f8f510c064574281807d11561f7c3eb831702aa4b8a766cfff19c5386e6308ce518ee54149b1415591c601fc0aa85290fda43920aac8e30c0601f47658ecd052e055407e8e1b016555ae0d486e4a1ff43fc971555d8eba557437250ff80fe3d4403e87df0fae1fe487f807702aa1b943b294b4aabb06843d948f191e24b8aa7dc1791dc509ae46c826b09714c8e488856f2645490e17f82c291e3557448884b10fae06f4a7d8fdf122251fc4789243107a0c947c2957d03621ba2990c9110ade4c82ab4c2470075559618d839d068d55763fc84b0aa3305f477154fb8c0623ac1928327165d4f8e474836f207e4f8c01d42a591820a9445d466f97c630048478c648cc7198c6548c990cca2fc2331c663191a19bc5f154e587b20f54166827aa95f10546254fd982fa3f622a3c5490a8e1eba9f1c8e904860dba9acc8e9204a522a833d0671775497665087051919490ea3f88f1293200422c4d359181112c6a6884b08a7f4e0c8118b70896312c4a8e890d295e14fc03f915d1ea215a48d689411a3215242a3893b13321d749218d968a7f12c4a8e890d0a7e1624a7795188b1349742c4535b814200e229fc5890962547448694af1fbe49749f188172a32152429f935b0ed91626258951d2ade53bc258951d121a52bc0de85891282520456e893b02fa15244cc8ee3102e4dac9714589896254744868588896353442585499906a0b7c41e4239847207fa258c4b127c65262a71cc5b135a30a21afc32706bd53764288bd0a7c724444038fdf0f8249748d685072ab650149f1805f115206b4a715499896252bc40b85490a7e4974a5a935b8f823f7c3298d630eca4e64a5c8f930fe60a04886525d8f823f7c4888e450a161124030883d22ba512c9f044b1a9a212c284dc7cf1f2333dc5e845898a161424224920d00be15242c444b1a95e06f426d84b1090e526492e8f9126b62b74a4081ad0a92141c02f939b1dc655c49714f91a4ba3e44403909aa84b087c1a3509b8a0e166ca7291ad28493e4640388e324ba141caae909b25c63e44ab483a90d61426e31a94b500be1d943b192e3295655ac208909aa4bb201c28444b1a95e06f426d88170a92121c258925d29025266377952ca9034d6c56e95730c695096a779560a4bb497447188df0962205c29f8549296a445c32b87650ec61b349cc8635014256048119025045a017406e93d9a2064b8a92ec8e311be12c440b853f0a92563c36686352662034c92e8ecd0fd617441b78367115600e41a19024a4bb497470f4f8791c6237c10c81ff05660d32766c8df1d9a2dc2258c8170a7e1524722850b0892017c25885898dd64e6c32b94b48963142c03088df11c65624258822d296a1fac40b853f0a92445c32b87650ec65424812803927a24b8a258c8e30892391440b858929de151c2a495650dca1ebc9ec89930962005405194808b1356243f5850b1c8a205c29f85491f0e1744455807d05be1db432b8589002a0284a7d458989b6395424394dd219a080497188e32aea0e6c1b88f650b125094029922b999a48ac6074f8791c6017c224881709b61b9488b939b29320dbc7c3558f902e563688b94b4ab13237c40b853f0fe61524ac494b52b17195c07f92e2ab13237cac454fb91c60184113834d279253ec971558996e2561e12392e2ab0b312c22d8c30ab07102c1ec55818cae02847b9557f8f920a1441e557d835205541b781f500ed55ee37195730dd555e68ef834ca95f5344a57557791e63292abac36906ce00e41219398aae706b48ef557191d61f9c1b7556f921a1b8c9ad8448aacf22941839212a95f52bc0de95670ffe46b4283850900be4f8c804939b035a02bc971836f049240eca5a5567a95e06f4ab3556d99862fc433a8c98aad7238c73d5567a5c6559ca5a956991c61d8c3b2864708220dbc7c2803aaacf52d43b1876508223dcc1238f850ca2080a973c13316c24b9c097541599a23364672941519ee3af2aaed55d25c555962a485470f59558e47a8c46aac31b943d781a129f1557e62b845718d9557647191ad0a0e1b9402f859b27360dbc7c287ed0fd6092401d85d302aa003aa57d4af0ffe556e8d685070b421b8aa57d4af2969556662f845718e9555e62c845718dd52be0de92e3222e238c8d6850700be1684372939b295d54fe1068c2caa3b1c8472254e3801e056a9bdc7171c894d6e371951900fe3d422c4ccd5192a4dec65f41bda9c61fdc0de43599d8e318a0dec359122a54fc2c4860f2a3a133c26494e3037a4d6c3148e312836550c7c6555585c21fcaaa9c3b306915546401850caa7f538c3fb953eaa87180ca3495430cad54fe0de85a1269a538a9a1c31d2a7d4bae404934299eb11cc19192ea8b13133c265860f122a20f491c8cf507d61bb40d98588aa9f183c9ca8652aa9b121ca96554b8f9e349c6e78aef159222f466e8ebd19a5538e1ac94e32a93245430784cf2a8f38c49715545850e20f2a85c7ff0a19538e1ac950b29c5550e3b19398aa3b06cca8e553991d60cac1948f72a9c706f42d083592a7246549718603122a0c8ca7195418fae23aaa71c47323ea538ca5a553f865208a2a71d4e308fa06bc0d98658a9c7) (ReplayFast.packedGroup 6 0x3ea2a5fc3e5107915161948544a81b245437186e70b2a05440314b2f82ae0fea224c32b11d5099e8cf826702aa24543e0954684cf467ca068155122a099c3ff955b235a457429a880121be2cbc2838061045a52fa133d40d233e055448a81bd08922b740ab8159165e55c4403955b047a1f1419495872a6a099c7d092e2ab0f17342e887f2aae31f14194891515ba054440b84ff00c60a0c1f982bd2b0e540a224d40d233e055448a85350a1614242248061100e437c8ae86e3045a2cbca5fd4bf2a7f0ca4a9ac7c524ca0914008540da33e055448a87d70fea503456e81592699540e14181fea81b1fe40aa8915233e1f5c3fa947f21be4d36475920d86523ec28cfd4d10c063ed281bc95719b13ed63fb8fb49fc354fc6084fb180f201ec03b95089f4f33744468ce49533263c7f04a759532325a355c4151f81151614783fa8a6b055448a81bd063a14d42a285a10c5e508496a8fb124a9151629a860302aa0c7448a86ab0a8a3e9c53a85490c5a1a2448391ad2ab60d2c47590df03e63dd253acfa702aa245429a86030d56151451c831d09b618d499880d310061ff4402902d003629bc5458a73158a2a9453a88510bc219fc6e890009f4f055448a85350c061aac2a2831d09b61a6c8f880d30ffa2014475902d161229bc2db8a730036567c54846ab82aa245429a8603063a06f47d385490c5a467c8d690df0d5600e4ab890368d57180c48a86aaa3930c742129104a33f1f7c28192549f4f055448a85350c0618d40698f3700a65032355c31d2059151618e95408a6b54d40de81550a6a0c7448a8a3921be48342a485450a1214143eb87df00be47247d387f70fea1fec35586af2ad2540c1fe934d090e264cacc8a9114de006c5628ad5151a0bdc446919eab330c74ad387b30eb65662ad3c121024a520a9a6d0df2699569648386a91bd5540e1a68123068d4836a81850910064832ad1c70519294836a81920d0a1205540de853521be0c743ff8b2f253e568ca5a86090ca61d8cacc55a38f8a245403f807d02ae22ac1fd95a183ea1fcaacfd23b15a9566618e89150f8a004414483fb0db623aaac7c7051985562647a8c38aad3055c3ae86e4aa071fdca81551da9160a4aa81c7d702aa2454a5a92e326f71824582535f911a310a9a6d29f165d49969328010a3930c74212922926bd14d618e89150b2a112496a87df07e63c7492a81590e760a1c141879682ab0554ab48535121a547449d8941130247247b7934ca393055429a890d2ad2547449d89011282442c2ca95890c0655ec8cd4535aad205540de84db2b124dec40187fd100a46b4283805f0b4214d48e486a30d12241c7c691ad00be16842588061037a136c1b387e70fd644347c98e08a39312c4a2786030c6a55ec4889245202a47247c8d58f11ea540c6238c151f2230c2a30c38d253147261d3836906ce091c9ad50158c0618d4abd8911289e265c7b2890906e223d480a91c917f2311c61f8c15186251846205015a0ea03748aa8e090dca1d943b184108a6b200c8d6850700be168425880610ffa201426d85350c5a1a24483834b15d248b47c645358962180c31a933101a655ec46f8911248a566492b87650ec63dcca848245245a040c32b850f2b364054a8188f515622fe461a8c43187a29a42f0803f0a6956768578cc8ab3749146688cdf1826331c6458bf50bc219fc6e887ceab33180c31a957b12224cc47045597911a3162ab0c3170209545e6038c6b247632fa7fec0811ff912c647184b0a6f70554ac486032ad206f49bd869b23e2200c3fe91ad0a0e55ec02f859b11be2444ab095170eb61d74a8495932b2b00a47c651c9a39230a2ac9c8e31f1a526cac8c24906cd3d964888f64ab1f33446308ce519be304c6178bb518915626ab48fb502a955a63fb8154aa4b2a0c30e55178eb25582a6dc6032af62b747a894b180fe477aa57c5f900fe170ca7c549b92060eb49185257a4ae19529a4c6a916112ed64288bb4a57f33dc3e7525d86360e84a7e88eb03e62d727a5c65f1e9544a617b93749e073c0ca4d4ee3a10a31eca6d8c8c9cd349746554a9999ba1c14660458f869a0d1c1dc80de896323a4375915d1dc5055625881550b1e1c849a4458f82aa46542d086ef09621f7c3eb81bd09b61fd43fc87fb1c96180c31794210e2e39a40298c5d19c2338c66d8c87181e330c2f0858f2a2e549461592d9296a23d45768a6515323fd41d294ae9533462486791288b1f336c6718c5d181e338473486ef18e6115ca588a992a4a163c6154a99a57e0d341a582b325c64afc58286cd1f5a03fc1ae81ff1531545ea8b9175063e2a62a57c2c9172255a2884c9232a5e318460b9325189523c6a9794af182d0d7e07b939882ab12c43eb815511e21fd40298ce325b252d4793835f221155f630487590dc50cfe19f88ea82ab12c43fa8154aaeb0d9c08c836eaadf313422b8c62aad71a749985521a07e4e641b6415582aa4b8a8e5c8451179445e3048759222d05560aa88f109624424a5a5137a7961ec2884c6090fbe1f5c0de910901fe00e419291cb1ea25424812853f0ca21924a7c9136a213442481d95092a420dbaa86c0a9007154165348ad0a2133e141248079064e0dba87fd50d18c1055625887f502a943968848c609b2318246c84fff98be31543828c4e82ab12c43fd8154862f))) (q (q (ReplayFast.packedGroup 6 0x2634471869b0eb2564c06b8ff706d23e325acc69b16b21eda745d09b200252f43fb880309b64b6ca278e8aa97b1d8c3b28012a003426c26784c90996183c00c801709b613f427a883b11c652cc8008805132e402496890751c114006a59900925a20e9c80083691202558499892db21ff4914a2790570f9e349c57790ff11e631445e88c1ea9671d9491fc6892a8540262e888aa9077136c375957b2902402441d94fea1371d6c3ae801289e72ee4a5e944f09e538f66448c9b1822333c662877f17e513ce27994bd003a132c30789150dd605445dc84cf1fc605e484d923f0fee2454267860f1006136ca6192451c6223ac18e930b0f9e23d46938c15188e2bbc71e509b8c1e2454265915d00261d8ca59502f9006011a279d4bd003a132c30789150dd605448ae8bb90e86133c7f18179037a546ca9a80810eda20142794ddba6164afc80544f3a136491426784c9002e136c71888eb063a0f8c9a180e3205e13cca6180472ae224044818657244e04cc0da8ddb2b1a4c2c47a8cf92b1f30f43828c36ab1b335c6448c9b199e56b46625579ab4632fa6edcc85192e29d466086711bca376aab8d0c51f4a040c25b89070cad54d648a860f00261d8c26d8f8d0646550496d88031d17530c7718e8aaa370074265860f122a1bac0a8915d099e05e42648019247e38c400985d125a152f600e860f0eb252ce267945f922a4292a06d24515f62be469e8d9f0f9e333c6658cc9184a1aac636523f899e132427e84f900c62014546c27f11d60f8c9a182c305b22a3288bc3f305a612d2852ce311f19426e3ef84fb205f50eca9a8062a00b0c1c25c50019aca0e9c83a868920023fdc37588e306d140067ec90089fc724440fe4e89aa563394663897318ed2ee63fe817896b3183c00b8635121206045dc811f03b5280646c8c7b0cf22f9246cc6610cca2f822a3cc81192619e45f5426b922252620bcc01d0c1e06f40bc826b2b1a132c30786e3121a121c00c8d8d29ce136c46c85470996183c371890d090e363426d84fd0715151e00b84cb0c1e49d42a384cb0c1e1b8c00c8d8d29ce280426d890d090e2362500c4cb0c1e1b8c48688e300323634a7386e5002e49d426484fd09f62d6403f807d062e17e44558d910f661ebc50089931ece1aba5acc7fb121a1f7c24388e31d123954a5a86530d22014c62e8c99181e30ac9788bf108162bb4511919284d70074265860f02f21b8c48680191b1a539c372801724ea13240de8fe312d6435c1358b5923a53f8e00e81790996183c371890d11c600646c694e70dca005c26487f510022d6426d815b00ba089c744805318ba338466a8ccd1856212c84d4f0b91c60e741a44e89a3a655e25acc317150f3644a5a4979a57e3a8a46bd55f200a55622fbc8d70f5d09ae4c784b911b61eca0bcc01d0996183c00b940d02f22434375915d297905e6ab8940d003a06f426d8179122209ac2fb8e5529de25e427a8f0b00a6563ca8d497989b6236640b924500a64b8c66694ab0f9e33dc97845f79222136c27b84fd29de0e2e0298e89190e32643388cc284d7007426784c9296a1d8c3b28013114a3f8c3f94179803a132c30786eb281a133c0fe813522ba06f426d8a870bee05e4135880715ae014c91f426b89b6395440b826b00a64b8c62e8c7329560e2a135d0a5205d05e600b900902f201748e984cf099209ac40b94b5222e25e2135d4ef132209aa2fbc4db037a0074a06860f0996457426781fd0dd6005c8e9900902f22a1c46c805d09922004a7789952002020445285f716b12366a5988d906e2200456b805318ba338466a8ccd181e488c425839b0f9e517c61554b3931e1d6c25c830700252a1e00b84cb0c1e1bac804915d23a604d426784c90fea1fec5438ad725c6359c0298e5518ba31cc1c5c45707152a1e375817900ba52d4abe8979932212e495b947d0fe525864b08ce319b625946394961950e52ca4afc95f19c631cc4b38cc292bf25e44b0895f18d525e6663897918ed56be42195ad911a4d12ad5c2932b4f0b6c16f87f2ab3f30741068c00aae353bc4b5555ba5aa0fca852d4ab21495526213953584fe490aa06d54900394bae622845b18e5467e307954699d733ac1bf838317f94006009831106293f8e12492e29a2f3f846674b5991ba2a3616a87f28a6b092cac343158b86174446e426791ea31020fec60f22ba4c8ca4c8012803b055448a919f04ce569c0aa8915233e099c00e8953127607f486490df27862b1454889570ffa006a0fec1bd02aa54d400e82670a6a07f4aad957121be2b145488957003507f64a9880910224bac8d685090b36437c5628a9112b6256456a8aa50d363f8c5ac401da33e055448a959f03fa0074a738d33205900760fe959f04ce467c0aa89152192437c37583e3003a24ec480897f205a532200ec155122a467c13381fd2b3e432437583e3205a1ff400e41fdab3e099c8cf8155122a06f44a081fd29ce50341948d1683fb2454864915d0ffa007419481f707e60a240fe95870021007686490df09b61ad4546801d062a2b1400d8a91111a21143fb900110063ed46938dcf151618545778ac9054742bc15155a983fa23aaad3c6e310061fdc8d6559f82aa2454133919f2ab655c437587c12b3320f41f788eaaae3200c8d6555b8fee099aa9ac915253e1b742a24fa98652) (ReplayFast.packedGroup 6 0x556a0b81548c53491ca10444d8ad6004a135c061274105560aa865a837b3c741fc82dd0525056e15e844c82ab1ef43df8038803b136c00e86ef0b4209ac0aa87f710061ff440286c923ea141c314862f0e421c5ca34801902b6238c4888915289e06f41f790ff22ae50521f7c3b316b906f6a27891512223d940de90ff22ad06f64cb8e171c11056e0aa8803100a011c00e85a10d921c8c30187f7235a09ac37683ef273618bc3148507002e056c0d0812b23ea51a438b872128421ff437781bd09b6513c5468d1305660abc7c8899712120dc47c6925d20012a363fe880510061fdc70443ef82aa00742d086c90c061fdc401933d11d646b413586ed0a0e006438b8721284247d440287fd0dde136cacc8e31151a4d0c1f183ef248a4b44161888b05d2513ca0a8a87123e552c6674a8795da2bbc69e8f3d0f9e53a23ebc60f0026055c3764155803a3c143eb815509921c9c486860f04d6132c376939b002e2a1a3ebc01d1e0a1c84686826b0b4206f46f287d723ea14342a494c48faf06f400e8f051a1a379448687d72a8d3c16135801d1fce2384488891502aa1324782949f29693c16a5a87f5090e13f426486ef09b6194c32e80531932336c7828ce09fcf00742d0919f23ea09aca93919f003a16848fa826b0a1a142c2a48fe6a33f00743eb919f0c0618a427e81552a7252d28cfc7f90fae09ac00e85a128fe141400b860f09921bb40bf919f27362a1e543815aa05331cc20a8c2aa02b32443a58c8ca01b40348724de5922a23a436992469b2332442f08c7897731e9425c4975a4aa0c74158955a871700f401c865882f31bb40bc924706561e5a135c01d0b420e2c13586c98fee5542151d44f1bc250b2135c26b0716007439087170ffa513a135c38b100609ac1c5801d0b421fdc286426b9b221d6400e86cf0d9a1b240de8629284209ac27a82a302a909ae00e8721284218bc3918629071636443ac89750d9e1b2c36686c90b421bbc0de84db177247d4283933d2966195c00b801911d609ac40295a7202a240c4cb9195132e0bfc02395a7248a50548149475095a0cb40999159111639ac6f28ac91176470467c8cc50bc232228e0cc812b3a32f2735cc0d19ba332c62d8c2917de08341c68e6aa053491425982c32052080407d9338a32b50ec1fb501592120d5ca0a930b11ea310c1638c469c73300464a8c9318ca18cc60e4d91871600742d08d910e422ee4aa84de1930238e26c8c38b003a16845dc95511bc23ff400e85a1177247d44ba838b0d9a1b2426d86290c5e50846c88019099e13d440288eb008e405480492d10fe60d8c1aa812f1c1140566f0801d284236441c58805099e18a45dc89750dde06f426d8d1326420a1c15982af0eda069c7c8899712120dc48008dd91f1940068008cdf19ca33446178c1316fa3182800d05711e6329c1638caa9f2312e448184b29b23007436786cd037a36426f0cbb9071600742d087172aa136460aa8179248e0cac7ba4bb98fee0e2a4bac7fd071700741c5871b12ea3644a5a81bd003a1b34367838b1a1a2ee4a5e8d3120021c6c3938f91099e132400c80170d921d0c2d086ef09b6378428688072b4e014c66a8cdb19c648ac68c82ff25c60b0c881822901be54ca6f0c4cf0992006400b87df09ee5504ad39015065a456444582d90586014c68c8cc31932336c6438ce318ba31cc6f08ec6a02b00248859243133125d64a98e3912bd25764ba895d299d34c62198d3087173e446c88bb9003a1bbc26d94ef2002121ca9684db09ee0e2a800c01d0b423e443fa950a9f232ee400e86ef09b613f4390954d003a18a45dc84fd099e132436686c90b4252d43b292e30cae23ac1b194b69d1733dc7a14e3da47a2bb26c8cbb9003a1b2c267826b297a52d25dcc01d037a05542d08bb92382142a5dcc6cf232a1b3436494210e2e0a8e0bc9247065653220bcc32905060fea00ec1bd003a005c00c860f0996132426781791fc613cc15186e529ce1ff45dc8e3d0fee200ca2784db280e530c03f807d062e2d644558d9121fe36dc9684e3da4ea4a5c3fb93ee9bb70eb4ab04bb98ffa132c30786e311c60064a73801724ea133c26484db09fa13d427c8bb9100a51a43728ddb00fe01f40a5831711564b441b48db7120e0e9c80a4ddba9f21a8c7044bb98d3652bc3d74b339c7a30b246bc6a3266113ce48689410dd6457447583e323a50a8e2798bb90e86007426584cf1fc605e42648019002e06f474582a316661fdc40184db0a1a017c2588805289e530c5ac806100be49141138ddb2792163c7c8940d04921fcc44589512aae235c5548d27156a2bbc412910920160f347ff4ddba89e530c5ac9245275a3e442c783fd1bb52d66922958d19b92cce1518e8b0996183c00c80170eb21fdc40193ef00fa136c286940700be1bac258880500c2089c5998b75275a3e32599c05f16664f242c795931f22241cac84b33a75a3e44ad28b0890770ecc1a342a39d1601f40408743099e1324265860f0032005c26d86b509fa13d45ac876d1076238c4028f59016a1a2432b944f248a185403e900101f60924ac8959b0fe648b41b883a7111650344a895592aae55bc59988d71566349c6e78a2915de2b2451591e305454006a7b8f91a48a3e425acce8b010213d427c85f909fa01f430780170d3618d4a408b591206)) (q (ReplayFast.packedGroup 6 0x3f8aa83c9132a89373648a8dcc82ab23940aa4d31921e34c29efc87b27bd4d1e9a39368a7eb541c6c650a3863e428a04ac90b01293b2e3e28ecaa16f1a4485b4d0b92164fd25c6c31b1a15128e2518b8ca21f243c88750538492414a6e3c7c91b8d40361e5900cab332614acc555b8f7e57caa8cc7212ab5490e48a92429a3b243468e4fa992263ea22a2c9130a894d664729358a99b0e6ca664abf921a2afaa41c31f29054f4e04093d29473243c51c530f8c5e4c3a8e3c987238d53ee1f195188c9b0684a7d40ad8c9a02b294ec2c12539597e044808b0925597617d848eacb721dc49d565981365392ab7d56f18fe318c60d90dd17c1595eb1d8d96acab1664442565398d631bc9a28c629bbb377466f565197ea30bc86e8c76ac9f520466f564d999630a45f78c850efe3032b16d62d19a14d164219344ac6f58dc614564b9992320c5578c0aac9332444ac8c9ca28b36d49889144ac8f0884ab25645a932344441e5643a57e4d8ab20c1a303b558fe6498c1d192e2df4600474d8e9a33f2b1ec2bd00c537ae18d86110c1e473cb008deaac77028c0bd80deac7334ac1a45637983225ec611563598ae2fec60b8c4b0c663162b19cca3183e319c6018633194958c66128843184d444e8898c96ac5f0afc49e562d985e322c609877f17e958ae6368c57184a33446498cbd17d6115c86e4ddd915a50b46178c8b193a31dc6638bf509d6178406181c31bb9434e4c090d2ab9f30bc645928718255576486897f0e363b1449d910b0b32167caae95ceac53322c64e9345198d533e48694cf2a35589e8f286e8ac3b0afc9ff961d068d0b4642182d0ac4b48dc3e85623a0063182b10ccc711ea30f2b0fc2f728d5587605280deac370dd41c68bdaac334e64007916eac2f263435481d9077e167403f9336ac2b16944445613a6163342b08c6030e2e1a6c3184f1f863e3c7ab07c1070165583601c8d56ac174d6c5ae560989d6322ab03c97126c5572e00795caac0b080405a94fca5cf03641dc86a325cd580e1c38aaea0e71aa48394ded89d60d241a380b5040237b2b00c1ed007557fe4798c02a7ef4afc9fb55fd84023d0aafdc3ff155d57e600b8102abef0dd461553f18dc64fc437655f59a1a1b4443a957e80b3031402c55f390fe086c3f155f184461f8aaf7c5cb0ae957b647b8ca4abd732fc0e18becabd30884a9d55e782fa018aaf2d51b2bc715a441a55e191ca34343688b42abbf087cab255dd98e20ffc61445cf8b9e172c26c807aabb70ac468955d98ade2d0aaebc56f16d957565bc82b30895574e0d281af02615746a94891f12464e7c428840518e149ee007801124f629caae7c05f0b4a1ba2a9ac6112a6957362cb86ec9ecb21ac7b255cb8022004c53946298d9e18a2ae4d57919ad571e0eb87b2ab8b54bc49041fd8f8e15c40fe483391ca05644199242833701740cd4b498c1e2d22ae1c0f50071016605e8058ab831c84301890d127e24ec218910b0b461664adfd57b259156f65278727121a56ee51e893eab7318d4aad915515b956de74089b68d030ff44a1467b8d0219ec64855b5850e490aad9c1b10ed93f6e0a88fdb1b99537e4a094df01aa293a9eec90d27ba4f6a3c6c60302b20cac3c64a97a7fe5082389c04f152e1c4aad8c28f03fd56b60c0818306913d3e7a7893aab4b1a8499855038652540aad1c32907f1567616988dc9e371f4c6b88f1a9daf0b741fa46e98dc63b5c374559b95ba4b22accc87b087a250aac9c50f0cad48be009922eab1b50ec23584b8aae3005406f555b8c0618c2aabcbaf09d6485aaa8c90d1a1a1b2c3678433050e551447383f89c4f113c22b846118e6389c622554d98f61d2c63f4e279a320e8c7134091864a0242a85d43b2a15552e92f8cf708351e36066878caa871c2442d891ea95b10b410f831d068d103642e840d124151c648880190f8e52b21ddc3bb03b212f29dec91128e134a61958d29277a003aaa0c9111b9a15a441e4dcd863a3734031552d94f654b27fdc7c906523feaa9ac32b1a5144ce23a8473226554b667e85e503761e1aa38d42128e1549e044808b092144d600791348be317c42d34df9aa163f446fc551ba2162502a85c9112a153d7e450830708d63d7c25c550b87ea0fcc0a894fe96931f1c5a454ff850e018aa7bc7190b4d53a64888d0d28dd533e2b485a6a6bb0bc49ae4bb185622ec2a62c4ed10b61f3aa5bcbc511d2238c3414bc59b9e367c5e24d45841a3d0a341cab71b3e3af48e98d4480ab01545f1868318f152ce6b48368a95f4c7460354a981a64b22a4fccd3197e422c45d548191ea310a14ecab705395066387870d1369503620294a8a45b03cc01c47dd8fba21bc9654ced8c0633b20cdc60301b648b20c9c19b0325501e20583d2a7df0e3c1cc8bd88327064c08a53ada8761e6a9d0c36f06ce0e94ab0534f884e0ad41f9479b86461e6a975d2eb19c53966a108e58a67331e43828c7ea6430fa42b586eca58b10cc686527588ea11cc008524386564d3a916d4210c7148ae30786e70dc605442b28062a3a71bbc2a786e29a530564694924707ea1bb4a108fe70316165c3a0519f8f5a12b43d75133801e44ca87fc60f0c2201da802c8e907f5400619192c49fcf1c64a0c4f658ade227ca0242a788d20a9a782c46b20093826239800e951b18c431c80d90d61) (ReplayFast.packedGroup 6 0x5a066868de5297e136436b8d3129d322ac9684d339a662454b784df9911a32524e2c9c5198d34ce4018d3326d237e43fb89150bfa517c474860f0a5214247d88b2f11564014b6993590dc25a649729690965f24543f9853f03ea2cba98cc2471d963e141b388ab075a4c62a5fc725286e34343938915149e0a1cb404df9ade63e32699c9151a6623a46fc88730ad22504a5f86e49a67245447594e91a6621d44a056f387563e82545c7c50f8616dc548801b154a2b6c53995af15155bc66868de521495bbeb298c64addb3ce464156eb949e3ca2b6fc6ed02b20fa4b6f88eaadd30eac9c7546f80c21c64a3756e7ac760fe26fec9151bf95b9648a8ed724860ca403c56e3986625946215695ad2a3b5ab70c8f718655b7e3de87bf00f554767f385752a3937f61958dfcaa3b245414483e52a3a1baab6ed2d507ba4a742cc86e4adb70c7448a8f1d07e605440ac8bb10b1d5b6664d8ccf191230b4608800b17e55b5e8fd91352b9657ccaf2800b2275350e6528c67183e328c6a18caaa00b2454b6990050dcd5b56afa8cacada74da4144827f245601e2933c8f724cd563617f958ca66f0efc0ec9336aa43060425e42d5931a481c23483a70f3212ecb3e82d52a415b463dd828721d620f2b67cc8512ca318ab66c97f2b7904b61df81d90d5204b2b65cfe728dd5b2630794c700724f8ab63c3731cf15b16b39815727b6151403b567380fa01fcb395569922a25fc38d8ec5258a407421a94370b3e34d43d987ad2ad21aa40ed54e3970a538ab61c0c306715b06af9922f2bca44d48fd913b0efe572ab5fc05f00ba2222b5ec6970ca52cd659a8b7f1786270ab5dcb3116f62efc4e156b9807a00e432d56b786ee3bb2b14ccdf2c523342496c981125a4072b46c0fb075a5a3484a56b588f6548280bc8e706dd20ce3048915063a23ac8b2803d02b220cc3b29017001e02cc1a08ed6ad671efc78a4ed79dae0fe2b58c8f5186903d607a8656ad5f04049cc55c992462484ae4884b1f0145961949164ad5b5ab463c867517c15ab6338867f17c557ae62a8c9118d62fa461183ff23f955beab78c4ca3d357ac63750d9997a330463f92a7197d42fe1ff8671148a2a7c86c848b217e47a417756a9ad52355ab55cc4d21262feab54cddf1b6d58b664e962d198d4ea637693a90dcd5a9e66b8c2d18ea33743198c10abd732fcaf5908b0f115a9637185d30e4a17fab51ce39192d5a8665f8cd319062fb45d08c0aa9371d8c3b2801129354e3e1918473271d5a7e4218edead3b0dcc1bd8bf6ad3730546208c33188618cc5fc56999282169ca1b565398e2594c6365631ac6230a2b4bcc3f1882210c62144f3922a13cab4ac18701c913ce27989410aca50dab49c2bd04595a4615f822c9bbb37746684d37858234da712c0fb1c495a3e2d1850cab7b56f4962568d9bbe0daaaa8c03900760daa927c9150c120ca41958f730ae255445278933249d55467f195511e515a06b409506ad17088484f56879afa186a419c15911ca245441996870dd95a26ab18ce4a6df2ec411382bd24853f6e18e84311fb656d47e8803b00f201dc01c936e9fb7343451c88731fb55a1e2b492d49a6f2224b0a8d36ac1b45dc9b6803b2c195a163dd831d043a56c26e6c86f1b995a0e00e87e2ad031b5c1fb567fa48e0a4ab3dc5e12cf559f61918366acf70bbc46056798e9631dab3bc1bf0f0959d60dd8788a58b245449d92c5127959ce2b887d6ace315c441f566f84d65852b36c32b1faa491c9c680b2a6db1f1c9b6566b922a01f40ab86e70dda165c7f5826b0e820fe40c48d292cd615d400c8292acd715c41478076a66f1aa499b566991ee30fab33c22f26a90a2e1d4828aaccb244438d897f10da24eab31ccad12ae329ab30cc6d23fa2faaafac8f71891579600780132bc957ce007801300222a2aaf2c01115b5553e6eb9044aa2b0ffc8fe904517ad0cb600b801906594e9e632897319211a9e35381cf0f613a9e0628ea6a57746dc95d4fdb92223f6a694c9151a51197e32f93a6a853241ca144161802a05825d0c67f174143864bf90e09bd718246f5520d86564832355c9710d55526e3b295148baf06cc2eb492d925a3fca9fcc43927f101461948050a30325948c0545192b6016a915c91524554f6e48a9534a72b14949ca53d18a4a553a4b4c3b512d13f8e2b88fe29ca7242c9ed4e4d864e4f425c6c42f17192afe55f8e4c95c3260c5708e5728a12c1e4c38b071ca6346284cc96f21313f6e7ed80629a530564694545792e6515a0bcc91502f150a61d3949a9c372dd470d52578c12495a0b0d42902c13a164878e84a7fb25649fe4ba192f62e82870c69b21c1537e48594dea92b242caf2520d91ce483288bc46b222d06f618e81bca92306a4a4a547b8c0251eaa17c28f285d175e03e85d69b930624a484939901a3722496c939125942be4b190aea8170184a0553f980ba4fe2028c28f00a1490618e9240a4f7004c93d46298d9a18a23ebc9150fad25d60308974a9b718bca6d53958f864e528d5c1b32355407e3e3901eaa9f1f0caa7526586524992005c67900150e5e28d8396a8df244ca375477873e51da1c8c391025925a6300896885eb25c417a504d8cea4132772c9591dc944464869110a077092481d55d992225762adac9132b69578648595f4aa8b242caf04fe38f8e)))) (q (q (q (ReplayFast.packedGroup 6 0x24fc4a089011206210415f91cf045a04cc05a8ec120ba3c54645929119a13c568748ee32aee22346f68c849d8350b4b148ee320ba23cc82b8ded18f53a5e69486e49a73172c2e38eca9a530ca448a87251a1a50dc67ac28307f12a1e006808102b634a42348a870b96171c9684a8782b60034a638a8719ea245437186ed04d605440ac806300f64d3427d852309b133d648a856f2dbe33d2694c15b001a2454a63808100fe38c423e4cf59fbe15bcb3786e2950f531c48a844d28c64c8403d400d922a0034a278a8711ca1f04915901d02b22bdeae68af6950f056c5438cf508da11ac0084cf5801a1fdc402815b150e49d469494d70652006448a8f3719ea54fc116806104d63b02694c8030fee2014543832900320054006944f02b624541478d290c124a540ab83f9285e1fac0ff82bd045a5b74aa04d298652245479b8cf5002254fcb488b0e99eb245479b966a950f056c67a846d08d62a1ca844cf5950e33d4689c60f0c223ec267aca8702b620b467a815702b254246ef84730fe602747c64cf5922a3cdc0ad8a87105a003437686e70b2e09ac7f5857519ea1344aaa94e8950f0034543860f0c22182403b8f14950f200c3fb800d02b634a40ab815907d62a1c6c6966f1a252a1ea278a869a53200c3fb800d289e056c48a86ed0dce165c2b8966f0e8248e40c48d2900ee2a1eb5c929480773b5c694400d82b600ec3e187c5150e50b4236846b245e131c007800c950f200c01d87b90f824074545872515ed00ee0ad803b065249d47938f8c905b0b944554829a6be5a6a1f4c329122a4fccaf0828f12820fe40a88a4e807711341f488e90c1e522c01c8fb1007601dc86995bd08fa240c1b543e9889a2454a318e3107d2365c376872710523ec4268941b29d120a61f390d32dd6342c03b92f2889b1844195946282b71ff40ad43e58f861f14571415b82b640149ed922b07ca1824226807f0a4e194c32d86971d2e040a226c91507ca18249e1844c895332fc66996ed199111360ad900507ca24549ed922b0fee20a430493930952113437348298c124f6c48a882d2cde1b8c6c688291ff65ae21f2c91502b640149ed922b1a722a1c3fb83e5269a0ca4401948507ea1b4c4755485a89e4d0ca61534da456531c7d893931a03148c680522ba89e1ee4b794a87a456056c8028d390fee4914377944f10063b8ca618b5920aa247c5788a8715464cec2758c8d1922325c6c88a76a45734e40ad900527b6513cb6287f72cde2c3c40196f8a00b20144964d3982b624549b48179289e40748028d392df63ec490687f724561b940a8934d0a3a5bda9a6c17911024834a2794c30a124d0c0fb83f30506018c2d385c50b821fca9a1cb5920aa49141fe95c9150e4cec275905aa67723cc63d522b810224542e585610b8e3b2c402943b26761fca80ec7b92de94016401815b02f248ac3fb8881203a183c9b485fd0a524012915d01d02b605e49b496c51e2b183ca278f14a03b056c9b489150dce055c80e9509269a5b4c0bc89152456109c40283f30fee4d0c4409548a03b2454373815702b605e4a2793691b1a3c5640187f7252905e64c0901c82b724543fb815b0c1252140bc93db2cde4e4c69994bf1fbe3c52a5fc15b0c1205e49ed8d330fee24549c994852cde20b478acf15095309ac7d8809d09b2165c3a095ab095120b69ed86092d8a2c3c2e7c01300225ae20bcc15b290a18243fb89150e4a50dc0bc85270ca6196c349882d1a66173a0bcc7250c1205e43e08af71a6505e668687250c122454a5f8eb31e4e2bdc194920d089a02740bc9680a90b245430493690dce1134699c7c30f8a5ae2226c8eb1c620ca404e951082b72454699815b11ce1f0c3e2807b02b254d49b492471a19056e4018d330fee24540ad83e50b9e4f6ca619055089a148c01e920d205a1b4c1fa83fb1fd607d49aa8f8c889b1fdc2e783e5285a530c5ac92450dde247c5778f3d27b6020403f8915290a183c226939309b1521648a920d00f623ac36983f507f60ff413781f50fe6222c6a0949e8b9f0f94040807f122a1c94686850d1bca23ac194832b241a173c291844d2d490f967ef94bf2cdd056e69987f7122a4da469c96fb241a01ec28483e51102056cb7b94850b8e169c96a96fc82b71fdc6998d3911022454b7d850926d201ec90696f7290a171c2d386e502a2018c14183f302b63c3ca8156ffa1e2320ab7dc08100fe183c22686e287cb34cc69c93690fee2454906807b2df6171c37283e508625bf685196da87cb20143f683e5127e240cb3e8f8c87cb10cc1f29378adf734cc9b48d39241a01ecb7bcddb1f194d6664e8c8b185e304c5fa800b19a1376e1238ecb1f0a0d9c2e58dda9a734da44538d8d1ff601ea699c7f7285a34cc9ed96f310061fdc69996f72cde4f6c48a96fb1a724d642944d39922a4d6448a920d1f6223ac59786d31a7222aab7dd3db0fee50b4b628b0f2df3004c94a56f790062454b7b852909a2183c37156f78bfa34cc3fb96f711024f6c48a900526b3183c8525005922a48347d8850911d62cbc45590052da64d640a886e107e6169cb1e56f7a7b61fdca1696c51b1a200c94a55cb9ff622a400852959dc614a429f88a900225794af9922f2716572c94a801a9a671fdca168d330f825bd43928af72de55bd69b496f390062a2ab78d64d1981) (ReplayFast.packedGroup 6 0xff413795c915da2bbc5328abb095223d49af88248d07377434146dda986513c3b68ffd2686561c3cd824a889b005c6808013089a02743b644f3900a1fdc48a8f370452220440180e3001a1d643ad950908d655242798fb10a521a0ead38dfc89e73f9c071800d0eb654243ac87f71102007400b844d0fda134457180e3001a1d6ca84846b0eb24e847c6444d88d62454ad384d90dba15948ca40e38ffa038a096cf851f19038e006891501c604b422684f300320ca48168f270db62dc403e81b30a8a22ac93f8b2e89e704b4226800d09e6183c3048fb12d9a3dd2279c12d01c6003448a8e311bb613ca254c4a9192913cea31800d09e65b34ade876d1202493a279c915001a1134a318fb12a12345c3b6809d272a569c2798d3107ee3434341943689e7113436786dd09e61364364c5a30d91345e48a897f0e363b14a1b94fb0d071594375412d81c6003448a868311d2183c30486db025a2dc403e81b307f615140fa88ab25012dc6008828907f60b944018529204504b634186090c22183c47480e3001a2454a458f751f622dc45628077003620143fb88031116384c096960d08f91a0e48a93c3122a3cdc071800d100a1fdc3418d171a6e37940ab8d4300ee15c48ae966f106a00743f48b489a6f245469b4de5801e004c6f24d178d06200c3fb891516ea003444094c3003a345c40287f7122a038c006876d2a123c3c32285252a713c3e48a8f3701c60034ad38ddd1bfa01e426c86dd07f60c8c734c8f504ce20a49854d37961e22a4146883f0dba15c469b96e49c271d7484d800f1bcb4e1489d9383271644d400d888b24f64c526eec82d2aa9376e3b28f8c9a8706c40d9966c9a67248c42891ee9a2f1d94539c5d71f191b4eb3f83fa8d07245471883e887d733449538c8a87d3530400640e3801a561c071808100fe245447494c70db6091c9b840e3801a1d8cac38f0f122a00342e685d1010238c4968400d8ffa003407187c10f721f143e188e711ca0fac402868307d234cc03c807722a51a0eab4891500fe3fcc03d81592a6a4da49b784690e3a3fc440180472c2e0394b0743eb81c61f043dc800d2ad249143e287c311ca24545ba83eb07d216dc03c807700362b145488a7315aa2c9c341880515923b7c89a43eb801a55a45ba80e30f821ee492287c50f86239448a807f01023fcc03d81592a6a4da4376844f08fa1bbc2a788050fce4f9480e86d307d6247c68b46d3a03a44545378fe924910fae5778f3d16ea49146a140e38ffa00340718ddd2ad23fac00c8e690c120fac3fb8fb511024064369473bacd2328a369c6d31bb650ec87646d39bca3f9a1f5ce691fd60ca400c800d01c63774040807f2ad220143fb8fb511021b4c1f58ddb25aa5b6c23e8d3907421b941a3834904321cea6edc5611c250fae00680e300fe02047f58e690da61fdc402860906523774ab490ef048e34e437281511bb6113c1f581ff0402407696d8b75245629bc88a9245203a337c63b928f182540765ba922b222a4914873901d1a0d48ae5ba91cf245648e6b538ccea45749144798cdf18ee30bc98a8c12a39f58cc6534ddb848e0ca400a967d1bb61704a1450efa9ae39a2876c329122a0fcc1fa828302a21b8470980628da70ca448a8fe70da60a0c6f283f908fa0af412395029cd339a47f550e999962fbc606800b190937e66fc8c96a03b2bb469e87d120ad3fce29381769fd7245407194c7001a3774ab487f711020074680920d11d53fa647990ee9a87350c7608c769a8723cc6a14fcd9c62092a46cc8d90c313b0666f8edf1825377648a8e970ade229caec94c71fce1b8a071c7fd01c52bde1948019002a01f423688ab165d038e6ee860915ee0064401852901c63b04a9f807d11563b2c7c64ec19bba182457b8019100614a40718329002a07b43f9882d26323e326eece6915ed344e7a196fe95ef038c689800d01c60fa4a2f809d02ed2b8e1918f8c94df43a466840e3801a038c73486092ad229bc93a8f8c8a7b14f43d74a6fad8a572a071c0e30e83183c224c6110c122b8a096c60f0c2201dc5378a732916182447480472d9204b456a950b266e0184b6b82271fe104b6428931505ee44ec9ba83fd2db5038e40187f7100a0034ab4891528de5b2c79b805d08923774071874115ee22a4a5c812d2dad37769b495b5001e4a745874af78e82222c454913b27164e14009913524f64c5400d474196e215c45b64449922a59cc224807687d324540ac8af726d100363fe800c82b7017c7f4400d922a003404083e911ca1f0c3e287c100f605649b486ed0b2e056c13587410526062c921415b801a24541f488e50f8a1f0c03d81590dda171c3dc93690b2e1bbc3e088e7010201fc0ad943724863f347f982a3258a11f4a0b880510061f9c4818ee327ca0dac0798ddd150f23cc65390ed2c650fa60ad83e908d2535c5434e978ade3b02543ca871cd30ca448a902c87d30fa4a278a87001a020403f815b08fa091c69c88050fee200c74b86091dc63b0492294c320ba2d6482a8feb11e639a27f5c91f1e2b2bb4541861909d64cea760c8a71a913a5e19489151e6e1b8c376826b07d64de21f4ca870652518c1f481790da634a21f4c15b150e0ca4a3183e91e4e0054006808100fe245423e8247100a1fdc40180471dc634e474b815107d60f7436981df03fe)) (q (ReplayFast.packedGroup 6 0x52362d28738a91717bc2a68e450f5d114e175845323610d4e6688c9d27260d4c4ce54859276167c3db47b58b8a17443da4a918c0a181c54854718d123e32a37c3b32069517e1d095f4a83b036c1dc86a3283a04caa02c43b130224f23f7cc9d272619dca0287ef1975501666f8c13193a33449c98c8b0cee1dc47ef85fd280a510c3778fe30a12533aa21ca850c323272a02cfdf0f8225ec79e8a6721263ce4445850f292a3e4ca0287f32a8a569c2b8951f207d1fbe4858c131916334466f94430de225ec2f0861900a6197c5428d7319c632b479e8a67153a424c79c90cf1d8e222c2878bf50e861a5c32988e50fde568441b5443998e2b5c6c0c97f127a24ec397910a8cef322c64e865d0cee19e43388ce317ea331c1dc8d808b9f195407c85cea85f18f47c65429863a0d2496e80db28370afc03154198d1633ca97ac41505ee25c497a848aa82f238c34492a3235a34daa04cc5317a230829f9cc3117a230529f8c7bb21d61f8c111821d27c2165c03153db921a536a9d0d5db28e14e563dc88eaa7273274b048cd0a7174a5464c5383a6c650345768c0b18122ffc69e92a686fb0df45f85371830e57529b7caef1e7a2bb469e8edf181e1fec4038ccd254e321a961c85725854d7e10e9682a69b54bc60b5347ac7e313a9a1c24712060d9a2c7d53d0b1d4cee2688528a577030c73c467b82ae4ea2339c67b17c619cc5f4426b84d65854a3845cf801e173a8dbd1b728324aea99bc1f504954ace3e28b5c91f74acc47d532185620a4a87fc31b21fd41e64489078a1ff03dc87f531990920bcc45e4ce999d23162962d28f18dd4a960e18be0a52b321c2758ccc9a0732446818cbca51f318c9538c6c99d331349538c5686ff0dfc6745169a2d259ea200c401136d4a063dc9442a4ff48dc757527b9e5631b292accbf197a308c7958c06a49f364464b50ef927e43bc49d50d9a1b23242924c61b1921490e11d836ea3ab4754376522b973647845cb520d9822214460651f9999632f45f58c090b122cb463651efa53a50228eac5c709a24ea28d4c21d2549454e66e8c290816316a2c6d51b221650222c3c58d0b0e1e0228cc51909b144467b78940a21f1f0c3e28078a1a3088c86850ff873e0da2877cf8323f143b6887893ea1371f0c6808012a0c73354666884b19c1408e8228d711e5540769f885752752017c9cd5019838212327f5c31d24aa10b415883f89fd31f0c4754fcd997a320485c8bea9eeb0c948164f0f852e534a74bc7e706d539a663a8c11199e317c61682f71c270834704c3ff28d537f619186289bcb0e1c5eb4d2f864a34ba6eec4152d8d376e0ef8181030a18d26a1c851187d34de3018d3699db033431b4a978d46180c99880d907722a5c351801d19d934deabd86349a63328447b8c3c8fb346b441c91ad0fb220fa694c6a32541345e3ec801c96e34444a8c4b2f8c061c84ae0893f222246a431c4b1f9b9e17848ea4b039102007257bc911114e575a571c88d194a4eec64146c98d920072552c5252d7a2c0a545d48d16b92a1e454883e91fb5a84637486198ea30446448cc517422fca36ecc65180231e46498ba117c51b6e9538d1317fe083460d43e595923a5216ad5ad03bd056e7cb8e94820f32443378c9681c7245400680e30f861f143e0810702ae06cc15341078ffa038c3e087c50f86239c48a815b020e11a41d395912aa205643694107820e056c07187b90f8200344018f8d0ec60b54007846b200a513c36d42d58f721f143e18a8b154a418c00d410782b6038c3dc87c511ce239400689150eb21d6c16a88051006011c99b810707ca05649b7800f01663fc4b4a43e58f8a1f0c58f886082b7038c3dc800d10061f9c0ad942d15160f9436e87631c12393236ec0e30f72200c0ad942d151620143f383e527ca1f040068ffd1dc64d1c377905d20ae2a1cae743e997d22f84ad78bec87cb200c07187b902b650b45458159100a1f043e288e7122a0f9476b83fd07d210c436dd4c316b223d461b8c3d188630d4341c071187d0fa6734868318ee4e8c61743e588fa1b4a0adc0e30fce20143dc87c10f86239c00689150eb21d6c1f483e502b2003c76b891502b2003c9f286db08e6056c6fe92472a391b6e48a897f0e3650dc367cd3521bd1a0e7348c9d185e322c609850d955e3342071c7fd01c50a9e03e807706561b4a071c00d054e055c0d980e30a8a43fc00682a70eca517a226c5a10a19038e00682a70eca038c226807f003249fc57b44f3855e0a4a226c00d054e1d9448a8a72854f038c006844d054e183c308860909e63dd474b876c89e71b6c30486110c1e23a448a875b05aa2dc440287f71006522c01b93372dae3fc421284a997620fe2153c0e3089a434c00687f71a6e0a9c74b8010854f0034071844d21a60a9c3fb8d371006513c254922f270657949c58013001e57cc445870524f6006c2f08a068953434c3fb8d37100a24547e69586854f245479b90d30eb21d6c40287f7100634dc023903f27325b5c1539336889b038c006844d200a05e4234846b0d9e54248048d290b9a4b42226c00d122a1fdc401844d11d2183c30886090db63ec45b895870eb607d4a4283f8889b24549e189150fee220400e924510062014071800d09e6513ca618b59089a48347d881590dba1d8ca84868308d63b5c47e850f1bfa) (ReplayFast.packedGroup 6 0x48bc53f89f724cf1b0447a813518660fe41d0880517620d1a917c61b016a47ee4818348a34f1bc485c91799c0a3d6a89dc31d0862243c49e893f1abe36ac43f817f2a7a08740de513598824a9c61f50f98e8e1e0281fc90b280940064b788511f653ede76490f9219d3dce0e1867f0f15098e34b82d51d7e03ec13185430cb13536220893c964f32044218c8295b73edc6494acf8b0e1862562c46920020dba332c86d0f7645e2009c0132a21131e48588732bc500f65278940806f1bc4860401b801e5352009ca3d2b69003e8d3937d273240fc6ab801b0d1e1a5c34980110026003c33287f7100a5b0200dc013001e00447b98609007a4e6432c84c70ed6006c9c2898d1aca4bea00dc013001e00447b984c70ffa006c593803d273219643a188e911c2199456d8037207e25946a68acf1aae4f8c1b5968d2276113c1b883ab23f6254489a80c315f62c0417b8a831362240c24592ed0c360ff49558ac48ccb1a24332438b8e56025201bc00f0022004c32e94d5006e1994a5196e52be60e2c9338667245e263426392fb00260044007955106465ad21c5c38b24cf5b94af994d5006e19740098011001e1994a5186670cda48bc8fd907324cd19963008f728717240ca6a4037a9aa19740088013001e00dc9cc8adb0716528c33291fb2dd65864b54937cadd753540088013001e2b6c1c594a30cca47ec1d6937c9a9b23d4263438b8026197400780111ee618241c5876b00261974007801129aa3dcc1c58d4d11d25b94af9867923f65a3497d56e590065352b6fc72b0c695b763b5838aa2431a643959120a78f21c49e356db8c621b2c26c5671a97259c2b6bd2a11026265ab65c6372d8f16847ac43f78d1a147c32c422b87ee238c1f840838456020c13656879b12036c8ec51bb993a1c1467250f79916306c63186150ee22f84ab780e318fa1bc43a3928aa09321248dd4a358de23c0440196ad100a18f48248b31177e32046688beb181217844b18747007e42e454f8a9d15422a0c5328a171e7a433c29c86bf09ce13742d8851714b628d42ad90af109226dc060861aa0931bc478088032d5a412427596c70c322fd46b989630e8e43da824c8030de23c04b568be119162c845b38bff12c61d1c82487850f0255540dc81c318c60ecc47a8c352da6113c04f968715f62be45418d9f0c3602d4b6556878636258c4a8888b112a22bc765903916ba082c05a96870fa15b4e18d83b326aa364cb33c24729f141264b18b6717561bc454f8a9d154e2a0c6fb8d9f1362186430d904909ca02d406080b90056599c63183b32d625b2e18d94cd06923224b64c3fd2601599e17b839311ea515412a8c35089e599ab63c6750de213ac2f08619150a35cc5338a9d219e304cb62c9630e8e3b1aae6c4eb0cea17846e8cdd1254d3c4e18d831f01560274ae64d958d120ee4a0e80d92d2a04bc09989811b290b561dc831b1e2642540d282d4ad7b17845d090cf14d629944d88acb28aa253c84953fb991e32bc0388cb8a07b4fec81e56b98b420d34a9e862f0e715a9e0c281da8e7f4a740c587c70fc61684265801d00c61cfc159890b10795a9630284fd0c724a743f1569b8e963122249c1c102ce124ab4ac6010d46507454b88ff2662168439e5691923e33dc86551d1a0361daa5aad1d116a947c634d91f0ad031f04b3fc9131e6d10062018400acfb33943a38cb8a113070c8445677a0563392a7ccb5d01422a2a7fbc31b07423ff47b693551b6e091cb0580171fed1e5e3018797299201dca7394f895ab0c7448a88eb205a1f0c56a45ad809e29f42d6566d91ea30eab35c8f518c156166488d032a5e1862994c8f518ed25e64bc92f398664ca462350e587f20fcc0d592f2a06713ac95f4979986e30cc61f8c49188230d4623903309d6256c4bc500da1ca4034ac25033a066311ab34ccb11972212c659563fa5fe1874b14cc8909d6333ab0bccb1191e4a4463e560f8df65052b06c31b1f1958265f28ca11dea319ab00cc750df63192af2c3a11f1942268448784abb71d843478654abb343d408b55d791e63282311c6230c5a54c2aeac8f71941294e5298a571382013c2dc82a4a71b491c9c683f4a1db243c39590ecab9f30f43a38c3aab9b06c432955cb91ea30caae4c26711ea310c6198c31111a397224fc6010cae194c0d8849eab831bbc9514cf5865233d28afd42500c541ae62a8c4d2172316a548d19b0e4224348af449fa7d6040c31a80170e66141a1bbcbf506ee0d441978a231a7a304c1e183c5041a12047768333066e32741fe80b50ffa337c7958cd920d6260424f8ce516ca214463090cb1f52136c5488636a0d73cac106906b19ca21443e84ced8d46181c6764ad7ab822b5a4d4c853135157066688d3d193a354410695bd900a304a9cbc97f20e643149508c4918ee4e5c60955b5927e21d472b55ab81f645baad0c22300c555a6106885123a1555637b9676aa93324c65886f119795516474860b2c020d1aa9acfbf197233143788c9aaa5f5ab463f867917d1547e6128cb1197a1bc494545438a86011aa88c90f2a215476487897f2a2324f449d84331cad542e94e9464aa1302d45ae54fba4b6036449b910b29d313fc31d54db89d6373c6b990f129af581430e54d38c3a3272a60c8e711d21362589c0cb162552fe305865692bb257466d8e2f1985))) (q (q (ReplayFast.packedGroup 6 0x1bec65b48a5914a228c00d52498f661ec42fa86ae9ecb440432d4daf9b5e15bc48887630c121b8c0bf88a70f823f7c5a18f65149e5852917cbe5180631ec646800b19450abe157831295ef24448d686e322ba1db499185a315ed47ee4709390a3bb0e7c84a510f81b6018a87fd1dd246143ce47195ad03b5437eb5387aca10b036434e96de9de30e74a568ee9147107864fb8ae68083010485380fb1de2069c0f04fdb91e6319a79fd4212b7d3c26395893e9db717844b786f5140d3a7e48795111b561cc421a893e96c31a3c7c64ad595aa00b44bf897d07fa3a7c5138d8501860cbc3b88b609d3f47f47378c329cff19e42758e7e96c3042c74f8c3511ee391c484880507852b564bf86a5005a2054085832f078624224bec90b127e1cc47aa47e1865e0ffc19987e12a2a567a3f0d661192519ae7748625288d0ac61d98d8284bf168c31841bd810211f2067c4eb17c1032e158831d0cd61834a3187b90cd60c74158860d28c6241400a825f12fe032c218890f0fc225f4b1d80cf07f22b543e081bc95ab018415a8739147125f648282b1002a097c4bf831d0862243c591806100ba1ce42c647e18fc20ac4306890504be26044bf831d0862243c0698f090d12201423c925d176211f41fc808101523cfa335c9050562097c4c0897f12a6032c18e84310cd62b54069897c95ab327c65087531db632343789609153e2a0c30d80b512fb3e344bac3a1069119ae4878431063a0ac433588f30f723cd405389748cd7097c4bf89050ea60ac44a980cb063a10c456a88f3198e32ec5fa81c30cd625f464e86f111ee1e146248a9f07422a0cb1c497d81a625d6a2f8348920b0ac400b801504be260407186031eee4da486f94a91fb643223f0c2b1002a0c74218890f149a028c4ba8b2285ab0d245d896e68563032c18e8431121e0ac416a8347069258ec59d83f885ab240c12f42b1856228e412f843105aa36ac43e80db28522b7c48287e10c750b5616a82b11472097c4be831d086242148798b6100c6221406d828f16452d8612f85a32a324df44818b60a1e7240412f508584be0ac451c831d0862243c97283f90356240c1a494292436168c254c9012a310b561588a3904be260418e8431121e018402e82b528524b941fc82690742055c301847d221e518a158c25f01960c74218890f1eee509c16a8ee905620a0c1a684a90c4a1f0ca3142d585aa06248fd42d581be47ea12fc431121e24fc16a825f1eef1c8407142d58862243c49e893f0b4a44ec18e801505aa3d5403192410146502a16ac05d03122c8a12fc431121e24f449f85a522760c74a1382b51dd2018c2c7818903de2c8a065c31d0862243c1dc929b068e0d2407180d5019609a4158806304be24f42d2893e84bf0c7421883b90692032c1a3929b01c6035413481ef0562243c4bf825f05aa3e3259dc80516753da618e815d1dae11f478e44a980f601e403b800e85ab0c741dc83490196035494d80e30d2e0b5403d80772db90b5618e860b11d63da43e380f902ba06f2134c31d0862243c9c2425f92fa26044bf8953063a10c41dc83490196035494d80e3068e09a416a825f195a32746638cbb19be12a459dc7f7176112a6b45881519a2322c2f0865e84bf0c7421883b9069203541a3929b01c6032c16a82b100c607bcaa8897f130209a43a98953121e097c3fb8bb12dd20a4c3e38a4f29be159c41a888b09523c74227895089532cec87f815c85ab0c74218890f25ca0fe423a815c84bf1fdc57e8f3d15f634f44bf83b908624a6c0718981063a0d1c1a480cb04d21d4c4be895301aa02d44878ad504be330416a86ef1472210452789c521b23b7c40a8c0685ab32840718caf15f2285c57d8a8324921b048428135102a12a212fc43112fe260418e83b9068e0d24065826912fa3ddc57d8a83077210c494d80e312fe260418e83470692032c1348753016a0b5412f8c8f21e6327a16acad515fa3cf457d8d3d12fe254c18e843107720d2406a929b01c61bbcaa48a391082293c16a8c8f19664a9c4468c7d1dbe205460242d5877210c494d831d08620ee41a480cb068e26044bf922f0de223d447982d4a45f0c7421883b90692032c05a8347130225fc4a988f511e61d1c16a922f04d2200c7718c7b0c363814763522f8e8e4c2c4018c350a8745e476342698d2e0ee413442d58772323461b869704d30b5475f80fb04d2150caa2865684bf2bfc5518af9142e2bec541831d08620ee41a480b5068e25f44c0897f12a6243c360813507f23b5c78e8bb104be1e0440a861b249d097e1dc865d102a3b8c12f82691d7e574c23e4ad592fa26044bf89530862243c6358c7718e22b541dc929b01c6319463486f10e8e499c76392aa95ab260463b897f18d610c44878bdf245e2b5463492fb0dde28e49be8b61074230cc4c0932896c30c74218890f068e0d245b08bb101b64e16a1f92e4a6fb0c74218890f076e428ca1283492852034c06d88732482057403e81ab05264b9256ac90f086226044bf8c6b18ee2f7c917831d0c062b541db937d06912b564878431130225fc6358c7717be48bc3019385120a2d8456a53858c0626048cd937d81a62b5297dc90f086226044bf8c6b18ee25f46388bdf12a61d1c93390b92557200c63152678e8e0c7454e8a1724cd48be18e80e318ca31a437886750e8e) (ReplayFast.packedGroup 6 0x307ab53d6a70e7d54866fb8a651e7a3eda952cffb2ad938464858e109c9f4a9463148d18876362443d88d12a42393ab74d56d1c615b9e18f832100ed5b960f488eead7303541cf8348a7e35ae44a04009a276242c4368e531abe00240c593f0adbb56841a34a0992ae0e4c17b840508ae282499f56c1a19e299c550945ead6b06048cbc4b7097a0b5c189473f92161eec4368d5f1276062c03182bd0e7e465ab53c90b10e624ec69a86658b421992b45c01909aa4f82b2bc9ed14650cae1958076ac7317340d8801a82e30ea40b8563799ca331c65d96771f663c5c95a56198cfe433a6f9c989131a337c99f8c768193045408b80990191227e44f88a10035098e18d83ad212a3afc6f98262abe725fc83955e392161992ae3d56d272956fe4bf893aab4706940d1836ea407480c48f41bd80fe06f2271c99f09c626da821c31d07f13f9647088e51ed320dc2e5883c9b5f229c7f248339b5e244c18e88330f8223ac300956d24460a3cb1d83490742568a419cdaf12260c74040828d1dae0fcc23982e5244e3da41a683492b6a45944758833044e509c3e3868900c2410c0718572ab6b23943058609299320dc41f85990ae520ce0408913063a45944758657044e509c3e3883300c215cc8214f69863a244c76b828d07e611cc913807d014605ecb1d8f690c021a247fc8d4f0eb24594a6455a3922652fa6d7c913063a3fc421283b317620d241f98e1f07f211ac00d80a302f636bc0ae558b80163242ab6c60d0c1601da97bc91308e64bdaaa8c2f704a9551635183b901b204baa8fc8ad0ee231dca1690929fef0e846f58d67019649747fb9656aa2b01fc040847a8fdf1fbca21c80319151fbe6178615115a1dc4a168c770a56178433888050fee304c66893932886349c79e92a71d2a3364420890b0fdd3ede17b8e9510823edaa70c6f1197538b67168c90a9bf58746a6435399be334466c884306a53d4e54f8a9d1506367cb1f8f5326014fee65a93fb196153566428f5b199552fe1fc83f3035611f2310d42d2512188487b528997d6547c6364621a512188461491a71841188627592890c4231a48d38c70a513150c5f746218186070c944862086b342d46b98a9d25160d62a56c61320592b3656687809ee725ec7b9549398522f64611963718323dcc60d548f998e31dca168cdf1ee717847b9548b954642e29a7c3f5269e05fc03140d181a201da747c42b1d1d4da66c6936900ed517e64e8c91191e493c7724de79bce2a029b7d5ad03b94c1e33c92ff0c324ddc06080b9260d362e3078d8aa447244c14795a2a3df1bd49018fb2a33f263cae34f139f264f5441c4497892e5292722c01b048a512c45482e687e3018414192d507e11e8e9f394928cc71d847d681a30f5d17be06d872d0c6915365fa888d17d9142e789865d0cc6517c02a867300a61fe4671860d0c1601dc2858ecb2445142e47088e90c1a1ffca478807181e010c66d936f07ee182c03b88e51116467c67091ef0a1615342f785c522161e8ca458e448f4724f43d18940a91704049714e45a972006c44282bf2049142e2858e450b46522c4a081a32949467e6668609196e326430588510df62a045038aed15de175469e8f3d0a9a3b7c26d850b1c8a31cc3ea805f233e08049b054a99cae1eb4729893b0b3e22128f7c43b130e47baa47ccdb19c6254c243896518e610ec8f7cdfb127a525c8f78e56a6df1834305807711d22394056875f0ec2006c29f82450ffe22a4416836f25c53c4e33980550cc6517c32e86570ca61d0c0d887f90eb21d7ca54801b291e040c78995a7100e45643ff888b115220b4ac8839b00a6336c6668c9919c632dc6078c7319aa2594421923326de317454092e519c119ce339956c8a6b14d400d54a9a8be198c32e958aa84f0afc1134f139e26509aa51cbf528c723cc5f2512591d24492a2fc6630a3e015602a8bf1193219e464353578f8202044539356a88f1d1c648543f98fe1d1c645542999a232f43a38cb0a84b48745984e2da49e1e0270fc46d07e5363e45389279152006a03dc46d003501e603c880500f64b8a462c09d0fe63d5c6ef407ba94203eca5a4079875e01e41908e2d0142231403d4079900a249c03c94cd1c3d01e603c843b105e037ca4b818124d6363c3fd8f82924f20bc03d8241294252aca66809f273203fc3fd948f01be1fcc45388011f0501ee40292e280f3201441783af130e249c40386b300f201eca128015002e0c843068e2d11d61f94ac0542588760ebca129427068e085403b809d297d509e474831f29c1509621d83af020606bc0d184b304ca0d1c4748f1280f710ec18d94a12aca4e6407f821500f6523c30588eaa80b30ec3788c3ca6fb196c32a851f0d653d5e0d98f569f63239c18f83211f6120be1d7937d22be168c2cc85a5280a20bc21d8347042a01dc3e1860509b2148c04e93991f194e164468cda905f4df48af85a30b4a50143fd9385047a08543e281ff10022204417880511d61804a5a540581a6181c31c5385a6fa457c2d1859927094f8e488957aa73335a4a55538580ee1f0c30284d9013a01e640294b480ef01dc03c515f875e40d4a3a915e80f301ec03c801aa6fb201418d92e2a64718ec31c86010d61052e488814b0dd54beea1d846d09714aae10683751dda35c66b89278a5371bec65d52679932)) (q (ReplayFast.packedGroup 6 0x1824ab688e911c2196486f87e900365c2410986db8db625e44ab8c968db74914b6c89d729264d1c54087b515da34f467496130db62df46134a2b80fe07443b0859c92f3255c3daccb5190a2fbc6148c5b0cf24af2109c28908d60feca0883f281c320143fe80e10ebe1d8400d80ad0c961834305956d11ca1fdc29f821311523e149a640e18c1a1a3c3da90df0c0255b40f1860911c21ff43fb880529260f0c6f2890912a625fc4bc87e90c9e4d34ada828f201a038473493470df644247358aed15e62a0c6fb8a23136248ac51582f525ea2d4c5eb930717fd4bd63048601292637949a386fb04124bd417b952910a240f460b534d8d1e0f0c484897f12a618049ac860913ae082447a952892f320141e1890912a618043fb93590ffa183486f86092ada23a447088e50cb2040c913807d035e4d343f981f507f656d447a8978a69b3794a49888b1156151480680e1269a39a67348cdca69b37949a3934d0df639ac97a96faa1bf01fcb8347b58d1e1804304956d11ca091c40287fd0fee1ed4227971724ea149c6d78ecb2e22222c4bf935916ea49144eb971321be48e2b89cc27183230a461080a31849437e86f8c6517be318c00590baa1bf1054805931515da48f466547b58ffa55b4123868f11d23e141b3864f0202240c76597130f6a171486f57178ffa55b4123868f11d25454b8b890306d6193c0808ecb05ca006ab8bd713034a1672b8aca4323014d36614934d17ee44a46124d218bce1bf469089dc9bcb5c545ef8de517b15c56b8a838d07122ff2b8acc1907262fdab89c59d2772076a070cc6517be318c33c80e0ae2319641ad89089af331ac5f48c5507fe030c6bc91fcae1f4d146584adb95b622eab86cf1726015c2e66e8c7517e633147b98c8881c331945ef8c1901c231a2b84d56d11c2512cada57078a4e040c32c54e1a9c232720c1c7fd12fe395c49f81830fb71f6c3d850f7a1ee31e2b82ce051ee550d64879434aca3594463052c58f721f049625703922654e2a19c55528654cee3e082dd22b24cec54350e18ffa1a6c8708908ae032f7433f8c549cff39fc5eb5047a08e1afab7fc72f1a3152ee18394baadfb04741b655b78d52385aaafcfdb18ed511ea238c8e893f194c32b849f03623d3e9f586369b4336843958f4f2dbd54a660a8bf9186e2f6c0058c34a92730ec6588c7d180a30845f392ab191d502e60e8c65192230046278be31baf41146eb9170a51323cc88cd22f183d2da61068036969b2f7c60c800b18c92846634845718a51af65118b4c816702cc03b40fd997a50a46498c6d12ce4a2201cc0fd007117765fe8bf717f62f5c600845712ce43722d9c8f526b1028e42189651dbe2b2c69e87d104022b2455b931b2476160447a8ac71ade25442d98d4700a6487450a8d9f0c661ad43ab86b70e8e1af475e80a304ea0f541fe8a1116d23ad45cd8b570bb92da65e58b870bb928465cf8b5b0bbb100467e40a39086259476f8acb1a7a1f44100923b11ea23cc5648ab71a8e09bc0298ad313620bdc3e582d10bba028c62e8c5118623154134c68f12fe3762051c31d0862243c56f83f9014605ec13445dd849a33846238c5f1956331419183a10d1e0d1c1fe88030916123c0239629072606d464d8f1117e50b464218edf15922adc6a3826f1596014c56989b11a7a18cc3e58c2b182e1774227845b05a230845b484db24750b463198c170bba117422f8b571736210c76f8ac9156e351c98d855519fa2844168820b040a09e25b4cc150646206417b824d01c62454b0883f324aa0ff44798b2d183e2f645b490948bbb210c76f8acb00a618cc6158ac9156e4c6c2a78ad115462b1c6b78d9f1a7a1204456824d12a21d0c47988f5183e30542ee8c2101c6182448a91190dc61c5c77f86ef2925177640c88ad0f961adc3a38ebd24aa30b4347897f2be6243c401890921c2306c9538c1c8413334410486590cae1d7c3b088e511d255b4305860d0036091429f82e506de4c2a104c81719020824667897f1212334466587ed0a4e1f942ee95db2816476439593cb0c6252a65e691f4a8172fac6368393261637647598c2518ae46045228a230fc1177647088e90c1a1804325859d2772076c06f95a30786502ca54420997d631b41c9803f19960bdc6e98cb119a25bf41048c930df61774a94844f08b630fc1918f8506de55b43f68656aa531bec5f5839305ee4bd46128833262f0ff498b93008bbb31b462b955f2a52101498b420998da0e4c01f82f7177e2cc43008d4f2bb6195c2e687ed00360b14104884110b2215c5878c572abe10142458a451bee288c47a930b2122355c4ff95b7184908266368393007e0bdc9858d57184a4c5469d889315da2bbc5798df71e7a26c412e88c3246a4bb410485dd08be5aeab7eccd1123231b466582f7248a332453791cb262a2b2c6128df704b608bc6ab930a93af30345ff8c0917ae30046028c11181613ac33c89d6a773167402f818527715be660696f9180e1a3c609896517fa481cb7dc8f517f15be64b18c12adef07644c784bc9c0318247004dc186360da46e081a326dd4d3e2d2929d269d2bae1838aea819f033c5f14ea98e563aa201ec90b007926be4d78f72957b27b455e56f5aada3acab79c43b2ddb261c4a156eb91162de2a46c93f291a24f26c0ce5312fa4a746c053aba756) (q (ReplayFast.packedGroup 6 0x12a448680e309621f142a545fd8bfa404c03f86e8905301f47fe86e88b670edc677454b9e4e3fdc7c642a3921a16cc4a083fd0ffa56fc1518de10952038c40188050fee152c414962b1bca58c49ac940b2c96210c8744829921a16cc49d89030ffa12a43fb8805105225022a5c90d0b6624ec48089030ffa12a43fb880510062504adf82a31bc2152c414d51b0886159406f80771f624acc8168f271bd63e322d9c7fd095224344208599100620143fb88851f060b0449f895312fe240c480961d1302152e3fe84a901c62434b1585b326b254a4a0588f32a5e55bc88c84eb0c121f3c7ba8ab11566373c04e8aa314522b2432995eb0e86593485791e88953152c7a68829095124160c382bd068a1112414c54b1e9a4f6c480919a8f2f099c66c45b7abea38d22a5c72102f216dc63b8fdb0e4205e42db8c7718de1ff4638890518322434367897f12a6180c402868925463d645fe8f7715ba02d406b815703be2cbc2a58c6d105208345ca8f2a8b6f2434367897f0e4205e4301879719b22dc4351863123362b7406b815703be16dc133854b81f6152a2dbc721121a180c5b886a30c62466c06687970d9e25fc3fe93c30b6e01dca738e3109923ff480492d096e31e5c66c89051eee1a24abb4797920a1ff43cb8cdf16e23ddc3448f4496e31e5c3fe8cdf121a1c8430186a30c62466c06693c300ee133c5b84f778e42180c48695b896e338c4a404797921a1b3c48087968a9724341d68e310262152c68b4797921a1c84301863115ba054459786cf12fe24140ac8b71111a254c1e593c30f2e1f0c71888051eee2fdc1688c249eef5bec446863326152dc648686cf12fe24143908603185e331c5b8863115ba05440ac8b2f19a22014609927f191613d49e1807696e3243448086ce965f140c6d594388d9f3ddc0718b71127e1a8ca1b86cf165d49fe17b884324fe3caa937d4351dd221fc937527d92fe3a7a8c3c20d0ce249f2341c8f5186a310c3418c469f9b337c6728c8b19a219c47494d7981f21d8432c460d810655b447483ad0c1a389402349d7900a020c02389d71af218347e687fd2c9e020c34b897f12120dc43fe80470c1a18044709187186e30cc61a8c1517f2312417b87f72dc630fc275820d24763104009897d201a0ff4a355187a30e4ca49da86010c1225fc3fb88f5272633441068f1b11c20ff41ff893f18c251b472b52bdab2e58d27e6c083008e18344eb93b70106011c3068fcd17f2461e47a8c129f9b020c023860d0ffa593c7e68c33188e442652f90df8fee30fa7e6c083008e18343fe964f11ea3f324bcc4eb12f13f3663b8ce514be06fa306c6970c0218341d695aa9af3020c0238d79075a5882716c1bd2b6935e604186970c0218348b780fb2c41297e572956915d9275e04186010c124314a65895313162634a9a8cc51982308c60387f71a0632f44bcc8512d21020e30080e101062fa46488c7f184618864028c0700160a963fb8cbc81fb1fdc9ac4083810603f20dfc7f719a103f630087f7100a4d62041d56d0c1218043fe80fd2d5a020c07088e911c206fc64b8963054a222c6fc86210dde54d4325c98120411886647944711c223947168a9f153a34f450b86bf0a9e20d442087f7100a324c77e8c00854b325c4b19447249e31e4b5682a51c5a2a6c6b7895111ea113c61b83a7048e0d9a152cc9712c61bbca9a8981127e24ec68c884110fa324c402864b2c4a22ea0dfd56d0c1218043fe80fd2d5a020c07088e10c4232d45f38c7d12c606fc37795351302408449f893b19663464446887d2e1d06fe3048c7d196a18f40df8805180906fe4b185e1216a35cc54e878b037e1e043a78751150a299c79e8bb716e62cac86784e7054a297c8c342a5809e269c44a82a48c4355b430486010ffa03f407088050de21d1c3fb8213151235cc5148a9d21d2258c7638fcd17c2396c5ff40fdad5a078c5cd8b57162230a45ec8c21183a306c61785e10de21d1c4b190b9234e2a7c54e8aa1184a2a0c50b8f3d0c32186c35f84dd09ce030405c8007133629c44da80fd101e2fda07ed049054a224c2ad40838ffa0384300860911ca50b40418c1918522f646108c23183a306c61785e10cea1bc43108f73101e2a7c550952117ed020e3fe80e10c02182404187f7100a50b487b96ad26b203f44bc8c6517c6511c6008ba1192d25e63108be700163012310c6f10e8e1882325d59f041a2f5c6068c050e8e469a041c0e10c0218246638be9192231fc0418c0700161fdc07e40838c96038430486010ffa32446638be9018654bc022956d11d2239440795491a06187454288f51a4e30f43e983ab0476080404181fe8c97038430486010ffa32446638be9018654bcab688e911ca186c6bc8a851a4e192c47a880f187a03f468190d904761f4c1478d148c97180407087f70c951ed67df93648db7313c5ee8c4d17f6002c62b41e183c21b02325cbe918fe301cac58cbc84275ab485a8619019e2faa070c7fd01c21a3c4c68909077a481c30688e104262c1c36d864b0ebe437a325ca2b2ada23a447088e5003609140ff95a704fa192c72b859d094e4ab236dc8e1045a5a4cb1742138d1e03844c68a2b12120ef41b892070c021824306860b2ada23a447088e50fee4d64b6c87b50c961d7c00d853f042622a436d47b58c025b649ac860d0206) (ReplayFast.packedGroup 6 0x834150838d09b61f4c5598a2906661b34191835718b6454c48489812bb91b360298cdb19be23cc65387f71996201460688f5188611fc27485dd003609249aa8c29041a180433d941917de0e3434482a109b61f4c5598a29066e02d47ac83330a9623acac886cd074e1dac63891d9082a337233dc09d0ca23e122eec54b0c021a240d98ddf00360b9416e87f3118a14943288f75064a5aa4866968d0b1e0a82274c05319b61fdc6658805181a23cc65386010d1223d4621847f190a2f1c5c18b3901fe0c9c6a786570b9a1fb49f28e4d06d630a4227809f03660dc41d6820d215a31c400d8bef140a290c239803f04ba36cc62d82f122e257748228cc1144a287c3ac8d27136632d43e992732a020f4c27496e48b1f141c030822c8a7f1bd4254c4151ec237a45a8447f80a6200c66d44118de213ac73343eb81b24a32196cab71b3e212c5e28ebd10460c74377854f09610ad689687d4854733646688ce51d163a8a0e6cc3d2d3630e207ac9150cf502b6304869701f24caa054c4eb0cf239ca050c4a90142343405687f7039a1104054821f076e427c1a78321292d02a625480a11a1a1fdc0e6844101ea02b4393890d023a3e3405482a30caa194c91391d485471104483890129bd04761d0831b1eea2a2c47587e727c902a640184a9014234343fb81cd088203d408e80ad0e361bbc3fe80e3121a1d0c3b28763003602a41d0824927ca0c6c7ba8a8a81531044a1695c915f62bfc69e8aa321b25ab48f48785015231c40e18bee839b201408e80a10e3602b43fe942d0952038cb1588030822502c2ee96f0823b02b405087250e3634343fe84a91a3a37844c08d190576201407983a70766200c096841081e712f425a81a5167d02b605087250e3634343fe84a901c6243440180f3015a34746f089812996360c68c844d056a0afc15d84bd096a048408e81cd27fe0fac15188e90c9a14fc23f9523065a3ff49d4453f91d211bc8bb8325213601da151c8eb0c1e184403b82a303fe091ca9143eb91ce20a2083cc7b194632841f58ca481eb23a430786110b1e086403b40ad81421c6c40186ef0ffa12a405681070fee3b8c07a905d2aee3b8c07a942d20ae23cc63d8ca107d756bc65340f5993a336466f8c8b19a24a9c6be8edc815b028438d88030ffa12a440280ac81e70eb41e083bf01421c6c40187fd095202b63fb80ac81bf152c3f280f481431ff425480e3121a028406f897f0d521fdc4848e17077e43ba06fc80301be03cc402804681bf12a4050880301be041c1d687fd01c6243447288e90c1e184403b824706d60d9c07b82a31a725454ac3898121c6589a151c529105a14fa079c0df0142243407988eb06360a8a079c3ad11ce152c0798e968547037c48687fd09523dd48bb807711d602844018107075a038c3fb86c91a020a8c480893f21de346421f8d3509610a8e8b795b31b2e1934a484107875a038c486860929961a5c40280fb19e6098c023916f0fca45da06fc7f7095202847c694cb0ffa201440180ad8f2e593c054c0a9015a3eba054d42d1b9e2b24b098843015202be63b8cc7182641fc64540ada85a0fac054c8f5187e30dc6218c3d2b5e30d2050c8050142243425487fd015a0a8c56e897f0fee02bc00b8fb101be184448084a90ffa200c208948108225ac47c688f50caa30fc6198bf917b630f43a18ba08143243425487fd015a0a8c56e897f0fee02bc00b8fb101be18444a9801501c602a405086eb1b2e1d0c2e4857500c22c8c1fe880510061044ae48afb160234f44d888f5020e171e62191351869104664e8cd919de337a06fc017002a038c1d080df100a53e206fcdb71aae46ac6f840af8fee2b744bf8953054602b430887fd0952038c486962b0b8e1bac8ae86e3015e02a46fd880301be1d8c81d84111daa113c889962d0bbb502cab7952f07d213aca8b85dd2d7a2d326fdc7430ffa12a4071900d1e4e200c6fd4f27993a59446634dfba01a444cb1595c915f62bf457f8d3d1e7a2a8c86c96ad21ee42c48f445c7854612a407187f7015a184400b890d1bf615d42e485c71b2e02a432d80df900a037a6fdc59922212b763fb88030ffa12a405680170546038c48690ef1f622014308893b127e0b04b2a957b1e6a4acc1b886eb026a49747bf874310820ff456e957d1f192b76a168faf15ba337c6428ccb260a39d256ed42d1f5e2b7466c8cef998e2fd46458cd12b9a304a56ecadd2b924c1457c8b01258a436450a89b11f1e44f45ed42a3815a18443fe84a901c6243468e8de1130220147c1893f1bf6346469a86eb09624e6c47582a3105255f4401812d2c592dc664b896319212b7662c8c4f17ba315462d8c5717f65734626412d91ea04b2414cf8d05470e9c74b412daa5230fa056c7fd0952038c48682a30a9602b468e8de1130220147c18dfb09623c9c06fc803223223cc9ac40ad8fee1ff425482a301c6243406f90ef12fe20a47c1894102fa1b9437580ad0c12183c7fe80771eda04b2414c4a901c624343fe80df21de25fc2a582a309623c9c47595611052183c03b8f8d1f0a479423d454b8f861f1403b40df85461ff425480e3121a2cbc06f84b10a9616cc56e4b2f80be3e0ca8d454b854612a4071890d0962152c56ec0770c1e3fa22a5c4a90546038c25887c51e4e55842a5955d0eb61d74b548f8c8a97))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fbc5ef8bd721022f723edc72d23ae06043ed4cef996a32e44ab8cba90532fd45f08be9105242f2676c1d723d9336eb56952f192130365fc8c350bc23a525eacf971d712e467588edf18c52cfe10e81fe951734247fc80769063301c3a38c0490532fa43a38be68c2337cc5fa403b897a20a425b400d8fee00ec006891121d621bc3dd92e326f60c6c6b386110c1e01dc10e8247229a54f496581ff073e20c44159561250254541b74449a376331a01dc7f70f7600ec3018871001a11249718865922245dc8b38076807721b4432803b289e0034438886f1082014c54587f719c231746158c9917e2102c06189ab071a494c6074b3997a22e9460e4b238e0a42d2552cc61193a2fd46098c2f071a4e72545c05300762a945458cc719862b7647a88f3187a07546504aa5900652d48a092e29517014c43688650076513c00688410fee338466d8ce318ba30ac64c8c870e0a19c42f08a0712924622516c9110ade4d5a11cd7011899085e5c8809100ed053e0a7807682ff085c11c403b8fee24440bf94b50c12459c971401180760042224c603122215c427e8f3e82ff1fdc4388fe702fe01dca778d8c82ff21c47f38611122243ac0a786e70fee53ba01dd44b150d0036006803b01c5003600694ef10da2194243800d0e8611248758151122221bc420817f0076014c66d8cc31856338c64c8ba50e0a2bc45518ec7190e4b8c9d68c7325c22fc48a094b4807743ac0a8891110e200ea0bfc86d1ca900ee30194210dd615c41958f46801b43ac0a8891110e23964006803b2446062ca6886e68077244487581511b160cac438886d26d205fc03b929d0312184401d4449a1d60544488887110de4b545459223106228b43768d8b089128b6875815110de4b549118911063a3b5c7ea8a2d00352a2e3dd8dcd2a8128b618e94c71e8d05fe9b48915298e15bc376817f02b2018c6d3807686570ca419549018d1a388a462c77120e1226e21d8079127920a616b94868f2f035c39186348643181447087331dd221d4abf82851fca15ca084c0d907721a8c023941d1e2255140d1878d015a042497383210a064964b1e834a815b18040568f008f1b55141dc86a31e22068c67688ff02111b3606c87948cfb244c718467ba35a2e2459488348bbb243c2d68433147a3ba449d45ad927e1cd47aa458f80d601b444d454b86d204c409795d301ae077a274cd7d219502b61dc8697266236543d38f10813b1a5c1df80df0fee360c0ea80ad0f1a24549e19539013a2a9432b923f2db6569c00e96711101120e6f7833288ff2f547a0435780a6037666d8cdf11e623d46538c4301ba07561d680fb03aa23a470e956c83ab0eb434b90a719e6149c15081b303aa239cb4642a1972219ea0eac69719e6149c85381b32d1a34fc1928327118903760298cdb03aa037466f88f51886014c66d88050542237c47287b902390a86150805319b6037464b847f190a2fbc33c87f700a6336c66f88f3194e2c5c47a8c4306360e8406e8c9708fe32146658ded07fa10ec66e944f14ea19f42a542a197de11fc6428cdf11ea310c0298cdb100a303401f83a101ba325c33c8c7107260a8466083570386020403e82492d5253cc0738201022a27743fb8dcf09d10a8666f88f5188623cc653805319b62014606831b07420a8422780dd192e11fc6428bef0cf21dc43478dd90fee254c4bf8ccb19ba37b41fe848320161f042a5448388fe32142758393007e19e45e38b3915da2bcc69e89df1bee29944d88a2d0bce120c2d6454b99be23d4621831b01ba325c4798ca72602402c7008cb486af337c47a8c4311e6329c0298cdb17de31c423f8c850542037464b86791982070c1ab847b0202355c123956d0fda3d5a274c47f190a35446654357a85a330466f88f518860c6c0298cdb0742037464b847f01c6032c65a8cdd14ea1d1c3c287f71ea50a8606e8cdf11ea310c4798ca700a6336c15083a1063620149aa8b91048e1fdc54542a180a6336c0eac7f700a6336c23f8c2901ba325c40290e881bb337c47a8c4311e6329c0298cdb0d1218043fb84e903aa42a4a3487ed06ae4d5415091f500be168406e863486af337c4798ca700a6336c0ea94690a4e23d46218d4f0202006c30084e9013a3dd43f690a90d120d6c04f82dd121243341ab92a3054224a410c93e7132d0d5e66f805319b623cc65381d528d21fb430088f5188613a404e8f750a4e353c080801b05ba4334100809f18e249d41ad8805181a42a45f7832506ae039c29287e90fee332c344847f190a136c8fa91ad1652163c3e985a10b3620e400e90f3156218d448b8f3b13c602d4660867f1ef10d5e1b8839306ce027c63841d599be13a42a5805319b61fdc6658805181a23cc65386010d1223d4621847f190a2f1c59c874306ae01fc04085a90ba2561c293875f0b921d8c765822f0cae50646608cb500ee039c1b2835d06c62fbc33f84bf09b213e4484803f09b6254c2ee8c2916ba4dbc05a80db00c60a640ea8113072631c4a3a914d290e3e420eac67f13c2277c5338a9f0a6e555484e81d50a2d1776106838d215a281412c435799be13a40298cdb0fee20144798ca70c021a2447a8c4308fe177433d86570202337c47a8c4311e6329c30084e900a6336c23f88050fee177433d941917de1a2432b8ccb181a006c12493551852) (ReplayFast.packedGroup 6 0x4f44a3487f30f221d9a331c31b1eea23ac3e180768c4b0c6c470815d0c4a1f9c1a494fd1ee224dc10c940089970e8418d92a30c6223840ae87e705df0d9c6ab8105835e04120c1d07f05de060c627869b2c46132c3fb8c5718c220145fd802918961ff462d86ef0c024a8c26d923b18b21f0429984c928d2195c3af876129724564528453386361804691869b0fee200c95191ad23ae0e8401480770a0e2ca4123859b06ce355c331847b05ba52e441c44cb8306313c1779623100a2fec0148c4b0ffa316c60b853309951dee829836e8a67305c2998183189e0bbcb1188050052312c3fe8c5b12fe438463087f712163fdc95e45338306313c17796230052312c3fe8c5b100a57cc5fd84cb8fee317c52f8c5688cf1a6c5848601254617bc91884238b361702177c2ef1fd10dce30184b109964b2431886a301250bbe62a8183189e1bbc630896306e60bbc38486f318be314c301890d01421f0421188752cd630c48b3833f145a36342b88d3722ba3d5a211c183189e3154630896306e60bbc3848c5f0de6314c486860301421f0447586ef03fa034c80143738306313c37781630e161bdc0b7817502e6317c6298603064e24340508c4b0f82293c47581fd01a65b9c618900d182e0dcc86d848c85df200c1778c4b0306313c2118c5f130241bc5ee8c55064e1bbc8108c59100a2fec62682390bc2119c86784db254654da233c88d18a61d1c4b18b19174629845338a651ade2a8456589510f124c6483c88f50372119a211c8030306313c62a86f518a6180c48c88ad0dde54dc7ac92a30fee46b400e93e311010bbe177833190063132177cc5512c6178476a85330662108c17789a90cce31440ea900285df258c58c8ba316be0bbc88944238a5631544568183189e0cc440285331ce6223462c89630bc22fec74a884105ee3b5424086ef16322e8c5af8aa71362400c83a87f7132e315c48582ef1282117c0dd83fd091d0cc629981831daa31542958bdd047220142f0852b12c62c645d18b5f17f639cc74a803f112a0cc45538a6b135214e41778a531f8d0cc61c9803f05ee070c4f28a0d1362045c99f8b2d173a0cc448e84228a67060c6278c550bc2258c3778acb15a22b4c5328aa313621dec6748bdd03861e243a1874b18a24a8ca3484db0a1e14ca3bdc52b090231544b18183189e08e43bd8667100a31445fd804703aa02b417b8c31201a5a742484ed598aa20148898bfb0e9e2e845ee8ce991ea30c40ea953683072c645d18b5f0c2a060c3b886f10e061c1c3828fff18a61ff41938c5b18c250b46258803189a19c42f087f718ae33a45588dcf15462b244d482ef1126201473949a98ea259d2177c5e105de3b544618895138226a278ccf191565060e4018c552202060c58b907ea2034404889c7f718ad44060c18c5520fe1a3c4028bfb189631343fe8c5b0dde13ac8808c5f0df6314c30487590ca614943f296e7222544064028bfb18961ff462d897f1ca64402889ce012203318491d8c58a1ef5b9c47550f384b614dc117850f0fe53e2630e90f50225060e62a8615182e1ff43fb88051006316c62b8bfb03061b6c8308c4b14be317caf98f88a0c31aa44c690608307200c62687f718ae13ac3fe8c5b100a305c62a86ef0d1e275c0c1898d21e6317c37d8c530eb23fcc3d693b90bf2164c92b50f38c2a532c36d41838d1e2fec60b8c4b14be317c4bf8c61247631644be890b1ede56fc1608183149d43be100933ea1c71a2483f50d38f7a01da85fc5ad2a16394a74dc2011d35170e2fc807f0b8644da83fd07f18a139963308e649ffb149c3294ce999d2014c85f8c5c99d31bbc6298ce918be242c30a88ad27ba434c42081fd0a1217f44bf8ffca1a7313473a8c56a17f313462b84eb0fa620149d245fd9216546ca67805f0ad217f285ed6e7069942c642a820b21e1427eab68ebf1ec208fc880509da86208740ae509b8ec203e41fb509398c2316c9cf8957123d41fe4798c60a0771d449a8404187521a540205013817a0cda7fec05318b93fde24093d712ca3fa63fe8c5a9fcb1f443e7820709c53f6e3e187c526b53f565e89201280d3ec651191fc9f5f06c4a5c4f799b2e03327bbc845111a3b6a2e0c5f90b821d7c7674f658e524f9c3c887932b193d8634890a69eaf1a243b647e78fce091c79fc15d11d53ceeaec861a9e6b33142f08cdc9e5325ec85f4f2792f645a276ac97b2cf53a5e4b8938291f725ec47d4a358c2a28d2571c95715c534860608d208fc312043f04e8b92c65af2739c97b2d55183e30796da9ccf25648a240a3911a028a726d56d1ec9389e19293429c4b1ff47134e23adce582a548c60315212b161a88ac49bf70c9471242a782a60a9a6f9c97b212537c6ab69580967f0c7c59f47978c061e5a190c607064116ce18f85b287e30ca41f84def86365ae26f5d6cd014137a63018dea9bc33ca41954dcd86464bda6d3c31b23b9365e302911c9b2b59940504607abc21d02193d0d301410576302832681a70c940ae407781a601da0a6c14d00ed054e0a9807681ff03fc03b40cd819a01da0acc15900ed02960528076816302c403b40a7814e01da193c60700ed05761938076812f025c03b4017802e057200ac01502b9040e00a8102820b00540824d1d99ba304463a933f1911343660286fb18013426b008c689a03)) (q (ReplayFast.packedGroup 6 0x1becb364e9b90a20c7448f8aed15de34f45418f3d1d3623d461a8bf9226a3b7c4458e2c9d37318c27590f11d36187a716c9130f823cdcab6828f1c5a3fea7fecce519a24e4c65d8fe98df633e26f5c1830d1e108c70b897f1fee0d5c40281d51bd638666728c7719a231246098f11262238626f5c42303aa1a3c70b8ff72b9607544bf818306ae23d461f8c35188e30dc78888512065108e7fb868f0ee2275c3fb8fe912fe57cc48492a906e2037c2118ffd1bd64ec40c195cb07fe23d45fc8c3f186e2abc61a4deb92fe1a3ca888deb121e5a3c00995390a4a194c8278ffe9ffb1a3c4bf890906e24aa43b889d71fee31dc6688c8b185e304c1068c9d1ffa43c45598a29272e41141fe8c6112fa3b14a88890f2d1e54e449f85250b4a194c7ffc4d90ebe15da7fecc7710825474afd8182884725fc34791d90e56047c3db842325453fa67fb88051fd13fde4c690c49fd32dd43fb81d506ae5a247f488f5187e30cc5fc8c1510a22e627f4c7f703aa5a241ab8c7719a230bc7bdca5f18253d5e03193e70f5a166c3184f3b98ce4c546014a5d85ca2972788c8512c0d3bbe08f9484814f23ac5ae9125014e52249844ed5863e52b2743c393212d36d637d89711b6939ce00496a6982f586c5ec838118292e160e884b7097610dc1894b118df64c1a20fc69b0f9624644568c170c024a8c26d841f0f825c0c27a8b84883f21444568b9b16224454613923b18b6107c564918c970b18043e089132e0619ec29288a9277e194a59ccc25185221441e58b85278a2ce447a93f2970b30945768a83170a19740298c2b0d121a4c3478c1d1836308c3828edc970b4f149d88af313620f2c6148bf703aa2f645c2920711e230646f28f7a970b2bc45518aef1e7a2bb469e8c2518522fdc4288b9b16ae2c44611880318361f44758820b112a224c4a49098967307546128851030657145c283a70dde38fc61186f516723084401917b0d12505c3b1949b0db6564271fc68f240d380e1ab818325b6415c82f885117a223cc576923d180534de9aa8eb505664432674c7c1064619f44898b0f02ba4a7c1478d3924ea006c6e58f84987323cc61c4c5f8e8651a262dcdcf1b3e1f3c48f8c5989b6570262bc95b189131566408bff18c62e6460d4c538ec24e1a627c5a1267931361cf92589897017c2f985a124612fee00e961097bb1a247774b9d85f612425afcecb01fe0d943e187f296331d7c3b0801a94ef239c9414a3b8492405c8ac4865923228ec4324a53923238fc4c4886494a31d943b1801a94771ff471f4a378e0a4aea516c7291eb126a601f8f3a923b0c349f3486580a6418a36dc46f08e2006a36ac31b296518b64c79475096e12d40eb830d00c507d6212831d171a0e6c2348dbd06ce06a411582db03ea4c8470741a98c5a06a400a462daa1a06a400b4627992a2a0465946258d0a3ff22c5c7810f0a162c74345518b42141a1c5c983071510863a18d8c84731a446794199882a4c020c1c8030fee31343fe8c5b18ae066462784eb2cd630c483f82390d1e20146308183240e312c7fb8cf918be25fc6ec84208473201462687f718ae318462a823917f51086b358c310332305c31286da84731ff462d89632cd630c40cc8c4f030613ac2f086710c322a146b98a67153a433c53b8bdd03aa31420ccc7f7100a0662119c7c110c9066611c93a517f6315c3138239182e08cc5598af3154e10843fe8c5b1e5631644858199066325fc87041998ffa316c0cc8c4b0c4e2f740c18c551ee60cc2210c199189608e460b818318be4c946304233941a189c5ee819918961ff462d933f066106663138bdd0472305c0c184810c5a24643fe8981064e419462d8803100a314c62c8c4d17f600fc1c687f718ae4e944218f2b15522acc6e789f7141a28a4564825904ba0bcc0cc802918aa42bc6304199982e0e3458c8ba316be30c41198333066e02fc05b8421146e28ec4f3899b137a15440cc462d8fee3fa44028c5718be2fec316895718c118b611c8c1718be21440c18e3d123d189eb11862583aa41fa299c459036e124211cd62303061ff462d862509b61b5431686270cc637643fb895318ae08e475a892b19f2317a11cc6250daa18b43fb8dd912a6200c3fe880517f6077c5ee84db18b6060c1008533057e0074629891d0472318248ec803189a316c0c1802912fe312c62f933f140a367c84945338c4a1b543168dd912a6200c3fe880517f61fdc31786270cc6036c0ef84db18b6060c03182270b4613e4177801d18a6318411c897f0a66245a11ccbdd189a315411c85e10e8e433c70190b88dab077c31284ad874253f418d8349057a200c40287f7044e006417796c70a0d077e1d0880306362014351907501b21b3492d8047025e0af4a0e8f1101ee018c25681df12fe4f22312c3a10daa1a8c83a80d90c76189431b46d5a1c61b52177c3a10636091c17746d597ba0e844018c4d0ffa316c0c18dd90fee254c26586250c6e198c4948c5f273e247c5778af11e7a2a8c36a8077048e31843b38c5520d625247584767ac224f9c48b8219050a433236ac3a10fee376426586250c6e198c4948c5f12a6060c3fe939f123e2bb46fb88df1b7e2f744018c4d100a2fec01f8c5b0ece08bc3f684d90daa165c39e802918960e4c773476791be37641d0831b06ce355c0d793cd0a4a) (ReplayFast.packedGroup 6 0x1afc2a785a7108213bc446833a89df051469e87d109dd05165478aed1e62400427740039a7e2d9c642943f16422eac6458c7917c2186453f8d73150635bc4fb8a9d15da3df436086bf0f0240ec491891f258616ac45782ab136a25444f38a6d20ee156c00181449a7f34fc5f1924f2d82300269fc619150a35cc5338a9d105234fc609917319bd34fe3a390b906ad29d6347869318fa246434487f727f5161ea478c8a89df1d1c35f8ee52172161c26185ab09de352c2ad41278d1e3304093863d10a21fdc72441278d1e1a2408e86970d26247c5768a830fee561208ec9190d121a3c34b86ef08923efc0718183100a1ff453a8d3f2af221144468d43023a32445f48c07281a31ac6f58c230fee049c7c04deb874e37ac03f81010da937ae18d83a71bd637c636d9591003537ae07186090ec6149c32d8deb16be172c372963b273610e443b4deb8fee5b4a69fc9190d1e1a247df84491a7e18243448db98d9208cc2928b489a8724642248d3f91ea563a5dac7c11c025b9c2b885250d92530208ec70512321a3c344844912b23efc304869326721a5c4028bb506361ff41d08c970fee3e04428811d122255e45e28ac9215d2f361fe8876976b246422487f70e0a30045f18c1d071a2464a9a80e312b21ff49a34a53911a4c6a516c43b00760d1a4bad155271912be25782231b7218dc1a484fd2dcd12be1a584af069d000606380012cb106e60898115017e06e4a194939a19e14e426d850f1b7e0a0431b4933922a39f407148b78ed22a2a43bc31b12e91d9e44588b720a21fca257c8e72d4a5b9a233cee90882119a24ec7bf21a5119e39a8ee91b56088c233834d11ce5b9c23bc4fd0fc5119e77482230e6a36ac317846688c3243c937831d08c23ba4390893304464fc41a684678fc6556c8694461921e49bc51c88771331107e030887d2255082648a83fa80af1804211868f038e015c10487910e521cb46a79469241e47cc31b4209900a4a8c10484c923ae108c0e3850700be3ab49ad86012bb6529c02b897f014a15f459491ad131a107c16c8c2e883f4a8c26d897f131a254c20f8c19185230945fb8c2d167248ec0c18b0f184d107e4c68de50c02576c95184c923ae02d44bf895308c21f9420f84672d11107e8eb80b52546136c300868f07965c0c20f446783061af47384461931a25fc4a9905306de113c2398d3f05ba39a40c1883914a639c2104c423038e475c951805712fe2634300868f02ee195c140875f0ec2017c0c3801b27d64cf410442d999ca31dc6688f7b19bd08264a9880522aa02d46f291592b4e222c454882d045648e492284670305015e30084230d1e015c0bb86570ec2082423b93eb14590826300805702ee1d843af801b0d1e24240e384231c7e0eac10486ef0e524f9c396872b16ea0a0431b84db0a0e4cf400c91592b4e08a444588a905b248e49228881282a0b0c1fe8357058e16247cd428181263ab46f8420988461a3c95191d727961edc5e685c080af1a3c4848371038e18042118281016a015c71f83ab18a64f2c29385250fda167400d80d30ca20dbc227847303060824a5492a284131bbc3958b751cd20824735885108cd0a06300868f23ed015e347890906e2071c3008423016a0a0426d84c9261e47d4594805f00c215f45e6859b100a149c3f487e50fda3d5c9188761093a12bc253801b05ce250c137846107965c0c9228057083e5be43b38ccf0f4f255c66547678f9e2aa45598ab514521d9c4ab810d18511d9e66e92d319ad107e92296fb2ac64c2c3e78ab31a4e28a4577891f201605d4086841f1851015e6728cd1185e304c02b900688c3060c23096890ece1af41e18c128d7b0d5c47a8d4288c3060cb7c83c308c2255cab144619996310c614915308c208347559448878733946688c49185e2ed466f4281816a1a3c4848371038e180421196110c6236fc40285270fd21f9429286ef0e524f9c3958ead078615cc9ad80a51456353c475801b1eca060c48b8281107221043b396f90d7a33946688c49185e0ddc7a446bdaac6255c6658c2922a61af47974767ad12119e7388b39185d071e30084230d1e071c48484671bb21ca49f3872b08ee47d43f285250fda18dcb738077068623aca81876688ef180434781770cae1d841f8d3eb2bf2141c31b41c78d1e180421181c702ee195c3af87610f22006c8eb93eb07420c6c12495911fb629743f943199c32337a0e3c97f0d1e18042f784230632071c31b96110c62353c0d4847718a618943f285250fda198c00d83f100ee11cc3b34477ac221a3c30085ef1a9e06a49f684790fca0fc69f3897f0c0214943f696e700ee23ac1f88766863325fc4a9868f1612180421184db23ea132403087290b36168cb7391d717f601dc3d387430ebe1d8432887e500365aa447588050fd21fb418c84772cfe0a24932924505ce080422782090faa2aa45598d6f141a37ac49c83569bd7322c3088c1292732544446826684130824604447788ee391448b47a78d1e18042f78b091a9e590494b44238d1e108c70b83b91bd6180499888ff01b21e9c3c88729127247d4a344deb8fee108c3478e1712fe254c7fb8deb01c607546bc96891d3632749c9960f197535e60ea868f1c5a22a445387e91af2006a74dc1d5084620143478e171bd6254c1dc8ff706ae4c2c7eb80e31d36))) (q (q (ReplayFast.packedGroup 6 0x40dc6598c8319b2124c65f8b1716121a6c6fc86fb15c5124e37a8e9d0e8e522c578415b82b63e9a1f7c67f0e8a45ac8bf4251816a0fba0adc15b049f22341ab415b8fee29bc02d9245100620140238cdf171e2f4c09f8c131916223c448815b2056530ca2789c52c6e3af4a0a8d770bc22bb45778af109b608344ef8a651e7a2a8c88a8eb90f1a09441278bf50cfe42cc6bd8d5c82b732ec6458a6f02b62ac46c283eb193a4e4c37d84598c32187c33c80b517ea0efc960415b99be3cac9539115193a032634d8b0880b71fdc401805b02b63e9c06490e718ed03261ab87f700b629bc401880502b62dd4447888d112204fc60982d919760c6462482f7222a318418e84591d7a3a8c37f8417019111666458aed1a7a4a9c64e83eb80ae3e32064c37b19162f4c5a28b8f1d7a3a8c38086fb07fa26944db8c9d24b6274c67e805717ea06dc656803f0cda14cc96f80c882b72dd4537924519ae33641f5815b0c4d0fae5768d3d0f9e336464184eb054732540adc8f300ae329202dc7f7248a20144018f0300b6334c66b8cc91906302c6598c6f02b632fa02dcf030fee4914402880306ae016c1518cc5180e32f46358a5f18450a8e1518c11180a2ffc6048bfd17ee1bd47d9807119f22bbc5788c0109b63cf45518f7324c22f5c60181d5283e303405a8ddc85470a8c22c83eb18aa1bd4658927f1841116663486f518e90a8e1518c6d18ea4b5c60c42a385ee0a8c1f5cccf191249fc61642a398aa06765ea8f3080b71fdc4018805111e22344488cc7008e016c6088c0517fe30245fe86f500e240046008af102ce2a8c7b98bd680b73c0c922804700b62d045e78cb9199e322463a84110bc23a5464d8acb15a22b4c0b38df714ca2a8c4d8886117e64cfcb8594550ee6082c37b86f3033a150202dc32f008e0a8c7df86f50e161c243828167176e2cac6348c7d19622f9c2f08e950726070c01f867f15962b244ef8d9f00b641b406442a3808e0a8c6368c6918c62e9c5b18411200217846328aed15e2059c5328aa317be4ad485c90b30e923572151c2f705460fac1c989af16ce31f45908c8120022bb45778af31a7a3cf44d88f431d2a515459692350402082c1fe90391d6a116460643eb97d62f9c5f0815ba00217840ad42a385ee011c1dc81671db22bb45778ae715e634f45418f3d13ee26c4a128e951d5e364463e8c811e86080410582a32c7e02d43ca834b181a0c741bd903d03050a8e17b8eaf16ce3a54771877703aa1b04606837b1d06124c81c416787721a8ca0e83ea827f059c66c8cdf0fee29bc4018c8b100a304c6728845289e2714a61813f205658dc75e8d77195a2bbc10686011e7a44540a280af03ea245a0b3ccdf1006322c3fb8a6f100a304c6728cd902ce254c36f88b320e6049c71f8bf5193a4e4ca758dd082cf1fdc5378803100a33940b386ef0c7e13bc1d69073131a0b6488a831b0cc6313436683fd04020a8a331ccd91916337c64e94eb254e37b469383fd15de402a31fcc8b19ca336466f8e3f00ae327495386fb1a4e32ec57780e31c3513be277935906a60c6c1d085b185de5422277cbf5191632b43368c13007e29bc66f8ce519b2222c014869b18ee0b6417b8393222a0c6c1d082ef09962f145ae807709b613e499e8a0514c643ca0b3ccd919be1fdc5378881100a304c4018ce5108a3af4a0a8aed09b64e4c69e8bfb0d36015c3e88d4509de080488a83a10d9a0bbca7e84cb02ba198c9f3842d122d04fe14b816719be200c6458a6f19b2201460980a119ca220400e92450c062fec95192c90c62513c4e28cad016a197435185e117ea00fc09f8ebd1aee2bb45778af113be299479e8aa30a723ae4555824f0c7e044a09fc60319be3364448888f14de201460980a119ca2f4c5a28b8f248a1ad438587090b621f3c3e88d4509de137c105802b222a0ff44db80eb028a402c67e8fef15ce04fc4df45b18e121c2c2f08ab11b9e2a8c5649049136e1d3484c44ef8fa235141008eb522290a5e0b388030142220400e83c325463e320b3ccdf1006322c5378cd9100a304c0508ce5248a2204377816707862feca10944f138a3af42f08d7715de2bc4100820d1e7a2a8c88a8eb9015e2a5c21b82e90766383c5fa8347058619fc18f829705ba3f2a1e1c8051826028407193932986060c7c683c3162e0c620b3c6ef19be200c6458cd9014233945379245110220140b38c9d2726530c95394151562254c36f8d8520e638fc46c966282cf1bbc66f880319b2304c0508ce517f61c7ca2789c51d7a35dc5778201041a3cf488a914d015d0516331925c824f3c8401484868027242c4bf8012819f1a3c30581770cae1d84afc400394ea049c08e86890d1e1a5c349865d000634fc0a280cf0fee2faa0a2c3570cba1a2434986970d1e047409380031a7e05143fb9392828b17843a38ee5153e2a745418a651b3e285c491891f1e624004155885707fa009436086bf02ce130c0a28baf237905162f0925125fe02d443b8b9b17ee013c01f8a710a7216c42ad400392321cdc642943f191631e45f08003028a2a7c54e8a831b3e494497f8923183602d45e6414586a21e140a281c32119000e63c8c851782000a0a2c7850386318c3c085d517562c845b384db028a2a0c92892ff183602d418d887706960ff4212947504024c040c18ae713ee) (ReplayFast.packedGroup 6 0x3344421815b1c360c741288c9d00b63b045648c5b2bca2f120adc7f70372339466c8cdf04a232740768c2f0d5631dc014815a8373336466f87f719a2210c1288c9d01da1a6c4bf81b9185e13bc0f4818324124a8463b9023182507a634d897f0e56242427790e106e2060c47096df0c6202d426d87cf156628a419a833707fe083463b83bd182506e6076897f04a2327434d8e1704a23274076869b12fe37643fb8b090e56438446f88e10bde18c440192310b3617e48fa85070102171400c92d081db1fdc0dc8bf519b2337c12880eb19ca513c6638c9d00b6334444090011d7a32ec3778603100a304c0f48c8b0d3e03b20f4c603108a1bfc7588acb159234f479587cf185e136c1d9819b065906e666c8cdf04a203ac6728845289e331c64e805b100a304c0dc8c8b1d622b2c69e87f719a2400475e8f2b19761bbc617860311ad06e64068251193a1a8c66c8cdf01d63394a278cc719a222048008ebd19761bbc30180ed803a18c2075c0a11976331c64e8bd3168a2e3c66c8cdf00b6201440187f71826322c66885e110860fbc4c0906f17ea19fc01f85b715722b2c6a3931b117e155c2aa82e905da0bcc0ee8c2f071a3cac1068ab11566278c5348a0d037214e412c80e70a1e07a40758cad1c6a3662075c0ed01d633fa0eec981076610ec25a84bd034a128c0ee45b7993a26048378c1319be34f47958c2f07660ac408685b687df331c66f8803191617843fb8cd1100a011c60980a119762f4c5a28b8f19b2016c63b942d2a3e49fc5648ad1185e2adc55180cb02ce351c98d818317ea09cc13a85550e020fbc65646ff8dfe31da380cc77198e337c300880319161bfea8f86778b622b421a9c8030211094612886150fee0d4c050880329850d4e66c82510fee334466f8843198e32ec208944284a3094437f8ce519761fdc66c8cdf00b633444218353185e200c64580a90cc72fd422cd5f30787108c7c6435399b2510c0658183108625fc30a8bd3168a2e3c29592a709d619dc5548ab1133a2ad46c28d472636186413982770b06155c37e89b5133602e4adb8bf484a3198c3fb86df04a2336466f8cd10c2a20144018c8b008e4e4c9538ab11b0a1162128c6df0fee1bec65d8803100a18541e1825120c24d62128d349162e0c6c177825106a5198e66c8cdf108a246430a891f0df632ec0718e1b2a1e2c5c1d988030fee33447c6831b0cc51bfe0508ce48c7f31ec6558c8d1d26328a0cec8450339189e4228fb28b630e4c01f81c30cfe17844f18a691546045c8678f73016a3a922a6c8e70f8a1f0c03b92b28a830cac499449b8c021a247ac8c4f0c6d09a66b08ee684cf04d4059424f8f861f1403b41b788be06dc24d40cf85e6216475c405b819e0d5c446957700b6033c12790e704d21a24a6c82668a6711a4802424f819e093c13480cf0fee29bc401880511ea25244798c41194a015c0ea96a089df1a6c4bf89090e56243c8768f0921c218ec777943684d3033c1348df88547373c6b994d70fa509a606787f714de200c402805b014223d41ab894911e625144468ca51966302c6418c4103aa153400591a7222a09a465f413f8de25352095c0cd0255033e02d8cdf19b220143fb8803182629bc6458843019e04fc4bf95f317ea0a5c64e939326b219e41d0831b1bb2267434785b0852f57cc4bf80290d36438463b8dd9121e30bc72f8182827f033c66c8cdf0fee29bc421880319162014609804700b6028465d89c50bc2104464e829717ea19fc09f8cad1c6a536463b80af05ee26bc56586ef179104fe3a2813e852f1a8ca6c8c7702ce49fc617413f99be17846098891111e2f4c5a28b8f021600fc5d08c7713020e9c0868c2f1e5608341c68ab115662a8c506825d116a0bcc1f7410d86363704516847126dd033e66c8cdf0fee29bc42188031916201402d80a11976043466f80cf1166200c64587f714de20146098cd902ee32749c98f8d254e108c5588bf514d219e486740cf9892336466f87f714de210c4018c8b100a304c02d813f02ee32749c992a715622acc5348a0d13623e34211868f17ea4d64584803f0cf2032c63b8537133a060c99f92930a1e02d410083fd019e2b620bbc7f702b7200c1f5413f99b2337c3fb8a6f1086200c645880500b6028465d810d938a104464e8f8d191617844218c130c021a240868c2f1e5649fc5588c7714d2532c5fa849f007e19fc8a7410d8d12180464585e11826011c0568bf5093e00fc33f850f0a72299456582b1015d016e3fb805b021a04fc14b410d849e1fdc02d8a6f248a2204401880519b2043465f8bfb1bf2056c5f6957719b24c74133415b990613ac66c8c0b007e19e44798ca50c121d640bb850f1c8614da086c05b19b21fdc5378cd7100a200c6418881003a49143b8810d0dde55e49519576821b334c66c9037123e2bc4551810d0a9a252485c410d99a640dc0388c95123e2bb469e8c0b152e3bf4613405b8fee4914402880300b6056c66b8c0b05462fb41df8cd3206e33246598c0b1906011c66c84ef138a403c8458e9d0e8e2bb45788a8314462a8c7ad92b51dca1e1c64a8ca50cba06d40ea80ad0266310461380b506ea0432277ccd3206e33246058c8324124d246fc8c270df625e2151ccd3206e33246598c8309de309c66c8493197e14cc4bc82a28a671bec15144ef99a6)) (q (ReplayFast.packedGroup 6 0x1fdc66893931742433c5318a6b14ca373c6b989e5141a26c456590b10bce072408b81931dce4cfca2a951f01320b3c10285bb09c1056e6098c8b17ea00fc0938cc70cfe1a24300815b035a195ca3480e70e86094463b81c30392277c54f87fd198e337ca168e0a84a351a43a186010d12195c0808127198e322c33f8d6529ea26044a98cdf01d633942f094b90fee1f04765915919a203fca5e88512cee46d20e4c1c3072604520d6c50f02b618046098c8b17ea00fc0938cc70cfe149406987fd19be03ac1198d231976242c6728257037d056e3fb86010d1207240ad94690cae06c49f596ca82b707246098cd117ea31241c08c8b007e049c663867f0a1e09440d692a30e661c7c6728cbb02b6095e2f08f33200106b628786010d12331c6458bf50cfe136c2d085371eb229ac53380b513ca2a84089811701ce070c32a8c770e861ff466f81ad01d5094628786010d12331c6458bf50cfe1bbc9518f5909b646b426480b50a6e29ac4f28117038631dc3fe80eb0f825c0c9f1864b2ced07260f481c90dde47cc95141e98c021a24a34865703620fc20e4cc1317ea31241c086010d12322c01f8127198e19fc28787fd19be03ac2f0853914d6299c4f28aa10b0e14942838637016a044c07386550e8606b685c895320ca513a0d5c5f303d1049e093815b8ffa337a093c1bf115a03ac4018c8b1826049c672897f002600b40dc818318ee30bc1069045144a36c499f8662824f1f2c40188ad02b61b7c0938b170356015c3e593588357304c456815b0dbe049c58b8c2f041a1a3c42888031916011c90483bf240e32749608c4921e202d45ca4127915a056c36f88510f96200c6098047024e1aa490483bf272653ac96080b51612534c2748c2e824f200c456815b0dbe24643e581ab26b2049c7c641ab915a056c36f83b3195a200c6458bf50cda304c01f88510f9603ac3e080c9052e32747c6831b05de029ca6d8b5d29f224445028a63016a355c65d90cf25fe08bc37d88b91506095c57682011d6e24920adc803115a322c42887cb01d6056c0d58c9d035a32b49dd86fb197624443e081c9154a3e34053c3a106360bbc05341c9915a1f2c48c88031916304c428815b035606b464e8cad27761bec65d80eb0f8224449c9818320c231dc16c8319080a503461782b51116080475a93710f2906b645688030846200c9c98c9d030622b40758c8b18262fd4552803f0cf22c5c63b82f72c0e50341c98aed111637dc53287c121e506ae0ad8183100622b4609885112321f2c07581ad09b646b40d58c7705b20c64202940d185e0e8418d82b5111608040ef84ad068e036c9e4844b05664b2c41c41adac221a6c0ad8183100622b46458c1310a224643e580eb035631dc16c83192c0e503461783a1063637645768aef111637dc79e87c103be184474a8bf5099608041c9803f27ce1ca41a392cb0ece4f54159883883571a6c0ad818318262c249039209185e586c5be415b900622b4645885101d609443e082f3195a07240ad88a90359056e075891312321f2cb08832d063a06ac5458ff900be0174147888902b50cb634d89190f9603ac61782d9131a481c904890918920ddc5768921123e0ff4377863b0c624554911815c835b200c4568c8b01d61f04453801b05e632b40d681c9993a038c94d93ba835b222c12888ad01d6244c60988510d3606b4617831d16122a2c63b828f05ee4dd41fe80ed21c906b634d89190f9603ac40182d9131a481c904846d03a22424624859d06ee06b45768545123e05740e442f38f9622b464580570d1e214445680eb193a038c65d86fb123e3a4c576867907de2fd45848d7884a3200c48c87cb04a232740718ffc84a322b4075880312321f2c12882f301d60a3c0ae82af1006244c3e0867b1e6e23ac4538c2f07ce0f8400d82d903a23e42179c80301d61f2c12891ad12261f643e088a7107a006c59485a311120aec3028f37185e0b644c681d125f5094648987cb051a22a43ec41e98e5248c20d5c31d15163fec0f481ab002907a618e8a8b051e2de491141b9921636020adc837107a172c2b940ed87e611d4239801a81d7337c66c80ed15da34f41288c2f0372094461780ed15da34f466c8cdf01d6304c79581be81d7203c0ad8251185e03b45768d3d19b2337c6688ad710864a9c075897f03d21a6c950415b84a230bc0768aed02b60bcc1288c2f01da2bb469e8cd919be06e61968c8a82b706e434d8251185e03b4576815b131a482490389090fee2014624837719a1056e66f8cd901da33944228aef1e7a016c0ad95bc865b20346688f2b06590fbe61782f38fee2b5a0dcccd919be339442280ed15de3cf402d82f30372322a179c2f3065b205460942f384a230bc66c8cdf01da2bb469e8f2b101a3342128c0ed15de3cf45768d3d19b2337c02d880518261fdc668884304a233940ad9007052e06e4a21429781922c24352939284a333643fb8cd119be210c4028c1301da2bb469e82511006322c9538c9d00ae0a5cb6a4251968a032c0c1805b19b203b45778abb19be1fdc6688d4704e6028465d931b0aae2e3c2a98bd304ee23bc421832f15ce27dc66380eb08221bc464586c10ea61a4c15887ee8373337c663944f1d61056e66f8c7716ea3b7a076c15b04a23274076869b161220140dc8ce518ee337c3fb8cd90dbe) (ReplayFast.packedGroup 6 0x8c0f38357137a2b941bb45099442367c2058509175e014c5e58541174e2f4c992854b0dde2f1c5728bbf0a6a02d419a8387101e2e5a2a5c541174e014c5e58a210a96204c5cb45359eb214d22a5d0450fea2efa2a0c05317961ff42a580b500a62f2c2848baf1b3e2f1c2a08b9f0b42168e4ab8bd28b4314245d780531796367c20589230dde3d642c3c8f71765152e2848baf00a62f2c5108d9f08160cd43fe8bc70a822e7c1ba85008a83102c0148bbb12de35b45e889231f822edc42088510dde2f0c3018911177e1eec7f182ce8a6b23cc5d945099b3e14244d68535179625545e945359b3e14244d68bd312ae14363fe8bc68a1328843828bbb00a62f2c28480b501862e4c28685138fee2efa286ca21100a2e5c5b2904506e22e9c81792c08a1301a40338065009a0124025840b06721fdcb5d820d0a0320145cb44e9930e4192270c307131e0764b7b84bb253a03c2265d56d220512b602984a399c60266402809888db2c3c00d444b91d24d9cab6444986360e6c6f48d2288230c6c89f43f1a13a119c06c863887df250c93480db1b550f9e84e850108ce18e424e80db1b5636ec4a143e5921642fa1bbc9fb04210dce48995bb1275052e3a0818b030e052c2b880b2865b03ec1b78f8504920cb400d435fab220d7c1b4432d8d2255b462942f38f821a3c4bf890b121223ac16783550a4a3f720f8c0cd0c6d02963dd89112d064e8430182cf28e2180c47581f1014a007431b42cf81a623aa12bc85b155a53120dfc6db2da5066e4ab8356824f1eec006935f01fb24443a088ea81d708341c3847e815f244c19588ea8133200c07e8c2f024e02640df80af0fee1ff407586ad04ae254c6ea40eb8ffa03ac3e08cc71916337c2f08cd1195a5164672944f10a258dc301891111d659fcb738571059e2bdc0cd84b0859f2444377871f140e222c5b640af8fee049c1798e8919ca31dc0df8bf51916331c6098cd1059e1ff466f8ba110a2464405742cf998e327422482ce85e731dc07e8c2f037e2fd40938cc7191602646568c130ffa032c66f80eb12161fdc6688ba10ea60bcca1787c1014d0bce6458c13198e337c63b8cd117421d0c48591910e4202bc3718841235a17f207ec1bf065e03f417987fd01d50bce3fb8c8b182606fc5fa8099195a049c668820d05e61ff4672838d007e331c3338cdf289e178442892992c6e060c18c8a690a7614e426d850f0f822d242a0431990a2083455887d0815f322c6638c1318ee19dc05742f3998e1ff4a2c8cdf18ee4cfc5d082cb941607f68c885b0837f02647c68099024e06fc0fe82cb0ffa095e64e8cad1916331c66f85e105e6112412b42f38fee0c9c668865f19750b2e0fe8481013206fc64e810b024e331c6458cad0cce304c5a28b8f0ffa337ca2785e10fee0c9c668939319761d4ca708f5b0a6629fc5428d73030627dc5338a9d22c61b0479c87830282050c28981c513de266c1028f4a83fb049c0ad8127198e322c0df8c770ffa337c2f080eb01320eb4656866718260b2c672890b0fee334417986ef29c2038c196884103fa142418c432d99a2327474a8acb15922b5ca6d8c2e8633242c64e8c8b182625042fe83fd2c0630ba179c1bf18ee1ff40758c13024e331c6458099195a199c1d682cb19ca242c3e08cdf0bc2327466893930cbe3dac65d8a851512038c79e8a671452060c0578df31e724114420888b0a1e30bc41b8ecb22b2525418d8bb11a6e2d7480f8b128597331c6458cdf0bc231dc64e87050fee33449c9885105960f920dfc7fd024e41d4179899701d6242c66f804702ce31dc35183ad0132322c0df88e902ba18143f3854b06ce03dca5c8ecb0a5234e46a49514837f304c61781bf041a1f044858387024e331c33e8183208a289472f8d271e7a36c442087d31be6554426d888b045e18c4a8c88350fe61ccc9ea42f3a0ea254c3518099195a322c0938cc71826262ca6c8cdf01d633943e087f719a22144b1b8603152e1e5c11989110cfa30bc7fc8373041a1bbc6bb40df81b212ba04cc12701320bcc0ea80de85e7254c862815b8ffa50b206fc0470132056c64e80df19ca304ca658c770ffa337c17b80eb015a30bc6248375024e06fc106813303060b668068e0882671f0448594cb0c021a5c2ee970322ca1494a348e2b0362240c6ed853502662c3c06b8a4e81bf011c04c815b193a02b46178c1318920dd430086971916049c663891905b231dc3fe87f701be337c0758cd110a22df40c1809d12265c0c65d85251db651a4715888b03622e248e842d9808e02640ad8c9d015a30bc6248c13024e331c20a87f719a208342548c591e350a5e3e0970282b71fdc30a812702b611246638c8b0ce202646098cd127260b644a98f01052d0b6630a812702b6112466382cf8ffa3f3214bd285185d056e30a80991916049c6638c130ffa532c0758c7703aa31241bd815b29c2038c5da81830fee30bc1ff850c82b71fdc3fe8cdf024e331c04c94cb1916334430a9393182619c494287ee8133322c0938cc718262fd433f815b193a026414b87fd064e260466f80eb29c239cc2f08cd127263d6c6ba90ce852f049c3fe944f02b6049c2248c9d198e095e3fb8fcc84a3102c73c41ad8ffa3c8204cc15b024e304c3fe8bf518ee0e4c66381c3193a322c01f867f17a62d145c78cdf0bc2)))) (q (q (q (ReplayFast.packedGroup 6 0x24cc4898b3b1dc10456025804d00ca019c03480490c0a5aec126808b011202340298bcb0ffa200c5e38bab008e045432e83e50d4a2f3c42886b916122e9c5ba809911862b2c5648ad31bee367c4d890fd1242124410083fd08b61af675a8b9e8d732eec338867f0cce2ebc5c9969517651a9632e82b109122eec338867f175e059c5c9448992fe06e21f2c115049a014c5e58803008e2eac3fe8bc700960134032806700d2012430296bb0f822e6c9158a051bee28845658489179e0f9401686a5174e1ae44b280988d73242c045808d23c6230c4458841106e56fc355c2b31cad0f961268bbb0ce219fc3338baf17262ecca2c81d5174e04cc8228ba2822b014c5e5880317561ff45e3804b009a0194033806900921814b5d824d0116022408a8b9b245628145058db11bee28845348aa3148e2b2c90b84eb175e12245e79459174e41145d185dd0026254c355411580a62f2c4018bab0ffa2f1c025804d00ca019c03480490c0a5aec0458087011a0454117825b141636c46fb8a691546291c565921709d62ebc1f28bcf10a2230c75c86df01922eea1f2c08b011251641f28ba712a625fc355c49123c6419c4a78098822b014c5e5880317561ff45e3804b009a0194033806900921814b5d87c10116021c0468115141637dc5348acb242e14e4275850f175e1fcc44588bf23c621444a983e5179d04560298bcb10062eac87e8201022a046c5cf46a592fe25f2244c08b011a21442d188c2823723d404c41158116021c044808d06363ad49aa83a11aae0ff422781af0696039c325850f0a7229ac4f289b1022a12245c98ba702363dc46b2469f820252e234bc8f517a51a4e27a86368cef1f0429287f30ca63ebc32b466d8f9a1872331c2910ac620e2325c7c10fe652e41b546118f821fac12382491626006c2b688351072244c8868d1100c24532302c7f70b432f2c4768bd28a970c6c997450983a21e9444f921287630ec4b7b41e789b618ea000c1e706ae014c01180010a12083413dc7f519990006011805319c64b64011840b14420ccc19c80b50002014c48c896b12da09ec607838d17e242dca5a427b900209ea000c0010fea09ea284c801181d0b3607f80b28003367c5e88865103228842058339124605cc2c8827b00420ccc0118509142a373c0298ccd10021ffc20d8c0f190e26944de838d13a6284c6a8800084f70d5c0f3c27b0d6a079c6cf840b00462464456848712461bbc5e888511442014ca5a92e3199a410430086850ff218d405a87fb066a303c023838d23863bcc5f8427b9b3e102c0118919115a121c49186ef17a2210419783cb04f50aa63dd968284f7121c02994b525c632dc97886091fc608ca0f3cd9f0816008c48c88ad090e248c3778fc10a122854510832f079609ec0298b3d19c632dc9788c990b6e24448db8cc3141e52d496c86090eb24c743738bf1026a079cb61427b9b3e102c0118919115a121c49186b500a6499a0f3c40b07aa560c166920a835b324c37d8cb0818f2e1c59e8cfe80d732bc4b78cb48047026400ec7f7004600740f3898d035a00a434d8a21065e24241de88f51b89008e00e81e7131a06b434d8e06803b06b40638a210816152c00e8c6b1316008c65e827b066601ac1c6837517d241d461e427b841a01ae4098c06804720242a5401d8a9620246cf840b12b2248c3778bd10b2221047e28d6d0a9622b40d685091442219440c802319622cc442f82a9067202d400e92c88047367c4ac8bd110ca206420589230b223f146b6854b035a142420d8023165626f44d28a1313a609ec106806a84f7185450a8a2108160ccc19c8001071a01ae4098c048047367c4ac8bd110ca102c49186ef1082152c0d68a210c06008c19c80b5003a18e2011c9111b3e25645e888410816248c3778fe3035a180c20d88190b223f146b68509142a008c1068207137a269450989e929ca23d42d09167012e051c035846504f6501a2d0c81317f1152e6cf854b06ee0d5a2a5cd9f08162464a2789230dde2f4442081ad054a35b43fb8cb12016180c7f18233261506b66cf81ad0b42152c15285b78e0a25644d6454b9b3e152a2d0cd9f0b4216ea0d6c1ad0b6e16ee3fb8c928b6f06b46cf85a186ee08463fe8c96835b367c2a581ad14421fdc6cf840b0ffa20146658c0912ae464c5e8905717d64c7435e41e7818e367c85d83770ffa31c20d6c0c71b3e24640d68d09135a1ff436f41ad9b3e24640f39535035a26b20f3cd9f0422102c3fb81e70a970ddc29ac7fd06ad0dde4ab94dc83cf367c649930103ce1e9a108cd9f12321fdc3fe8cb1196a33bca6e41e79b3e4c044a98a211ae6079c61f88111902204c604804723262fac35490c52422328c05a866125fd079e7378beb077e2044409804718124b041ba8fba818f1ff46cf9325142a115c70681691a761644a03895b229212042848a2108160cbc1bb8021013626f44dc89b513f6284c4e889e70a6a0d5c57281e706660e1c1c480c725f223cc4028d0d27463794a578c0283cf079c108932502d2115c4ad83570d5642049058a4100d622546b781470d72397229acd9f1a764c942c88a1508ae38340b4895b229214242058a21280e0ddc01089b913a226f44fd809b016a1bbc30a8f59018e0e246aa81e70a6a41142a0c7f720ad14d6108885106ad0dde19a8339070e) (ReplayFast.packedGroup 6 0x8aa157c22b0352195a134c1b323f5072621d8a2d232e00d44718d4c838f0b4c1574033adce23a43508032806b12f415d91968067036434940318bea1b142708b18805f00bc0298b86805f00bc5b788f3171d00be019802f006a1fdc5bd880316ce144c5a7803116c620145a98393038e2dac33c84eb0a6e29ac5068ee70b0d071e0188b630a262d3c4028b530726200c5b387f7006600bc30087fd1706015c7738b770b62282a018c8050a262d3c018880316ce1fdc5bd802f006a2d4c0e3865d0d1e1a245bb8b6b09d61dfc29b8b5714c61ff46e78b83254e2dfc5da8a3516e5071e018880316ce1fdc5bd8513169e37545ab8083071a479c5028dcf038e2d6c1d38d9d24f22daa0e3c7f710062d9c5bd8513169e0e348f38a05041a4aac8568b6a80632e3c28682690ffa2e0c4018b6713022d8c0e38b77005e00c45a7867f20d229ac4f281c90a5114360ea850c84d309a42c3c7fd170514a64028b5284d32e3c4018269169e144e0ea851284d32d9c5c587f716f6214445681c716ee254c249867f16e641a45318a651b3e2b2c48f8ba51d621bbc5b5888b00b64a8c3e089110cf5071e3fb8b7b006600bc01a898912fe26345c18b8b16c620145a98a5f16ae200c0e3842316ce2dac5a7867909d60e4c13485368a272d6c47a8b8e8a1b23d45ad45018ebe3d82252c3a91bf5124664686f119411226a8a847b05ca4cea228d3ab18451086147828702a605242b38062872b01f403f80ed297d03e6433890b130a24f43ff889d10ce1f0448588351002011c3fe8c0f106e321c1ca8985071e30ac8328c990856346421e843f221a159c2b1859311ba1fcc18384a50956002c294829100362fc404280f902510e564858867130a0e3c3fe8ccd1276357c68c880b0b2e19921c7c43b12790e0e65a87fd196d0e064288492835b0e046848ae503590e06699891e86eb4004640401f8046007c01789c28047014c5e580230a010d2e3948cfa833b119c31c850309fa442c85e4167893a18e2046c14d00c502269a98653042a55b2043c87d2de501a65de80d280cf346c10a815c80cb0c8ca15404d863610ec89f404b808e1a8c0b3810913023762024c0c30cf238da011c5a10ffa2f1c0438b9b0112012c034804d00ce01240328023166a1fdc1a54087810e0c6c34b8b9e811713d43184089810e02245cd831b173e022c1c08b928117021c0448b9b06362e7c1bd8ba7011a2f2c3fe8bc70046012c034804d00ce01240328b35049a200c5d58109175e4d245dd808b218a161a045c08b12a626045e7870503390226043808d01122f2a046c38f07062e6c18d8b9e810f16840258069009a019c024806500462cd430296bb010e0804045808d0ffa2f1c02d88432c4a22fa043c0870b410d2e034806700ca0134024804b2d7647846f18f2a810f012c034804d00ce01240328023166a1ff45e380871086144a043c0230ffa016c5e380871736012c034804d00ce01240328023166a022c04687f7117e5aec91b8f2a81130dd41c68b9f172607545d988f317a5021e011805317960e54043834b069a0dc41d983fd174e597c5238f3d0a19021e0298bcb072a09342488b930086021c32e845101122c2435c88031755022601187fd178e022456989b1174e0e4cb2f952707fa3ad4210445180a62f2c1ca80230ffa032c2fe8bc717462e9c044839315a626c4a93848908a21af21cac7fd178e168c5e783950bfb10ec41d408780a62f2c01180870a1b1434044c8ad00b6478a043c491172602d40298bcb009601a40268067009201940118b35010e02245658ac913be367c08b837107260d1c5d383fd08762f3c3fb8ea32d75124601180531796012c034804d00ce01240328b35011602341dc880301b21ff41a38bab175e2f1c02d83fd0bfa2f3c21d8ba7092223045658d3d254e144a248c95312f612422fec08d108a3e644a9896f092356dc5dd448987fa10ecb2f8ba688432e7c22d8bd287333f640d44395974e25945e941158a1e3882011c24d022a008c1ca8bcb084200b44bf8489174e379483993a317350e56011811506e218143e0824d072a0e641c1838f174e2e4c5cf8b9b087653349fc831b068e293c7b38bb10c22192c3f48d0a8843008c485811506e2012c026806500ce01a402486052d761f0412687fd10062f1c5d5804708422e6c06584910d4a2e7c18d88eb0cbe4db46f486030c0e4f747da85fd149e24d46f7465f977602345db86df174e0e4c5c9816703aa2ebc32f8bb28dbf242c21d9459207e2604a66948d031249aa352c24d07020dec5c98ba727f2293c81f44919776258c5e9442190062eac3fe8bc71776008c08a804b009a0194033806900921814b5d808d06ea0e341c38b9f17262e9c0ea9459064e2ecc5d78bb70cbe0f964b1809880470454025804d00ca019c03480490c0a5aec3e0824d01162f3c1f28bbb00a62f2c3fe8803178e2eac023885112de3ae45648ad11b3e2a8c8008bb717a624445d28e9d175e1bbc30188eb08422e6c1ba8023173e0c8c5d144218d725b9c210906687cb2f3c2d0804b009a0194033806900921814b5d811506e2022c04687fd10062f1c04c885112ae230c5658ac914ca367c248890907ca26345cd8387174d12465d5865d0d36555a1f2c92107fa1f045848ba707260dec9b18b93173e4cb45d18eb51bde)) (q (ReplayFast.packedGroup 6 0xcc65c88510132258c4028c05015a30840358e3d281101ae4018805180a1fdc65880ad184202640198cb904c6323c3b88c7d0bc201ac48987c115b2057479f8e31015e2b8c5f38319007e19fc5348539219e143c26d8a750ace1cf482c4ae381321f044028263191e1dc435188f3193e149433b946904971fac1254ad98132098c6478033197201ac48991650c024162056c80318fa20140238099006632e41318c8f20b21fdc658885112c620146028b2b015a2f9c62d81fc8b73224c36f41fd8cfe00fc2f0896314c62a7456485391d62033c8a3850f0b72317c3c6406b8fee32c44288963115a1dc403588f31592316c64f4033915a098c647809900662604a2c8cb300b607f46ea868920b107f604c8963100a30143fb8cb118422a5c56c40338132258c3fb880504c6323c3b88c69023630ec01981fd0796032c1658ad78646032c48787c119d23cfc43a8247051e4de2165c8ad100a30143fb8cb11966016c168404b85ee1dc45d082cb1d9100ce4028c0507260e1c5f38c210d4641d4019804a83fb046c61d80991422060c4028c0518d20bdc4b187f7196207f47098c2083fb098c6478771100a30143fb8cb103be2f9c401945518fa29240fe8ba084c70264131966c830b242c3fe8981076610ec0e48e53030a5232131c7710c2a098c3fe87f727f62b62555c7fd0943000c250426395561dc404c8ad701962b8ca65826295c723e41c1877115c604346344ae397ce201460287f719622b6433ac67509d63a2a56bcaab18422b5c56cc80318f92b5e4028c050fee32c43bf81d517cd2b3608d8c3a8e7b180434492a31b7e1cf2556cffb02b92aae64f8aa591e60262035ccb3195e32d4035805b108a3ac254bc843163e3caa53ad4c106551eae18e92b88f531ea43d5803a94e744343f5883894df458c8c2955494a33464b7649adad0e3aa23f4d07b0fd24f7a132c27504e622420eec96f135904363fe83a1009a26040ee8265021928b665780a3197d284e68e8bf293f7013c52b49f391c23eb46ab8db70cae27be0d993ae820b0c9408249d1863a0a3c79f49378d460ee406f4033806653ea1dac0d91dd224dc1da466b8cd605724e2c6012339270e3008b048553003415449c1a67a1ccc31a431f863e40b24dfc2152a75246e18d8c4c876b0ed448d49bd80ee18d24dcc7c11369037e06c89b901bd26ee06c8d67073e26e6a41815c936f0514177815c9347268c61e49b5914e20fa4d6c5e1159a3ac24d3cbe518ce3b0c63d49a5984a30a460c8bd917ee306c61087471741268e61f8c3318862f6c5fc81cd174230d24cfc43b255926760c1845722e2340228cc7c30a3117c6399887909fe17c2033c8e900cd266e6c489431dd20c3407949558a4a41f24a7c6551b92483a493c0d306ba02ca257c60101b20e7c34584ae924b56848a648fb8f721f8a477c0db093a57c403148ed91ca51340ae48d9920a1f8a46bc1b1015518a615f8019044d151627f91a089e3160427844d780b6151223cd43d01b60672104c3230412006a07ac91501ea006423c815700fa135c31487ef14e5135e48a807d02ae11e431487ef01ea180c37684d721491fbe3018a5123aa51a2314c0f502ae01f43018915296a294437684d72a8d11e607a8603122a59cc2b887c722ba5084143950705823be2104c4750da5052e432891e81eb055c07a89151cb20cac923847525c6055c07a89151cb20cac23c924681eb03d41958603122a06cc0d886290296457207ac32b02ae01fc301891501ea06cc10495a9054d15169c28cd4829724540ab83f5248e15a42a2814b00c511e623a84791f191616671890f18ba1dc47198cb7167a285455b88d9104a16144138c871092155446b8afd15fe3cf455187ef0dee1aec3b383da8fdf178485c878711da050409e87ef0b1523b61ec83db02da1d9a46ccab71a8e1fe466648d7956e285c4a8846508c6209c8b1889086f30de460795f7188922fe10e92289173104c80c43bb931a0efc0ec83bb006922d637f867a91671ff466540c78d8a19ea011c023018d162e011904a805f00bc011858a9123008c0179432911f008c0178fe48803008c20044e3804600bc2714861804600bc88f485f805e008c588483b805e008c93b4815805e23ea3f7c02f00463c9a3f3c02f00463ca217cc02305f10166011802f00b11c4e01187128fb300bc011952c8f4f00bc01188ee8f2f00bc01192ce8177008c01780ba867700bc011833a805700bc011802a8f2b008c8dc478d805e008c84c47838046430a3bbc02323051dce011802f21f51d9e011802f20ed1c4601187108e9b00bc4f94749805e40e2003c02f000d1d16017899e8e6f008c01790868e0300bc4d146ff805e266a36fc02f004633f2362c023005e270235ec02f0046269a35cc02f004626ea037c02f004601ba352c02313491a5e01189bc809f008c0274695804626e2349c023136d19ee01189b48ccb00bc0118e628cbf31acb3c8c668c2322747c946079e86333c64d96290fa5181641c85971e2504161b5810506cd17f69f3910f27d116862d086308b474f9c8eb45a19896141a2c3cd5726aa41cc082453782b6257a294cc3d186625ec289c7fd1885092e12595a7266d092e41f85c90ed6532403e801904951436952967e89c336bc49344bd884a354a018c1d90d2a00c490f42d388d6) (ReplayFast.packedGroup 6 0x6c3b582490c1e19dc58141278f86304401f9587203608bc26d8dc3024d1de62378b5f0fae1b6a3b4c3a71006015c3008689028a0c6c2a689f302024dbc3b48ecf0ef211bc5af8d690faf229c80447798d1204043b48ecf063651bc1d38d650c025644713801b01fe406c27c914d28ea018c15b8f908ed3027c82993548207180476786570362040a326c31f00ed184e0278a7c8b0717341b584518366377a223d689062f339416dc1d522ad0aa66628c9b2a6a59f4763426b8cf21de430e41cd85b64cda081c1032bf2388a093cc11185a3f841c68258801b1ff404c87f7001a11446cd400d8e861d4c04c8911024e180c309800d05521eec2c193a1059e3e32093c7fd0fee0264223875301c61da483887430ab21d4c0718183013224442238919076609acb7381271b36214432683fd087251d4490856915ce26cc3eb86e90dca01fc18b81350daa3e3c0e647d78e8615643a9891904d65b9c09390710132366c428864d28ea15a43e080fd122223ac1d980e32cde3f7cb22883d224a512c47a8f67039909ae07187f704d5184e3a989110c061f04475960d088e184c3fe87699232201470146138ea61d0c07193bd0c060a1c48887c1015e15c44da8a870fad114683888510ea6156422387430c2620142c38769030624540718603118a11447958aa91a4e2ad45778a5323a6247a462c3b30a9a3cda3b4c3cb20e21d4c402805b0c2621442ac844712321d0c4798f8d19420e9c70194b7159242bc401954c8c9b02646cd8559076624643a180e30c9a09acb7388032aa60d1caa68ee3016a080480a84eb1afe43c2326c0991b3641c42ac83b3088e1d0c309805b10065534a5b8ac9215e575a135c26b1b1912de48896e727ea362c32684b68e7b02f406288b48cbf1f0c0ac4587980e161c60140a5801a0292309ccbf194a161e3a580988b07160c07145598a4202643fe88c50ab221443fb8d9a8b07180c6f08f468ab3231404c874b0cbe111c2ac8183100a200c6018c7b05ee516a2acc0990e961d4c2ac80e30c0624543e08e312b1115663a980e3118a02643a5844700b6160c40285592c65160e3a98603118a02643a5865f088e20344078c7b085e300c79d8ad1275616c449b8be48ab30c743fb8803100a038c49986031a2e093c2a689070c6d14865528ca0888f111c4a38098888f24644b5442f97223ac45ff43bb8bc23ac4a82853a84f30b3c97141f18c025164485868b04f207c497182cf07334b8c2928cf285ab14847ce41f18f761f1c3e480cd138207c213cd4590c024f620b0c7331dd21c84487943702c233d20bcd1c51a3d01ae0028053196d00ce49e8f83291900160358005030600cc657809911e623d464f8c3b0d1e05e461083991972536416a83ff18d105e604c88f3193e23d461d81d517ce00cc657868f02f200140c18805180a2c5c6ec8eb5100631a44bf820118fa282465c4179806632bc04c817904f22c5c82c427984f232e4610806b073300140c18099100a30143fb8cb10707214471e837684f305e41fe8033195e201460287f7196223e41c1843b005a3084659820d1e562acc514833306e20e346c186a917cd05e604c966d07fa001440287f705aa111c13c817926aa0af457442d5800a02645088c69030600cc6578805180a1fdc65888f907061ff44bf95f305ee25945f38393091629145238a231e7a411461081b91966016cb4f4279800a545463483fd030600cc65788050fee111c9e4831b074205e45d88905057a2d7457480191aae15cc52e827913123764347858684f31fdc6588cb9100a301465a888910a220e402d940c82f30e8463480991972256c0028a11100a30143fb8cb129fa02d43fe8cb505960e4c5f380d905a9001600283fd100a30143fb8cb104f23084106817919721ff465a8cef10a22d52002c7fd04f23084002891302f232e40198caf100a30143fb8cb1196a297c634898d159a0aee1d38dbd08d20e643cd4279813209e415d42cb90a20bdc98942bb8fee20140198caf000a244c15d8c69063a32c40bc8cb9180a0b2c34d8909131232d442882f70f822744176834920860e5490d42ed92260ff421796eb255d0b2e3fb8805006632bc0028913057631a418e81791972301465882cb07fa10bc1768b5d0f921da4147861316f21a3c4458909131244a465a42ed8fee20140028913006632bc15d82cb085e0ff40bc8cb9013231a44ad80b5068a0b5498491250f8202ba16acc8f0fee32c465c8033195e56dc4c48cb51006108c4288c7d193e248427586612a4a2bb2165c31d06920d1c5d89043072a58ec0bd8015002e2c4a15dc31d076610947f8934901920b52002c179006632bc3fb9669000a308418e82bb18d20ecc21280c916120d24401865d016a585a15dc00518420c743fb8cb1196605e4b348cb901322014602895b0ffa32d402d8edf15922f1413cc3a12cd90016659806b0fee32c40bc8cb9079602644028c051656255c4468f2b2a962aa46938dcf156a2bbc5648d4714a63cc47e091cb240a160c20e82ed0b5619ec5078a6d04f200142ac4179879600cc6578099100a30143fb8cb111f20e0c3fe897f019613bca8880131842323c659820d1e562acc51482cb18d205e4215892d1cae11a415d8c3b07765adc5f342cb92ca0b2a056c9592a8500ce019806b8ffa32d2019c7f71962))) (q (q (ReplayFast.packedGroup 6 0x1c14401860d0fee052c3e0867d29c6060a270c00506ae20a43a392511d8e306a1aac7f705e6200c3fe835486eb30d47ad8c3e86ab026448c8682827f1c1457d8af915fe2a0c6cf8aa3027e3b1c1ba42f39006148417981d52c410bce30a82f3000a1384611835509de24442248c3d176a5752277c7fd19821fdc65e885118fe185448c944f09c2308c66d90d91a4e4a4457780b52c422f3449042f38ffa0bcc66044e7a1b235f4ac244e197d2188463f43558c2a2464635835518460ef466d8d2d1d12138407195eb144e36143fb8d030c39138630a87b500090ef656e809886ab1fdc30a8d03197a31ac04c87fd100a330460382f32476001465f8bb52bad0bce66389570df618543fb8cbd1a0633e2154d30900ba5ad20dccc2318522f6460d8c1d184a1bc4b828f5a8183024c59440138096200c0608013055206e429a42dba1fe166c2e141b9813206e43fb82db20bd00463a087c10eb61d7436c801085b70b6c4bf808305e6001438d87591efd0bce04c818308ae20144bf868f12120b6c0418c2501324edc5fb8c530146309c4858d230f820bcc1aa84e08757417c04c41b983060eac3fb897f037202846ec868f000a026422b88f320ae329405183b7900a300a1d5c97f07562d8448443ab92fe06e405080050132060c22b83b7023631045fc80a321bd0aa63fb80c10026060c1ff80990096200c16d897f0ffa14d415490e100ae1cac34d88e1121618c4484863509b60dc405a9057066a289469388f31d1a3292154c09903060ffc24082db12fe1dc41548c932cc2288452191811812026430896128553060c1d587fd00b602644b2832f09020aa44028e38825b201409642a987fe0cbc24082db100a37943f08a272c96361481182a8875702640c182db07562014479922e875702644b283ff065e115c4bf868f12120dc41de8fd70756567cb0f8c00877b25fc347890906e20b6c1de88050fc10ef64bf868f12120b6c04c8a271442361452188f523020aa41d58ad517b50aa673f8bfe8027012c40182db0132032ca8e927d09de210400988f50779004e025890f12fe1b3c93e801301960f2c0608481100602643b887fd0a821bfc2738c29184e0aa44028bf68dff25fc3fe801300b613bc93e80cb0902026464b89651c720eac484868f20b515063fe805b090232146418c812d9e0b445ff83ab121223cc72344e78096243c4bf86cf000a200c93e951d1082004c3fe805b09de032c06082db01321dc42a08beb11662cc42a38389018625943088c0911e600fc76f8ca31a422b2c0418a831bee38c47ba861d267e1f0c26e84e7012e2182308c3ab121223cc724454192fe5474420801301321ff427580a917da2fbc91d8bd7075623cc484868f17c90306025880305b625fc06080cb2a3a49f427788410a820aec6318bdf183231b40548c648577243c367842b05751506a8e884124fa13bc06582db02360ef660a8c3f17b630d40548c368183012c40182db013225fc3fe80c1062e18442a0868f1c7e24241de87f700ae04b22a0c04b1006030418b85408c230b6c4bf87fd16122c5c1d986ff0c221cea37fc3b3161225fc3fe880f03921e840eb8dab2de50c5e18b8b171f1a2c5c58483b30f960b6c4bf87fd0c23013440281c905de1e84a1396f28c1f31ec6f68c8c862f1f2c3fe831700ae565222cc09911ea417471f8c36862f20143e5809905b60c5c71f812c862f1f2c94440c185b625fc6318bdf018236540508f4d1d8a31b49ee8c6507fa306406188051bca2ff46b883348183060c18b80c12175111e2ab855308b103064bf81b918de1ff402d800505b62f7c58e8c7118c602643e58843088e3194947867925222aa405c80c1156a294c6a385570aa609dc22cc2731169111e4bf87cb0ffa015c34d8c671bb25b8218bc2db17be1ff46388c6318320c5c63790bb0f96210c0548c650663015caaf431798322f7c4bf897d12163dbc198873f18ca31b4005880517f90b6e3fe84588553223440c9713184a306422b896505a1012e401804a84d7054c1fa404bad120c5c02587f704d62014b6c426b9912012c64d8bf30cf20b6cb4487f72c52333c1d087fd100a0aa41358201088e38fc50982a31409181e05c86fe888f09acb44831b100a1fdc1d08c890096326c5f98679199e0bbc5ae83451bd909aeb44831b100a30443fb87fd199e012c64482db05520e8464d8bf32c52339475a94fd29e64d4c05a81872ae20924135850f1c9a455a16dd6890096326c3fb8ccf19ca111c616880518223f8416d8cd70c0e2acc514915703aa47ac5f942db8fee333c02588051822111c7f080e3030630b464d962919ca1f0416d8c752ab20ffc8228eab144a28bc5228d2707a64604865826f19ba210430842db85b626343fb804b2d12201422390732db10b6e02587f72d1220142238ce505b62cca223c805088e012c3fe8cdd0fee326cb148ccf19ca304496d8b17176a31d491d8cd6888f012c3fe87f719ca513c5ac8bb522ad0aa666e944f19363314a9a91790551049e3cb867a80971ff440292db024e200cb448c7519ba1fdc6088689088e2fcc6678c8900ae33144cb804b1bb23f82093d2db2d120e9c0938525013e1fb40698366824f1fdc22392db2d121da43448d6517e6200c6448057198a19fc79a8601199e3b3c32b81b10ef2389c07f87c3024e) (ReplayFast.packedGroup 6 0x311c1e08013077e14a41b883b909623124ae7845b100630d216ccc33182a0b6461844b1877e30cc61b80030ffa310c1e08bf905ee004c29483b9182a0dc4258445b98661ff46218bf905ee305448c80130c2a116ca0284b181c61fdc618900d1c2630fa22dc52b0ffa310c48c8013187a3b1c54f8a830fee0dd2084cc3510a230cc0018c3708b60014301810917b612644028bf8893317842d88ad11d2904260018c37100a04245fc8a5f1829116e2f088510ee230cc0018c3712321bd48008aef15e23cf45518e951ee649845fc8bdb224e5b5a21bc31b1a450bd628183f0858f254ca3388e1210a257a0dfc96d124106b659b822a808301040bcc4a52ad904c61cd85f30bda1b6c316412da7be395a053c1d90e561a741a5959928e605e2008c9132da1000e04c800312ae14d2001c0a7025a000c1dc801111ce201407ec7c50f862c4c95940038006029c098868f20ae000c098868f1006004407e80050c2a038c0c187c1014e20143fe805b10ca06fc0d641318006200c00880fd000a185407181830f82029c40287fd00b621940968b0908b604c40d6c1ad1a7a1f3c2758c851d2e318a0d6caed26c6557a098c7c30f82239446f81ad1ba61d6480e40fd814e00443e08865025a200c001861515022bb45778af315063cf44d880fd0cba151c584813081fb02643fe80110f82029c4328a8115e626c45778f3d15da37dc54186fb0f8a1f0c04b88030c3203f46408beb058e137417a40fd8006026405380110f8221945408aed15061ff457989b115de3cf4096880301fa2c5c09840a78f7200463fb8003025a029c58b801120ad0b1e0968003162e0aa65528ca28023000c09680a710062c5c9a48a010ffa0264008800501fb1bec78a8a8110a23d12008c0a70ffa04b40018615037e263440280e316124d241d98011055200ec0eb8799096e554cab880fc8023244421b947508723f9c2b484b111d60044374807d23ca2e120dfc615025a000c4c688050d924d241d987fd1006026448c886511020b1c69e8d1304020aa4a3a8499037e15842f494f685530d3c1a382a92dcd126647a948118824a9c61a42c78c2a04b40018803162e4d2450087fd01322bb480583fd1f1a0ecc18d88f30c1d029e3fe812d1006246430a800301321fdc053868f08460b1c00280e31ba61d6430488050306194c7f98bb50a4a016cb73845b09322bb480588f507fa4bcc07f88771b9255c224cc8650ffa04b440180990c2a34f4689820126a60e8447a85c688b721946368e9719950b1e40187fd0006029c21187f71232185404c86fb058e2bb45778af3150637dc79e89b1026232042a38beb0c3258fc26e80b905eb20146658c6d19021bec24c8c090b120e4c01f933f1dce079442f874526820bd44ff889508b64242098c6fb0ffa200c0988c6318e21504749413190061ff400180990df6201424c877102622f846428bff10a20bdc1c98edf1d2a48d444a88931fd213b42f18a7914f61b14349845f05e904c637d87fd09d604c430c867917dd0b1e37d812d10061ff400180a708461fdc980814b2ba20ff4b3f8833214655b2098c4eb0df60b1c04c40a78fee1ff409688031f1a0e845528ca718ce328c63d80a710a213ac0028a810df62bb469e8a8321e2581430f40a79f1a1fdc3fe812d1006000c30a80e3100a060c053886500b63a5a053c047074216ac48880a70d5204c22d5c31b1222122407e824726a915065ef867918c50f0e41b93b311b904c60e780f7026106b63af8ff2825b1ff41e1812d0fee200c00180990ee2185448c8805035a038c0c18e0306ae1a3c4eb8e3f0eb22ce48d18de50a4a08cc432805b1ce23a5c0618bde835b1fdc4018805078604b40018005035a32142a08c8110a231546f3898d0cba35920d6c0050df620141e187f7100618540d685470cf22f645eb897906ad06b600286fb100a0f0c09687f71006000c2d590e9035a3a4c71f90568b571bec6128e93185106b630a891921d206b47498aed17d62a0c73b43c3900a200c001812d20e6262421183570d52481c3fb85aa825b04b440180030ffa0f0a096c7f71006026430a812c8b6b380c04c45ab813213be47984e1983e328c6018a5f18cd126601280210c3d0d56b1d922285e716ac2da8a0684e327dc3604263900a1fdc02d814b1f2e25bc3fb8865085d00ae01587d083bb1c144b7970d1d8d051e3e0867c80071ff40014107871a2da204dc8f3020d000e179880300061854771809a827f35bc4a8409b86ae02644ac89190c2a1c1447987f70c7d000e1aa84e107420c6c179809912b2246430a8705100a07544018cdb0136051c00280030fee376409f8f53132e1e04b69844f0932254443b8357115e02d46f3414786aa075430a880319b60bcc04c89590e0a2ed402d87f7029621945778af106ae077479e8aa323822c845f08c83207602ea04dc35503aa18544018cdb09c20bcc04c89590e0a1d1c1318bb50fee052c5768a831b5218545da80e303061d443a7874712b21c1430d80b510ee0ff4a898ae7136625341e983d502ca026c0a389e913ce1ae413a827119064ddc33d44e186aa0bcc04c89590e0a185440284ef15da2bc45418aa303aa200c27080e30306170c3fb8b388b870d540ea861510060bcc38287f70425150660d80c317c11386270809889df0d54179809912b2)) (q (ReplayFast.packedGroup 6 0x18cc33c863f0ffa200c0018c79192a325c6fc8423108a0bdc5f18edf262a3e6c5658c1d07fa37dc1d090ef068d18fe04c804b000632540358c9103aa200c31f8be28cf3026c02585430c66026400180e300d6319471f931f1006000c5f18c91192a18fe63c87fd192e211424946338132000c4ad96491c7e31922a1c09b0096000c82e409b8fee026c04c88031232004c07187fd00d60aec3a988f307d1139e6118c91180e31fc0058be887d3329c6508ca3191a12442a18c7a81371fdc401890f01960c8c3068d23100a14cc06587fd01c6016c04c82bb2d46200c04d435991e6473a0dcccc118d632f461184e7197d026e30a800300961fdc3fe805b057614cc065801300d6594c04d880503aa06e487483e906b21d1ca14943f2b1620c21acc0030ffa01ac874801300b6594c30a83592a921bc4b5084e78c66301a1acc0030ffa004c30a835909cd0fa61f48bea8137000c3fe801301350aee48c801312a60aec0ad46218376117c2464611900a2b5a307c8f9094623cc02d942d100a58ca2f4c18318b9177e2ab85531169022e774808a8b8f456c3c2867b02e6104c19a45c38d263a422d9c7c9175916c61918e311a461f143e182a701fe07aea4e836e82a703ec091956d1f0a07ac765412381f60c8c853865b0a4a07ac84a836f1f0a048c493815320a516ae1cf831b221637bcb6e4547848e2d74ab68da316251506343918e82cf2394233850302cd11de3de84768a531f041208daf0db64dac6d280d3020252e424a45138bbe4662276c21d167e0d1c707945c897b0e6c18d836682c31cd40b040ed86361f04b40956d048e0a3c6d780ec896f1e7c51c44b193aa194a0bcc1791ec1037e080865a81a31a741cf80de8117057404580d08933033403b83c888b70b940d985d1003510864c78fd314a10fae47188e10cb60dbc1728b188783263c1e08d190e5e17cc43c87b3095623721e0c98f077e0f046c488d513410f062f9898f14a2236c5dc43bf931e04b44a1919f1b11023614682870842006c2b193d3011901ee235807a876b216c349438f88d206a21bacecb16be39320fac987005a0e3c4cf82bf110d021e0318e57010d06a66c98b8d03ea06a425e41a387360c6c36d84b326de068c36a431982ba36b408142d9808e3bca125cf232ac902768d2809c83fb0ca4ad84177aada196a099c46f0971042602f86850fb503460ae86310c6a13fc0688062820705744de409d8e921e22002c80517f202745ed80051866200c61a87fd18861fdc61f8103186e000c00981331879040e3fb8803186a20145fc87fd188600141df8c331f1a02745ed86890c02015c61e81090b6212646238a492d2e127ca2a890b0f821494a9c900c800b200c3fe90df1f1a040c0bb8c3d18860f0461a880517f202745ed81fd000a30dc00195cd188e3104193818483fb040c7c68177187a30d44028bf9013a2f6c60a877f186e305c62185e10cfe07f494c831903062a8c07a8c3b1dca31220bbc68f131a200c3fe8a2a82071ff4621810302ee255c624417780260f0461e41038ffa310c04e8bdb02ee040c61b8003188e004c1938c3d1876200c61a8c492b9e469c86f410390061ff43fb810307d630f2081c7fd02ee30d408181fd100a2fe404e8c1518861fdc61f8bdb007e19fc2f0831914d2433c29c84db0a1e3e2c34486011e9e195a0fecc15188620145fc8c35188e004c4c09065187a310402d8a9721bd040e3fe8c4302ee3e2c002c0c9187a0ecc4028bf9013a2f6c58a86890fee360c0818c3f0a9a3124623852510a2124c0fe96e7000a2f147008c4082ef1ff41258013000605dc61b424b9006092c61b87fd188620145fc87f7187e04246238c3d186602745ed8c3513462e8434486010e86126432a969701564bba125c7f7187e1ff461e8c33188620145fc809d17b6200c61a81338cea3122084c7f7187a310c61f880302110276402845b05b230540998c331316310c1ba89030d46360c623895317f21fdc61f88510496027471e93f284971fdc61f82d9182a04cc6198375100630d45fc9209187a116c4c58c4312a6310402d8a96813b116c16c8c15026630cc4c5837518921f0461c891324121a8c3009539013a149433b824b0ca50b661ba835306ea24dc61f80d908b6254c35188130b66310c0ae93310c6e1bbc1da84db19f2311a099c8050fee2fe461f8133188e297c289413397f2116c4a987fd187e12dc19793a30902310c17b820d05b231244bf83751006011c0998c3888b70dd4351906f1a52385c6198bf9182a0efc22d8c35102220346218c3f096e297c62385dd096112de6218c4100b618ca258c3750d46116c61a880d187e385c60a8d2917f208348378c331022310c17b83bf12120dc416c445b896230f41ba906f077e1a8c70b8c151a522fe448483711866116c62387fd18860bdc3fb8c3f041a49fc62085dd05b10a663778ee90532224441383d10d85116e1ba86a31c2e30546948bf920de116c61944b186ea1a8c70b8c151a522fe48378c330026116e3fe910906ad0efe619852918ae004a1bac3bf06ea356448443c192c631221bacc37000631244a987f70ffa310c0098c3d100630d42f0867107825014ae787811c0a0dd21e0cc370006200c61a8c47130230cc3fb8c3f01c602846188f8d100a2ed45fc8c15274657ea1dfcc370006) (q (ReplayFast.packedGroup 6 0x3412f809912a6047440287fd03be200c3008073003a0284035874704c62b2c5638a651ade572472e814517fa318c49485e12546136cb0c8bde84c710bc59385e11182162442188fc84bf04743448dd90195047647c811d0945079e41282651045047655288051806319c039800d0ffa329c4bd801d001e060c22b8f8d07420c6c08e8be505de097ca2a806b0ea629045248d6f1546397402d87c112163cfc64684911ded04763fb8073154a003463388051f1a04745648803003a003c0ef8ee3191a31ec1d08ca309d60a8a08ec7fd1806200c63d800f03be329c17b81e71d5e222c02d88410f82242c3fb8837086e2ec41528eb51daa131c885400d954a01cc00e800f0306012c0018803023a31ec6468c67001a077c3fe8973080a2f94653867f134e2a9c4d8908f076d047640187fd100a007406583a116ea012c00180730942265c6ec8d9d023a325c5da826281fb239c07e42a5900a2384472831b0772003c3fb8b5d01aa2c4c52784d52d1659142208eb484bf37a4050890d086d08ce47984a283bf077c402835280e72014039801d1846301c63587fd1982003c0c18099230229145119045054901ce47c84a3046601ca108c6010d121f0433b890b21ed01ce00e80992bae1fdc00e8cbd001e060c635809908ae056c1088805180e0e4c0398c2307fe0834a3582f70ffa3302039c099010600743fe8cc10422042c4018cbd013220146038c6b0636097c6488d03000648ec0258cbf12161f0470084372ada182c8928073176236bc9aa8d5714ba532212fc01d0ffa330465e800f030631ac04c8457100a301c6ce8601028a265c486890b1459084600e83bd17d106e60a083d6803b004c48c801d0ffa2dd200ec8050026000c12f800f0306319460081b9183a026400e8a43230208420dcc25f0026000c600800f03063194202809908ae06e440182af17c60e4c3fe8c97059616ea157c423131256da0dcc1b904bf1ff440287f71006015caaf835704be200c02b800f0306004c04c8457080a23cc60182cb1945097e40180572abe200c02b80992bfe003c009809900ae24641bd8393000a380c0ef946284670e84041422d97ee30646128457059507be0f7932083d32ff493d8c6e81371a24300809b0c6e141c26481e883fb1e043c285e11c9d073647b8c1e83730264009800320b5046e0e688c9045503d647b800481c3169412f40cb8236001204dc6892d95003e04c800f010723d4002400f8646020c04d89150c06003c7fc8232801f026c48a80830646028400783a1074e0eb407089750196491ca10959a8197026c0508323122a020c30188eb1006032c00783a7075a0e84070897509362cdc1b781f90cbd038600783a10136028402580cb10060eb41d3880506462454041860311d6026407a8473003606e48aa91f109363a2400680e1120e18d2070c6030dde1c7c0a5933d15e218dc551865d01c106e6050804b10ca02643f792190dde1c5c744814b15da57fc4799057247a307a065c09b01060c8c48a86032729003e401832301362454041860311d6003c68b92a30fca020c04d80f5247e51a42398dfc801f020c04d8323122a180c47580cb0f72003a065cd172c21003e04d80a10096201419189150106180c475809901ea1f143e1814502b2032c2398469001e486437795ff11e6557c82b8ca10952307a065c3232b221b4a04dc09b0096020c0fe80cb100a1ff4308805b01320aec29983590136012c4878083064606e479f87c303fa18440ae80130d1203fc6a786570bae45b20fec09b0096243c041832303721ee479f41e7980631ec6f98ca683731fdc041809b009614cc48780cb0ffa004c30893c30c020d5c3fe860e8353243c3e4828f107a07f443a822c81c7367c7d9409b8fee026a070c8f32c11026e04d806b0132020c07180e10352009c1d3846900ca1ff440182471e4205740a3805b0fda06e46608cbd197e49545548d271b9e2ad45778ac911e64b4c48f900b117a328413786ef023a0ff417482af1a1e18d20dccf2101323ecc5768aef06ae34f479e8edb293e470460d8f2b17fd06a63fe891901360264a9580e101c601ac0418803100a31540d48601028e016c0dc8edb06ad06a60708805013213bc1ab40e18136246404c808307421ff4401838f132e41d46ce88050ab2528c4798ca118ce328c6018c7b1742329a04dc0990106026c3fe87f71006015c82a409b81060c8c04d89130f9600a404c88050ffa03844798c6700b624645ba87cb10ca329c6018ca51dbe138456483a1178903863fe80e08137026c29a40e38106210467488648137201404c80e3013621444ad87cb010600a434d832309de26dc62686cd01b20ff42168201056a4f9c0f340e381061ff41ab87cb115a0386401805681371f2c04180290ffa200c19840838136012c001905d0a86244c04d804b0006038c19180e118ca11a498f88030352020c69140e188fe026c02587fd0646000c2a1891301c2200c2118c97100a30041d082f71a461f0407687f7224a324c5d8885105d903860ea880301c2348a23fc4810136012c3198099100a000c60080e32a6a19e460e8387264a2bcc4d8847f0c7e567c64b8809192519e604d804b0c6620140718aaa89431284025463f80064e9c6328c91082a07543374543900a026c02580031802038c19180990a86) (ReplayFast.packedGroup 6 0x3406495d680271fdc0658805000a015c001800f03be016c0098917136d001602b800300b6003406480992bae1ff41ab809900b600143fb9054800b026400280a101050016002809900b655da050c0570006003c0ef800d12221122002c00d064e012c428801d0bc21ff402b80030192513c04c888d11ea3e64052800507fa0804208409ba35e20e202dc00300ae00343fb800f03be1ff44028769019500a623383ee8027003402b800301920432001c7fd100a003402b800308760ac44c083270fee016c00983b3030a00a40e4400391f2128c025800320b6099402dc0570026003402d800300960434065405b8ffa23e4251801300ae003402d804b021a3f5a02dc01316e20074295924f192e2f8c6488b2519b6003c0c1805b00d6517c2498a9f153a214442c885714ca367c649917d0d2a203c52a86171801016e0098b71003a14ac9278c971922003402b83b320ba2ed402d8c9511ea211400290af140e0c6c3fb8ac9178a3e0202bc0570136004e009800308b2003204dc7fd00ae0074295800d0132026c1938981100a01ac05094cb19b605141ab88f5000a0e9c3fb81070bc21d1c0ad8c1d1802324c5f1959f071a00fc0cd8a9f15961e04377902100b62b6a0cdcd3d1bee288c77e825d0666210417483fd01e9056e3a3852b0de200cc54f8a831eb6084c6124145803a14ac02b809b001a0284a65880501321ff45b887f72de2258c083c4e71979028605087fd01320d5c1f295d68143003404d8057003a14ac3fb83270ea601ac3fe8aa507d1026e40287fd00ae012c0018c97183a0264007818318020e0c2dd40578ffa015c04d80130336026204dc35700ae0f940a24073801a5164a274057900a1ff41ab80570fee003c47c809b001a516402d807301421a6c02b8145020e0eaa0a2c0570a41041e02b87f7020e0aa2090c9fb1f8d041e006945900ae007454b8aa5194903d60798942814b589475840a18d461a6c32e87f7003a015c006800f03062c346048c070b0e2f5c2f080a1064e5164035805b1816210c5378eb115922b4455b8aa31da2079a039c0570fee0074295800d001e01cc60480a5062e16d2052c7f700ae300c5fb801d001a003c60385870bc202940358c13064e380a052c01d0cce003c0c18145001a536407a4073803a14ac02b800d00e60284a2c831729b2016c6988005014a2a5caf640a5800a015c0e640a180ae1fdc00785b48137380c25140738fee015c0078073123216d2039c7f700ae003402594d90e75015e006868900ae012ca6c80ca80af1fdc00e852b0ffa015c007818301323c844028357167223d400281d500e62fa465e8c07071a2df2039c0990fee003c0c1801d0a561ff402b8f21100a23d400281d51672000453183570bc201cc1c18beb0cfe1804344801d007e24e2039c01d0bc2003c0c1800115922a7448c8b0d17ae3024902920d112a25244a588931faa230c14d878c8067258c763401d900600cc60d801d18f2000c0098c7f00960264006832700d626044028bff11e631ec3fb90c51902041c5f04033801a00744018c790006012c193806b0ffa32140098c7f13020ecc6ea843b0fee201451a81c9030a1ab4014c121168e00ca00ec803154a31ec0068099003a2f7447a80050fee20140ea8768803b007463f8aa518f600340078183183600a44c0898b0096321447a80050fee07544028c8117c251845ff4029954a31ec344800d1aca020a00ec00d0052020a006c0cb01360294401880503aa1ff40068073003a23e43fb96f10142306460d8bf7184a2f6433a84a28143003c0c1800d014a026c0ea880510061fdc6f280a117be2fac5eb95fb17c102860078183013600340528615100618340ea88051bca01ccb5680030096030c050806b0de2441c1ff90bb18c62d345fe40a19b720282052c09b0ffa0034039801d001e060c29a80a5183a356c63283ff03aa20144018be32d5a37943378c0118f2493c5228a471bee288c5328f3d0fc21ee47db40a58a6a00740ad809901361ff40068073001e060c40281d51bca029402588f10fee08b40008a4323f2267494c8bfc814b026c3fe81d5100a200c00e815b01321a240068073001e060c05281fd00b61fdc0f44211a10639720f4c06b0e8e26941318acb158e34f46b78e5d03d107f630086890f82242c69182cf0a4a19dc1b18656814b003400780a11522546405291ac8137201404d4145a316012a08ec7a70d8d026e3fb800f030602643fe800d06ae23cc60f8c671806328caa79180801b0474132800d023a051444587fd00b61f0440187f71216026c40285350546240c152806b00e65ab400e809902b61d1c36e86f103fa2a7c54e8a83142e186c35f88f5016a153c00294fd167620fa0a2c7f70421026e3008689100a200c18f81450136127c292807684231ff41088356854b2ed40504211823a0844132c1d501950846108800d11f2200c15280a100d6201415784a3023a200c1328072855f028403587fd00e60074007818312a65bbc04c84570e8e254457a8262854b201408e8803042201ccb56800f03062ed403582a312a602643a386dd0de207f454d8d6f1cba2f7c63191a718d90a8e08e8bb500d6200c039809904cb28d43a386dc84bf194c46b865684230474006800f0d1218040ef880304be084448584370fda127a12fc00f0306)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9d413b81410f4e1b7c26f85111399063625182a30bd214dc427884d05520a940e688f303f21a8c37b867b031a288482286a990020aba0c6c4a3054617a422b85370552290c57c9171075a25440cd90a90f2e3c1c0c685270ce91a8e22b86a315f2254440e881b07a6595c35f469d8a6e0a8c3e583c704f6128c347884f05520a94420893d12760ff437786171dd21ccc3a382b9086617a422b88f303f21a8c54e8af912a2222c44b88990d3a00ba351ca15142e19941e9469d894623743ff831720f63c1c34dc8f504c91a3e13d80dd10860612344cb5f0cb503f63e287c306360e7c916947901f90dfe13d884501b90dee1bf826506f60aba341c8e311c203ec6798583214d146e227890f0bd2242c13d84a30b1202d407d88e311c20a94151951507fe146c37786fd0df21bc415482391ec21a44287874308a23db44f782af058a0dac193811f066a287c51089b3148654041e9918102821aec13980dd0cf6260c36287970f6e17544f5451b921e17a415183ff121609ec2c488e311c20a9428d90a70e86114439b82af14460c9c19a451b921609ec2c4890f0bd20a9432e86910c360bb4541873681fb1ee407e44878b122b82044c68d1632006c28d808885c33afc1708da682f32c640bc42cf859e121a2acc7ff0ab10b464b282d0836f256c0db458d80c21632025c4c70095067684e819c87330e6408645078ebe141a2d6c90b0b5919f6487926e8023017400846798d6a1dba33bc6b5122d19d635a876a8ce71ad439c40158d6a005200bc6b5002d15e635a85788aef1ad42bb45738d6a15ca2bdc6b50af5057e35a815e80d71bac035466f8dc601aa334c6e700d505660ac806a829f053c03546678d9601aa2b5c56b00d5197e38f806a8c871c8c035463f8e4e01aa319c6d700d505460a8806a82af055c03546278dc201aa312c6d900d51886368806a8c2f1c8403545658aca01aa308c72500d5183e3b2806a8c1b1d74035460b8eb601aa304c75900d5180e38e806a8bff1c6c03545d78e3201aa2e0c71700d515be2b7806a8b771d8c03545618ac201aa2b8c57100d515a62b4806a8b6b1d0403545b38c1201aa2d2c60300d51626486806a8b0f24540354585922201aa083c709020d121e48684868aff233446842dba61e0b6a2acc0610fd10b2e4b882ca892725642494551a43a223a168c88d05a106ae02f81aa836f0e240db454d80be33b22a2c5c10bfd150e4c18da08a83212c9fb4535921e5a62025c913009514ce4b386208a2725bc289402180421cf2271c60b0ced0e5670f8394889310c42244025804a138a290c0251075142e0308fea864b11bc750415b864a056a16ac7c705a90e66305839888f3110c23c44958f861252283c6010c4913c61cd86d489df1ee42a644a5894a427a0bfc7bf02fd139e3e08dae89c32384ada44d58de23d6a268c96f2695126e3e08a8687530ea424d44c7922616ca261c6010a810236147808c86531ccc2a2416186520582254c4c309e10c86190815c89431efc59f449780a60a920d2c1a5092d127e02982ae893703ec252956d06d91146a0784510935116e372806a86db0904a3c836d11ce034c292849508b6196a172c6ed00d50a2e07d84a52ada3d8411c8b19047e0a2c24d82dd05ca239c47180d309a220fa24dc0fb07520daa0dfc8e70f8a09243e180ff06dd032e06d80ca8007000c0df42c780060b1a24cc00309310e66001839886f3000c1bc4279800609e2248c0031d99121e001858488ff000c991446180064df2011c0030045116600189608893000c230442f80064922216c0031a49108e001850a80ab000c02a43ef800619ca1f4c00329e10f96001938a8793000c94a43c78006418a1e2c00322650ef600192ea8773000c81443b780062a321d9c00315310eb600192d88757000c97143a78006121a1d0c00312d50e3e0018f62870b000c8184381800625721bec0031ca90d8e00190aa86b3000c742435380064dfa198c00321ad09860018260864f000c8e1431780063fd2177c0030cd10bb60018e32859f000c71742bb80060f1a15ac00307910ac60018992855f000c60742a98006330a152c00316790a8e0018c728537000c4cc427b80063352135c003078909960018c4484c7000c4c8425d80062652116c00319c1084e0018c8683fb000c35841f9800632a20f9c00319cd07a600186ae83bf000c35941d5800632620e6c0031855066e0018bf0830b000c66641838006205a0a2c003198632640a286710ffe321a0a2c003021a330c670896b0289056e0808e1c828b000c64c87050ffe321c0a2892315da2a0c76e827a828b000c971848107fa40a420285e9122603b2086c0032969041e42d80e323de2a742bf87808207057403b81030aa218da065c6350c721a1c59440c98006330c6708c5d28ae2fc2050c03f239902660018385188a0df463940838006338466a8d41199901ce0018ce119aa33346078cc31856189c67b8d4480b7000c3218cd480af0cac135404b906e023441a401d80062cf462e8cd5028604f42ef40138006180431b8349069a133c0f9821f2b8603fc1e3400f885a09fc821400d864607e493a836e800b000c4c982da80070034001801328b2012c002806b00ae003c0ef805b0ffa032400e80730fee02640418aa5194e2f941c08ca28107000c02b805b0132) (ReplayFast.packedGroup 6 0x1564101414384f6050c2aa820882870a9433d85e904f61f2c3b383db0286050436282c51e1e078c2ef8209904e2af435f41c1865e261442089431dd20c343778d1f121e17a42c482ed0946213c42682a510020abc10681c10666287c4d989f70d7e155440f820883830dc41bc84b501e61b6c18a90a9021901be0ea8d1f121e17a42c482ed11c2128c427884d05520a941fe8931087607340378897103a082451989ed038108261ec83d3027a1d9a0e0c81b1132225c427884d091d01be0ea84a3109e213415287ff1002084c157820d038228bc547916304122bec349814100de1cdc1e989510efa1aec13a82770dbe047428889ce80df0504231806e84130f6440f86c6838334f451187d3242a0ce2037c13d07a21a9444889d3104e2ae4511833306720e348ff401f8f960f1c0ea868f1082007c03781658946162430b89410b4a1f2c0b281870376067c31881c10cd24e6c09b868b0cb64554292864c8383128c2e481c1114a1db400d868b0c8e19141d68a3b049245644008a7706d6093c15a41c18c1e04320ddc66f2ae601aa0cfd0c91ea252c4334416589460a8c2f484570b12185c4a083fd0b4a18e431a816500d604d4086868b03360e144008393055d05962a491ac80df162430b894107fa28e4a1b806f03360594086418d8f8a1f0c06641658c2e16942c4868b138a18c427c80cd0f8a54e2037c5370546128c037844f077a16942c480ef026f23cc0fc40ef9c6216c43e281bf0f8616ec0ac820880df07341548fed148a288c5a886a8803f14dc15187cb078e0754251868f05521d1c0c685e9121e007c037845d12a22c044d884a308ba04341d580750a4e200478382af03360bac8d8406f8f960f1c0ea818d0bd2243c03785a900eb04341d586011c620f143e187c5037e0a9c00d406f803e07543e583c7031a17a448782a909461d1c29b82a304f61a3c427884d10860a9442080ef02ca01bc22783bd064601d40178a9d142e04343608601026a38c41fd92470f8a06fc14940758cba043430080751c62121418b4075864601d2037c2a30552070425187470a6e0a944a88afb15f22bfc5808d3d142e2a8c4d8802f0f0e04dc03786bd143a29f42f2852b0a5a0c5c3e98201033e0734209820d2cb904de15484a30e8e04dc3604165908203bc3a382a3054a1a5c3498a1d0dbe117c0dd895115f62bfc5808d3d154626c401787d90f0e19fc296819b0fa608040b2819f88620c745d44165854607340ca820d173903be487874705460a9437786f7128228e434983fd0dbe117c0dd8951032a3aea00fc7cb078e07540c685e90552128c3a3827b0d1e213c42688971132206c00f81650d8e243c15487470a6e0a8c15288411526285c4d88a9d11e623d40fc82650c0238c43e187c501fe025c6b1821305f61a9434989d90dbe06ec0cf80ef0cfe00bc377894114720ff40ca848c85f703fc6b1860102c61bdc017865d062e0ea4066804724c505964a584a280eb180467980fb19e238c200fc27b1036128c44c88970f960f1c0ea818d0bd20aa43a3853705461a3c427884d10860a9409a801f089e117c5268797039a065450c867b0dee070420981650d7e2a3c5498a2313623bac03a401f83aa210400f4195839a044619386a8803f04d448782a909461d1c29b82a3021a0eac30083231c621f0c3e280ff1ac602cc05a824f019a07340cd83170712007c5108a17066a46cc35f401f83860e244ee8a430222045c45c8195003d063615484a30e8e14dc151827b109e21341528457031a2be44a888971132207440d86af03730f4c1ed840105f5063625182a308ae0aa43e583c704f61a3c427884d054a210450a86b30372063440f83cf07a60ff434e43cf8dde1aec4a083fd07ad063625182a308ae0aa43a38537054a09ec426884f0d66254457d81b9156e285c50a83cb0f960f1c3478841104e1afc13a82770dde1bdc08e86c712821a4c25f8141079e1b7c0c686ad0b52442c109857b0be11ace50b8747112e226440d848f818e1bdc24741b983721f2c1e3892911c22adc50b8a1509460a8c22b83cb05521d1c29b827b0d1e213c4268843054a254457d8b0113621acc41386bf04ea1bdc3638697079e28740c686ad042656940cd913d03860e4cb2e46b38f960f1c0dc892b142a128c151845704f61a3c40f869d0d760f6a34ec5370552128c3a382a308ae285447a826512a22bfc55183d307fe1ffc0e6891b03360c5c77a41b98a6e0a8c13d84a30f961a3c1e3884f109a0aa415288410d3a243c17685890bd2115c0dc89430dde3ba43598a15142e031c4a88b0113621afc40f88f50d82458c132814111220f4c1ff81cd2bbe246c15784530335031e44b889910361b0c0a0813d018d1ace25182a30bd2115c29b884f05520a9454e8af9075a254444b889910361ffc35f8801005e2a3c15783171446246c82281cc8373128c151890f0bd2115c2c482ed11c214dc427884d05520a941fe8931031a442c0dc8af912a2225c44c881d10360f4c357ca3313da458c247c6c70d260bee0a086de8373115c427884d054a2854358867b03720bec4a841b9903a06e43cb42fb960226c457d884f054a213422b86b10d2e287455b88430d5e084cad285f10336153c89e81c3104e0e4c247827505f51ac650b91628d5f2854356c84d109e1a4c1e983d5103e)) (q (ReplayFast.packedGroup 6 0x3c1c85480fb1b2e03342938f8504d219d20b4c0d907e21f7c0ce410b885a08b400781851082042c0b481cd08ce0bf41f34169801e0614216822d02d2084414fc7f501b9084615182a9115a0a6c33e85e922e229245518f7302eb1fe41094169885a08b4151800f055221043778169039a105406e829b09ae0d6449d85e905da08448b841698b221bbc085822d054606141548841089217a422b83e705360fec14f816902ea385214fc8ad054a0a7c155823687cf00a4a3283e72216237c2818dbb08fd0a7e1518457030a0a9445683fb046e44f414f9302885b0dfc20ac00f08271fd40c243fb85460e4c40582ae87b30ff420a92e904590f5e2d28e30879f461435f438f89220bb4ae341638c7e058a1bcd43725d10bd617a85aa862b19f417ec7f505350bbe2d9939484e32124423867a846f013c560886283130624ab842298cba0fbc18b91bf05dd07de2a7866e83e709c453f41ef88d20fcc0329117096a07dc27941638c22018a077d0431dae07ba017c65d214e07ca011c07d03de0e5200fc43125ca2934b1d8349069a0e745d8400f8f960f1c011801f04f61a3c154800f024e0aa437884a30e8e17a442782a501de29fc6b98d6f13ee2a7435f86c10756206c2aa8135147e14dc151895108ba00ba077c4d50461003e08687cb078e008c2f4801f0c2a1a3c420800f02c6113c2d9890f01de08a41de400f8b66243c51c831d063e23ac31f86110f86018c0ac850b001e2c4c7ed830f08c1058e3e5868f003e16cc1e380230bd2243c1548841039a058c5228a9f045214dc15182370dde048c0cd8ed31fd9099e191880108e6092415a836682470eac2d98123061e11cc0774237855206540cd8ef70e8642d487a80bc832b0bec1d54163827221045418a2302c6066c11b80c3071219b477641639a7a1ffc10983ab075249e415741398552049e3388230817b1854154819b08c2039c82640238f96007c13d84a30d1e0f1c427884d0552210405e874305da12443a387510e9e16cc13381cd05fa008c69e8a8314460de41d54023839a16cc13d82a5145e2ae401183d3062a10240934023839a16cc1e58615055209ec152827504ee1b7c3c1869302c60314204838f026a04e433482e50046184425f80630aea57bc2df852727be10b40ca9106862b0f6c41381350a9e0b92133c4a305521d1c1768615075604fe18d80c6817b210413d884d109e1f2c1e3868f003e18541d580bd039a04340c788010546185429b84a301ea0c6c1e582a9054a210415781ed0846066c1c9813f0b1216cc475831f0f8603fc230830f04920dac13386ef12820ff41a0913d0166290c09a913084cf3bdc54f8a9d15362a0c50a8d6f12a2207430d83db016a099a09fc6f11dee2a7454d86b3027d0c3e30785bb003507b618d839f1b4e0b8475f80fb1eda151a0c7c98508760134a6680f31002250c0c4867300c2089c5748ebf2ae103d618d844f08ae52ac6d382a30736364cb3384bc817b0eac25180bd01ea0434427884d10860aa442081ed031e0bac4c28801055e08341878aa91aa208c2187c9b307a6396c1fe819b12861bbc17d418f9132225c1528a1f144e26cc55183d307b625141fe83ff08120a8c349898510021b7c4a182af031e1bbc3c391870b8503d605e83ab0946210408681ed061e16cc25180f50dde0c545548a7f143e0de61bc82032206354410943798f9618540cd83ef0186187472d83c90673201c15743159ade26cc4a883d312a61a0207ac2a905f6066c85a8a7f1ade26cc4a8895301e90c3e15486f105f6066c9288a891452396c35441ed909e0aa4152884108c6119417e86f105f6066c0f692511122411a0f6c6f103da2a3c8b142fd88ae08de1518229930a03ce2c4893d1276184468c40bd894602f422b82a3130a0f34227827704ea207c1d582a91082043410180f3074a0bec84a86ef0287238c49d40f388ae0a8c1a8884f10860aa4152884103365b0c51282291b621bc43c1814313fe286c157823705fa0e3412a40bd84ee207440f83ab109e21341548841021a02f41fe83ff0546261410189430dde08a417d819b1cb63bb41578371061e03ca17dc3a9055e461c118c7ff042502f61e58231026a0e3c5178d3d1446080c88d8339017a14843e94231821a128c118820306665b0c19c8371033602d401080fb097e034c1b582472ada02ca175c2a90a6e0a8c86e90450587066c1d482ae84630aa450f8d6f12a2254c29b82290dde1bc44a185890b66346403586690b92164c30788a52976006a114ca271b0a287c4fb86bf216a16cc0cd83a922060abc104d1870425080e10686a883db03145418a230c3e1f3488d41c1871a066a0a1c9850b123894308893a81eb16241e983fd1279031e3a184910b6623ac18f806f8f8603f407f8460803f1f2c347801f03aa0f1c4c2884104f601bc4a18ee9061a347c47180c7039a441407a839b0755031e3e5868f078e007c4c2884104f601bc4a186ef03aa347c48785e90b120bb4251884f109a0a940e084090cf6050c44b881d018e1e5c3b38a93028227d41ed414390020a9468f890f0bd2102433d832f130a250c774830d0dde1624176827b09461f2c157820d03da050c5178a3114662aec4f688270aaa1b040a0801d0d8a08c44e341ed930a250c774830d1a3e238c13782c3045207b408683ab03a6) (ReplayFast.packedGroup 6 0xff407885f50be6084c88581cd10020abc1938aaf082504963fa819b00160612078c8410532003c4c18143075603c446e88a50fd6568c3d981b3270103c630a8841001e04b44c1829912860adc1d580f104820c1400d81250322069c0d987b702e205ca0c8c7b30f5a073c0b9c80703d104961208b1902021ecca5081cb2b460c8c22240f19082003c09689830532250c15b83ab04f60abc18887f50ffe232c03e80f104920614109884d109e04940b981bf092a4564069819082e724643b882a503f2198433c8487039a4a1c99981730e2504963d987ad294a0494b7e42b7810217b445188dd0572200418842998756003c42082990bda0e3c4c1872b0bfe395c397873111461fd43ff88dd030a084c18582b9056e0abc08681d501022c647e785271a7215e4ab684950a02196c0cd930906ba002c1a781cc8533003c14c878f0f2221040868b190ec20e3c72b8301114a237214cc10d07820eac00788410fea0f1c2ff872f0aee075472b89830dde1ffc10983e5089a0f9c06984151ec20a640cd80550036229430c8301150a237453385d51002433c157441591ca2384ab6893d048e0af44fc429982021ffc10981d50dde3d8432d82990336143c30c8a8514ce458435443e780321f0c292956d09b105fe250817f05690f06007872b071d04b61e08841001e263c0968943071d04b61e083e7001e0e3c09681d10f4a22941df412d801e0e3c72b830d07560f044c784b9025a1b6a1fdc5d70c06018a1e0c3c1001e5bfc1c743c18fea0f9c0078841078e10840e881d9034a22941e0412d801e17b4451812d071d0f9e00783ab10821fd41e3810d131e2c64237830707ce4f044a143e79a3217ccab342e3860e0b8c46e43d1802e54321c7c7f5078d0d662f6860b0f650cde2c381570c1a0c561fa88e90cd10bf62ff8a38853f066c0ea821300aa26a214cc65d27220152134c7550d89094e1d684a2832f23dc0fc416b8356442a085c2a9054614dc77b400f801e128a019c5051c964442007c00f030a0aa413d884102160f9c1578033039a065c0b58019235208743fa837f01ba135c3fc822d0426392c1d5804d048e0a8c14d84a11be624ec13782cf1591065e01981cd06360eaa0b5c00f04f6042c0ea8033039a05ac2f48197030a0aa420a837f01ba0e0426b822d071e0434ae38237153a05d67638174846f16241528a170cca0b3a0cbc1850552210437787050de208b42c48941127610ec17e416b801e06143fa816a83130754154867102e905ae01981cd063a2104007818502160dfc116890f086244ec51c829b021a4e54ae3844b117e0622019c3e7021609ec0078185108205ac2f4841506fe037426b822d10920d64019810d0f7216cc75983aa80671bbc11b82af03aa0aa415287470ff2084c33885e100662a7c54e8aa115362a0c50b8f3d1ade3a9c36086bf20f225440cb8890846f254c1d08fb90a6d05ae007818502d61fd41c0416b865e0f9c00781850f72042c0ea82a904f60a94420810d07560a640b586ef0e0a16443788707045a16cc11b8589128224ec4568d2f04f20a6c68c816d89f6107a0b5c27b001e061408583e7021a0eac14c832f055e1ee40ea82a9054a210413485b30fea1fe41bf80dd09ae0df410988470b1234bc13c93950a4a05ac26d88fb2982089415e89410cce194c32d80fb03bd05ae2f086710c322a146b98f3d14ce2a746f988c1219e14ec763878b04a61d442c5816b02da441a134c27b001e061414c8269108e0a7a14cc849053d09a615487470216075413d800f030a0a943fa87f901ba135c109867100662a7c54e8a9b1506285c6b78ea70d7e08a64a885550ecd08462da866e82c3161ca1a893d0c2250da085c10b085a08b2085c10b001e0614420821108564ba40b0815d121e1ee471883aa8423042c13d800f030a0aa442085e904d21fd43fc80dd09ae084c42488470bc20a643a38315066e136c1e883e7055e084453182288423211c42482cf103e08421f3c00f0ff606121e8c00f030a210413d810b04d21fd426b80dd1092211c19b84db070217a414c831505520f441f383f18ff60aba1f3c2a90ff2084c2f08229833a066c11490ce87a3155c3a38a6314c2285c1678d6f0d8e0f444a84337830a1fd41c082a905321d1c2f4831507ce238406e87f9042617843dc87e30c7218c43fd8201016a197415783f1039a06143fc82130c2a0a940ce819b071a00fc5378337009e289452b8a671f8d0fc60c287fb055e2384318865d0c721fd447180dd05521fe410985e10c2a0a9488291a9076e066c03b803f097e25542a7821114c62a747e3955513f508461528a1704220b3a1f3c8e10f7210ec21e8d19087e140c3f186390ff608940ce8eac862b06143dc8941087610f468c85030fc61fec112801904f20aae300810c85331ee42d285891282346428186390376159419f869a84d317a4085800f030a06740cd82a90c2e1d1c23381cd0dde09ec15287f50ff21fec06e838109ae084c15790b90bc20e3454f8a9d15422a6c5118a17156e3cf46b7907912a23a042328298833b0eac08683a51e0e42a404f82a082d31804850410b8216066c216822d001e061413d831502d2073429b82a305520a942f483ff033a1bbc30b87470d450676420819d05fa24ea0cec5890756067409b421184ee04720cec68b138a))) (q (q (ReplayFast.packedGroup 6 0x11c097441f9032025c377872b03aa107c2f483ab0fea061440087ff055e011c10983e507d639d40fc812f9562361430f8619016a197402a8ef301f60a8c0978e5f073e073220fce5710f6260ca8842c18a020f1419641358c2e16242d283fd0ee21d0c3a5866f0cd20b0409a829b087634642ca863922aa05a41ea8c50883713d428c44158e2a1a9454a42c18b1224ec49f82c10cde19a469a95e6880715bc33743eb812e084c0c281d507ca399473a401d8bd209ec04b8823054a079c00e840307a90f6e3d58425045600542c343c1adce514c03b438fa20a23a4ab543698b0e109413e8b0f00f6006c0ab8f1c86c305441ae8dc702b10d762c285710f8e20d21a8c2872a0e01ec3199194865f1a442638b0f2ada0ae2188c69105710c2e4899499253e006c2da860d0cdd0c16489856f00224a7c1344301912a16e213ec7c1114e09f216fc8350ad2018a15ccb190b9d0ade7208ba4853f167c2fc427d8ade20d2138c06302a219a2134c3fb0b6a096e2b7860b0cdd08e63d180d70b45084621384290f4507ce20d820f1ad507962b4866e82ff054403540f1a242238458340979082003c1d580f10d1e0dfc116809703aa05fc3958941021a18043fd87b9067e359c69790c708ed05fe470890f0bd204340b6c4a30e560374283868523b2314c00d86311b2e02d4124850314a20a8c0b681cd07fe1fec157838721b646020b6c0770bde128413e87a2812f025c086413d8dfa04f40f9861882ab17fc2c48210812f03c434787fb01e21a3c3fc82af04f6003c1d580f10d1e0dfc11680970a4e1d7c040861501ba211c420821302da128c26b817f03ca136c0aa81cd0472039c07d819b007e096c06180551f1108e63af817682ab055411c817684b70e4c1c682a32de6073211cc2af042603ec0cd803f0c2a015407384db06365bcc51c82a307261f7c9a9835d04720d3405a8f8884730c6c885945d09f607fc07f41e584260abc0aa861501ba0a9442088fb040205dc07380fb033600fc02a81e5039a0c6cb798a39043a0a8c2f4956d01fe571c1c9933f097e13642c48a051416153c6908ab713c6209c138811304ee181a0bbcf8502ed05fe10982af0ebe185472b817f11f6556c10082232ada073411c865b03360154073803f03cb0e34061912282ff1cbc72b86ef04261d7c0aa85a90c7a185415284db0a0a133425f82391d66066c02a930f0bd218645428a8914ce28a48b0851714b61ddc0e6831b044651120b6c213055e03c4347800f012e1d7c1d5837f045a149c0aa8615108205fc00c956d04723acc329865b03360154073836106b600fc4759515130e05b439787310f4224c4492803b039a1f8c1c680c304d105b600c96f302da29420bfc2af01e2084c347800f012e0eac1bf822d0a4e185442080d304b6172c2e287eb02fe039c07d835b01fe066c02a8f1f007e07341c680c3022627746b9853103ca09a626d8f8883cb14d42d38a512a2905fe3af865906d60fac3488b072a2a0ad425b9510812f09ec07880dd108e2124347837f045a0eac0078841012e05fc28f850f0f9603743fd85250fda0abc069836f06ce0cb4328864901fe09a415182b505ee46a426d81e484d3066c1b88615130e0e6c2ce81cd036a129c06189430dde0a7a0c9d591056d05fe078868f0ff2025c078800f07560dfc11684a30d1e037442087fb055e0c04151817f11d20c6c1918239039a17a40cd918107fe3ec4522417f9082003c1d580f10d1e0dfc116809704f6037425184d70ff60c041518213055e1854196819b00aa00fc0c995c7048e3b2c1b388ab05be05fa0c9c32d03360e4c17b84a306a20a94470890f0b120ae42f48d21020209c400d89fd058a42445018a0b1ade278c72e819304d10c0602382af042618545838ef311c2238c0cd8055007e0ae4073810100360924ac884bd06e207340618f892246136c10088fa8573196c1b7824916310adeb578368812f03c400783ab06fe08b413d868f105a025c12dc7b90fe62d7c76591591c99025e06e88471092210428f86db08b20a8c1e285e9089e185406e82130f721fec29282af01a60bdc04b810101f60d941ad80ff0036066c78f82dd072607340ff83ff04020c0204bc615089e1b6c1e285e908b2037428787fb0a4a0adc15c82af05460bdc06980470f96025c26d850500be1fb41b581e51d7e1a440e68033088a146c7d6879d128507961b882af04260a8c30a82a50336015415a803f22c20cbc53589e5141a179c764825b0d2a079496640978426037415782f70a1e14940698615054a23ec10087ed06d60dc418083fd07fe100c4a081cd0d2a23841cf821d08460d0c0cd809701664cfc09a8a051416285453483db22c209dc26e87008603122c5228df714463b24199819b1d7e073215bc0dd05460abc17b80610a0a0ada15cc0dd05460abc17b8e571c960ade47d8201044607341ff832728d50a662c381590cd107a68ec81870d0a260c32b823902d6483a0e7c7610c821eba078c0f1071d072e11981f8825b006c452915881e3003c42080f103aa3d741d5812d0532260c4a182b724da237c470810d03231a143ff863118a6006c45287f50492456424a85a123ea0b847b740f185322104007898312860ff409680f108821fd40e6818502e71aa40b8c327155e08c2078c8410532003c4c1812d1286) (ReplayFast.packedGroup 6 0x25c26b823e830f066c0e682a3056a0abc1b5803f1dfa08bc5598a0d1b6502ce71885b10f8611cc23a80ff294e196a03ac029021a004c487861702ca183c18780b30b76014c03a40b38c2e1774146829b0166219c2b4837882d71e148ad841482cb0594334866f0d1645548d6847e826b1f1c2b3883481af15a403580c186c2055c44f408b8182293c0c385ac805300a43ff87f50e56043434286010c620eac62991d90052260c04585a1279613243db81e9119e3aa2045c6850c02150c46f872b23b249b44c1850101ae36240c88ea880530eac395810d0c0247643428c530c6200a467985010992006c06980cd048655d416e808b04721ee410d81fe81170eac08680290e561a14300863119e613240698501214e11448818182805304348ec872b0d0a180431883ab18a6004c9e5808b2242365c01480d30f5e384458c875f0f7209243fd82b506d60d9c3288420811704348ec83ab0d0a180462993cb00261cac31884db016a022c0b581350a7a194a0b5c013075604348ec86850c02314c9e5808b0e5618c426d80b500521ebc09ac74300a60a8c25180dd039a06140cd85e907120ffc22b8335144a287c5108d271ade290c4a8848b11621f3a045d1d90e561a14300863118a60c8c0458eb300524cf43d7805f1632483c14084730ef5022e39586992dbe4484487816b0c6213d427f808b22aa04d20c6c7b91c6105b60a88daa82d7063471841678c7246b403541658b4a46bc3374135921e50dc195844524962502045d155026a061c2198ead011504d601e922300ba022a08ecf690ae503067c180c0822b045431c4013802611640868013058e14dc4a9868502d626b2048c5a5012218d208bcd391371045603590c90cd10266487828319ea0e5400a40918b1216940dd819f0c61023e1f385250aee172476740298b361512009c05304a6004c086890b0c0210da009c2a3012e00a439582a90dde094c77484411236066c04780dd08ce577c15782f7135e084c0c2866b0c2e09ec18d84a30146115c08685e900263aca047c09904a60c6c04b80290dde1cac30b8ee90882119c0c2891b2bbe0abc15482a30336070c25187470ffe066c1548213062e00fc3c28a9f1a7a277c08b80b51e4900a608a808f04a60a8c0cd8029023a442c0488329039502461518253011e066c014811d04f604340228135030a10c42f4910b01ba0c6c151860123b21a14318890506820c6416d91ad1256128c04881bb08ae028c1574135a21610c484e887d0a06059c46c8638823b04740c280dd021a128c13d860123b21a1406d863109b648ec15783652aca085418c8062823b128c26b80dd012e4274b239121055e084c76f8acb1bee4cfc10084791b5628e42f4816d026d00a604782531306128c014910b03561a1409b402995c223844c1831b1d5200a443d8d8910f2036c2fe834d1e1618a2047c08f022b03644e2810c811f0aa415180990336023c08a808f01ba025c12982a309460a6c26b8029127e061448782ed0bd239749198afb055e34f412541158862128c065c5e907fa037426b8457227a290c5208a151ade39743a38134811f1ffc13d84a305520a8c0cd81c3054a0264109831701960ff4218910b0bd215f443c8457227a290c5208a49142a35bc55187f5011e06140b287470d6225441c2889907a6050436282730cf5032e08687f5030a094c18d8601022a21ec6c480db01960d341a48019161504561298317042609ec25182a90546066c0e18097054a026451c89410bd216241768457022a02d412c82af007e045c4ee89e113b6277c6e78a15142e27246b78a45153e2544229915b011e06e43e7882104ee137c08e4259863609341ce82d6822b237c18b82130946066c04b831b1e1611fc1a682af09b6080401f87d515522ac45598d6f14d228344a89161022a0962009c6870026358a11fc2a901ba084c18b85e11f7a3ac2009c24f002508ee300897684430c6c10a80908167227ca11409980a6026415180b305ea066c1c982af2bd20884b23849d01b6409c88540b385460264059823b055e0e4c0cd86cd01b2246c35082bd22163ba4a74423b86e2026405984a306ca3ba418d82330476036c0318329026d08ee1a4863909fe442a119c60102ba019c10bc23b020902ce04c831b06e208cc0fc86010166162447584ef0c2e1624300809906360dc44b48045042e10c488583c10c7226fc8d684f901fe19bc1b5823f061d0f0618d8905037602442b28076842f180404c831b11d60dc41a483c1127e250406d84cf1b1218c4342829a8167180404c82a306360dc405980db01b2066c0228393055e0d947748217121e10c47788f2d068e00f41e092410046005a1b2c4412bbd085e1518099016603640cd8393055e0c6c1b8821705af0f04a50835306ce545452e8494842f0a8c04c80b301b2066c1c982af06e22414a5082af0636040410b835306cd085e1b292b108f5024611d809106d609b40d782d708f502ce300831b06e253f41a482bd0862442c2218ee9138a18d431c819b09f20e4c15789bf042e03fc311815f0165026602984a300a602641bd8969026d0dee1bd8ceb0545111e1238104888b221422243cd879a17a2222c0631dd218d40c38940885b206404b82a51046111c4124421905a4dca097c7ff0d520f9410981d51032061404b824d1cea)) (q (ReplayFast.packedGroup 6 0x55b4682401980520394436800d00a6075406e84a30546242c22c810d012217a43fd8457055e0bdc00c81cd07fe46041c38a4528d6288c10091932296066c0198691073100663fd82af0f7621b4004813528fe05248a8879f003105264859499106a229c00d883d04de17a422b83fd08822d2c9f0826502b60dc4981848a826b21b4485914b235243440c38e5722a10246485800d01da04d4a3f8091089e0ef419180cc826b1eec436890b107a004494f8e572b8e0f848a8409181223a7c3dd886d1216452c3fd95e316363da441b87eb026a1cbc3cf84e30ae504d6436914b0ff6073415182af070e0bdc10083d928d503960868053030a00340ea83c904260a8c01480e50bd205240e683ff026a053e2f481cd07fe580c1574135826a015414583aa826b07341d5828b023b066c06183892499006609a87c1121624f44a08e570e5e1e440a788eb2ada0064abf82850239053e47484b0829304340068029121605241d584372ada091c75f814f088655c44df8182829f55b44a08e570e6208649b04149805204344858875149e21cc72b844307560c6c0c187c111d655b411e821509ce07fc1a692cb053e20aca258181039e098209ac90b0bfe16cc0658609034e0c7c3348571029e293a072c029021a014c07683ab0f82242c0068323029a05240cf8b0f098e012c58c956d07ea054ca1b843501ca04d4166414d88e60f14453852706ea139a076c7c112160c7421880ed2cfe05b4ab6828f21c905263e083231216293c51e8fa907ea0fcc0a4814d10560a3400d852304c23e840c141a7921617fc06585692a3503b6485843101d9067e45488a70326006c19682b5020239ea0c8c60d0035061eae387fb067a08920b6d67f0a1a55b40de828f09c105aea5594a1035e12220b4c90b149e0b7a048c7bb10da0c142ff8091061615a4a1b402980520556029827a805300a425640918b1217fc4a04029805202441ab8459111a043402983ad0546025c2f487fb08ae0abc76f8ac9158e2b4c50a8ab71ade26c44128e5d230209cc13b81cd0636047c3ab801c823f16241774091805200341ab80530546025c10984a30bd2075408683c9030a135c91d87cf055e2aa45588d6f156a36141d68e5d2636153c1d480551dba1adc2c480ca80531164006890f021a014c04b827b0946037426b80290122047c0e6827b0946135c0ea80dd012e0a8c1528459075a0c8c3dc95c70ff603340f18247055e113c1938edf15962b245698a23156e26c486a92fd104620942ef826f1a2a404a066d5c70ff6091c0668f84823f0c7421884a30546243c1d696472b8e0abc1238edf09420a74564402980a6128c00681d501ba084c13d8097054604341e4818524760abc01481cd0152066c1d483ac819718242ff85b30cdd00a6029827b01ba061425184d7012e00340ea83c90f9e2aa455a8d4704de294c5588d851ade0a8c91d82af021a116401492e5089e25441d686b7094a015430c4099921e250472b87310131024648786090bfe16cc048866907ba0544a2040919d3e243c2ff85b301964ba433483e32729007e6d3801e80530c74218810d121e003430485ff0b660bf433786690b320244442858d057e58ec1a386911ec200a2066c36701f60ad2065c90f1b5624d40a88314812305b417e4041aae258ec9204029921e2cbc21892e9063a0034014811f0f5e167c2fc85bf110a02040aa8283297d00a69849571002716d414c400d8026003422c838b0a6d004e00684590fea004c006853708b249b402982a3039a061404b85e91cbe1aa2006c00d0ff200a4048800d00822afa048c053019a17a425182a3001a00a4086809105521d1c22b82130fea025c06e84d712a22bf479e8eb08123014c25180290552004c0e682a3001a162430b80910fea1a2c14d819b127e0e2406540cd8052003433e804180820a6a034c3231b960dba020c7f5001b12b41558069001a00a40098053054607340c285e90552115c08680cd0e8e05a457d8b01144626c48229171055e066c02083aa82d30eb44a8888b02c90336006810d0d0e01a430b8091019a0eb20b2cd631dfe147c88181011d96201c33a80ff00860e5a066d2ef01a615c420d4069855612b4006810d00a6243c47a8265090a38c2006c2ab095a0034086801302ca014c15181cd030a01a41d5838707120b0a034c029075601a432e831719e603ec85385cd0cea069c0d9839107323e140664069802600a415483ab0bd20734151806915f62c0451189b1208a45c41614069802600a415185e905520eac3a38457039a2544445816b0bd2242c0b481870f820abc1248dd700d23c1c0cd416b85521d1c15185e908ae0ffc152809704f6397c15783a903360e140e191710282291452487971a7a288c551925f0b8d05a64858241030d01a68b3806911d50596006810d002600a430a89190b12185c0b2874302d20c5c029819b054a0a8c0e681850bd20aa41c481c307fe45c45228a4914462a8c7408333041e05aa0c3c7c1092a0cfa0b4c6170b1227140b491ad0375003600684ac816738c43e280b2801b003403ac1470755003603a890f021a00a402981870d161a6c71890a919e603ec2e684d30cea00341e282a6830f01d4014805305521d1c0c2801304260a8c487810d0336070c0c883ab1c620c8c04b87c30f8a03fc40081868323) (ReplayFast.packedGroup 6 0x1d1c378928b0336065408640338012006400680530552075409380090fea003c02983ab00660432007c00f0012032c1d58111021a16cc70841118f76219c48580d306ba15c4450883d03f6231c6af40cb801e00240068053054607540c283ab01960734088811d0bd20ffc1188801155e0aba065c009001e0eac433890b113a1f0421b88350c4a1884485951b00be007c47280ca823b219c48580c1023a18442b480d7253e16d208ecdcd0646242ca1b922307ea0fe42da8475050e006c031856f0c7e05fa007c0090fea003a05ec703159d003e0048019001a014c15481d5024e006402982a9001a075400786f109461d1c0c28009054614dc1d5810d006607349458195033500ce00c82a909461d1c0048537001a00cc0cd80fd07523afc0f682472de900ce15481d50de20a8c84487ff07c9003e006805303aa002400c81390b12014c0c280090032003400781d509460a8c1d6810d0066073408e89dd148602f41d48123055e397c2f440bd839a16cc15482a3033602f48b8830f04ce17a208ec18503aa373c07640c7855e201c1f240338b6616240c281d50066031c18d831f11d616ec30787c301fa377c07f819b1b0e0abc3ff82130792077c73a86571562143c534916081db1ffc73a8212818f16cc2c4831b006623ac0df830e80df077c3294033863e0c6c03788ea803f242c30881e4801304bc02980dd00320aa4151801f053612b429b800d006600240c481cd0ff21fec10982af0bc237cc5688ad3154626c406391810bd100ce076814f15f2285c57d8a231bee2a0c0298033039a061400681d501ba006415482a3003e12b408e86f109aa494435f810d0426066c2a78099100e0abc17b88f5041a411413282550bd2132c11781a8823b053c57d8a2300a600cc0c2800d03aa006400f829b021a04740e682a3095a17a422b82eb075504be00f80190536222c0978160829f014c01981cd003e05840c280dd0546006414d84ad0a6e003407689511cba113c1de85e903aa0aa4086811d0de24a2c0cd83a901f60abc7c291870996084a085c5b31c6103b6019801f00a6061400c82a3053612b429b800d01da006402982a9095a1d1c151801f0536115c08e85e881db0aa43a384910b6607541d6811d039a17a486e819b0752440c0a78212806705840298185001a075400c82a9003e0a6c2568e5300661bbc3a3816d15f62bfc5418aa309aa042c109819b021a03b440381ed075505b600c8053055212b414d801f00661d1c06e82a311e639740fc80ed0bd10586029818502c205b40e6817585460eac193817387120abc0cd83a9021905b62568053039a252402980dd095a224c445894b00a60a8c00c8537095a23d4132800d03aa0aa4086816d0de24a2c0cd83a9055e08240b8c51f1d96132a0b6c00d00a6075406e801905520a8c152801f053614dc08e85b30bd24374175819b1446440c3f3821282c3007c02984ad1116242c47a8265086e04340a9d56d048e3b2c09a864f2942060a097c90b10da24ec6af818b0f7620dc41a82b31a6a018a08ec3730c7e1844a1b8f54812b21b44858837106a2c6ca3f914a8067394c31f861122163d5200fc019095a014c26b8537003e00cc57e8f3d012e03741518edf07e100ce00f8019095a014c26b809701ba0a8c14d8537001a0eac3fd82af05ee22f40ea82a915a22b4c55189b1006617a4a1a80950dde1d1c0ba4033855239748c082ed0e8e00ca063d435012a1bbc87c401f803212b4029827b09ae00340ea80dd05520a8c29b8185268a084c00f8afd1e7a5a7c19c401f80a6037400681d504f6006429b82a9095a135c0c2934504260a8c47983ab03f2007c2f484571cba0bb43a385b32206066c86e8033827e073200fc05300320aa406e84ad04f623cc0fc853709ae0eac00681d5030a4d1410982a30796243c1918807055e00cc00f89510146031a04ad43502c218fc6d540198032025408e8053003200340ea83ab24da17a409787ff00aa054c1d481cd055e05c4209412f83aa07e43308230823b014c0b685e9003200340ea83ab025e043420987ff04260a8c1ff817109d60abc1d4811c825f05b40b980530bd209ec04b800d03aa0a8c15283ab003222b43b881cd0fea061440082af021a1ffc0f6812f04260f240cd86fd0df239d45588ab314d2043c53d8693080209cc10582f1055905ce02985e900a600644c1827b083e1624b2d81850546121c0e683ff001a05cc0ea417185460ffc0b8416da4da00620b4c3230581054e3488ae11b4e0e7c34140959216219c44e87c1106e260c04a86ab12f9052640083c28047055c3068668803300643fc80190046046608680ef07550396072834681df03bc08c88a9163104d628f8fdc823303bc34f83f681df1f0428f8ecb22b255b458c8d0481cb087c72b40cb9216293c0b480612a350266193833880470064011810d00a6061425182a30bd2115c26b80dd04f6025c40382af2466028c3a180918b663412020d5151059008e256801900460f2c403803386ae014c151827b030a0b44157402980a6025a011c00d0032008c086401f801a113c00f83bc804710c418e890f00523e0c0118adf068e010408c909b120237fca9f956c804700a47c18431063a243c07782bf004659540658015100e089a00fc31d003d00a6218831d14720bf4a8887910132)))) (q (q (q (ReplayFast.packedGroup 6 0x1b601e8009006b1fe416c403380a607540e6819b018600f4157838d005a00dc06e810d094600cc15483ef003e025c13d87f903be084c2f090af007e2b2c54189df14ca494408985390b66039cac9403380a6128c0ea81cd0336030c01e82af071a00b401b82a50012261c3fc8b07238e3a7c02a8589012e09ec26b85e9006600d43778531220e29fc2048ab506761d5c0f34033807a014c1578213007e16240e680c3071a0a9400483fd087a00cc8c99107044a080451286fd03c6448c55d842d01d2079a01ac009160e238c470810d07561fe44c387b9006e00f44a1887f1b56075c2a68035020a12e4189947d256e0dbc32491588067014c0e680c3007a0abc1c6802d07fa24bc92684db11f500b602980090066066c0ce80530066066c0c281cd006e037401e82af00120eac08684a3074a03ec01682a90702007c13d84d7152e084c2658dff048e23a41b5402d8756014c019819b021a03ec01e80091de642dc023802d099637fc7ca80848067014c03681d5039a061401e82af071a043430084a30756083401b80dd00660aa41c0801f09ae025c13d8a971dfa37d41098aa915663bfc2428ab514521d0c759882506660f344a84033806e0eac019810c80db014c0e6803d055e06140058e610426025c08c8037003e0432021c0ef021900de3fa8009075600dc1cd831b021a02a423888a501e6025404940378012014c01b819d0fea07540c283ab006e014c05382a9039a043417d86f1008500de029819b0826014c004803703aa347c036890f0bd101b602981cd001203e404b803d055e00dc0ea8d1f021a3bf45598a29141a2ac45348aa913ee2ad43ff82130c7a128c05382ed00860834154827b115a0a94240916300de01b444b81e6806f014c0e6803d055e08341c680a7055200dc02140a780a6073400483ab007a0abc08680a70ffe075402382131de60492082c46f06b6027c58c865a8117002421d872b2de60e3c01e808b009a0e6c15f942715d20412079c009087602a4098846f16320efa053c0091a3e1cac4c38685014e362449781d71ca21edc58c88d50265029e39580091a3e238434291d72b32029c4c3894314a210fc1a58f570502129c0d282a081e3142425c40e594364732054c0090736013421d8985007a12f425a830d15d10256004843b130a441481a899a812700241cd803d0afe063a017c65d07de00bc67980fb074a160c89c406f871a00fc20391cd1432286c52c87770bb642ca01ec03d0219010e2c48009130a01ba01ec8010ff6014c0c2800901ba010c154803d0756128c1c0804d0a52201c26b8201012e0294109404380a6061400483ab0a52201c01983a90086025c10981d5033602a40e6407983a211c425d406f81e621ec6c481631c75010e0048987075e10ec03c889b2de6238c07240198d0a006201ec7fb00a6128c00f84d704f60e0415480dd030a00f40ea9345100e084a01ec053030a007c12684a304f6135c04b8381055203740048601075a0d4c1d188070752009c1b68213008a0294758820115962b241368d3d156e0c2418187cf10463ba414a84db0a9e0f9c31c80d301fe3f6c0ff401f8702014c1548009030e007c3dd83ab007a010c1d2812f012a229c3f586db0591010e00f87bb07560e040298187055200f40ea886d1216128c0cd80430b6609e4292857101e2526427b830f00dd010e02981cd01ba1d1c37887f924a2084c6b98a9d217100f602984a30f7605dc436890b01ba002430081f102b605fc6978e1103360894b22874701a6017421e854f012600f426186ef04260f3c85c401f830e014c0e683ab0086014c15781850c7a002400f83a5030604be265812f02e1007e02981d5041a20641c084a305520374152819b07de3984061838d0efe00dc77690c110a6215400f8a25143e289c51487070f0619ec2f48d271e7a35bc6c28aa314b629b43e984e50a2a15740c587510e9e1dd48a387728317062c4a887670bb216f20c5c8af1da20c02021c3ab030e242c004860103e2010c3e0833f030614943438329072e17ec5c04187801214a41d5414f87360c6c0a1814e8303242c3e088b682ff185c00487fb22a2346428185692bc505de4858009085611a47d496e882db1fe40fe89550abe058636d819282b721b4004914b08ee140c0698d1925de0c848a841438286054e36d835e829f0e6c18d81430db6068cac8948682871f045d88f69022e509a09cd56d02a604be0ad8d8e824f00242348e8e811b1fc40bb401f801210ac2348a3f06463ea47e88e8f051a0234485815702a205642da801b149e018c3e388350ba2007a088c5b3061e0442091c601049e23aa08ec57105c90446201866902ae006a078c5b30ae2149426c40db8f820a5c475852504bd00660048b0711c2261c39580f10c6215342818018819700244c394cd009a0e6c0e496f3284e075cab8408783b2072201dc009130e10ec026839b044600ec0eb808681171a148ec86010e560024b79804d01b60384a0d40338d0a180462991d90e56002427485070db6006c12484bd059200cc1948d6314a23e0c90740338012141c36d86850c02314c00d8249059212f4395863123b2261c084808b241e050c1b740199b562942007c5070d0a180477f894e801b3c643e84009801a006429b8009001e00cc02982a303aa104c0e684a30552) (ReplayFast.packedGroup 6 0x4cd40c9400d8042014c0e681850122002c30086850a0e02fc2f4807b10020abc3ff820d042603c401d809704f635145598a2906660ff402c819b04d600fc25a82e9001900ee30086850a0e03c403d889d009a0cbc04c8b0f163200ea078c07b18a6229400d81bf060e456412482e70a4a2b1414480fe817f002c01085070d0a180402981cd030a024440082af041a2d945128d271e8609ec34d87c118a61b6c096801b0a4a414c18380d306de391407f403b9c521ec43d681d703a217cc00d943b00c609fc01d40af845645548eb40a188d23c3204ec58504b502664c793e7061a109c078408b8dea16bc17991ee8043014c15481cd030a0244152800b0946030401082a30772022c06e885115ca297c5768af115e60abc5118aa3136214cc1d5810d13560ccc1d48601016a083c0cd81c31fda02fc4a6845d0e920274808865d0dde18d2039c841012e1ffc039408b8042029402980c1039a200415182a9030a0244157853f010a2e62039c913113a1f04587883522860522010c10d00a602440c2802101ba214405380c109460aa40e6800b011617a405082af041a2d541fe809900e6161c056869a8133024406084a301ba214415782a9011617a43008e3d013102b62348323263e1e6c1f98fa5038e12e204cc9130f823ecc04c828d093615c405740a1830a0aa4060808b0bd2009c1d5409992263a747d986ef0221022e04880dd10a2128c000929915920abc1d58529100e135c75882128043030402984a3055207340c28091054a008404b827b2a96022c1d582031e862d545598d27083a283457780ad0d2e28743ff8213115a12040298801263e0abc050819a8117030402981cd030a02442f4840b01310086029800b030a030415481cd0122022c01080f31f662bb469e82030fa103ce15480910dea22743e08185108220042638b0f00960abc106805707fa120a02bc9130f821e6c08d87f309ce1254a53807b00ad022e02981850ffe03040e680910bd2102c045809984062d52045c053012207342f48001140a084c0058185115a120406082a910ba2004157820d033a066c04c808a8013002433b40eb80120512064c0090191020e004808280e70024039400580120012074c0092d7d0396004940281af0024b3740cb80120f1a063c0092c29031600483a6818300241d040bd80120df205bc00906c502ae00483308153002415840a78012098a052c00904b90246004822c80d7002444440218c021614035802100f616ec0484099801208b40e685e908160a94049809512420fa45aa8aed016e083c69e8550812b21741da409388161c2c05f8e78807700ec11592271f5901ae4898093004250ec8ca83f5050e0cac03185710c8601aa049c5870cbe21a406b40918ade0b92026c68510d61cb40eb8429009a234a045c03f01c9021e2c3827d08d9008e2c38022810b210443287c10b0a227441b88350ffe450cace83c280db15c441f4059931e07647828310809b263c7af8b188017002400583a700b20024026800900a60614116800b01ba21440e682a301322b941f292be80b3002400583a70012014c0c2822d0016037442881d5039a01b415183b915ca2d545768d3d14461f3c02c833480db0024026c053030a07340ea800b01ba01345768d3d045a21440c28efd018e1f3a026c009094608b44288a8107560024116885106ee24842f483fd0b0e11a4191806d009a0fcc554827b04de2ad4969406d801208b4013804d055e351413d404d8b0e051c2da8fa9051e045c93a400b8016014c0ea87ff07ca061400482a9042619c41168705039a200494282ae807b263c0ec8ef315d605e4023403b87e646540558faa806f1c3412b4033883a1c3c0628e78805b03ec8ed81788043054443580c08017014c0ea81cd030a002c08687ff07560024348822d075203ec157804700423bcc37d833101d60a8a010c6090b661952005c053033607543ff8213039a0614400800b055d007e33785710025006630480908013002401e8053054a00dc06e801907560434251831b009a007c3dc803b023e087415483810e8e55b4ae38e111d66025c13d84d70ff217a410990af15922b1c50b8ab7059e08dc6b79163104609cc3798228803f006400480370756013410094cd0636014c251810d01ba061400f808b0c02048c154838103021624176809709ae00b4052844f042612f43f58164803f0064004803707560e6c01e8021130e021c00f402180a600dc00c83ab063600f4004804d1762049c2f4810d094603d421d8381004200b4485814e805b00dc0298185003200241d5804d0402128c04b84d71bea2542010c0530552006425183ab05da1d1c09f401f806e00640868053001210ec1d5839b007a06140ea831b084637b4109851f009a261c0fa80cb0d1a072447087930ca50066029803701ba00f415782a50012073401687cb004218541d5810d094606743dc87f9003218040cd831704260aa41c0801f1d660e342f0803f012e09ec26b85e911760eec5658ac914462adc7408407104612a42c089fa8043014c0ea802d039a00dc06e8009075604342518033263e03ec2f4806d05520e0400f809704f6135c3fc82130ce242bc5658ac915a22a0c55b8aa3104620942a7827704e601bc08f85b301a612fc29283e70cb6136c3a1861d017a0082037c6f12d89)) (q (ReplayFast.packedGroup 6 0xc948af88a700c2158c41c8d1105221b34019405f82d6000202ec0011b4e3afc1238ddf162654c2024c00107360c6c01c804902a5016e0008585086d0156000831b090a3bea01cc00107360c6c2c280490db613c425e959103262cdc123801b0b6a00e40d8811c809b18046b180ef0202363c0b240498b0a09f201ec98f03a2183421740358dde052a019c001073a085a016c5b30f761614008402580fe182c736845a801f000428184fd0fbe003a010c001131e0e6c02f81d70c0618b41ac86da802b0004a3b802d05b1004e000839b0636017421c95ad2c8e465a008cb050001003eb73807722e900362b785d28017263c00086010d0a17bc629800b0db611bc3af8e2928f63d5c39482192299002e00081310736180434285ef097a18b403080e11eae0b8c58c400180a60734007817500a6128c000810c800716d40114001875a003402980dd0122003c15181cd00161fec157801105ee00042f4800314864bb422780128003003402980dd001e0a8c0e6809100025c52009c00f0646244c066401180a60244007800d09ae016a001c323001e014c15181cd0122003422c8d9f00263d040ea80030e0a0aa2005c00d00a60374048800f07720a8c0e68459001600840c286010d0a141c4288a5f15ca2d540f98c5313560abc5768af3040e006c05a83a91a7a288c4d882c503361f3c0db8fc3244a136c012863b0dbe1bbc2e0875505e6480a001c1d50122003c1dc82a3039a003422c80031e8206641bf86ef0b0e18242d980110ae219ba009c00f05460734048800d08b2367c0008d070bd202741bf401192261eec30480ad0222004c079821b2049003e0868015001e0eac0298033006a1fec0084033801a014c251800f075600541b881cd00161a14300850718a61b6c0c9801b064609242f482c901e90056086805309460054154800d0702003c1d580dd039a024424087fb055e00f41c687f9263e067410985e903aa178433880010b6e1c1454e8ac915da46243c5914715061d443a78ea70e99005608680530946024400680dd030a214400582a90702003c1d581cd0c02005410985e1033a00f415780270a5217a426b840b1f31005600783ab00a6201c8818011807a0aba007c053039a024400684a3018a024c08683ab015e1fec01a82af0336003c00a81d5018600441bf827b09ae26ac1fe80331bce1fe402a403388d20c8c0cd8091003216cc304858704260154026879b007e27740ab811301ce07aa008c46906461fec00880ef00fa363c0808761011900562348323006a1a143008507019e01a46298211003609241b780db27ce1ca4396827f0aee08ac4aa80152a19003e0298093021a0eac057803503361fec1578771001a031406e81cd054a024424085e90002277400781d50066030c12883e90df61c3442c80190d26084c02a89f1007e0fb4024400f812604341d580af006a1ee400680c500a6024434286010236003c1bf800907d2130413c400f8a0e18043428c530036092436d800d1b1e138c8ac80d306de03fc3288e45001e0bfc2d140af87560434049800d018a014c25180dd039a02440058185033a1a14300850710a2314c36d801b01ea17a401382af041a3bf45aa8aa91a4e0ff455a8aef123e1bbc057826f051a4b4c13d40f58492061406e809107060ddc1578aed0a520e8c18194131a7a57f413d4069922611a408f818d1b1e1fac0ae828f00d103ce48993c6811b02340e940db8d0a475c6cb80af05124d6a03ec09100fa075437d87b9006a11a40cd80551ff6030c6f3861b10822a0c0258aed2d92015a03ec913013a1a14300807d01b5033e2d985870b821a1408d96b301e5004630487bb015a018400888710ae215bc03d80f8815b244c2d9860907f603d41384093801a031402984a301ba073404882a90042029c08683ab0ff6024c2f4931f0336033c0ea8a3716460ff454180ad15da244c1bf8ba4819f003406e80910ff2027408c821306fe124a049c10d07561fec15480910002102c54e809303aa1c1451b8251033602d41d280fb0ff2084c02385e10ce23f240944093812200045648a9d14c61fec15787cb0552128c1528615033a1fe40cd83170426024c2f0803f019e451c0928513024104964a488930f19015e02b828d05a5047e4898469155a063203ec69103b21fe4283860104720844023807b0572017413f807d0456005400b950d0255046e304800d0b82003c8eb40358ff600d208cc5870f720f5a08bc5b30c123d82082c28707f503e62c3842706a23ea4009409d864618047a340238046027400d40f58b660792079cf79138903c637d81e1123d00f69f781c10399003600683ab007a014c15181cd070e05ca01ec7f500a60034400849f039a0e340cd819d001500c6018803c817f11d452540998646314c0808475248655b202cc76103a2263c342834b0f62247497d404d9b3e2adc48f88230dde07da006c7f5001900ee321865f00c500360298185039a0a9404880210ee2002c30a810d0756128c30086850a0e1ffc6298213114a006c124849501a6003415183b9015600ec2f4800108ae290c24681b510020abc10690451cbe4d742418a25143e032c42d86ef02de349c4d98fdd0bee1c443e992732a02194426d87a706d618ec0f18498801b008408680530946263c006403b864618042838169078a) (ReplayFast.packedGroup 6 0x22b402d809710020abc1c9803f1cea00dc5588d2713c629a457785e7021e51443094039821a014c01a84a3022e1a6a01ac0bd00a60084151801b01d602ac0ea82a90e0a052c5768d3d012e03b40c240218756014c00d8125006a263c010800b026207e401e8079019a1ffc1f586ef011900d602980bd0946061400d81d50552030438287ff04260f9433880350a8209ec01c8841056d00d605e805300361ffc1f280c10552049408f818503aa20042a0827b00921614435814301aa048408e401b8fea0eac08680530ffe01cc02c803b00ee046c01a80690a0e18043428c5300c60f140bb88a50036237c0ed824922b212541b78651020617dca9f810127cd01ce03b805707550166029803b00ee263c02c81f900e623dc1324073823200d4400812508d2062c22384b5061a089a02cc03b0ffe01dc01a819f0a0e1804342805900f6006c0bb807302060a240e040738a4a57e432b40638c0201f40da88eb0e524cf201dc3ab0076043202bc5a50b0e027c09c81a500ae069c3e1865f0c8605640b680628077014c05e82a9006a066c03b80850546070c05280c109461ffc039831700763ecc37a8747225d021601a88010232049407e84691b7a062c2c3807f976202fc0d6407780a6128c1d6810d00a6061403f80770ffe047c05582a30bd201a43008685012e042c26d86370c62048c00485c080ff014c05e85e9094600d40cd82a910020abc03b82a3014a115c1c993fd0192021203bc3ab100204340928181023e04b4067860100fe228c29380111d9605748ef8077016a002443582d50ada13e441c8bb102ad02d62dd80b50ad618ac22d403580a6128c09b80bd00a604fc0ce80ab030a18040a7803500ea136c5768097271104fe1d5819d100206dc0864099817a101422a814107a90226346811b01e602649c780888217590c05e40fd82c20464234879b01fa059a044c089003503e608d87fb02320494234812f0332062c0858dbd2b2203e4a43935b052612cc11581a1002d04a6489812b0b6a091c0b54115827e244c08d812907e60544a7f40dd8c021a140bb80dc82170184089817e81c3161c08540238f82049c489811b022a06ec011934f07f6038403d41b58246475a08ac119122616d414792231f52189c4dc807a81eb1f0408d80f5047a56c205fc11b023204bc092818b08d236f405f8bb1045607041e840578b4a161c00881a5034e1f0c0ac811480971f0408c804b098e015a0cfc125001500ee300811b0b0e04e409181a50f86056401d41878f8218040d281b482cf04640508bb10315049e489846b051a067a07ecfa5024d00d606c89c50c0201d401a403b8b0e05b401d85a502cd019e0c380fd0292019c1ef8e308273046c2c385a511d5007e2c3801e800304e40004123824600020e0c3db000106fe8d48000837b23b400041bb86d200020dcc233000106de0f6800081fb03f40004103820600020daca8b000106ce25e8000836313b4000413182620002068c0d1000106ae45f80008353434400041a7849e00020d2c31f0001068e4928000833f1eac00041998a9600020cac9bb0001064e4e18000832312bc000418f889600020c5c4110001019e0338000830f246c000418189de000203bc077000105fe96e800082f3369c00041778bde00020bad125000105ce211800082df4e64000416d8a1600020b5d685000105a65e2800082cb1f740004163876e00020b0d1c900010576a99800082b73e1c0004157a29a00020a9d4a10001053e47f8000829352ac00041479e3e00020a2cebf000104fe96a800082674d4c000412f971a0002096d035000104ae6b3800082533c74000412793960002092c39b0001048621c800081b3036400040d581aa000208fc31b000104761a7800082370c740004119884a0002089c2230001040610c800081f3087400040f5842a0002079c39d000103a61cf80008063000418d803081cb0004366891b01ca08d2073c86f0091031e00c8182804b01242c2856f01c203a4063802504d1038645385850ade2d0a06fc001088e0c6c81a89250a06057431c80770aca41f429186db09e2564459b963908b5037630086850f45036e28380ce81a70204453866280bb00040ec8e98806342541708ebf2a2a3db4123956d01f6368c02e400b80020c6c018800b1002033c45185270ebe1fd4765956d29f20242067c00106360582066c89f10d6237201ec001019a008418d898f060e0c3406183fb00c610bc01e84ab0036158422d963b069103360008131131e076457580c30f66175c1fd9475061a0ec2061c60b032102260008089120102d62d985bb1f3d02be00096af09e102b62948182808b00041ce824129420ea424a8045044203fa04fc5a500b5027628f85b30c1e037a04dc44702b9024e00091a90fc623b486893e70c7218c403b88ef06860d142b387a92441023e00080a70b4a0c6c1cd8013124a197c18c863901b205b403b408d811a023a048c00107360c6c1b58d930cb611c4829408f80020c6c1cd8131076618343058df0811b0004304898f0b660c6c1cd81310f660744452808d032618b42b09270811b027c344407d8002180418f86850c62040c394808e800b000430086850476475c002863080d30004300889d0f821a1428385ef18a621ac09685250206512c302809a80670004417831b2732))) (q (q (ReplayFast.packedGroup 6 0x6c2006c001017a002c003801b00a617a425184d7018a061400681d5021a003c1518f1115da2bbc69e8f3d254e5a7c19c8212801f00040298003001602f400d8007092e049424081d5030a128c26b80c50b66033c2dd85270122194c07d800f0426077c1f292a7006e33e45548d271b9e1c3c55a8aef15922094063840d239609d412682f8801f0004029800b092e006c00380bd0b66049406785bb012203ec0cd85270ca619740c284a309ae031400c82a9017613443828f172075003605e80070036014c0058001030a17a425184d7018a00341518f1115de043479e969f055e0524403804100890036086800100a6002c00d8007017a04940c2811f0946135c06280db019e0aa42dd8eff0426178490281691591001e0008154800700a4000c10d0016006c02980bd004a0abc00382a305ee000c489811b0002031417795c7030e05ac14781d5048e0914a5f83bd06f64c5a003c053001a09940038196801b001c001811912260004094818d024a04bc234879b1b7a3ea4058801701ee2cda003c0030232244c08d80012b8e4e540c3818f03560d52001c3ab003602f402984a30bd200941578003000e0a8c22b8405001a003c0ea8db515e626c4479803503f200c40cd400f817a006c029800b000617a402180070152128c1518457080a003401282af0426047c00087c101a2066c01f8393006a29146fb8ee711e608bc0fc80dd032600143428601021206a431784e318a6057c0ad82cc801b0004016810c800f00940018043008e001c0868125023e000400a80cf028e02043af956d012200843ef8132800f002c092811f000200943e0805d01b6111c0b2800f0125000e0058053017a006c25185e900020aa405380030426001c1518405001a0754086802d0e8e0772006c0530946043402980bd0552027c37a8001004a0abc0c8819b0726399a003c00b00a602f400d82130552000400981a301ce1bd43a3800703aa062403781dd153e0ff45418d2b0331001e00081a300c243ac0928503037e06f400380cf0db6058c0d9859714e5001e03080d280071fe4000c00b004a060c02984a300060004154810d01de1a6a000c00b00a6006c05e84970002128c0c28851004a0abc062881920021bd43a380e315da2b2469e800d03aa03c48f7808b19f200dc3e884e50ab608141058a71000e04ec027400d9226046c0c3810c8007014c00d80bd0002244c08d8185004a0abc0158023054600bc001844f001a0dec16583fd0076030ca5f803317620a1c14782bb02ea0fec00f403b915200ea019c00d1226046ca5f8105006500ee005891302361f04587828d1dae01b441f81590ad201440354033801602a406186a708f900360298473078a030c28e88a70bd60032001c053003602f401282af05ee061408a85d70006222c6c7937507fa0cda001c1150bae046c3e088831ff60a34001402f801602f4029849700360094157802b00460a8c17b81d50002128c0c28851018a0aa45d28aed15de2bcc6fb8f3d13623b7c74a810d1116225409a822f005e0ef41bd9327102900be005851f12261f0404e9159010e035c0884023801600044898023024e06ec06b8111021900ae00087c102710006000800b004a060a000c10d00a6128c019803d007617a41d5800b00a6006c05e81d5030a21440628a8115da2a0c69e86fb004a0abc08f812501de000488182a9005e066c3a38de70c32041c53780b909ca00aa01ec01b00a602f42f484a3030a214401282af0546115c202940d0596222c1bd8393033605c4086403b80a600cc251810d00a6006434d800b0b6616140928049019e035c2dd8402806702f400d80530bd2128c0c28851004a0abc019821300760a8c22b8f11080a0bdc57782cb1e7a0dec1c98eb911e6066c154803103f100ee086800b006602b41d5403380660eac026810c8067027c1d540258ff6014c25180250756014c120803909ce04da012c053017a00940c2803303aa1bec1d5800b003602f402981d5018a201c10993bb1d2607e41d4817280670eac08f880702a6052412080f3035e192c0dc8d8f0066545423d804529da03949e740338016201c05680328073014c1e28148804b009407a85b500e900961d5801b017a014c40382130b0a061404f8153029207540d780711b1e0aa4012804500bd009600587c1004a05ba008d56d002100d6005805300360a8c22c8e86804303fc057956d05a9006e1ab800b8fea0eac05e805300360614010800b006a1ffc10981d50df602ac819891e806b014c00582a30036032c40080eb055e1ffc10983e5006a00c4086403580a602f424b81850036032c075877110b6075401086fb115a066c0b98393007e18646908a85012a299c297403180a603a40bc814d0061002e02984a3006a04940054035817a014c01a801b03aa008437d891f15da08c40298d3d006a061400d8e7503a900d60298125094600d4005c0b70016043201ac10d00a602f424b801b01961ffc1f2821310020abc251889d030a216c42e884b1082049424081d500421bec456819f019e012c15485a90bd213543a3867114fe2a146b98a83027a1e546b789f714ce2a7404a876714da2b0c4a886bf0f0a27c42c7855b038a13148b04021821a0eac02980bd092e006c01a801907ca084c2d9803902e6066c3b8802101560a8c251818503aa) (ReplayFast.packedGroup 4 0x2425184d7018a04940328dbd048e003400781d50df62a0467c8aef09b62aec98d88f30a9e07e41f380fe801f04946de84690232009c0b0807f03150036000800b024a0024032824708d204bc08c8027023e015c2c380a10f3607bc0e38bb102b2029c9869309023900260058053017a006c00384a3018a17a400787fb055e002409280e90546066c22b8405006a4c447e040098002014c00787b9001a0024251801311e607e40088247028a051a009c12b032a180404d400f803602f4005800700a6000400685e90946135c0628185001e0a8c22b8f11080a2bbc5738083157626cc13b827301320072007c00100a6001c24b800b000602f400d85e9001a04340c280090946135c0628125019e003c2d481d50df62a045768aef15ce34f455d833b254e209498d87570e8e09d4139855311221af42078a7d0bc63e62007c053000602f400d812501b601541548edb04250036000801b000602f4029800b0bd2128c26b800d0ff60abc00980530bd20034007810d024a047c2d980cf0b76149c048865301f6051c09987f901fe044c0ef856b07f6116c9cd817b02fa0662007c00b0002014c00d80bd00061fec15784a309ae003c009d40d0545003e00580010b4a1ee408f8125025a068c030865f0a0618e406c80df01ba033c0478081048e)) (q (ReplayFast.packedGroup 3 0xc05e801b000e014c00484a309ae03140c2800d0546003c0098149089e00440ea8a8111e62bb457381f91a7a35bc1d492a712a2084c3a3808905510046029800d0546003c00980090946004408640138002014c00580bd092e001c00d81850946135c06282af05ee5a7c05193751592117422f841708322adc448931a8023006c05e800300a6054c0a480670072066c283852705522d7c24985d11dfe084a007c10d00a6002402b81d50b0e003415185b3001e0abc01c85bb0165003e0058001003602f40038053030a128c26b80c52d3e48ec56483c91b3e006426882a8801b002c0008003017a006c0038053030a) (q (ReplayFast.packedGroup 2 0x405e80030016006c02984a309ae031400687fb055e003c00482a3000a075454092c715dd001600080530016000c00380bd00360024151800f001a1fec15784a309ae03143fc82131eee23cc76f82a903f22b240028d9f1f450026000800b001e003407c8008801f00343dc800901c20432006c00b0002) (ReplayFast.packedGroup 0 0x756))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474016 : (runProg 6 (evenMask 217) (s2474016,get4 s2474016 0) p2474016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  intro h58 h59 h115 h116 h122 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474016 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u116 (R u115 Z2680 115) 116),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,Z3505,Z845,Z845⟩,⟨Z1483,Z4037,Z1483,Z1483⟩,(R u121 Z2093 121)⟩,⟨⟨(R u71 Z313 71),Z2800,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1034,Z3708,Z1034,Z1034⟩,⟨Z1587,Z4106,Z1587,Z1587⟩,Z2242⟩,⟨⟨Z519,(R u116 Z3095 116),Z519,Z519⟩,⟨Z1193,Z3886,Z1193,Z1193⟩,Z1733,Z2339⟩,⟨⟨(R u70 Z670 70),Z3303,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1383,Z3970,Z1383,Z1383⟩,(R u6 Z1912 6),Z2456⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2716,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z886,Z3564,Z886,Z886⟩,⟨Z1505,Z4054,Z1505,Z1505⟩,(R Z2143 u58 58)⟩,⟨⟨(R u65 Z396 65),Z2836,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z3761,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1622,Z4124,Z1622,Z1622⟩,Z2264⟩,⟨⟨Z566,(R (R Z3180 u58 58) u61 61),Z566,Z566⟩,⟨(R u121 Z1252 121),Z3915,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1783,Z2361⟩,⟨⟨(R u71 Z714 71),Z3320,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1405,Z3986,Z1405,Z1405⟩,(R u70 Z1949 70),Z2474⟩⟩,⟨⟨⟨Z187,Z2753,Z187,Z187⟩,⟨(R u115 Z933 115),Z3614,(R u115 Z933 115),(R u115 Z933 115)⟩,⟨Z1525,Z4072,Z1525,Z1525⟩,Z2198⟩,⟨⟨Z434,(R Z2884 u52 52),Z434,Z434⟩,⟨(R u70 Z1103 70),Z3817,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨(R u1 Z1644 1),Z4143,(R u1 Z1644 1),(R u1 Z1644 1)⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z596,(R Z3209 u122 122),Z596,Z596⟩,⟨Z1307,Z3935,Z1307,Z1307⟩,(R u116 Z1833 116),Z2381⟩,⟨⟨Z755,Z3382,Z755,Z755⟩,⟨Z1421,Z4002,Z1421,Z1421⟩,(R u71 Z1991 71),(R u121 (R u115 Z2525 115) 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2778,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u116 Z986 116),Z3652,(R u116 Z986 116),(R u116 Z986 116)⟩,⟨Z1547,(R Z4089 u127 127),Z1547,Z1547⟩,Z2225⟩,⟨⟨Z471,(R u121 Z2940 121),Z471,Z471⟩,⟨(R u71 Z1153 71),Z3864,(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨Z1698,Z4165,Z1698,Z1698⟩,Z2320⟩,⟨⟨(R Z631 u69 69),Z3271,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1360,Z3952,Z1360,Z1360⟩,Z1880,Z2415⟩,⟨⟨Z790,Z3436,Z790,Z790⟩,⟨Z1459,Z4020,Z1459,Z1459⟩,Z2028,Z2586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u116 Z2684 116),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z3512,Z856,Z856⟩,⟨Z1487,Z4041,Z1487,Z1487⟩,(R u121 Z2102 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2805,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1041,Z3715,Z1041,Z1041⟩,⟨Z1608,Z4111,Z1608,Z1608⟩,Z2252⟩,⟨⟨Z526,(R (R Z3101 u122 122) u123 123),Z526,Z526⟩,⟨Z1200,Z3902,Z1200,Z1200⟩,Z1743,Z2343⟩,⟨⟨(R u70 Z677 70),Z3307,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1387,Z3974,Z1387,Z1387⟩,(R u6 Z1920 6),Z2460⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2729,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z895,Z3570,Z895,Z895⟩,⟨Z1510,Z4059,Z1510,Z1510⟩,Z2154⟩,⟨⟨(R u65 Z405 65),(R u115 Z2845 115),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z3775,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1626,Z4129,Z1626,Z1626⟩,Z2268⟩,⟨⟨Z574,Z3187,Z574,Z574⟩,⟨(R u121 Z1260 121),Z3920,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1794,Z2366⟩,⟨⟨(R u71 Z723 71),Z3331,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1409,Z3990,Z1409,Z1409⟩,Z1958,Z2478⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2757,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u115 Z942 115),Z3618,(R u115 Z942 115),(R u115 Z942 115)⟩,⟨Z1530,(R Z4076 u127 127),Z1530,Z1530⟩,Z2205⟩,⟨⟨Z446,(R u116 Z2891 116),Z446,Z446⟩,⟨(R u7 Z1116 7),Z3827,(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨(R u65 Z1670 65),Z4148,(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2303⟩,⟨⟨Z609,(R u59 Z3228 59),Z609,Z609⟩,⟨(R Z1318 u122 122),Z3940,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u116 Z1839 116),Z2386⟩,⟨⟨Z763,Z3388,Z763,Z763⟩,⟨Z1427,Z4008,Z1427,Z1427⟩,(R u71 Z1999 71),(R u121 Z2532 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2782,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u116 Z993 116),Z3658,(R u116 Z993 116),(R u116 Z993 116)⟩,⟨Z1561,Z4093,Z1561,Z1561⟩,Z2229⟩,⟨⟨Z475,(R u121 Z2944 121),Z475,Z475⟩,⟨Z1163,Z3874,Z1163,Z1163⟩,Z1705,Z2326⟩,⟨⟨(R u6 Z642 6),Z3275,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1371 u123 123),Z3956,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1886,(R Z2431 u127 127)⟩,⟨⟨(R u1 Z804 1),Z3446,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1466,Z4024,Z1466,Z1466⟩,Z2039,(R u116 (R u115 Z2626 115) 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u116 Z2690 116),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z3519,Z868,Z868⟩,⟨Z1492,Z4046,Z1492,Z1492⟩,(R u121 Z2109 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2810,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1051 u69 69),Z3739,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1612,Z4115,Z1612,Z1612⟩,Z2256⟩,⟨⟨Z550,(R u121 Z3148 121),Z550,Z550⟩,⟨Z1210,Z3907,Z1210,Z1210⟩,Z1747,Z2351⟩,⟨⟨(R u7 Z691 7),(R Z3311 u127 127),(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1391,(R Z3978 u127 127),Z1391,Z1391⟩,(R u6 Z1925 6),Z2464⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2736,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,Z3594,Z899,Z899⟩,⟨Z1514,Z4063,Z1514,Z1514⟩,(R Z2164 u122 122)⟩,⟨⟨(R u65 Z412 65),Z2863,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1089 70),Z3782,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1632,Z4133,Z1632,Z1632⟩,Z2274⟩,⟨⟨Z578,Z3194,Z578,Z578⟩,⟨Z1286,Z3925,Z1286,Z1286⟩,Z1817,Z2371⟩,⟨⟨(R u71 Z730 71),Z3339,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1413,Z3994,Z1413,Z1413⟩,(R u7 Z1971 7),Z2484⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2764,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z963,Z3625,Z963,Z963⟩,⟨Z1535,Z4080,Z1535,Z1535⟩,Z2214⟩,⟨⟨Z454,(R u116 Z2898 116),Z454,Z454⟩,⟨(R u7 Z1129 7),Z3831,(R u7 Z1129 7),(R u7 Z1129 7)⟩,⟨(R u65 Z1679 65),(R Z4152 u127 127),(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2307⟩,⟨⟨Z616,(R Z3235 u61 61),Z616,Z616⟩,⟨Z1322,Z3944,Z1322,Z1322⟩,Z1857,Z2392⟩,⟨⟨Z775,Z3415,Z775,Z775⟩,⟨Z1442,Z4012,Z1442,Z1442⟩,(R u71 Z2004 71),(R (R (R Z2563 u49 49) u52 52) u58 58)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2786,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1006,Z3670,Z1006,Z1006⟩,⟨Z1566,Z4098,Z1566,Z1566⟩,Z2234⟩,⟨⟨Z500,(R u59 (R u57 Z3003 57) 59),Z500,Z500⟩,⟨Z1174,Z3878,Z1174,Z1174⟩,Z1718,Z2330⟩,⟨⟨(R u6 Z650 6),Z3279,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1375,Z3960,Z1375,Z1375⟩,Z1895,Z2435⟩,⟨⟨(R u65 Z826 65),Z3470,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1475,Z4029,Z1475,Z1475⟩,Z2049,(R u115 Z2639 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2700,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z3545,Z876,Z876⟩,⟨Z1497,Z4050,Z1497,Z1497⟩,(R (R Z2138 u41 41) u58 58)⟩,⟨⟨(R u1 Z370 1),Z2821,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z3756,Z1057,Z1057⟩,⟨Z1617,Z4120,Z1617,Z1617⟩,Z2260⟩,⟨⟨Z556,Z3158,Z556,Z556⟩,⟨Z1215,Z3911,Z1215,Z1215⟩,(R u115 Z1775 115),Z2357⟩,⟨⟨(R u7 Z701 7),(R Z3315 u127 127),(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1395,Z3982,Z1395,Z1395⟩,(R u70 Z1941 70),Z2468⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2749,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z925,Z3602,Z925,Z925⟩,⟨Z1519,Z4067,Z1519,Z1519⟩,(R Z2168 u122 122)⟩,⟨⟨Z425,Z2879,Z425,Z425⟩,⟨(R u70 Z1097 70),Z3805,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1637,Z4138,Z1637,Z1637⟩,Z2280⟩,⟨⟨Z586,Z3204,Z586,Z586⟩,⟨(R (R Z1294 u25 25) u58 58),Z3931,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R Z1824 u52 52),Z2377⟩,⟨⟨Z746,Z3375,Z746,Z746⟩,⟨Z1417,Z3998,Z1417,Z1417⟩,(R u7 Z1977 7),(R u121 (R u115 Z2516 115) 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2768,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z975 u52 52),Z3642,(R Z975 u52 52),(R Z975 u52 52)⟩,⟨Z1540,Z4085,Z1540,Z1540⟩,(R Z2221 u123 123)⟩,⟨⟨Z463,(R u116 Z2903 116),Z463,Z463⟩,⟨(R u71 Z1146 71),Z3860,(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨Z1687,(R Z4161 u127 127),Z1687,Z1687⟩,Z2313⟩,⟨⟨Z625,Z3267,Z625,Z625⟩,⟨Z1353,Z3948,Z1353,Z1353⟩,(R Z1874 u5 5),Z2409⟩,⟨⟨Z784,Z3427,Z784,Z784⟩,⟨(R (R Z1453 u25 25) u61 61),Z4016,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2019,Z2573⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2793,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1025 u5 5),Z3689,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨(R Z1583 u127 127),Z4102,(R Z1583 u127 127),(R Z1583 u127 127)⟩,Z2238⟩,⟨⟨Z507,Z3052,Z507,Z507⟩,⟨Z1184,Z3882,Z1184,Z1184⟩,Z1724,Z2334⟩,⟨⟨(R u70 Z661 70),Z3283,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1379,Z3964,Z1379,Z1379⟩,(R Z1903 u69 69),Z2444⟩,⟨⟨(R u65 Z834 65),Z3491,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1479,Z4033,Z1479,Z1479⟩,Z2060,(R u116 (R u115 Z2676 115) 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u116 (R u115 Z2681 115) 116),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,Z3508,Z847,Z847⟩,⟨Z1484,Z4038,Z1484,Z1484⟩,(R u121 Z2096 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2801,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,Z3710,Z1035,Z1035⟩,⟨Z1601,Z4108,Z1601,Z1601⟩,Z2243⟩,⟨⟨Z521,(R u116 Z3096 116),Z521,Z521⟩,⟨Z1194,Z3896,Z1194,Z1194⟩,Z1736,Z2340⟩,⟨⟨(R u70 Z673 70),Z3304,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1384,Z3971,Z1384,Z1384⟩,(R u6 Z1914 6),Z2457⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z2721 u49 49) u61 61),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z889,Z3566,Z889,Z889⟩,⟨Z1506,Z4055,Z1506,Z1506⟩,Z2145⟩,⟨⟨(R u65 Z399 65),(R u115 Z2838 115),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),Z3762,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1623,Z4125,Z1623,Z1623⟩,Z2265⟩,⟨⟨Z569,(R (R Z3181 u58 58) u61 61),Z569,Z569⟩,⟨(R u121 Z1255 121),Z3916,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u115 Z1784 115),Z2362⟩,⟨⟨(R u71 Z717 71),Z3321,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1406,Z3987,Z1406,Z1406⟩,(R u70 Z1950 70),Z2475⟩⟩,⟨⟨⟨Z188,Z2754,Z188,Z188⟩,⟨Z935,Z3615,Z935,Z935⟩,⟨Z1526,Z4073,Z1526,Z1526⟩,Z2200⟩,⟨⟨Z437,(R Z2885 u52 52),Z437,Z437⟩,⟨Z1105,Z3818,Z1105,Z1105⟩,⟨(R u1 Z1647 1),Z4144,(R u1 Z1647 1),(R u1 Z1647 1)⟩,(R Z2300 u61 61)⟩,⟨⟨Z599,(R Z3210 u122 122),Z599,Z599⟩,⟨Z1309,Z3936,Z1309,Z1309⟩,(R u116 Z1835 116),Z2382⟩,⟨⟨Z758,Z3384,Z758,Z758⟩,⟨Z1422,Z4005,Z1422,Z1422⟩,(R u71 Z1993 71),(R u121 (R u115 Z2528 115) 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2779,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u116 Z987 116),Z3653,(R u116 Z987 116),(R u116 Z987 116)⟩,⟨Z1549,Z4090,Z1549,Z1549⟩,Z2226⟩,⟨⟨Z472,(R u121 Z2941 121),Z472,Z472⟩,⟨(R u71 Z1155 71),Z3866,(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨Z1699,(R Z4166 u127 127),Z1699,Z1699⟩,Z2323⟩,⟨⟨Z633,Z3272,Z633,Z633⟩,⟨Z1362,Z3953,Z1362,Z1362⟩,Z1881,Z2419⟩,⟨⟨Z792,Z3437,Z792,Z792⟩,⟨Z1460,Z4021,Z1460,Z1460⟩,Z2033,(R Z2592 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u116 Z2686 116),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z3514,Z858,Z858⟩,⟨Z1488,Z4043,Z1488,Z1488⟩,(R u121 Z2104 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2806,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1043,Z3733,Z1043,Z1043⟩,⟨Z1609,(R Z4112 u127 127),Z1609,Z1609⟩,Z2253⟩,⟨⟨Z527,(R u121 Z3136 121),Z527,Z527⟩,⟨Z1202,Z3904,Z1202,Z1202⟩,Z1744,Z2345⟩,⟨⟨(R u70 Z679 70),Z3308,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1388,Z3975,Z1388,Z1388⟩,(R u6 Z1921 6),Z2461⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2730,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z3589,Z896,Z896⟩,⟨Z1511,Z4060,Z1511,Z1511⟩,Z2156⟩,⟨⟨(R u65 Z408 65),(R Z2856 u127 127),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1077 6),Z3776,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1627,Z4130,Z1627,Z1627⟩,Z2270⟩,⟨⟨Z575,Z3188,Z575,Z575⟩,⟨(R u121 Z1261 121),Z3921,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1799,Z2367⟩,⟨⟨(R u71 Z726 71),Z3333,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1410,Z3991,Z1410,Z1410⟩,(R u7 Z1962 7),Z2479⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2758,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z945,Z3619,Z945,Z945⟩,⟨Z1531,Z4077,Z1531,Z1531⟩,Z2207⟩,⟨⟨Z450,(R u116 Z2892 116),Z450,Z450⟩,⟨(R u7 Z1118 7),Z3828,(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨(R u65 Z1673 65),Z4149,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2304⟩,⟨⟨Z610,(R u59 Z3229 59),Z610,Z610⟩,⟨(R Z1319 u122 122),Z3941,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u116 Z1841 116),Z2388⟩,⟨⟨Z769,Z3390,Z769,Z769⟩,⟨Z1428,Z4009,Z1428,Z1428⟩,(R u71 Z2000 71),Z2541⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2783,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u116 Z995 116),Z3660,(R u116 Z995 116),(R u116 Z995 116)⟩,⟨Z1562,Z4094,Z1562,Z1562⟩,Z2230⟩,⟨⟨Z478,(R (R (R u121 Z2945 121) u122 122) u123 123),Z478,Z478⟩,⟨Z1168,Z3875,Z1168,Z1168⟩,Z1707,Z2327⟩,⟨⟨(R u6 Z644 6),Z3276,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1372 u123 123),Z3957,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z1889,(R Z2432 u127 127)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3456,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1468,Z4025,Z1468,Z1468⟩,Z2042,(R u116 (R u115 Z2627 115) 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u116 Z2691 116),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z870,Z3524,Z870,Z870⟩,⟨Z1493,(R Z4047 u127 127),Z1493,Z1493⟩,Z2112⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2814,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1053 u69 69),Z3741,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1613,Z4116,Z1613,Z1613⟩,Z2257⟩,⟨⟨Z551,(R u121 Z3149 121),Z551,Z551⟩,⟨Z1212,Z3908,Z1212,Z1212⟩,Z1748,Z2353⟩,⟨⟨(R u7 Z695 7),(R Z3312 u127 127),(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1392,Z3979,Z1392,Z1392⟩,(R u70 Z1935 70),Z2465⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2745,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z900,Z3595,Z900,Z900⟩,⟨Z1516,Z4064,Z1516,Z1516⟩,Z2165⟩,⟨⟨Z417,Z2867,Z417,Z417⟩,⟨(R u70 Z1091 70),Z3783,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1634,Z4135,Z1634,Z1634⟩,Z2275⟩,⟨⟨Z579,Z3198,Z579,Z579⟩,⟨(R (R Z1291 u25 25) u58 58),Z3926,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R Z1820 u52 52),Z2372⟩,⟨⟨(R u71 Z732 71),Z3341,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1414,Z3995,Z1414,Z1414⟩,(R u7 Z1973 7),Z2485⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2765,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z968,Z3632,Z968,Z968⟩,⟨Z1536,Z4081,Z1536,Z1536⟩,(R Z2217 u123 123)⟩,⟨⟨Z457,Z2899,Z457,Z457⟩,⟨(R u71 Z1139 71),Z3832,(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨(R u65 Z1682 65),Z4158,(R u65 Z1682 65),(R u65 Z1682 65)⟩,Z2309⟩,⟨⟨Z618,Z3264,Z618,Z618⟩,⟨Z1349,Z3945,Z1349,Z1349⟩,Z1860,Z2394⟩,⟨⟨Z777,Z3417,Z777,Z777⟩,⟨(R (R Z1450 u25 25) u61 61),(R Z4013 u127 127),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2005,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2787,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1013,Z3682,Z1013,Z1013⟩,⟨Z1571,Z4099,Z1571,Z1571⟩,Z2235⟩,⟨⟨Z503,(R u59 (R u57 Z3011 57) 59),Z503,Z503⟩,⟨Z1176,Z3879,Z1176,Z1176⟩,Z1720,Z2331⟩,⟨⟨(R u6 Z651 6),Z3280,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1376,Z3961,Z1376,Z1376⟩,(R Z1900 u69 69),Z2436⟩,⟨⟨(R u65 Z828 65),Z3472,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1476,Z4030,Z1476,Z1476⟩,Z2051,(R (R u115 Z2646 115) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2703,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z3546,Z878,Z878⟩,⟨Z1499,Z4051,Z1499,Z1499⟩,(R (R Z2140 u41 41) u58 58)⟩,⟨⟨(R u1 Z373 1),(R Z2829 u51 51),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1060 6),Z3758,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1618,Z4121,Z1618,Z1618⟩,Z2261⟩,⟨⟨Z557,Z3173,Z557,Z557⟩,⟨(R u121 Z1246 121),Z3912,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1777,Z2358⟩,⟨⟨(R u7 Z704 7),Z3317,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1402,Z3983,Z1402,Z1402⟩,(R u70 Z1944 70),Z2470⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2750,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z926,Z3603,Z926,Z926⟩,⟨Z1520,Z4068,Z1520,Z1520⟩,(R Z2169 u122 122)⟩,⟨⟨Z428,(R Z2880 u52 52),Z428,Z428⟩,⟨(R u70 Z1099 70),Z3806,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1638,(R Z4139 u127 127),Z1638,Z1638⟩,Z2285⟩,⟨⟨Z587,(R Z3205 u122 122),Z587,Z587⟩,⟨(R Z1295 u58 58),Z3932,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1825 u52 52),Z2378⟩,⟨⟨Z749,Z3376,Z749,Z749⟩,⟨Z1418,Z3999,Z1418,Z1418⟩,(R u7 Z1978 7),(R u121 Z2519 121)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2770,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z976 u52 52),Z3644,(R Z976 u52 52),(R Z976 u52 52)⟩,⟨Z1541,Z4086,Z1541,Z1541⟩,(R Z2222 u123 123)⟩,⟨⟨Z466,(R u116 Z2904 116),Z466,Z466⟩,⟨(R u71 Z1148 71),Z3861,(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨Z1693,Z4162,Z1693,Z1693⟩,Z2315⟩,⟨⟨(R Z627 u69 69),Z3268,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1354,Z3949,Z1354,Z1354⟩,(R Z1875 u5 5),Z2410⟩,⟨⟨Z786,Z3432,Z786,Z786⟩,⟨(R (R Z1454 u25 25) u61 61),Z4017,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2022,(R u116 Z2579 116)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2794,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1027 u5 5),Z3690,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R Z1584 u127 127),Z4103,(R Z1584 u127 127),(R Z1584 u127 127)⟩,Z2239⟩,⟨⟨Z510,(R u59 Z3058 59),Z510,Z510⟩,⟨Z1186,Z3883,Z1186,Z1186⟩,Z1725,Z2335⟩,⟨⟨(R u70 Z664 70),Z3284,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1380,Z3965,Z1380,Z1380⟩,(R Z1904 u69 69),Z2448⟩,⟨⟨(R u65 Z835 65),Z3495,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1480,Z4034,Z1480,Z1480⟩,Z2061,(R u116 (R u115 Z2677 115) 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u116 (R u115 Z2682 115) 116),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z849,Z3509,Z849,Z849⟩,⟨Z1485,Z4039,Z1485,Z1485⟩,(R u121 Z2098 121)⟩,⟨⟨Z315,Z2802,Z315,Z315⟩,⟨Z1037,Z3712,Z1037,Z1037⟩,⟨Z1603,Z4109,Z1603,Z1603⟩,Z2250⟩,⟨⟨Z522,Z3097,Z522,Z522⟩,⟨Z1196,Z3900,Z1196,Z1196⟩,Z1741,Z2341⟩,⟨⟨(R u70 Z674 70),Z3305,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1385,Z3972,Z1385,Z1385⟩,(R u6 Z1915 6),Z2458⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z2722 u49 49) u61 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z892,Z3568,Z892,Z892⟩,⟨Z1508,Z4056,Z1508,Z1508⟩,Z2150⟩,⟨⟨(R u65 Z402 65),(R u115 Z2839 115),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1073 6),Z3763,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨Z1624,Z4127,Z1624,Z1624⟩,Z2266⟩,⟨⟨Z572,(R (R Z3183 u58 58) u61 61),Z572,Z572⟩,⟨(R u121 Z1257 121),Z3917,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u115 Z1786 115),Z2363⟩,⟨⟨(R u71 Z720 71),Z3327,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1407,Z3988,Z1407,Z1407⟩,(R u70 Z1951 70),Z2476⟩⟩,⟨⟨⟨Z189,Z2755,Z189,Z189⟩,⟨(R u115 Z937 115),Z3616,(R u115 Z937 115),(R u115 Z937 115)⟩,⟨Z1528,Z4074,Z1528,Z1528⟩,Z2201⟩,⟨⟨Z440,(R u116 Z2886 116),Z440,Z440⟩,⟨Z1110,Z3823,Z1110,Z1110⟩,⟨(R u1 Z1653 1),Z4145,(R u1 Z1653 1),(R u1 Z1653 1)⟩,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R Z601 u5 5),(R u59 Z3216 59),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1312,(R Z3937 u127 127),Z1312,Z1312⟩,Z1836,Z2383⟩,⟨⟨Z760,Z3385,Z760,Z760⟩,⟨Z1425,Z4006,Z1425,Z1425⟩,(R u71 Z1994 71),(R u121 (R u115 Z2529 115) 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2780,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u116 Z990 116),Z3654,(R u116 Z990 116),(R u116 Z990 116)⟩,⟨Z1550,Z4091,Z1550,Z1550⟩,Z2227⟩,⟨⟨Z473,(R u121 Z2942 121),Z473,Z473⟩,⟨(R u71 Z1156 71),Z3868,(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨Z1701,(R Z4167 u127 127),Z1701,Z1701⟩,Z2324⟩,⟨⟨(R u6 Z638 6),Z3273,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1365,Z3954,Z1365,Z1365⟩,Z1883,Z2421⟩,⟨⟨(R u1 Z795 1),Z3439,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1462,Z4022,Z1462,Z1462⟩,Z2034,(R u116 (R u115 Z2623 115) 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u116 Z2687 116),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,Z3515,Z860,Z860⟩,⟨Z1490,Z4044,Z1490,Z1490⟩,(R u121 Z2106 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2808,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1045,Z3735,Z1045,Z1045⟩,⟨Z1610,Z4113,Z1610,Z1610⟩,Z2254⟩,⟨⟨Z542,(R u121 Z3137 121),Z542,Z542⟩,⟨Z1204,Z3905,Z1204,Z1204⟩,Z1745,Z2346⟩,⟨⟨Z686,Z3309,Z686,Z686⟩,⟨Z1389,Z3976,Z1389,Z1389⟩,(R u6 Z1923 6),Z2462⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2733,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z897,Z3591,Z897,Z897⟩,⟨Z1512,Z4061,Z1512,Z1512⟩,Z2158⟩,⟨⟨(R u65 Z409 65),Z2859,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1079,Z3778,Z1079,Z1079⟩,⟨Z1629,(R Z4131 u127 127),Z1629,Z1629⟩,Z2271⟩,⟨⟨Z576,Z3192,Z576,Z576⟩,⟨Z1263,Z3922,Z1263,Z1263⟩,Z1810,Z2368⟩,⟨⟨(R u71 Z727 71),Z3335,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1411,Z3992,Z1411,Z1411⟩,(R u7 Z1965 7),Z2482⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2759,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z3620,Z951,Z951⟩,⟨Z1533,Z4078,Z1533,Z1533⟩,Z2209⟩,⟨⟨Z451,(R u116 Z2896 116),Z451,Z451⟩,⟨(R u7 Z1124 7),Z3829,(R u7 Z1124 7),(R u7 Z1124 7)⟩,⟨(R u65 Z1675 65),Z4150,(R u65 Z1675 65),(R u65 Z1675 65)⟩,Z2305⟩,⟨⟨Z612,(R u59 Z3230 59),Z612,Z612⟩,⟨(R Z1320 u122 122),Z3942,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1847,Z2389⟩,⟨⟨Z771,Z3401,Z771,Z771⟩,⟨Z1430,Z4010,Z1430,Z1430⟩,(R u71 Z2002 71),Z2560⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2784,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z3661,Z998,Z998⟩,⟨Z1563,Z4095,Z1563,Z1563⟩,Z2232⟩,⟨⟨Z481,(R u59 (R u57 Z3000 57) 59),Z481,Z481⟩,⟨Z1170,Z3876,Z1170,Z1170⟩,Z1710,Z2328⟩,⟨⟨(R u6 Z647 6),Z3277,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1373 u123 123),Z3958,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1890,(R Z2433 u127 127)⟩,⟨⟨(R u65 Z821 65),Z3467,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1470,Z4027,Z1470,Z1470⟩,Z2045,(R u116 (R u115 Z2630 115) 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u116 Z2693 116),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3531,Z873,Z873⟩,⟨Z1494,Z4048,Z1494,Z1494⟩,Z2117⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2815,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1054 u69 69),Z3746,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1614,Z4118,Z1614,Z1614⟩,Z2258⟩,⟨⟨Z552,(R u121 Z3150 121),Z552,Z552⟩,⟨Z1213,Z3909,Z1213,Z1213⟩,(R Z1770 u51 51),Z2354⟩,⟨⟨(R u7 Z697 7),(R Z3313 u127 127),(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1393,Z3980,Z1393,Z1393⟩,(R u70 Z1938 70),Z2466⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2747,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z923 u51 51),Z3596,(R Z923 u51 51),(R Z923 u51 51)⟩,⟨Z1517,Z4065,Z1517,Z1517⟩,(R Z2166 u122 122)⟩,⟨⟨Z421,Z2868,Z421,Z421⟩,⟨(R u70 Z1093 70),Z3801,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1635,Z4136,Z1635,Z1635⟩,Z2276⟩,⟨⟨Z580,Z3199,Z580,Z580⟩,⟨(R (R Z1292 u25 25) u58 58),Z3929,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R Z1822 u52 52),Z2374⟩,⟨⟨Z739,Z3372,Z739,Z739⟩,⟨Z1415,Z3996,Z1415,Z1415⟩,(R u7 Z1974 7),Z2486⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2766,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z973 u52 52),Z3635,(R Z973 u52 52),(R Z973 u52 52)⟩,⟨Z1537,Z4082,Z1537,Z1537⟩,(R Z2219 u123 123)⟩,⟨⟨Z459,Z2901,Z459,Z459⟩,⟨(R u71 Z1142 71),Z3854,(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨(R u65 Z1684 65),Z4159,(R u65 Z1684 65),(R u65 Z1684 65)⟩,Z2310⟩,⟨⟨Z619,Z3265,Z619,Z619⟩,⟨Z1350,Z3946,Z1350,Z1350⟩,Z1866,Z2396⟩,⟨⟨Z778,Z3422,Z778,Z778⟩,⟨(R (R Z1451 u25 25) u61 61),(R Z4014 u127 127),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2011,(R (R Z2567 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2788,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1019,Z3683,Z1019,Z1019⟩,⟨Z1572,Z4100,Z1572,Z1572⟩,Z2236⟩,⟨⟨Z504,(R u59 (R u57 Z3012 57) 59),Z504,Z504⟩,⟨Z1178,Z3880,Z1178,Z1178⟩,Z1721,Z2332⟩,⟨⟨(R u6 Z653 6),Z3281,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1377,Z3962,Z1377,Z1377⟩,(R Z1901 u69 69),Z2437⟩,⟨⟨(R u65 Z830 65),Z3479,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1477,(R Z4031 u127 127),Z1477,Z1477⟩,Z2054,(R u116 (R u115 Z2674 115) 116)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2704,Z35,Z35⟩,⟨Z880,Z3550,Z880,Z880⟩,⟨Z1500,Z4052,Z1500,Z1500⟩,(R (R Z2141 u41 41) u58 58)⟩,⟨⟨(R u1 Z379 1),(R u115 Z2833 115),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z3759,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1619,(R Z4122 u127 127),Z1619,Z1619⟩,Z2262⟩,⟨⟨Z560,Z3178,Z560,Z560⟩,⟨(R u121 Z1249 121),Z3913,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u115 Z1778 115),Z2359⟩,⟨⟨(R u7 Z706 7),Z3318,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1403,Z3984,Z1403,Z1403⟩,(R u70 Z1946 70),Z2471⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2751,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u115 Z928 115),Z3606,(R u115 Z928 115),(R u115 Z928 115)⟩,⟨Z1522,Z4069,Z1522,Z1522⟩,Z2170⟩,⟨⟨Z431,(R Z2881 u52 52),Z431,Z431⟩,⟨(R u70 Z1100 70),Z3808,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1639,Z4140,Z1639,Z1639⟩,Z2291⟩,⟨⟨Z590,(R Z3206 u122 122),Z590,Z590⟩,⟨Z1300,Z3933,Z1300,Z1300⟩,Z1826,Z2379⟩,⟨⟨Z751,Z3378,Z751,Z751⟩,⟨Z1419,Z4000,Z1419,Z1419⟩,Z1979,(R u121 Z2522 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2771,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z977 u52 52),Z3645,(R Z977 u52 52),(R Z977 u52 52)⟩,⟨Z1543,Z4087,Z1543,Z1543⟩,Z2223⟩,⟨⟨Z468,Z2909,Z468,Z468⟩,⟨(R u71 Z1150 71),Z3862,(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨Z1695,Z4163,Z1695,Z1695⟩,Z2317⟩,⟨⟨(R Z628 u69 69),Z3269,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1356,Z3950,Z1356,Z1356⟩,(R Z1877 u5 5),Z2412⟩,⟨⟨Z787,Z3433,Z787,Z787⟩,⟨Z1457,Z4018,Z1457,Z1457⟩,Z2023,(R u116 Z2580 116)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2796,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1031,Z3696,Z1031,Z1031⟩,⟨(R Z1585 u127 127),Z4104,(R Z1585 u127 127),(R Z1585 u127 127)⟩,Z2240⟩,⟨⟨Z512,(R u59 Z3059 59),Z512,Z512⟩,⟨Z1187,Z3884,Z1187,Z1187⟩,Z1727,Z2336⟩,⟨⟨(R u70 Z667 70),Z3301,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1381,Z3966,Z1381,Z1381⟩,Z1905,Z2449⟩,⟨⟨(R u65 Z837 65),Z3498,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1481,Z4035,Z1481,Z1481⟩,Z2062,(R u116 (R u115 Z2678 115) 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u116 (R u115 Z2683 115) 116),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z3510,Z854,Z854⟩,⟨Z1486,Z4040,Z1486,Z1486⟩,(R u121 Z2100 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2804,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1039,Z3713,Z1039,Z1039⟩,⟨Z1607,Z4110,Z1607,Z1607⟩,Z2251⟩,⟨⟨Z525,(R u116 Z3098 116),Z525,Z525⟩,⟨Z1198,Z3901,Z1198,Z1198⟩,Z1742,Z2342⟩,⟨⟨(R u70 Z676 70),Z3306,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1386,Z3973,Z1386,Z1386⟩,(R u6 Z1918 6),Z2459⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2726 u49 49) u61 61),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z894,Z3569,Z894,Z894⟩,⟨Z1509,Z4058,Z1509,Z1509⟩,Z2152⟩,⟨⟨(R u65 Z403 65),(R u115 Z2844 115),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1074 6),Z3764,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1625,Z4128,Z1625,Z1625⟩,Z2267⟩,⟨⟨Z573,Z3186,Z573,Z573⟩,⟨(R u121 Z1258 121),Z3918,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u115 Z1789 115),Z2365⟩,⟨⟨(R u71 Z721 71),Z3328,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1408,Z3989,Z1408,Z1408⟩,Z1952,Z2477⟩⟩,⟨⟨⟨Z190,Z2756,Z190,Z190⟩,⟨(R u115 Z939 115),Z3617,(R u115 Z939 115),(R u115 Z939 115)⟩,⟨Z1529,Z4075,Z1529,Z1529⟩,Z2203⟩,⟨⟨Z443,(R u116 Z2890 116),Z443,Z443⟩,⟨(R u7 Z1113 7),Z3826,(R u7 Z1113 7),(R u7 Z1113 7)⟩,⟨(R (R Z1661 u41 41) u49 49),(R Z4146 u127 127),(R (R Z1661 u41 41) u49 49),(R (R Z1661 u41 41) u49 49)⟩,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R Z602 u5 5),(R u59 Z3217 59),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1317 u122 122),(R Z3938 u127 127),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u116 Z1837 116),Z2385⟩,⟨⟨Z761,Z3386,Z761,Z761⟩,⟨Z1426,Z4007,Z1426,Z1426⟩,(R u71 Z1997 71),(R u121 Z2531 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2781,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u116 Z992 116),Z3656,(R u116 Z992 116),(R u116 Z992 116)⟩,⟨Z1555,Z4092,Z1555,Z1555⟩,Z2228⟩,⟨⟨Z474,(R u121 Z2943 121),Z474,Z474⟩,⟨Z1158,Z3873,Z1158,Z1158⟩,Z1704,Z2325⟩,⟨⟨(R u6 Z641 6),Z3274,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1370 u123 123),Z3955,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1884,(R Z2429 u127 127)⟩,⟨⟨(R u1 Z798 1),Z3441,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1465,Z4023,Z1465,Z1465⟩,Z2035,(R u116 (R u115 Z2624 115) 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u116 Z2688 116),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z3517,Z863,Z863⟩,⟨Z1491,Z4045,Z1491,Z1491⟩,(R u121 Z2107 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2809,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1048,Z3737,Z1048,Z1048⟩,⟨Z1611,Z4114,Z1611,Z1611⟩,Z2255⟩,⟨⟨Z544,(R u121 Z3138 121),Z544,Z544⟩,⟨Z1207,Z3906,Z1207,Z1207⟩,Z1746,Z2348⟩,⟨⟨(R u7 Z688 7),Z3310,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1390,(R Z3977 u127 127),Z1390,Z1390⟩,(R u6 Z1924 6),Z2463⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2735,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z3593,Z898,Z898⟩,⟨Z1513,(R Z4062 u127 127),Z1513,Z1513⟩,Z2161⟩,⟨⟨(R u65 Z411 65),Z2862,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1086 70),Z3780,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1630,Z4132,Z1630,Z1630⟩,Z2273⟩,⟨⟨Z577,Z3193,Z577,Z577⟩,⟨Z1269,Z3924,Z1269,Z1269⟩,Z1812,Z2369⟩,⟨⟨(R u71 Z729 71),Z3337,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1412,Z3993,Z1412,Z1412⟩,(R u7 Z1967 7),Z2483⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2760,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z962,Z3623,Z962,Z962⟩,⟨Z1534,Z4079,Z1534,Z1534⟩,Z2211⟩,⟨⟨Z453,(R u116 Z2897 116),Z453,Z453⟩,⟨(R u7 Z1127 7),Z3830,(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨(R u65 Z1676 65),Z4151,(R u65 Z1676 65),(R u65 Z1676 65)⟩,Z2306⟩,⟨⟨Z613,Z3231,Z613,Z613⟩,⟨(R Z1321 u122 122),Z3943,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1852,Z2390⟩,⟨⟨Z772,Z3403,Z772,Z772⟩,⟨Z1436,Z4011,Z1436,Z1436⟩,(R u71 Z2003 71),(R (R (R Z2562 u49 49) u52 52) u58 58)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2785,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3663,Z1004,Z1004⟩,⟨Z1565,Z4097,Z1565,Z1565⟩,Z2233⟩,⟨⟨Z498,(R u59 (R u57 Z3002 57) 59),Z498,Z498⟩,⟨Z1172,Z3877,Z1172,Z1172⟩,Z1716,Z2329⟩,⟨⟨(R u6 Z648 6),Z3278,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1374 u123 123),Z3959,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z1892,(R Z2434 u127 127)⟩,⟨⟨(R u65 Z824 65),Z3469,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1471,Z4028,Z1471,Z1471⟩,Z2048,(R u115 Z2636 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u116 Z2699 116),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z3534,Z875,Z875⟩,⟨Z1496,Z4049,Z1496,Z1496⟩,Z2135⟩,⟨⟨Z368,Z2820,Z368,Z368⟩,⟨(R Z1056 u69 69),Z3749,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1616,Z4119,Z1616,Z1616⟩,Z2259⟩,⟨⟨Z553,(R Z3155 u127 127),Z553,Z553⟩,⟨Z1214,Z3910,Z1214,Z1214⟩,(R Z1772 u51 51),Z2356⟩,⟨⟨(R u7 Z700 7),(R Z3314 u127 127),(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1394,Z3981,Z1394,Z1394⟩,(R u70 Z1940 70),Z2467⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2748,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z924 u51 51),Z3598,(R Z924 u51 51),(R Z924 u51 51)⟩,⟨Z1518,Z4066,Z1518,Z1518⟩,(R Z2167 u122 122)⟩,⟨⟨Z424,Z2869,Z424,Z424⟩,⟨(R u70 Z1095 70),Z3803,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1636,Z4137,Z1636,Z1636⟩,Z2278⟩,⟨⟨Z584,Z3200,Z584,Z584⟩,⟨(R (R Z1293 u25 25) u58 58),Z3930,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R Z1823 u52 52),Z2376⟩,⟨⟨Z745,Z3373,Z745,Z745⟩,⟨Z1416,Z3997,Z1416,Z1416⟩,(R u7 Z1976 7),Z2487⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2767,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z974 u52 52),Z3641,(R Z974 u52 52),(R Z974 u52 52)⟩,⟨Z1538,Z4083,Z1538,Z1538⟩,(R Z2220 u123 123)⟩,⟨⟨Z460,(R u116 Z2902 116),Z460,Z460⟩,⟨(R u71 Z1144 71),Z3859,(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨(R u65 Z1685 65),Z4160,(R u65 Z1685 65),(R u65 Z1685 65)⟩,Z2311⟩,⟨⟨Z622,Z3266,Z622,Z622⟩,⟨Z1351,Z3947,Z1351,Z1351⟩,Z1869,Z2398⟩,⟨⟨Z781,Z3424,Z781,Z781⟩,⟨(R Z1452 u61 61),Z4015,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2016,(R u116 Z2570 116)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2790,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1022,Z3688,Z1022,Z1022⟩,⟨(R Z1582 u127 127),(R Z4101 u127 127),(R Z1582 u127 127),(R Z1582 u127 127)⟩,Z2237⟩,⟨⟨Z506,(R u59 (R u57 Z3015 57) 59),Z506,Z506⟩,⟨Z1181,Z3881,Z1181,Z1181⟩,Z1722,Z2333⟩,⟨⟨Z656,Z3282,Z656,Z656⟩,⟨Z1378,Z3963,Z1378,Z1378⟩,(R Z1902 u69 69),Z2440⟩,⟨⟨(R u65 Z832 65),Z3481,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1478,Z4032,Z1478,Z1478⟩,Z2059,(R u116 (R u115 Z2675 115) 116)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2710,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3563,Z882,Z882⟩,⟨Z1502,Z4053,Z1502,Z1502⟩,(R (R Z2142 u41 41) u58 58)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z2835,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1067 6),Z3760,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1620,Z4123,Z1620,Z1620⟩,Z2263⟩,⟨⟨Z565,(R (R Z3179 u58 58) u61 61),Z565,Z565⟩,⟨(R u121 Z1251 121),Z3914,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u115 Z1780 115),Z2360⟩,⟨⟨Z709,Z3319,Z709,Z709⟩,⟨Z1404,Z3985,Z1404,Z1404⟩,(R u70 Z1947 70),Z2473⟩⟩,⟨⟨⟨Z161,Z2752,Z161,Z161⟩,⟨Z929,Z3613,Z929,Z929⟩,⟨Z1523,Z4070,Z1523,Z1523⟩,Z2188⟩,⟨⟨Z433,(R Z2882 u52 52),Z433,Z433⟩,⟨(R u70 Z1102 70),Z3816,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1640,Z4142,Z1640,Z1640⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z592,(R Z3207 u122 122),Z592,Z592⟩,⟨Z1301,Z3934,Z1301,Z1301⟩,(R u116 Z1828 116),Z2380⟩,⟨⟨Z752,Z3380,Z752,Z752⟩,⟨Z1420,Z4001,Z1420,Z1420⟩,(R u71 Z1988 71),(R u121 Z2523 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2776,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u116 Z981 116),Z3651,(R u116 Z981 116),(R u116 Z981 116)⟩,⟨Z1544,Z4088,Z1544,Z1544⟩,Z2224⟩,⟨⟨Z469,(R u121 Z2939 121),Z469,Z469⟩,⟨(R u71 Z1152 71),Z3863,(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨Z1696,(R Z4164 u127 127),Z1696,Z1696⟩,Z2318⟩,⟨⟨(R Z630 u69 69),Z3270,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1359,Z3951,Z1359,Z1359⟩,Z1879,Z2413⟩,⟨⟨Z789,Z3434,Z789,Z789⟩,⟨Z1458,Z4019,Z1458,Z1458⟩,Z2025,(R u116 Z2583 116)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2797,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1032,Z3707,Z1032,Z1032⟩,⟨(R Z1586 u127 127),Z4105,(R Z1586 u127 127),(R Z1586 u127 127)⟩,Z2241⟩,⟨⟨Z516,(R (R Z3078 u52 52) u58 58),Z516,Z516⟩,⟨Z1191,Z3885,Z1191,Z1191⟩,Z1730,Z2337⟩,⟨⟨(R u70 Z668 70),Z3302,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1382,Z3969,Z1382,Z1382⟩,(R u6 Z1909 6),Z2450⟩,⟨⟨Z840,Z3500,Z840,Z840⟩,⟨Z1482,Z4036,Z1482,Z1482⟩,Z2063,(R u116 (R u115 Z2679 115) 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474016 ok2474016)
