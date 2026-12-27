import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2444370 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 2040037) (lf 286727) (lf 286727)) (node (lf 88858040197222780681601030) (lf 3539325) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216672799) (lf 136904298930377)) (node (node (lf 1187977) (lf 9482770506747171700928) (lf 1187977) (lf 1187977)) (node (lf 3288703019) (lf 17046757502) (lf 3288703019) (lf 3288703019)) (lf 125907571876035) (lf 69825364418591)) (node (node (lf 119309428007061) (lf 3408169) (lf 119309428007061) (lf 119309428007061)) (node (lf 8855234388183685070992) (lf 117659958689846) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13893214411) (lf 13208337187768711561254)) (node (node (lf 12819095707) (lf 3424597) (lf 12819095707) (lf 12819095707)) (node (lf 9150449853405299277976) (lf 138553901154406) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 132505178595529) (lf 9298240007367613317292))) (node (node (node (lf 565253) (lf 8389615707) (lf 565253) (lf 565253)) (node (lf 8486322024707362447494) (lf 12214255621) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200551866527) (lf 121510733373595)) (node (node (lf 3556941843) (lf 3482023) (lf 3556941843) (lf 3556941843)) (node (lf 12684992677) (lf 1867921) (lf 12684992677) (lf 12684992677)) (lf 118210990497987) (lf 140202699612319)) (node (node (lf 120407194837147) (lf 3506485) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464594523139899412) (lf 131953878499386) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315497029) (lf 132506789404901)) (node (node (lf 87046201075363972919820304) (lf 3490139) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1548349) (lf 5839151123) (lf 132507192058031))) (node (node (node (lf 79790579942186610048679940) (lf 69827243532351) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168335525) (lf 16107217008) (lf 101716168335525) (lf 101716168335525)) (lf 11806208975238779502624) (lf 8389402717)) (node (node (lf 47832446984211) (lf 3293455) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702695) (lf 131951596797976) (lf 11879702695) (lf 11879702695)) (lf 48933166964805) (lf 12986944727638820388896)) (node (node (lf 4093911069) (lf 3522875) (lf 4093911069) (lf 4093911069)) (node (lf 104465886920854) (lf 15302459464) (lf 104465886920854) (lf 104465886920854)) (lf 7449747535) (lf 136905372803273)) (node (node (lf 6644080675) (lf 3342691) (lf 6644080675) (lf 6644080675)) (lf 106115557187765) (lf 12617996333166656897094) (lf 62129722695761))) (node (node (node (lf 647175) (lf 141304359002361) (lf 647175) (lf 647175)) (node (lf 32438747504683) (lf 12885426183) (lf 32438747504683) (lf 32438747504683)) (lf 1597507) (lf 1826911)) (node (node (lf 7895918115861830975622) (lf 3244315) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62126769446957) (lf 100067638165556) (lf 62126769446957) (lf 62126769446957)) (lf 119310502125705) (lf 1594330349826490402)) (node (node (lf 1302559) (lf 3227975) (lf 1302559) (lf 1302559)) (node (lf 106115288719529) (lf 16644784218) (lf 106115288719529) (lf 106115288719529)) (lf 16040714439) (lf 68727060930637)) (node (node (lf 125905424130211) (lf 3359091) (lf 125905424130211) (lf 125905424130211)) (lf 1564735) (lf 5973401673) (lf 132506789224625)))) (node (node (node (node (lf 9518817198302440767492) (lf 1876149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100616656707747) (lf 3441023) (lf 100616656707747) (lf 100616656707747)) (lf 106115691405487) (lf 1117015867454570696)) (node (node (lf 1204243) (lf 3162371) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 12080783412) (lf 7315267629) (lf 7315267629)) (lf 8412634141899923931268) (lf 123710025195727)) (node (node (lf 7969822190145161576596) (lf 3195179) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959857203) (lf 126456051843126) (lf 3959857203) (lf 3959857203)) (lf 13893198019) (lf 128108608413863)) (node (node (lf 14966841503) (lf 3359063) (lf 14966841503) (lf 14966841503)) (node (lf 94905178124558541550600218) (lf 139654083887216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 132506252353741) (lf 62129856897071))) (node (node (node (lf 1613957) (lf 8255135803) (lf 1613957) (lf 1613957)) (node (lf 31338833174565) (lf 12885991488) (lf 31338833174565) (lf 31338833174565)) (lf 9371810785588751548590) (lf 999920078253801626)) (node (node (lf 3557007381) (lf 3178761) (lf 3557007381) (lf 3557007381)) (node (lf 1433647) (lf 2031761) (lf 1433647) (lf 1433647)) (lf 127008023060679) (lf 9371954918371161129118)) (node (node (lf 102815008776339) (lf 3424567) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638441930775) (lf 109964048269376) (lf 34638441930775) (lf 34638441930775)) (lf 14832738507) (lf 136905372803303)) (node (node (lf 123708011454623) (lf 3318163) (lf 123708011454623) (lf 123708011454623)) (lf 33539064504349) (lf 6241804309) (lf 16040911055))) (node (node (node (lf 6198790635083801870468) (lf 1720444884831944766) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 17046741118) (lf 101716168319113) (lf 101716168319113)) (lf 141300197744801) (lf 8389369933)) (node (node (lf 84023517546408279781031942) (lf 3162391) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226795) (lf 98967321215016) (lf 12819226795) (lf 12819226795)) (lf 44535120453641) (lf 141302345474265)) (node (node (lf 85837127663781805736280084) (lf 3350935) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 31339772813337) (lf 138551887888456) (lf 31339772813337) (lf 31339772813337)) (lf 6375989319) (lf 8855486620552901755048)) (node (node (lf 3422904355) (lf 3457383) (lf 3422904355) (lf 3422904355)) (lf 103916399665325) (lf 12617996333166656798742) (lf 13577312605488510795824))) (node (node (node (lf 9961593105864873607174) (lf 141304358969585) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1342104577880981547) (lf 14362402902) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 5570617411) (lf 53332690034719)) (node (node (lf 18143619768341) (lf 3211553) (lf 18143619768341) (lf 18143619768341)) (node (lf 91882494649641645491191824) (lf 117659824472116) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128107132035209) (lf 15638241445)) (node (node (lf 6375612447) (lf 3457353) (lf 6375612447) (lf 6375612447)) (node (lf 136901614297257) (lf 126458870415456) (lf 136901614297257) (lf 136901614297257)) (lf 53331750412361) (lf 16980517101)) (node (node (lf 6641602578041397330052) (lf 3506547) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823350956091) (lf 48934106505241) (lf 8892402629997261095088)))) (node (node (node (node (lf 1335443) (lf 17249018041) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 1105925) (lf 127005875314855) (lf 127005875314855)) (lf 106115691372703) (lf 52233044189211)) (node (node (lf 5570224147) (lf 3227907) (lf 5570224147) (lf 5570224147)) (node (lf 90673421238059478307651620) (lf 12885426193) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56629748359235) (lf 140202833862871)) (node (node (lf 1269787) (lf 3457325) (lf 1269787) (lf 1269787)) (node (lf 3959840803) (lf 139650191573046) (lf 3959840803) (lf 3959840803)) (lf 1679437) (lf 1071984270166769830)) (node (node (lf 53328528793625) (lf 3490135) (lf 53328528793625) (lf 53328528793625)) (lf 105016045559963) (lf 8855446076609906966672) (lf 69826438291503))) (node (node (node (lf 319495) (lf 1711436586065559612) (lf 319495) (lf 319495)) (node (lf 31338833158153) (lf 14630469637) (lf 31338833158153) (lf 31338833158153)) (lf 9371806279240076607646) (lf 6510321755)) (node (node (lf 810733704834072708) (lf 3244301) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7449485359) (lf 102264782405656) (lf 7449485359) (lf 7449485359)) (lf 127008023109831) (lf 53332690051105)) (node (node (lf 837756402579759250) (lf 3178809) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437233557518980268054) (lf 15302393920) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15906513101) (lf 136904835915945)) (node (node (lf 123708011454617) (lf 3440993) (lf 123708011454617) (lf 123708011454617)) (lf 35738221977645) (lf 1531274456747098132) (lf 140203773452495))) (node (node (node (lf 368669) (lf 141304358887615) (lf 368669) (lf 368669)) (node (lf 6789194545579406164104) (lf 10201653272) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728417) (lf 123709890977949)) (node (node (lf 100615985504407) (lf 3375385) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040583343) (lf 119858042454056) (lf 16040583343) (lf 16040583343)) (lf 99135754527527676485877828) (lf 9445746397716005191888)) (node (node (lf 14832345243) (lf 3522881) (lf 14832345243) (lf 14832345243)) (node (lf 35737953542185) (lf 15302574166) (lf 35737953542185) (lf 35737953542185)) (lf 14027448523) (lf 15906463915)) (node (node (lf 11476967587) (lf 3309935) (lf 11476967587) (lf 11476967587)) (lf 106115557138605) (lf 122609976533143) (lf 132507192107217))) (node (node (node (lf 1433759) (lf 141304358904001) (lf 1433759) (lf 1433759)) (node (lf 11611234467) (lf 1867783) (lf 11611234467) (lf 11611234467)) (lf 13624713411) (lf 69825498701903)) (node (node (lf 84628054252196339615170568) (lf 3391779) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106114751783081) (lf 126455917625396) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443769480) (lf 1892455)) (node (node (lf 4228112407) (lf 3260747) (lf 4228112407) (lf 4228112407)) (node (lf 136901614280873) (lf 139653010145376) (lf 136901614280873) (lf 136901614280873)) (lf 62127843418185) (lf 15906676941)) (node (node (lf 30239321546787) (lf 3187075) (lf 30239321546787) (lf 30239321546787)) (lf 69823350956079) (lf 53332287234073) (lf 1007715)))) (node (node (node (node (lf 1089541) (lf 141303956185305) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 10201636888) (lf 127005875364007) (lf 127005875364007)) (lf 105015911309487) (lf 104576584825608357357895706)) (node (node (lf 10403094675) (lf 3326211) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 14630469649) (lf 15906218155) (lf 15906218155)) (lf 56630687883331) (lf 122610245099727)) (node (node (lf 10404224882845128286226) (lf 3375413) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339638464533) (lf 119859250413626) (lf 31339638464533) (lf 31339638464533)) (lf 5436448837) (lf 62129454243913)) (node (node (lf 53330676293661) (lf 3277145) (lf 53330676293661) (lf 53330676293661)) (lf 104466222637210) (lf 680003) (lf 16175194319))) (node (node (node (lf 1368199) (lf 17249050845) (lf 1368199) (lf 1368199)) (node (lf 89464347790445215167578120) (lf 1867909) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738356228129) (lf 6241869853)) (node (node (lf 47830433718291) (lf 3162383) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228243495) (lf 119856968712216) (lf 4228243495) (lf 4228243495)) (lf 8486466157489772093574) (lf 12986944728738600517712)) (node (node (lf 1946378261) (lf 3309881) (lf 1946378261) (lf 1946378261)) (node (lf 104465954168998) (lf 138551351017536) (lf 104465954168998) (lf 104465954168998)) (lf 8707854109071898132676) (lf 132506789388457)) (node (node (lf 8265006124671624741008) (lf 3162467) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723839311901) (lf 1761367) (lf 62129856946281))) (node (node (node (lf 1417373) (lf 140754603065534) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123400) (lf 12214255623) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595545760) (lf 1135030266232520908)) (node (node (lf 118208171532435) (lf 3490073) (lf 118208171532435) (lf 118208171532435)) (node (lf 62125695688745) (lf 131952670539816) (lf 62125695688745) (lf 62125695688745)) (lf 114912455614661) (lf 9445746397715736690848)) (node (node (lf 12684861589) (lf 3227973) (lf 12684861589) (lf 12684861589)) (node (lf 11511056563710617518104) (lf 138552827412566) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 13893198023) (lf 130857723052202)) (node (node (lf 29139809902627) (lf 3441009) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401697964) (lf 999917878962077846) (lf 132507191877809))) (node (node (node (lf 139273) (lf 141303956250817) (lf 139273) (lf 139273)) (node (lf 12550791339) (lf 16107233392) (lf 12550791339) (lf 12550791339)) (lf 4899512387) (lf 52232909938719)) (node (node (lf 119307817394327) (lf 3309861) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030833321) (lf 139650057355316) (lf 132503030833321) (lf 132503030833321)) (lf 50033081278531) (lf 61029808365639)) (node (node (lf 10805829783) (lf 3211601) (lf 10805829783) (lf 10805829783)) (node (lf 136902151184537) (lf 16913301628) (lf 136902151184537) (lf 136902151184537)) (lf 101553901283135817486237712) (lf 132507057823949)) (node (node (lf 56628540153895) (lf 3416479) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705591) (lf 123709622509721) (lf 811059))))) (node (node (node (node (node (lf 286739) (lf 2039989) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 3359103) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 96111964126363120197550110) (lf 123709622395033)) (node (node (lf 1319057) (lf 9482770506747171569856) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 10200743953) (lf 3020251173) (lf 3020251173)) (lf 125907840311491) (lf 105784551419033653416149022)) (node (node (lf 101715631349897) (lf 3424553) (lf 101715631349897) (lf 101715631349897)) (node (lf 8855301943827497320592) (lf 119858981978166) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 13758980291) (lf 13208364209916567142438)) (node (node (lf 14966579355) (lf 3473749) (lf 14966579355) (lf 14966579355)) (node (lf 1531963) (lf 139653412798566) (lf 1531963) (lf 1531963)) (lf 132506252353743) (lf 1957999))) (node (node (node (lf 1122437) (lf 8389615675) (lf 1122437) (lf 1122437)) (node (lf 8486322024707295297670) (lf 12214902838) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551833775) (lf 122610245001371)) (node (node (lf 29139004497941) (lf 3514795) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218149) (lf 15435874321) (lf 15906218149) (lf 15906218149)) (lf 127007083520195) (lf 140202699579599)) (node (node (lf 102814874558611) (lf 3522869) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608667668) (lf 16644522042) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315628109) (lf 136904835916005)) (node (node (lf 88521357631641) (lf 3211615) (lf 88521357631641) (lf 88521357631641)) (lf 35738222026805) (lf 6107586627) (lf 140203907735759))) (node (node (node (lf 79791760533807327459983364) (lf 69826438225983) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318121824393) (lf 2031621) (lf 97318121824393) (lf 97318121824393)) (lf 11806208974138999439392) (lf 6510321693)) (node (node (lf 47832447049751) (lf 3326223) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819243183) (lf 16644243480) (lf 12819243183) (lf 12819243183)) (lf 57729259987013) (lf 123710025179297)) (node (node (lf 6241394717) (lf 3277117) (lf 6241394717) (lf 6241394717)) (node (lf 1515577) (lf 126457259802696) (lf 1515577) (lf 1515577)) (lf 5302214727) (lf 136905372803241)) (node (node (lf 2886000675) (lf 3359079) (lf 2886000675) (lf 2886000675)) (lf 106115557187757) (lf 103366625961301253300994070) (lf 62129722695729))) (node (node (node (lf 385055) (lf 141304359002353) (lf 385055) (lf 385055)) (node (lf 32438613270563) (lf 12886007872) (lf 32438613270563) (lf 32438613270563)) (lf 4765294659) (lf 53332690034775)) (node (node (lf 7896026205551489900678) (lf 3277083) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 62126769446953) (lf 102266661453876) (lf 62126769446953) (lf 62126769446953)) (lf 128107132035269) (lf 15906709733)) (node (node (lf 2214846491) (lf 3342663) (lf 2214846491) (lf 2214846491)) (node (lf 106115288719513) (lf 138553095848026) (lf 106115288719513) (lf 106115288719513)) (lf 16040845519) (lf 68727060930605)) (node (node (lf 125905692565667) (lf 3391859) (lf 125905692565667) (lf 125905692565667)) (lf 35738356244535) (lf 5973401625) (lf 141303419117745)))) (node (node (node (node (lf 1204359) (lf 138555109966004) (lf 1204359) (lf 1204359)) (node (lf 127004935774371) (lf 3473791) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405471) (lf 1117012018962432152)) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 4094009381) (lf 12214255633) (lf 4094009381) (lf 4094009381)) (lf 1026932878448541828) (lf 140202833862875)) (node (node (lf 7969822186296669536392) (lf 3244331) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3557187619) (lf 131953610063926) (lf 3557187619) (lf 3557187619)) (lf 14698537163) (lf 131407143297191)) (node (node (lf 8191210140627843104918) (lf 3408215) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94905178115550791936065562) (lf 16913465468) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 132506252353737) (lf 69826572574799))) (node (node (node (lf 1105927) (lf 2072701) (lf 1105927) (lf 1105927)) (node (lf 57727112241189) (lf 13422862408) (lf 57727112241189) (lf 57727112241189)) (lf 9371810785588751548574) (lf 120960977551514)) (node (node (lf 83417800140907063963435012) (lf 3227913) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719403) (lf 92369177608216) (lf 3288719403) (lf 3288719403)) (lf 118211393151171) (lf 9371954918370892693662)) (node (node (lf 120407194820755) (lf 3473719) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339772698647) (lf 117660629778496) (lf 31339772698647) (lf 31339772698647)) (lf 15906480331) (lf 132506789404873)) (node (node (lf 106113677893785) (lf 3342687) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860085) (lf 6241853461) (lf 16040911023))) (node (node (node (lf 7379382255801213173892) (lf 1720444884026638398) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 139271) (lf 128105521160357) (lf 128105521160357)) (lf 106115557171377) (lf 8389369885)) (node (node (lf 87421443301523) (lf 3211543) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 100066832859176) (lf 16040452267) (lf 16040452267)) (lf 48933703852101) (lf 141302345474257)) (node (node (lf 10805813403) (lf 3375425) (lf 10805813403) (lf 10805813403)) (node (lf 35737953558569) (lf 139651399532616) (lf 35737953558569) (lf 35737953558569)) (lf 7449731143) (lf 9150666052579047833768)) (node (node (lf 6644129827) (lf 3195245) (lf 6644129827) (lf 6644129827)) (lf 103916399665309) (lf 12617996332616565440534) (lf 13577312605488242360368))) (node (node (node (lf 1302663) (lf 141304358969569) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 14630469639) (lf 102816082665643) (lf 102816082665643)) (lf 6644359235) (lf 53332690001999)) (node (node (lf 31337759301653) (lf 3244321) (lf 31337759301653) (lf 31337759301653)) (node (lf 91882494649641645356941328) (lf 119858847760436) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 8560262142083443769540) (lf 15906676933)) (node (node (lf 2080595991) (lf 3490121) (lf 2080595991) (lf 2080595991)) (node (lf 136901614297241) (lf 131956428636256) (lf 136901614297241) (lf 136901614297241)) (lf 62127843434569) (lf 16175177933)) (node (node (lf 8412526040113556504708) (lf 3539315) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356211759) (lf 6510288969) (lf 9445818464107209818288)))) (node (node (node (node (lf 1597587) (lf 16712016089) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 1089543) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117047) (lf 51133398278171)) (node (node (lf 5570256915) (lf 3260675) (lf 5570256915) (lf 5570256915)) (node (lf 11879686315) (lf 13422362641) (lf 11879686315) (lf 11879686315)) (lf 47834058006599) (lf 123710025162911)) (node (node (lf 50031738724379) (lf 3178801) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 105565599039546) (lf 1482805) (lf 1482805)) (lf 5436448843) (lf 127558852591782)) (node (node (lf 53330676293663) (lf 3539287) (lf 53330676293663) (lf 53330676293663)) (lf 103916399583387) (lf 8855446076609906933904) (lf 13503521126143398363182))) (node (node (node (lf 581639) (lf 14020088513050138345532) (lf 581639) (lf 581639)) (node (lf 57728185999397) (lf 15033171973) (lf 57728185999397) (lf 57728185999397)) (lf 1581121) (lf 68725987057755)) (node (node (lf 810733705035423876) (lf 3260685) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 3154468903) (lf 105563317338136) (lf 3154468903) (lf 3154468903)) (lf 7896134315035445444742) (lf 53332690018385)) (node (node (lf 981871590655615122) (lf 3211577) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579116744491030) (lf 126456722931776) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14832738501) (lf 128108608430249)) (node (node (lf 7084274890716363292816) (lf 3473761) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738221977629) (lf 1531272257321074708) (lf 140203773452463))) (node (node (node (lf 630813) (lf 141304358756543) (lf 630813) (lf 630813)) (node (lf 8560118009301034123428) (lf 11274616839) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197630113) (lf 139103053766861)) (node (node (lf 118208171548823) (lf 3408153) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 123156577386536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 99135754527523827993837576) (lf 8302034753247350751392)) (node (node (lf 10805813397) (lf 3547567) (lf 10805813397) (lf 10805813397)) (node (lf 35737953542169) (lf 126458199326806) (lf 35737953542169) (lf 35737953542169)) (lf 14027448519) (lf 16040681643)) (node (node (lf 11476983971) (lf 3342703) (lf 11476983971) (lf 11476983971)) (lf 106115557138589) (lf 122060287959238) (lf 141303419363561))) (node (node (node (lf 1695903) (lf 141304358772929) (lf 1695903) (lf 1695903)) (node (lf 12550774955) (lf 1867911) (lf 12550774955) (lf 12550774955)) (lf 13624729795) (lf 69825498701855)) (node (node (lf 84628054252200188107210760) (lf 3178789) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132503030849705) (lf 131953475846196) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443753096) (lf 61029942616163)) (node (node (lf 6375596055) (lf 3342667) (lf 6375596055) (lf 6375596055)) (node (lf 136901614280857) (lf 15436906598) (lf 136901614280857) (lf 136901614280857)) (lf 62128917192781) (lf 15906676909)) (node (node (lf 56627600613411) (lf 3219847) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956063) (lf 12691792317210438467608) (lf 1007699)))) (node (node (node (node (lf 73733) (lf 141303956185273) (lf 73733) (lf 73733)) (node (lf 6715398561535624495238) (lf 11274616837) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 105015911309471) (lf 104576584816600607743361050)) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 15033171985) (lf 11879686309) (lf 11879686309)) (lf 56630687948871) (lf 140202699612375)) (node (node (lf 10404368998033204142098) (lf 3391797) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782372) (lf 123157785346106) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241787981) (lf 62129454243881)) (node (node (lf 53330676293657) (lf 3359067) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844155546) (lf 679955) (lf 16175194287))) (node (node (node (lf 1630343) (lf 141304224653533) (lf 1630343) (lf 1630343)) (node (lf 89464347826474012186542088) (lf 15435874309) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356162593) (lf 68725718605901)) (node (node (lf 30238650343447) (lf 3211535) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449468967) (lf 123155503644696) (lf 7449468967) (lf 7449468967)) (lf 8486466157489704943750) (lf 12986944728738600517664)) (node (node (lf 4093878299) (lf 3359035) (lf 4093878299) (lf 4093878299)) (node (lf 104465954168982) (lf 139650862661696) (lf 104465954168982) (lf 104465954168982)) (lf 1695823) (lf 136904835899593)) (node (node (lf 1335331) (lf 3195235) (lf 1335331) (lf 1335331)) (lf 68723570810925) (lf 52232775720983) (lf 62129856946257))) (node (node (node (lf 1679517) (lf 140754602934462) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034107016) (lf 12214919222) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595480224) (lf 1135030266232520860)) (node (node (lf 118209782145171) (lf 3522841) (lf 118209782145171) (lf 118209782145171)) (node (lf 62126769446959) (lf 16644374568) (lf 62126769446959) (lf 62126769446959)) (lf 128106595147973) (lf 9445746396616225063072)) (node (node (lf 14832345237) (lf 3342661) (lf 14832345237) (lf 14832345237)) (node (lf 106115288719541) (lf 139652339056726) (lf 106115288719541) (lf 106115288719541)) (lf 14966972619) (lf 15839346858)) (node (node (lf 29140078370853) (lf 3457393) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697948) (lf 122060220711062) (lf 141303419347177))) (node (node (node (lf 270353) (lf 141303956119745) (lf 270353) (lf 270353)) (node (lf 12550758563) (lf 2031623) (lf 12550758563) (lf 12550758563)) (lf 5167947843) (lf 69825364451407)) (node (node (lf 101715094462601) (lf 3162407) (lf 101715094462601) (lf 101715094462601)) (node (lf 132504104607917) (lf 102266795671606) (lf 132504104607917) (lf 132504104607917)) (lf 1486230763086635074) (lf 61029808365607)) (node (node (lf 12819112095) (lf 3342673) (lf 12819112095) (lf 12819112095)) (node (lf 136901614182553) (lf 17047519358) (lf 136901614182553) (lf 136901614182553)) (lf 101553901350691461298487312) (lf 132507057823917)) (node (node (lf 56628003266595) (lf 3441021) (lf 56628003266595) (lf 56628003266595)) (lf 69823216705583) (lf 136903762043081) (lf 679987))))) (node (node (node (node (node (lf 548883) (lf 2072805) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 3383707) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 96114251522628260181950494) (lf 136904298930329)) (node (node (lf 1450129) (lf 9482770506746634698944) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 10201735192) (lf 7315234859) (lf 7315234859)) (lf 125907840344261) (lf 105785658228184424664121374)) (node (node (lf 6789122479188201341064) (lf 3457321) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827497287824) (lf 123157516910646) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14698520779) (lf 13208364209366475784230)) (node (node (lf 12819095703) (lf 3490133) (lf 12819095703) (lf 12819095703)) (node (lf 94905178124558541550665770) (lf 16644964464) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 123709085556937) (lf 69826572574823))) (node (node (node (lf 1220741) (lf 8523833435) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 12483338298) (lf 1384489) (lf 1384489)) (lf 140200551833759) (lf 122060556427466)) (node (node (lf 1946361877) (lf 3547567) (lf 1946361877) (lf 1946361877)) (node (lf 15906349229) (lf 16107044881) (lf 15906349229) (lf 15906349229)) (lf 118211393167559) (lf 140202699579551)) (node (node (lf 120407060603027) (lf 3359031) (lf 120407060603027) (lf 120407060603027)) (node (lf 1499191) (lf 138550948364346) (lf 1499191) (lf 1499191)) (lf 14027432139) (lf 128108608659657)) (node (node (lf 106113677910169) (lf 3244383) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311931) (lf 6107586579) (lf 140203907735727))) (node (node (node (lf 79791760605864921497911300) (lf 1720444884832075870) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104984289447) (lf 2031749) (lf 128104984289447) (lf 128104984289447)) (lf 106115691389089) (lf 68725987057741)) (node (node (lf 84022336846697872777953286) (lf 3522835) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040468655) (lf 138548666662936) (lf 16040468655) (lf 16040468655)) (lf 40136939708425) (lf 141302345490641)) (node (node (lf 4093878293) (lf 3162431) (lf 4093878293) (lf 4093878293)) (node (lf 35737953558581) (lf 131954818023496) (lf 35737953558581) (lf 35737953558581)) (lf 6375989323) (lf 132506789159081)) (node (node (lf 3422871587) (lf 3408231) (lf 3422871587) (lf 3422871587)) (lf 106115557187741) (lf 12617996333166656897046) (lf 13577312605488510992464))) (node (node (node (lf 647199) (lf 141304359002337) (lf 647199) (lf 647199)) (node (lf 32438747488291) (lf 13422878792) (lf 32438747488291) (lf 32438747488291)) (lf 5033730115) (lf 53332690034767)) (node (node (lf 7896026205551422750854) (lf 3490077) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 91880723694654925561987088) (lf 105565196386356) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128107668906181) (lf 130307766132933)) (node (node (lf 2214846487) (lf 3408201) (lf 2214846487) (lf 2214846487)) (node (lf 136902151184567) (lf 139652607492186) (lf 136902151184567) (lf 136902151184567)) (lf 1712209) (lf 1639371844329504812)) (node (node (lf 125905692598437) (lf 3424627) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244527) (lf 53332287348809) (lf 9445818464107210014928)))) (node (node (node (node (lf 1335431) (lf 17249018089) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 3506559) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117051) (lf 1117015867454455960)) (node (node (lf 1812111379) (lf 3195139) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 12215001142) (lf 7315234853) (lf 7315234853)) (lf 1026932878649892996) (lf 123710025195679)) (node (node (lf 7969822190145161576584) (lf 3260715) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3557187603) (lf 16644489270) (lf 3557187603) (lf 3557187603)) (lf 14698504387) (lf 130857454854342)) (node (node (lf 1318945) (lf 3424599) (lf 1318945) (lf 1318945)) (node (lf 94905178124557991190806554) (lf 17047683198) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8265082710607389065360) (lf 69826572574767))) (node (node (node (lf 73735) (lf 1711436586065690716) (lf 73735) (lf 73735)) (node (lf 31339370061861) (lf 14362001413) (lf 31339370061861) (lf 31339370061861)) (lf 9371810785588751483038) (lf 122060489179290)) (node (node (lf 86321931657363) (lf 3178765) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719399) (lf 98966247473176) (lf 3288719399) (lf 3288719399)) (lf 127007486173379) (lf 9371950412022486253726)) (node (node (lf 120409073901723) (lf 3506487) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437260579666835947558) (lf 119859653066816) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027432133) (lf 132506789404841)) (node (node (lf 123705863938201) (lf 3375457) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860077) (lf 6241689621) (lf 17114718415))) (node (node (node (lf 7379454313395251101828) (lf 14093884496544365527102) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222793) (lf 1105937) (lf 101716705222793) (lf 101716705222793)) (lf 141300197728441) (lf 123709890977997)) (node (node (lf 100615582834835) (lf 3227927) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226791) (lf 109962437656616) (lf 12819226791) (lf 12819226791)) (lf 48933166948361) (lf 141302345474209)) (node (node (lf 10537361557) (lf 3408193) (lf 10537361557) (lf 10537361557)) (node (lf 35737953558553) (lf 119861129461846) (lf 35737953558553) (lf 35737953558553)) (lf 7449862223) (lf 16040960203)) (node (node (lf 87650737709102135901454371) (lf 3309933) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021037) (lf 122610110881991) (lf 13577312604388730732592))) (node (node (node (lf 1433735) (lf 141304358969537) (lf 1433735) (lf 1433735)) (node (lf 11745468587) (lf 15033171975) (lf 11745468587) (lf 11745468587)) (lf 6644392003) (lf 69825498701911)) (node (node (lf 31338296188951) (lf 3277089) (lf 31338296188951) (lf 31338296188951)) (node (lf 106114751783085) (lf 123157382692916) (lf 106114751783085) (lf 106114751783085)) (lf 8560226109437932765320) (lf 130307497435301)) (node (node (lf 4228112411) (lf 3162443) (lf 4228112411) (lf 4228112411)) (node (lf 136902151184565) (lf 16644833376) (lf 136902151184565) (lf 136902151184565)) (lf 62128917192783) (lf 16175177901)) (node (node (lf 8412526040113757855876) (lf 3252619) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356211743) (lf 6510288921) (lf 9445818464106941382832)))) (node (node (node (node (lf 1597603) (lf 16712016057) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 1089553) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117039) (lf 104576584825608357357961290)) (node (node (lf 82814444134824463330082835) (lf 3285391) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11611234469) (lf 14362001425) (lf 11611234469) (lf 11611234469)) (lf 56630151028807) (lf 140202833862863)) (node (node (lf 50031738740763) (lf 3211569) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538930286629) (lf 109963645616186) (lf 33538930286629) (lf 33538930286629)) (lf 5167996997) (lf 130857387475110)) (node (node (lf 35736342732825) (lf 3178841) (lf 35736342732825) (lf 35736342732825)) (lf 105015911211163) (lf 712787) (lf 16175194343))) (node (node (node (lf 1122439) (lf 1711436585126035516) (lf 1122439) (lf 1122439)) (node (lf 57728186064937) (lf 15033475168) (lf 57728186064937) (lf 57728186064937)) (lf 35738356260897) (lf 53332555816989)) (node (node (lf 1237015) (lf 3293453) (lf 1237015) (lf 1237015)) (node (lf 4228243499) (lf 109961363914776) (lf 4228243499) (lf 4228243499)) (lf 8486430125394151096454) (lf 53332690018337)) (node (node (lf 1286173) (lf 3227961) (lf 1286173) (lf 1286173)) (node (lf 101717107859607) (lf 131954281152576) (lf 101717107859607) (lf 101717107859607)) (lf 15906480325) (lf 136905372803301)) (node (node (lf 8264866511433774596240) (lf 3490145) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723839311925) (lf 1531274456344330260) (lf 9372026984762097385646))) (node (node (node (lf 630829) (lf 140203773386943) (lf 630829) (lf 630829)) (node (lf 8560081976655523119240) (lf 11275395112) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7121298999747529801888) (lf 139103053766813)) (node (node (lf 118209782161559) (lf 3424537) (lf 118209782161559) (lf 118209782161559)) (node (lf 1450033) (lf 15302197288) (lf 1450033) (lf 1450033)) (lf 99135754527527676485877768) (lf 9445746397716005191840)) (node (node (lf 12684894365) (lf 3178821) (lf 12684894365) (lf 12684894365)) (node (lf 31339638497305) (lf 131955757547606) (lf 31339638497305) (lf 31339638497305)) (lf 14966989007) (lf 15973843146)) (node (node (lf 93469629776035) (lf 3375473) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472877) (lf 122060287959190) (lf 132507192074417))) (node (node (node (lf 1695919) (lf 141304224555201) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 15436144742) (lf 102816082649251) (lf 102816082649251)) (lf 111063963566275) (lf 52232909938767)) (node (node (lf 84628054252200188107194376) (lf 3195173) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132504104607919) (lf 16644472884) (lf 132504104607919) (lf 132504104607919)) (lf 1663051) (lf 57731273482311)) (node (node (lf 6375858207) (lf 3490127) (lf 6375858207) (lf 6375858207)) (node (lf 106115288604825) (lf 16107995248) (lf 106115288604825) (lf 106115288604825)) (lf 62128917192777) (lf 16980484301)) (node (node (lf 30239724216359) (lf 3375485) (lf 30239724216359) (lf 30239724216359)) (lf 34638576148527) (lf 123709622509769) (lf 1007667)))) (node (node (node (node (lf 172037) (lf 1153058409375531192) (lf 172037) (lf 172037)) (node (lf 8486285992611741450374) (lf 11275378728) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551866551) (lf 122610379350219)) (node (node (lf 84672462880915) (lf 3416479) (lf 84672462880915) (lf 84672462880915)) (node (lf 12685025453) (lf 15033573472) (lf 12685025453) (lf 12685025453)) (lf 98530627489893313900199942) (lf 122610245099679)) (node (node (lf 87421711769747) (lf 3424565) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464596172608782356) (lf 15302344762) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315529805) (lf 57731273269289)) (node (node (lf 87045020344130017658339344) (lf 3391835) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 103366643761306) (lf 6107619411) (lf 140203907735783))) (node (node (node (lf 1122313) (lf 1153060608667254972) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 15436128358) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11806208975238779568176) (lf 68725718605853)) (node (node (lf 47830836387863) (lf 3244303) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449600047) (lf 15302066200) (lf 7449600047) (lf 7449600047)) (lf 1646665) (lf 12986944728738600452128)) (node (node (lf 6241361947) (lf 3391803) (lf 6241361947) (lf 6241361947)) (node (lf 101167352037526) (lf 117661166649416) (lf 101167352037526) (lf 101167352037526)) (lf 5436465223) (lf 136904835899561)) (node (node (lf 2617548835) (lf 3228003) (lf 2617548835) (lf 2617548835)) (lf 68723570810909) (lf 52232641470535) (lf 62129856946225))) (node (node (node (lf 1679533) (lf 1153061708313116862) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 12482723847) (lf 1400875) (lf 1400875)) (lf 9445602264933327044768) (lf 1135028616763637916)) (node (node (lf 118209782210711) (lf 3162395) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737416605737) (lf 138549740404776) (lf 35737416605737) (lf 35737416605737)) (lf 119311039013063) (lf 6913024067)) (node (node (lf 14832607389) (lf 3162439) (lf 14832607389) (lf 14832607389)) (node (lf 101717107974297) (lf 123159932829786) (lf 101717107974297) (lf 101717107974297)) (lf 16040714443) (lf 15973564586)) (node (node (lf 10773096719422698307588) (lf 3482023) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 9298010295745849426076) (lf 1777753) (lf 141303419347121))) (node (node (node (lf 401425) (lf 141303419248833) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 2031751) (lf 837765199746654370) (lf 837765199746654370)) (lf 5167980613) (lf 69825364451359)) (node (node (lf 119307280507017) (lf 3227943) (lf 119307280507017) (lf 119307280507017)) (node (lf 132504104607913) (lf 105565330604086) (lf 132504104607913) (lf 132504104607913)) (lf 113813212455107) (lf 13208364209916567371846)) (node (node (lf 14966595743) (lf 3375445) (lf 14966595743) (lf 14966595743)) (node (lf 9150449853405433594024) (lf 131956831289446) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 132505178595533) (lf 139104396091597)) (node (node (lf 56628540137507) (lf 3473789) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705567) (lf 119311441666201) (lf 1666398938913718322))))) (node (node (node (node (node (lf 548899) (lf 2072757) (lf 548899) (lf 548899)) (node (lf 96218610196643) (lf 3408255) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405495) (lf 136903761928345)) (node (node (lf 1712273) (lf 9482761497348356702400) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 11274616849) (lf 3288703013) (lf 3288703013)) (lf 918844288368394372) (lf 123710025195735)) (node (node (lf 7969714099905612644488) (lf 3162411) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3691421747) (lf 15302311990) (lf 3691421747) (lf 3691421747)) (lf 120410416439491) (lf 131407277777095)) (node (node (lf 14966579351) (lf 3539285) (lf 14966579351) (lf 14966579351)) (node (lf 94905178124558541550665754) (lf 138554572243056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 132505178579145) (lf 62129856897103))) (node (node (node (lf 1351813) (lf 8523833403) (lf 1351813) (lf 1351813)) (node (lf 26940786663461) (lf 12885426181) (lf 26940786663461) (lf 26940786663461)) (lf 7084410014100092207262) (lf 122060556427418)) (node (node (lf 3556974613) (lf 3383707) (lf 3556974613) (lf 3556974613)) (node (lf 8707709976289488486564) (lf 2031633) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007486189767) (lf 8265145767599913156766)) (node (node (lf 120409073885339) (lf 3408183) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638441930791) (lf 139650460008506) (lf 34638441930791) (lf 34638441930791)) (lf 13758980293) (lf 128108608659625)) (node (node (lf 123705863954585) (lf 3277151) (lf 123705863954585) (lf 123705863954585)) (lf 33539064504365) (lf 5973368853) (lf 17114718439))) (node (node (node (lf 110512261243017) (lf 1720444884832075838) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160359) (lf 16912523388) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744825) (lf 68725987057693)) (node (node (lf 84023517438318590189256710) (lf 3195157) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11745452199) (lf 139648178307096) (lf 11745452199) (lf 11745452199)) (lf 48933703852103) (lf 123710025113761)) (node (node (lf 6241361941) (lf 3277119) (lf 6241361941) (lf 6241361941)) (node (lf 31339772813353) (lf 16644636744) (lf 31339772813353) (lf 31339772813353)) (lf 7449731147) (lf 136904835670185)) (node (node (lf 6644097059) (lf 3424615) (lf 6644097059) (lf 6644097059)) (lf 139101174472891) (lf 12617969311018801217558) (lf 13577312605488510992432))) (node (node (node (lf 647215) (lf 141304359002305) (lf 647215) (lf 647215)) (node (lf 1342097980676988962) (lf 14362001415) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 6644342851) (lf 69825498701915)) (node (node (lf 1253401) (lf 3178785) (lf 1253401) (lf 1253401)) (node (lf 91882494582086001678942224) (lf 109963242962996) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128106595131529) (lf 15638241477)) (node (node (lf 4228128799) (lf 3424585) (lf 4228128799) (lf 4228128799)) (node (lf 101717107875993) (lf 15302656096) (lf 101717107875993) (lf 101717107875993)) (lf 62127843434573) (lf 16175177957)) (node (node (lf 125906229469349) (lf 3473779) (lf 125906229469349) (lf 125906229469349)) (lf 35738356244511) (lf 53332287348761) (lf 9445818464107210014896)))) (node (node (node (node (lf 1597575) (lf 17249018073) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 3539327) (lf 127005338443943) (lf 127005338443943)) (lf 106115691372719) (lf 1794139)) (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 12482723857) (lf 7315365933) (lf 7315365933)) (lf 1630279) (lf 123710025162959)) (node (node (lf 7969822190145161560200) (lf 3309867) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959873587) (lf 138550679928886) (lf 3959873587) (lf 3959873587)) (lf 981897982156300482) (lf 130857454854310)) (node (node (lf 53328528793629) (lf 3473751) (lf 53328528793629) (lf 53328528793629)) (node (lf 105016045559979) (lf 139654889193596) (lf 105016045559979) (lf 105016045559979)) (lf 8855378520966094717072) (lf 69826438291535))) (node (node (node (lf 188423) (lf 1711436586065690684) (lf 188423) (lf 188423)) (node (lf 57727649128485) (lf 14362386518) (lf 57727649128485) (lf 57727649128485)) (lf 9371810785588483047582) (lf 1810525)) (node (node (lf 99516071190675) (lf 3195149) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228259887) (lf 100065759117336) (lf 4228259887) (lf 4228259887)) (lf 127008023044291) (lf 1843297)) (node (node (lf 120409073868947) (lf 3522871) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437260579666835947542) (lf 123158187999296) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14832771277) (lf 136904835915977)) (node (node (lf 123708011454621) (lf 3408225) (lf 123708011454621) (lf 123708011454621)) (lf 68723570860061) (lf 1531274456747098180) (lf 17114718383))) (node (node (node (lf 630801) (lf 141304358887647) (lf 630801) (lf 630801)) (node (lf 128104984289417) (lf 10200743943) (lf 128104984289417) (lf 128104984289417)) (lf 141300197728433) (lf 139103322218715)) (node (node (lf 118207768879251) (lf 3277079) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452263) (lf 117659019165736) (lf 16040452263) (lf 16040452263)) (lf 48933703852041) (lf 123709622460577)) (node (node (lf 12684861595) (lf 3440961) (lf 12684861595) (lf 12684861595)) (node (lf 31339772715033) (lf 123159664394326) (lf 31339772715033) (lf 31339772715033)) (lf 100949364644900102929465414) (lf 16040960171)) (node (node (lf 11208532131) (lf 3285391) (lf 11208532131) (lf 11208532131)) (lf 139100906021021) (lf 122610110881943) (lf 141303419363565))) (node (node (node (lf 1695879) (lf 141304358904033) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 15033491552) (lf 102815948431523) (lf 102815948431523)) (lf 13356277955) (lf 53332690001951)) (node (node (lf 84626873552489231146975240) (lf 3359011) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 132503030849709) (lf 15302295604) (lf 132503030849709) (lf 132503030849709)) (lf 8560262138234951729288) (lf 1062977070777794724)) (node (node (lf 6375596059) (lf 3195211) (lf 6375596059) (lf 6375596059)) (node (lf 101716973658265) (lf 138553498501216) (lf 101716973658265) (lf 101716973658265)) (lf 53331750395977) (lf 16980484325)) (node (node (lf 1368103) (lf 3449251) (lf 1368103) (lf 1368103)) (lf 69823350956087) (lf 5973286937) (lf 9445818463007429755056)))) (node (node (node (node (lf 873787397950718084) (lf 16711884985) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298467) (lf 10200743941) (lf 127005875298467) (lf 127005875298467)) (lf 140200686117023) (lf 104576584825608357357961242)) (node (node (lf 10134659219) (lf 3293443) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 14362484822) (lf 12684992683) (lf 12684992683)) (lf 56630687899719) (lf 140202833862815)) (node (node (lf 50031738707987) (lf 3309873) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538930286613) (lf 117660227125306) (lf 33538930286613) (lf 33538930286613)) (lf 7315497035) (lf 1908841)) (node (node (lf 53328528777241) (lf 3227993) (lf 53328528777241) (lf 53328528777241)) (lf 104466222637226) (lf 745555) (lf 17114734831))) (node (node (node (lf 1237127) (lf 17249050861) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582308) (lf 1867781) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356228145) (lf 8389369947)) (node (node (lf 30238247673875) (lf 3326221) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449468971) (lf 117657945423896) (lf 7449468971) (lf 7449468971)) (lf 8486466154191170060422) (lf 53332555800609)) (node (node (lf 2214830107) (lf 3277113) (lf 2214830107) (lf 2214830107)) (node (lf 105015642742935) (lf 16644571200) (lf 105015642742935) (lf 105015642742935)) (lf 15906611405) (lf 132506789388489)) (node (node (lf 8265006124671624773776) (lf 3514795) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723839311917) (lf 1531274456746983444) (lf 1974385))) (node (node (node (lf 9887797121271134814212) (lf 140754603065566) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118005452542083208) (lf 12080701492) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595545776) (lf 139103322218701)) (node (node (lf 100615985488019) (lf 3473689) (lf 100615985488019) (lf 100615985488019)) (node (lf 62125695688749) (lf 126455112319016) (lf 62125695688749) (lf 62125695688749)) (lf 99135754527527676485861384) (lf 9445746397716005126304)) (node (node (lf 14832378013) (lf 3195205) (lf 14832378013) (lf 14832378013)) (node (lf 35737953443865) (lf 16644751446) (lf 35737953443865) (lf 35737953443865)) (lf 16040730831) (lf 15973843114)) (node (node (lf 1351717) (lf 3408241) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 118761685827734) (lf 141303419363537))) (node (node (node (lf 927837191354318982) (lf 141303956250849) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11745452195) (lf 16107044871) (lf 11745452195) (lf 11745452195)) (lf 1613893) (lf 69825364451415)) (node (node (lf 88520954929289) (lf 3227941) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751766697) (lf 138550545711156) (lf 106114751766697) (lf 106114751766697)) (lf 50032947060803) (lf 57731273482279)) (node (node (lf 10805829787) (lf 3178833) (lf 10805829787) (lf 10805829787)) (node (lf 136902151184553) (lf 2031844) (lf 136902151184553) (lf 136902151184553)) (lf 101553310987325458780586000) (lf 16980484269)) (node (node (lf 56628003282983) (lf 3391869) (lf 56628003282983) (lf 56628003282983)) (lf 34638576148511) (lf 136904298930391) (lf 811091)))) (node (node (node (node (lf 303109) (lf 8523849851) (lf 303109) (lf 303109)) (node (lf 8486322021408760414342) (lf 12080685108) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200551866543) (lf 122610379350171)) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 1867793) (lf 15906250925) (lf 15906250925)) (lf 98531217785703672605851654) (lf 140202699612367)) (node (node (lf 102815008792731) (lf 3473717) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363446580124630417428) (lf 126456320278586) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241755205) (lf 62129453998121)) (node (node (lf 87046200935750735069642768) (lf 3440987) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 104466155389082) (lf 5839151171) (lf 132507192058063))) (node (node (node (lf 40134926082057) (lf 2089087) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678565896) (lf 16107044869) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11806208975238779568160) (lf 6510321741)) (node (node (lf 47832447000599) (lf 3260687) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702699) (lf 126454038577176) (lf 11879702699) (lf 11879702699)) (lf 44535120453701) (lf 12986944728738332016672)) (node (node (lf 2214830101) (lf 3440955) (lf 2214830101) (lf 2214830101)) (node (lf 855785096552431766) (lf 123158724870216) (lf 855785096552431766) (lf 855785096552431766)) (lf 6376005711) (lf 128108474212521)) (node (node (lf 2885984291) (lf 3309923) (lf 2885984291) (lf 2885984291)) (lf 95507501207548606221221916) (lf 52232641470487) (lf 62129856913489))) (node (node (node (lf 918828892453732484) (lf 140203706269886) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 25841543503907) (lf 12483354682) (lf 25841543503907) (lf 25841543503907)) (lf 9445602263833815416992) (lf 1135030266232406172)) (node (node (lf 6715326495144419672198) (lf 3195163) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62125695672361) (lf 139649252048936) (lf 62125695672361) (lf 62125695672361)) (lf 128107668906183) (lf 6913024035)) (node (node (lf 8117414157133615939732) (lf 3211591) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614297269) (lf 15302606938) (lf 136901614297269) (lf 136901614297269)) (lf 14966972615) (lf 1941613)) (node (node (lf 95119098552483) (lf 3506545) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808193998979228) (lf 6510288983) (lf 141303419314385))) (node (node (node (lf 663569) (lf 9482770506747171700960) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 16912539772) (lf 1417261) (lf 1417261)) (lf 11953832472922519257092) (lf 69825364418639)) (node (node (lf 101715094446217) (lf 3309863) (lf 101715094446217) (lf 101715094446217)) (node (lf 7084346957107568115856) (lf 109963377180726) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410416455883) (lf 13208364209916567371814)) (node (node (lf 10671579287) (lf 3391829) (lf 10671579287) (lf 10671579287)) (node (lf 9150418326558640242840) (lf 16644882534) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 123709085573321) (lf 139104396091565)) (node (node (lf 56628540203047) (lf 3506557) (lf 56628540203047) (lf 56628540203047)) (lf 69823216672815) (lf 136903762043033) (lf 2072825))))))
set_option maxRecDepth 524288 in
private def p2444370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c2668c0a70639333e0348793118226a44e84ccd93e225b21edc4710a4e122a1ecc3db00b20f62501c81f106227d44538a03174d1dfe2c4877e99970d84108825887ab0f5c1ea4cc98f42331e10a870e998b0d8419c4cc390ae216c20b8be2993712c464d4cc18a66121a65fc4af197e1c342ed87a10f3e037403b4cbf802a12bc38687130f42086a65ecb670bee2d4265dccbb167e17dc59e4cbb8bf618045a74cb98a66122a65bc7a10fd932d61aa803f01e932ce3338b60996305e40c2845a978319545e04caf8aba15443f64cad8826216a655c375195306c40864ca78c061b62647c4a70e19246e647891a994b1e543864ca38e561c3a650c8251915327e3f782c50fc9227644e89af0d753276104833c92d327744b44c9b8f3e1c3264cc48f0e29325e0f7870e992b20b4649cc0313e930363c28c0c99231e5c5f04c8f93f22402646c66d19170fbc4244c8997ea1702643c9ef1319321632985c0990728144c44c819792211263fc069080622fc4e7894698fb159436b4c7b892e1bf263cc75f18ef09743ab4c458a7e3112612c021003a3092461c9ab113701a444d88c298eb0eac1c34c738b3a198c30b4c7192fe27e44d74c6f88de12d2636c12f073d31ae3bc805e98d31e3c422490393de240a633c89f1061319625485d68eff1de43f7477d8efa1dfa631c41306b5227e44f891c98c3227c4c04c5f880e0cea62ec2110e1d316e20e839898b319b44244c578d4631563d8885698a712a43864c5186860cea627c845189b300c4d64c4b9886234a624c2cd00ed2f265e48a02988f310c4a64c458a822112621c9f91235310634385d48eff1dfc02f48d9936e236261fc69110b530f61d0839898772494502894a91bb27c446e4c399092153442348bb80d2046c45d88df93e6237a226c33b089a0e6261bc5c10a96211261ac78b108930ce17e845c985b008400e8c2c98631a54617c7ad10ad30b62ca85b2920b0e9441848a191422412615c7fd123228144f04c298d32309e285862c984b19042db4c238cc22112610c79d10b127de4fc89f6983f084419e4c1d913a271260dc6610ba90d6e1ad833a98331a742ed4c178f2e215a60ac3690679304e286862c924722944914c1186ee0bf412c4c0f923230364538a03108d0f561ea805e9147228c4c24c0b863e30264c28c07936e2482602c9f912fd300e5028a0298031a6c2ed4bff912a046a5fec633106123f64f688fc97f71e543874bf9870a24ee453893a97ef007c00e831e92d7228c4b54bf5931a27bc5044bf394862fc64008a3697df12a43894961917a24364f68960911f01a445d888f1212099a44ac8e3112a24341334bed86120eac18d49c3940a270a5f1c56117c52fae3d9856100ed2fa613d875c97cf082c398871297cb1e543ae4be385a201da5f0c86910ad2f7e295862a97bb218c42b4bdb818603045ce4bd99576029c5764bd593ba27225d0c11f07310f3e21086a510bd0e461c88ba116dd0e461e7839104f209ec1398a9d14de28d440f882116e22d74286850b0a0a005c03b805f17aa04bc210815d07312f561e7839104f209ec54e8a6f146a207c4108b7116ba14345ea801717af04bc3134bcd817e0cba5e2c5e10b5d2efe0fc832c8ca72f244c443cf872209e41398a9d14de28d41e78bbf16e2207c4128b6f16ba04b409380770eea017c3aa86530ac618925dfc3cf072209e41398a9d14de28d45d08b6f10422d74096812717aa2efc02f862510ab14dc3aa43cf94de2a741e788550c5a2d744128b7110422dbc1cc8421177e215c41b875490ab0f3c1c8827904e62f145ae882510422dc45b78855179a1d5242ac85507312f1654e8a6f146a18ac5ea8b71103e2dbc5e2865500bd0f3e1c88279153a29bc1c983cf16e22e845b7882116ba18b45eac6a10d3e01da5e9c89d12360c725e8c79710b12f26453897c879f0e441c98273153a28d440f882516de2d741e7805f178b194c3154bc18ca6017a1c8c391073a29bc54e8bc116e22f245df875d0eae0e4451a8bc516de20845ae850b00ee2f3e20f839e97932f045b8839108420e7a5e2c3cf0ee92f061c88a9d146a207c5b78bc5073a207c5b783cf17812f163ad8775079e0e721c8ca9d14de28d45e2814f072204b45dc8bbf16e2207c5e08b6f0eea1d6a5dcc7570eba0a94295805e87232f140a78a9d146a2d741c8882117712f1654e8a6f146a2f3c0968127072e2f143ab875d0eea142c5b78077103e2f225e7cb5d10422dbc1cb8bc50eae2f363b78b6697970b340ea4bc9883e2dc25e2c181153a29bc51a82d100ee1eb42ae8b710eb6207c4128b6f16ba049c3ba439196ba20845b7882516e21d6c54e8a350722053c1e6805f0a022f140c18b6d178f218442d4bc596ba20945b88a9d14de01dc5e1c7af0ead2f0654e8a35103e20945b78b5d079a141402f4bbf8f5e1eb403b4bbd91762eee02b88af911e22ba5dcc77516dd2ede4448008976b14343ad4bb381522ec60048057111227c44564baf801225dc4f888888eef281449247758eee1dd402f4bad8a162eae34f862497530f041cc4ba787f2211a5d2c3b5105d2e8e25485d297431ffc5b64b9f8a0e11d241cc83910b52e760fe81ff17370024034888d13e622ea5ccc8bb00d1227e44f89fa972f11c43aa4b9581aa175a5c9c2110e252e465ab85df16d9) (ReplayFast.packedGroup 6 0x15a004c8990011225e44b80089127224c00448919122002265fc00f197d2e760188b9c998700ec6614889803e2222226c41d089934661bd8daa998300ec6be4beb86f636925d3c3631af10ba601d8bea818f00bc063407d80fa0ba2173c07d05cd0bae03e82ea833b01ec0ce41a180f606820cfc07b033d15de4138ba685cb01f417241dd803e0772064c02f0191031601780c4840700c4101420180620802102c03104091276019849c893f00cc24f447f804211fa021c07f0aed006e00d80428083006c020457b80fe15ea2bcc07f0af1011600d8044815700740554cb9903e2e92637c2951b5102160428e0a810f021c6bb45938bfe34622c8c03b18dd00a60148cc08b1f00a465c44bb810e164a25cc03b097512ce01d84b2896f00ec25b44b5807612e2026c03b096900d601a804c8b1b021c2c64305810e1642058c0870b1d009601280b08603021418042ff810a0bfa0d9c0850609020e04181b28373020c0dc4049806a0122025c035009506d604181b497c700ec5f140df806e037a070c03701c1038e01b80e2844300e4110421b8072086a072c03701c9121e0148486816700940594303810a0c0a0f6c02703d906de04181b6843f00e410f42238072088a10ec0390439122e014848a891300a4244448d805212320f5c02703d507a601381e89b2b020c6ca4099804a02621edc02907b538362fb85d291131b7436f800903ba22244f888f29c170a4c1814e0983360d4c21f4e0782ba197c702c05d07bd380e023810c9c0312c438a4dff8dae1b440d8860a9bfb142c3aa4dfb8356117a6fcc5630aaa1fb26fbc7e70aae1fba6fac50b0f521d526f9c3491799313662686be9be3011c0874def8ee21bba6f6c31b123b27bc48e4deb829611626f4c48108e9379e0c183989bcb162436b4de38ed61db402f4de184e60e5a45cc8b900d1377e28087549bbb1a2c42d4ddb8cc2216a6ecc4971b21375e3238dd5877a20c26e9c2bd05760cb26e8c4011b9f19cc4244dcd83ca09cc1534dcb828e0c7245ac057135222d26e4c6771b8f16742e04dc582b61b4a367c6cf0fdd370e3f385310fd9276e4ed89dd136537060be845c9b7f0c1c05f8349066233f42e44dbd93ee262a6ddc645105936e640f882e9b6f1a1c2e94db589523372446c88d001136ce38180b5091e17626d8c27905a522be1728057115e24524acc9ed12b136be15782ad065936b613c839692af27cc4ab498d93de26342e24dab8e8e181c40e4099813205340584da983a207aa6d3c0470209369602386070219368e4108633105936863d3885e9b3f1e0c42f4d9d83fa1b7c37f4d9b8e8e17ec40e4d9984f60e5a6cbc69b10bd36560bb814b036936466c886fc9b271d1c40e4d918fee171a6c7c87d0b161fb26c6c48109dd362e3e3882f1b1327dc4eb4d87873e0e5c0a78bb898d71dec635495d93e225726c2c2110671360e18783f9070d36065d388471aff0fa457e442b842e0d02214c42b00e210a20a0c9fb1362191c41881410d7535562008d278d0221224e4c0bf0bd2171a4e3c7f50ff23554423492b8e06271c4e489ef13ba28244958d27108d35f620d8be28493092c12484f29af7177c6764d798822034419d4d778a6216326bac34b061e35ce1f1832c93c7278c3fe4d71898212fc35c4c49807231226b7c7a5083e21626b6c309060e2bea6b5c4250d4a216a6b4ca7d00ed359e0c285da917327c445c497f8ffa25fc2e04d6580d2031445f89cf119d358e184831a9ac3218442b4ce7903e339a6afc81f1059357663085ae930327bc4c04d5b90c234e26accc870b8123564f788d49aab35545054d57860e334c1a28d5692cf27bc4b34d5793f624a4197492f92a624ba6aacbd50df9354e4378c169aa31e0c3ab4d4f86ea1152685c5e51a1535363ca87e89a97082c3874d49891e17026a3ca0b0f96301e4ee89da930b2614603831c9a8b0fa44234d438f0a125c6a0cc89108934fe05f834d19ea0fbc67e832e9a7b1cdc3f74bdb865e2f6c19648bd917a01a269dc51509f525b64f8896d09f534e63d388569a6f218c60b4d35989a1aea4dac9b7136934ce13d839e9a6318b43a9839e9a5f1e5c4434d2d90460eac418490590462412695c41d10b134a664189ac9a4f1fd41964d258f6a1d52691cc93106134864168d1f9926211268ec6bb1062346e4fb89ae9a33020c04080d506d6043268bc307063510d621a86ba9a2b1e0c422496192c201a2689c5ed19f13446053831e9a1f07e437f4d0d8bd6342e2ba86b8983b07e43fe86ff183a278a684c3ef1916341e1968d05941224a64f789289a0727bc4e34d0181aa0d8c0864cff81aa043267ec991136e24b24bfc98b13f2278a44ec89d12fd26264c48aa899f717846744c85990a33a24c4c8011541229e05f819b0b8a262445389ad0d7533e60cd86ba99ef1e9c42c4cf5817e1712679c97d017e229c4c485c499d733ac18e4cf185c61f1a677c7830fd133b62ca85ae99d7320c48c4ce98b2a16c24a8c2170e292296452895099cf19b44224ce58aea1f32671c0bf124b0f8c19748d1924a281446844c58b8e1314078488d93e622325decbbd00d1338614582870885028e051831c99bf0e8c21f4cdd8e661c32456c8ad00ad336e2ca8cd9814e16c25dbc3e1072d222e4458bb699af125c2e04cd593fe228c2d84cd3876a)) (q (ReplayFast.packedGroup 6 0x300c4fd891d13020fa41fd83f907fa0f8418483ab1ac639f47238bf7063a076405080a714f62a9c5868ac31d622cdc759c3631d313ac623d8a978ce22a5a23dc8b908f62e62052c0a501e911ee456847b11193abe25485da9d5b0a141c54eab8cda3a0a754c5990b362232753c1d304f938461fe8e109837249c503832f109202d460d4ea586f217fc40e8709974e03542ea85d706760cf434c8709081e003410e4c478746311a751c59516b53a8659d83e316213a7e4c28ce89d3b0354632c5fd18c93a6e10b84b11cf13a667248b909d2f19b47248b569d2b2dcc5f78b409d270cbc5864e91870e3a3e08886269d1b20145bb447b8b3211ec2d74e0f865e374c70780c69d17394c5864a97988a1ae22c9ca8d150a164c54b4e898f0a2cca743c37906ca2aba117c7c5045e1f22704c5fb09e5311e0538e09188e0c72742c2710ead3a0e2ca85c49d030e8c0c9843e9cff16544884e7d86120ea473dc0a9063939e6007800b007139de46f890904ce0e2c73ac08d0235135e01f84d69ce7067435e48bb856e22ea738ce6b070d39be36e86df173539b6254872b194939ae4a08a0e9cd3190c31f8bba9c8f0c247234e679cba39965c58e6390022de2730c7850aed397e233847e91af25a446b4c0b814e302c66c4e5d900a1ffc5bb4e5b8b32166c4454e599a1a2b0272bc5750be21ae272ac0d5021133662f68cd88b4b16944484e5381aa1752728c5a31339393e0ce86c08adf15bc35c4e4d95b638bc5c24e4b85c610f2724c0d50675391e1d38e4583b60c6a721c23f047a06f41024e4185c60d5a71fc5a50b4604545cd4e1b8bbe16545048a0d1302321c70d89109c7b1e146278d0c9c77177c2f08b3e9c732fd44224e378c6216c271ac8a5141d38ce187834b065938c61fc8bbe9c5f0b8c1a8843c9c5b0fe41974e2b940e2112714c5610965389e391870c9c4b154c2c64e2387fa0fec5de4e21822e2ec24b0c88d1196031224fc03307f621142a58961093d387e03f807b0d7d38765b38b510cc62d7a70dc9b50b82384c35c49e585c6279270cc47f0012256a4b6c47f12da2552709c46b0a7a16c42d780a1097e14647094e178612267270ac89111c1384e23f895512ba222c36f849e9c230fec6b24e0f919a22f2705c99d140d36ae0ce8da9913223b24b8c19d09f625c44764da591ce06726bfc981133d35f64b784fa9633209c4128b189aef209c5264cfd99fa35dc5ae8677169d35de333866d169933f65b88b5b0cc62d92637c30f06592a06136875894ff2db43198b6094fb1a8c352800e8aab15542af84f094f309ec6c34a758ae615b45de4a7385960b3c0ea4a6f842a1c52534c27b1bc61d5a532cde30ea9298e03a855b0eba27a413e4a5f8e561c3252dc03b006e175a071c18701c5295606f85d6949b29545264a5787d20fe457e4a55909229246bf4a51830604c2526cb1319162bea524c3f91091291e2b187b5148301c43554a3d80de01ac3554a358fa61f6c3aa4a2f9046207c5934a2b830e0382514c7f30fea1714512ccfd06610206040802294472914554805e943f2ae405f8b02943b036c19d4a199042208c58c4a1586020a7c509c2930ead28466968aee940b016c09849f9807600e438a49f38eaa27a43c049f1961a27040e9833893cf07444f349ef960e0dac55e49ed87c60d2c21e49eb8a1a11d24f4c75505321d721abc19b06ae110a4f3c29503d1279618783e3069607e41968c3b0879276e35e89db0f99005e520801693c728bc4f549e1945227a24eeca2313cd273e52389e4939728d44f149c1948a27824dfca4913b926f651589ce9377287c4e549b9943227024d4ca3d137d252651c89bc810b28744dd4079944a26e203bca15135100ae509802a803300644a44027804e31ba01ac2bf0109008e01180348093008c024404b8046012a00dc0790035010603c8040808b01e4022401b805a006a020c02d008101160168044801f003c03b400d801a01da005c00b00ed005e53c801693d729a400b49e994c6005a4f3ca5b002d279653f801693c729bc00b49e194fa005a4eeca81002d273e53280169397295c00b49c194a2005a4dfca75002d26f653980169377295400b49b994be005a4d4ca4d002d01b6036801680d701ac00b403b8076005a01cc039002d00ae01580169293284400b406f80de005a01bc037002d015e4a48056801325240044069935201a244bc9a9112d22ce4e788b29133273c44c4893939e224a4b8c9cf12e123064f688c0912327b4448499793da265a49ac9ed126923de4f688f6919b27b446648ab93da22aa370c9f30dc126de4f989ca92df27cc4b7490993e6242247ac9f311e9231e4f988c691cb27c4472494593e22512483c9f1120d23ee4f888fa919327c4464491193de24424cec9f913c507364fc81cc933727e44ce493d93f224f2478ca0511e122de50288b692a728144cd409592a602524a0c9531281236e4a988da8a9f26dc2a74149936e05224d0c9b7134126464db89908523277414847fd93d61ff24bac9e90ff924464f287fc91e327843fe48ef93ce1ff2370c9bb0dc123964dc86e0918b270437048c1937a1b8245fc9bf0dc1153e4ba854e8523244414841cd91e2073245bc8ef039905264728148812b231404a4069918201a2459c8bf00d1015e45b8056916322c402b48999166) (q (ReplayFast.packedGroup 6 0x44c30b4f0f818a172a64cc1ef19313c360c1862a9ce729d47394f0b833a3c2645988ec9e0f086438a48c984260ce2064c8c90191372e1848dca9dc33b841c54f058e4a314a45dc309063a0e1c1c280a102de22ea6e5c3a91b953c0e2918bba81470c241d480a2988f0c246234c7798ee0e2a780ce8d1715000600082669d672cdc7598ac29c9f29d47274eff8baa0354561404f809e294a77ec3ad105e0a141c24ef987fa0fec5cc4ef1988a152c26a4e2d861e38b2568c3e915112a66292858c95130e940cd843e950f2a24005800f001a26ea529caf514372004577404f809e3b422c9c0e90d75150627b8614809f164c1c18e67145e013c2a08ad3150e294c56886331df634b41fe83f907f60fa44fd89f51302254c6018667108a165c66c86150a8e22e449883588a83013c2c983831cce28bc1a383550a822a645ae8b0516da2aec50d884912e318dc4b84a99870628bc77d8b0316c22ae450d8a6b8c823be24b8cc931a591506766804f06aa0d441a383430b26399c1fd83fd07c20e0c517882b0a26190469689fb13ea27fc4a98c03136a150433388450cce26041fe83e10612165c48886150c2e151c236811312e2177c4008b511d0e392458349718b5e1aec35c851912e115065358a9916062cb455c8a1b0a82177c7248b4c943719847698cfc8a270fec1fe830916c229fc53d8aa70b2e199c69689fb13ea27fc4888953180626d430a8617108a151c2368113113622cc4b988ed09f6067428986bc809f164c1848e6707560e0c517804f15a62a1c50d8a5315a218cc3338efb1a5a0ff41fd89fb13ea24744a98c031ac60c744228da58b2e0284488861503823bc2027c04f1d99356650484971ab1013e2c983831cce28bc0274a319c3e2a5c35d88b9027e3692027c3090756013c77d8a3114d62a643208d2d13ea24ec6018385108e212461c82b70ce62b5a77dc6330cce3be66968ef399262122659c6411a5a27d46018cb31091013e77983e907f60ff418483ab0c8234b44fd89f513fe24744a98c03136a2fdc6b18e7d1c8e0c740ec80a1014e3bd43338597108a1854488854708da013c525c4fb12e6015c5258008809f013c28986bd033a239c45c8ef7900229c277ac80116bd3bce1fd83fd06120eac3208d2d13f627d45b08a4314f62a9c48e89531806199c2cb8d63063a211430a891103b20284778c54708da2e6a0b5c16b011e046a777c1f90e053bb60ba866b17313bae0b68ed692370ad4133423f83b6391c144891b047d021600680849dd300344e04ee793fe26d435d456f8c8a15ba772c1bf0506099a2d0c08b0b421712771c1db06413b860ec82669dbf0fec1fe8309075619c473b8b989dbb358c7238edb83b22ec276cc5a1011e171276bc3091c8e0c7444c808d11c6046a2c9c5931da32e3474cc80116f5164e7338383145e3a642c98ecd9d7a2db2763c30913f627d448e891112760e1c1c281cb04ce01440ed8ebb82363546050832097f30c241d58ad718722824503891d13ee24f473e8e471a5a0e1c3248ecd11ba22b256bc309075622cc45c88e315ae34b441786490c9622b4723828517f2246256bc30913f627d448e893b1d9a0e1a44ac25d1aa1164e30783090756190469689fb13ea247449d8c03070e0e14423884918b20adc33086730ce23b3c2c985dd0bd617b444a8a8714a62b3c56688b311c6174c76684a906862b5c40e87850e822b6244ac9fb0c1e0eac44a834706a23a1c75d8afd1d4b3b4c5954895856e247444a45938c8234b44fa8c03109219c4339884707560c2449d8385056e0e1c4fd891d1302183c6128eb10b262a1c52988b31732238c08d80a9064216c40df8ea88b27260475888490ce219cc3308847056e316448e860f06123b441a3835106aa164c5418a4f1d8d164e2c98ea515fa2c042ff87089dab02a41904ea59d62183c7528ed3152a3b1e4598b9911c63b1a769c5ff1ca53a965308ea514cd3b464248673108e0adc48e860f112b358c7238ecd03b22252767c6710ce6198456d8ec98c8234b44fd891d0c1e0eac76485dd172217b453d8aa715862e6446f8ecd068e3a2a766c3091cfa0c74765c0a102353b263208d2d13f624744c083090756309453d8aa71732237c7588ec7823602a4762c3210b623b0e0ec8ea89d63166c05085b09d330e0c7338a2f1d323ac475e4ec197aa23ba75fc74110393af64008b66986f19fc61b4c898cfe32246344eb19d623ade4008ad49d630fa475c8eb106aa0fe475b85df1d0e3aee2ee87089d6f3ac41aa83430c8234b44fd8981184a3a1c4fa89ff136a27ec643898107f20c2475b866d0b2a171435c85c111e200bc7094eb78e12204c75b4eb18c8234b44ff89b513ea300c4fd8c87123a26041f483fb07f20ff418483ab17ee358c73e8e47063a076405080a71d6217742ef8e870e123ae64008b309d0f200455e47099d0e164c75b880116a21c245834eb19d763ae45488a611d613aee33685950b8a387c0178eb09d733ae42c98ebb10023a945834ebb94ce2a547584eb99506293c7584eb7900220742ff8b509d332b6c5b683e907f60fe41fe83e110560e0c3208d2d13ea27fc60189b51d6a0d0c1aa8a7b154e2cdc5868ac31d323a5c2a0c6bb108a1ae40c6854108b2117445c829d11ce0f7409a819c9d2f0f8474b4eb58c8234b44ff89b513ea) (ReplayFast.packedGroup 6 0x262c73e8d491cee34b47b0c94114013d7e18483ab063a27dc49e8d2d1b9639da63bc3ab104e0c2448c89231276300c5008849108a34b441783ad0f061e2c3af8761148629ec5538e23027a31da72ac3631ca93d7645189749eb70b6c21e4eb383621b52725c35319a1136e1f48e4a8913136c23784889a8f209c5cc8ef91a8d235e2f08b4889af1c7c05383551cfa3acc0d0857108fa32d446b84d69187230c34140a3807e165405383550612260446a891d122216cc078831f0146391c23e846701723b6a7acc4730ab212ca71ac3511c693d5e4bb80429eab1a4c3478e789ea7209c1fd8f518f1a211a7a7c1b106c611624b5c96b12413d3623e84d09e9706c42fc8d009e933d0c5c28e35166d3b56019802f0b8d0ea618483a91da93d1e7298afc9e8b17e47294e35904e0fa47258e3510913d0e1a88b369e83394c5954e4b8746392a79fc0a70b653cf63e583a105aa115279dc5f51745393659b83a31c993cc637e87f70b813c267988f091435351e3c682d91a8d3ce632086b8875b0eb479bc763105d164e64389811d0603a467442bb941228344c08c87136a33a42c98e82847b0ac415d823c80fb22e445e891311fa390c03e8289075a20ba11dc23d04760a1c03e49d393a61e4a6a3cd47108d3cd606285c49e633c2457a4f2b8bfa394a78dc1f918dd3c5e36f81f30dfd3c260278ed09de3346c35e4ee79dce34b2771c9b50d793b8635c81690d813b7e2b985210f893b1e04580c69d4b0abc11e4e699e12067a72fc1cb04cd393e48e831c9b4b02a423e8e228a270ff41fd88b912ee19243258e231e3e1d8c16f871f00861f22027c04f1d7a144a6a4c3090756098c1fc86490c96388c1d385ab014238447414a91916a243c1d583091dc129ae1d588271232248c6018a01108a34b4417878b0c92192c3b18e2294c31d843e24a2787f60ff44138f32809f144c0278eb68b4f16546a4423193ee249a027cee30a26013c11888271df60eac1848f2b144e198433986710cda190469689fb13ea27dc4948c03108e29845188a83152a169c2ff8347183529860178031149e299c1998ed314b128c618489f512760e1415b838713f6247478e806911662e6448788e31d8e166c754811b03b23b52513c82714d51ace44f8d2c84630eac413830907c20ff41fd83e90462295c5138a9114c2190469689fb13ea27fc4c0891d180626d41318ab30d662a5c77c8ec5146219843368ea48d670dac2ef8e491655098e1aa8cd084630fe443c82310cc219b479586410b4e098c5278a591da6299a2d3ca8315163b4c54a426387f21984333866d1cd20c241d58d2d13f6247478e89f5127627f46038981108619c41fd83fd104e3be445e88df1b4a397c05080a902360e2c2d3876305be098c3e48ea911221acc48884670b5d169e1848d2d13ea24ec41383ab07fa02a43388ef911be199c050811b07160fec45988ed13f6247478e89ff136a0fa476f8e4f0396169c4884e6996162b047698b549cbf3c741908233045a076475485b10d661f2c7974da586120eac333882717da0c747238e7d1e351efe44f831c84630eac7958eeb13fe26d478b8da5046218cc77b882713ea300c422830913f6247478e89ff136a254c1f483fb07fa165c31a89110c2a39a4798846d00aa35f477c42319dee3bac4ff89b51e2e209c4fa8c03108a24ec4fd891d12060fa41fd83f907fa0eac184823100a201540ed83a70c8228c405085df0bd6397c77c889b117a3c2c46f897b115623f435e811b003615e41c5878505be1efc13182050471397e3c5878f16162b045a28b551d3a2df2118ceeb13fe26d478b882713ea300c4228309075627ec48e8f1d12ce26043208f3500a602a41908233046207647788e5f1e623be272fc98112ae3aa44888e5f0b693bc641385eb1de216c47548ef89e6b209c42283090756247478e83e907f60ff4734cf311cd23cba6d2ceeb13fe26d478b882713ea300c4228309075627ec48e8f1d12a624ec1fd83fd17da0c7472381d91dee3cd43198da49e2f190478b4f3587560c2448e831d0152209c422830907560fec1fe8f311e6739dc77c4f318f163cbe4008b749e5b12543814f2b87560c241aa8eeb1e5327ec793c91d19a13bae3208d2c9dc32fb47758ee09e4b167c2e04f23800602341d382669e4308b43e54f1f85be1d8c3e34f1d803a007c1904f1b83b23b7a78ccc870b953c5e03f807b0d79127e413884907fa292424f8e110b953c466968d1b0d7129d603f8a749e1b22d44e687649e030144184813f026e3b841904c4786a6311a771c5131d9f1ffc7314ec98b2a1702739c0d7067539a65cc88b31cd223b47394ec38bf62e8a75ac95313593ace1aa80a31c8e2eea74bc3e91c5f0e8c7174cb387d221221d3c309074e3b8a441cf0d0c49144e413804f1e0220ac441843315b62db4659834306aa0d1c5868e9716c2144c77d4e9796da190469689ff136a27d4601893b13f624744c083ab104e0c2474b8849108e0e1c1c28c390cc219cc15b8ec89d2f2b0c5538a7b14862db4413830907c20ff41fd8e971d6628c454b83210b623b0c77c4cb396da2b6c1d5882706123ad465986411a5a27d449d8c03070e0e144238849056e3b3a75ac8271d6918d631a8f109b531aec35c8165033a15cc6d44f158bca15d468581430d7d3c4e1fc8bcc9e23)))) (q (q (ReplayFast.packedGroup 6 0x2a7a460c827075620bc3b08d2d075a2fc477b83fb09ae388c3c588451412281c48e893d0c6e2a423dec3ab1a5a209c41783ad09ae1d841fd8d4914d61e2c5488e6b1089135e1fd83f907fa209c1848dcb027a247c48c88a11276300c1c588450f0a1e2c3de87b909ae099c487890b1eda01a226bc1d9038608da235c29d060108ce73383ab104e3c242358b85148629ec55382330bba135c625897106aa2b0c30185f9168e2d5c340867f04cb39342ca83ab104e0c2469683ad0c96192444c88b11776238c5cc8f531412281c6438911127a0e141c38265023605ac00285c7092e2302625c4d7154e29ec52183ab061219dc7388b5713f617e448e8a2784c62b0a4b8c4d7154e29ec5218e5509ae2a9c53d8a4307560c24696864b0c92288c48c826315ae2b0c34085f916ad135e2ee8aa714f6290c357884309ae25c41aa8ac30c0617e45a38b570e3e19fc7b289fb13fa26046038f1f0a2633b46d28ce8913f02a471144d787d20fec1fe85dd154e29ec52186af0cf619dc77c88b916ae239c2fa85f9168e2b0c26b889f1ec925c65538a7b07560c244b889fb13ea247449d8bed063a391c0ec82631cfa2b0c2fc8b570cfe289a4b8c3e907fa17745538a7b14860eac41383090d5e34b441783ad0ec23d94325867f11322d5c47685f50bf206845a38ac3111f029c1318c4b196908ce3308971111e0d541a38ac3161a08cc33b8e1084672e141a38b0d06aa2b0c5538a7b0cc20eac4138e5316ae1a0433f82331c9b27d46018a31108d08ce7a18355158606c45538a7b14860eac41383091a5a20bc1d6862f0ec21b4c2b2864b11322eec4718b991a8e3d4c1198a09140e247449e83211d960e1a447c971170a2a9c53d8a430756209c1848e4d0cf619f473889fb13ea247449d8c0317da391c1c28f5303b2223a738c67d0cf60eac41383091a5a0eb4308863b0c7a0e1c5dd89411732283c7a94e4d970a2a9c53d8a431c9a395651189f49c9b2e145538a7b14860eac41383091a5a20bc3b0864b1446252c48c8e4d063a098c04f8ac303622b5c0b7868102e60e1c5ab893f1caa24a47494ad78756209c1848bf91dae39c47a94a238756209c184893b18060e1c7a98c3902de2b5a4b8cb850cc20fe4586897106aa2b0c77f89fb1ca624745ab8677170a0d545618eff13ea24ec4fe8c0713f60fa459b81b107f22c344218aa714f6290c33083ab104e0c247298b570cfe3ccc2ca88f1144608d43b087631e43388c1d482331e41288e2ca8a7b154e3be45b0898107f60ff452188270d5e159436986510c9a288c13f8f491ed30fec1fe88b912ee3be41848e23008602a42f08ec49e93237c18480530a3216d40508e770236072c1c542358f8a08d43e44f33954e29ec52186af0a253bfe4138d2d075a0fe45868aa714f6290c3308d490cfe38467298b5692e32e145538a7b14860eac41383091c222464491893b140234b441783ad0ec23bfc5b0867b12e13bfe31783f9161a0fec5538a7b148a290c33088270c963524456867f120e2d5c62085d30c4a189c06d8473022200dc1c581bb04cd38461f48b3707f22c341d5830917da0c740ec809f1c2227d477f86771edd3bfe49d8309063a027c72383e9166e0fe458683fb07fa2a9c53d882704c639f456181b11caa2d5c33f8f329c23391c1fc8b0d154e29ec52186610756209c1848d2d105e372c3b08e230cfe2d5c1318efe89ef0e1444a884688d7399c1d5882706123c247a4846b0bba2e145218a7b154e13dc4248a09140e247464389f7127a34b441783ad070a0e1c3b0813d177622b446588dd1ee60d541a38ac30bf22d5c7b48c7782d63a0a27bcaa714f6290c2ee84f706aa2b0c30185f9168e2d5c4c6c595074e28245038c8713ee17042498f64874f29ac2ca83f9104e21143c2878b074e3d9405089fb1c22263227bcc7707560c2427b826316ae17e45614f6b8a463c32235ce670756209c1848f09170a11ac4248a09140e247464389f7127a3c74696882f075a0e141c3862f0ebe1d8412e8111027a2a9c45687570eb62374483855d0c6e2d840b586270d0e2d5c2ca89111ed6172a7b9c13d06120eac78e8bed03b22a9c45689071ee3099c31b80631dad11ae1d5882706120f841fc8f7106860d545218aa914f62a9c5868ac3067606c405a80d516ae29ac2ca849f1412281c643891113ee3a0c2e58d2d075a3d94235849b0c9619242d588ad064207644724f7187f20eac1848c77063a027c58684f71edf098c5ab8ac3036239527b6c8fd005a390a7b5c46b0396239413386f105521ed27b4cc870b3a045408b8911018a072c2e5846b11153d9e7b383209e6b165405085ab1e693d9e184823303b208b413387cb071614f40b585ca893f16544138309108a1e143c583a7013e02840878e11004612f47b289fb190e24442e5846b093d3d964138d2d075a35221d3cef90756209c18483a7064207646a48d2d13f6260448885b508ce1b826a4c64b0c92388a4b8c63b0c7a388a27bca7b1a921674553897109ed2fde4fb86371a5913de41388450f162fb40ec8e4706120eac18e8bf71df239f405086371c46223469684f71ec727d44a986149a930fec723830917ee209c6a48a0713ee24f46968aa70c963d7e3248a909a9329ec5538827108a1e2c1fd83fd17da0764723830907560c745fb8ef91ebe) (q (ReplayFast.packedGroup 6 0x209c2c5873709e61bac24287e50fde1e0c17d805f035e1b6c36c862f0cc2347c6964239961a3d3c56140c9954e0d5449088d917e600fc2918cb50192050c0d08b7f11d21c7411f8bba819300fc49088d906aa32d40788b0d031a02d422d842b05f607a2048c03f06aa32d407881430342024406488e6846b17a45ab42338cee2d42011c1b106c6117414e83dd02ba056436d810f0b16008a117c5970c2d08b617d87ea840b00040a4ceb715b501f63c584931a8101861908ecb071500b60e081dc8003399c78486af046601f4797802d00c218142fb860117e60c241d585dd09ae209c0008355149e2adc55a822f0d0219dc132400186120eac2ee84d7104e08bc00089fb13ea247449d8c0304c60e1c4238a4f156e05bc33b8a3080030eac1848d2d000218dc324864b1232098c5278ab70d022b5a030cbf112e201841aa83470756209c18486af1dee05244fd89fd13ea26044818c071276300c1c283871ea6211c61c816f0f0a28c45cc88b9117a19dc30885971212265447e891103961b84133820508ce076c3b182df0b5e17cc38f8239099e1f320a4c06106a20d1c77b83550cc20eac41383090d5e34b41d68e710c92192c44c8057177622b4471897b02921a0433f859517321e3416c8f531412281c5058d03122224f46038385070e2304159811b000a239438d87cb0e06125c02141499d0e0e9c7a38b2a80c325c45f883ab104e0c24030814917e200044a5891909b608b2000cd2d0c96209c1d68649116a243c1d58637061224ec6018a23070a3d4c000422d9a5a192c41383ad17e2192444c89a7075618dc03083090d5e098c18e85a90b5608b476b8ad70d060e1c019802f127e321c2e3422d904e05bc3408173070e24fc494832f074e3ae2030c82700ca0184033867b17f105264fd89f5123a24ec6018bed1c8e0e141c38f5303b205bc133890f1dee01a2016cf2f00fa0eac18486af108605242ee86050bee180426b802d06aa293c50b8ab5045e3d9477c871f13f627f44fa8981123a301c49d8c030a263c7c1168ec50ec2227a016c3090756177426b8bf3045e08d4490892311b228047b2802f005a293c05380f0846b0fec1fe83ab0612098c73e8bed063a391c52781d9014235247b28c6108f508be2ee867f0a9214fc65d8ab70e3e00fc131896b09a9052603e8f2f06120eac24f89fb123a3c744fa8c03127627f460389ff045e0d541fd88270d5e3bdc4b88e87045a1d843b182350a8219ec77c8e23121202a4780811302911506357822f093e27ec4fe8c0713ea24ec6018ef712e208b43b1876106120eac48e8f1d06aa210c33085410cfe152c790454187f20fa474383a71e82295a1d3ce8710f61c2477a42358cc218bc1d38540845b0c241d5891d1e3a26041aa884307f60ff44138235188a3be428988b912ee26542a586770b2e1ef4021871f1b163c7c11683a917751ef628c85710be616ba2a5c3fd07f6226c4d583090756247478e88430a263be44c088270d061654488854b07f60ff445c897706120eac78e851300861c7c78f8f688a9701547a4422f90860fec1d5882706121abc5f88ef712e2127c4fd89fd13ea2474603893b1806098c73e8bed063a391c0ec80a10a961ef411787611c4619ec54847bd93020fec1fe8827188a3be445c8e2308f626542b885f30cee39da2a5c91d1c8e39f431b8f5e893f0fe44b88ef717e20f8433083831a5a3d9431786370cfe127c2a0c3e91d71127e43d86d5035206bc4008b0716be2d441b28627143a04c21d3c87b1d65028e0508edc80fb0eac4138309093e177430285f70c0201f426b80a310922824503891d190e27dc49e8f1d1a5a20bc1d68385070e1d8409e889911c60e9c1aa8ab70c6e31da1d3c30907563c7409e88b5121e2fb40ec8f7081470c241d584d701460d545278a17156e263455a40a386120eac26b86af17e6028c4fd89f5123a300c1318a4f074e2ada26bc07b1506223c54940a39a5a18dc1d58827105e0eb426b876107fa38d444c87bd11da00bc0168a4f14ce068474180f311b6264a03ec3ab104e0c2453b8a3f154a2b045aa8b4506aa098c0538595014600fc48f8919124223c44fd8a091142320c4518849149221142e085b307fa0fec1f486f90a96130c03e449f8756209c18486af1e5e127c4248a09140e260448e8d0313ee24f478e8d2d105e0eb41c283870ec204f44b88899116a2eec45688e3121e25e477b86370a8223041338e5b00c61e3415989110236001405088e50e361c0c6a38043097e131c2d948c1923a07640e583210b5224422a0c06500ce3c8c08d449f92e23cbc460882713ea300c422878b1056127c31b85971dee27d4413830911e2254c30a846d09ea300c422878307f60ff45cc896f09f6200428889f2893f3bdc46089f518060c241d589fb123a3c742a0835506860fe471a880116622a8455e8b5f10f606c424f8708918334b431b88c094d71b7448848c19c6a0fe441383ab105e25c45f88ef70ec20eb4696854106aa0fec1fe83090c9635245358899116a1e2c47188cf121e21145048a071416321c49e8c0710022cc45af8abd10f61c242ca8f351ecd15061fd83fd0756209c1848ef717e225c446089fb13ea247449d895318062fb418e8e47108a07643c58b991212099c1c58139011a2eec73b888d0c7638fc2a049719002) (ReplayFast.packedGroup 6 0x378e51c8de28efb28e43be43d594720f525e0ca391781017e51c805e977328e45dc477594721dd27e8c8250cee21127e7c5270a1d3f3614a827c9f97054c22d43a78a7e0e9a69fc5951a7d3f260e182029f8f1a041f9884a9f8b19b435c4fc38b8e15242e24fc186c2101c6c24fbf86c20cfa7dec74310391ace3598bec9f771eac7084fb990c621627dbc17f01c11f463e886d69f6b1cb462e4c978f06325a7d9c4970b3a198c2e04fb18d3a17527d7c04d0bb53eb605a83409f571b243134fa981ba0d027d3c67f18d13e962ce8fa48fc71f8c12d4fa58cee17127d1c5830fc93e8632088a30ff633627cfc3f317793e76412867710913e6e2ce86630b893e6628587990ea9032639880c89f2f18947cac5630ea93e4e3d6869f10bd05a60b3816910913e463d387149ecf08741678f669f1f217c3e9885a9f1b0d8c06a8c5e9f1703542fc8c409f13107442f4f8785c60ed46c54f8593ee25327c1c823105d3dfe15c8f7e9f0307140de831a9eff0ab421e4bb181162ec27bec66119213dee2f18cf49ef318dc7bbc82110613dd62cb86370b6139162ba87ca87630ec47224f7387620c6c7b8c2870879025605080949edf20846694f6d8a921bf27b4c94d13ee334a7b3c2c70ead3d962fc85d49ebf09e43ae4f4f85a210ba5e7c279179d3d2631786d49e8f0ed41f78307068a2824507891d1252229418d832d1e83089c79b4f3f903e18dc33b8ef31a8d342641286771a113cde1da843c9db70c1c1a283ed01860cba73dc1db1db50ece1d98e7a892719fc24985c099bf0d141f18cde99b7212461c88c292430f7c1cc48d984f20e7a451c3b5014e19042f6831d1242247445189fb0b621fcc66944c58b2a178c0538a17063a24644908c8311b213124c2c0a70bc6261466d4cf38b2e178c66d867719e53cce2fb85d491a303c44688330948b15642ed4a39947220045224ebf90f23afa791c7bf105d3c8610d870e8b5b16b42684f1d88020cbc0b988489e03023408c4eff87763cda76bc7390ddd3b2e33388251092185c1f0811107313b16324882c847f181411f4eb7856622e2759c3a11b59312e625892c8a83165c2a04ead888a1b524a1c0c30b890efe44c8943077d34c60968d309d2704b43134541814e1502740c3e71d0139de41383fd1b9d36be6d787ca9ce3219442b451b8a32146c6764e558bfa175203ec67f00f9393624f85c69c7f0bc41694e35841a103c19f4e1184f21d5a6d2c2c90eb935261f7832c9a8b209c6a24d47903e334a6a0c70d0e261e8410d4ceb903e1e146c54cbb892e00fc38b80a70bc6165448f8919124225a464188a311b2135466b85b1196a1594330862f031a1b5c40c86d293db0b8c4f64c778e1a1c4c3d5821a989726444e44c098b2a178c0538ceb19e92fe62f18d3e97e3165466b8d291a1922762ef819b113a336a5e9c72f09652b5e206886d10b52aa647889f4954b177c2ca8cf50ca63362550c181084d2a763d7885895271dcc3b8805e952307e436e833101822242541c74109e529de24c849b1735293e49787fc947f165c3188cd8946316542f18f3e94471d9c3f24a178b2a178c05389850b6526562c584f0931b11bc25c496b8b161b6a472c7830fcd23060a8839c911f178c66d47bd97a6249a384c399052e0e7a375c3a513c91b861dc819508851a0e0be80828723208c1c88b1a8c232a74006800b1395152e313862d02ba14a402f449f80662eec24f40bb8eee23c4197832d0dba02dc05d8b9c8a830eac31b8513863a30242d844db8d461ec442f44d790e630fa267c17f01bd127e2a483a782ea2e62132c32f05720cc2064c21106d2095a048c73f008e13ba011ce67040a3c24048802316ee17741c1882b07b221f41fc83e1148a2aa458680c91586180c2fc81b106c6020422e829d05ea0f740ae8159020a02d406880cd04ca27d4696863716c20b7c2c186891bfd0b7e006800f006d09965ab8595168e21f464185c50b8e198424784971bfe2dfc3f087d90e1903265538a430bba0eac1f483fd104e0c243578355014e098c48c8921124624ec45188d9140234b441786370c92192c3af82df168e00fc65a80f10342239c47488dd177605ac756402396ee081478483831cce20ac04883d910fa26241fc83e101922c340118ac2847f06c408740c9840a3c241c18e67105602441ec887d13120eac1f483fb07fa0c2435780e70092029c1318a4514f62a9c48c89211246320c46c8a011a5a032431786370c962d1c5b085ef196a06340d086d511ce198434388b916ae124c76442398cf631a2064c205047e3c22048ce67040a3c2413280c901222dda064c3e907f20f8411c40918bba0eac1f483f907fa0f8441383090d5e039c0538263166e2464490892310fa228c46c8a011a5a20bc31786370c921d7c5b082df0c162d1c2dc8687196a0324048818d0b66116c36b84770fc21bba16fcc0307d22cdc43e8aa714f6177441384bd0b1617d439b8b570fca16543c185b311e22114233847f0cfe255c77c426596ee0fa41fc83e1040a3c241328239966e21f411c42659cce0eac1f483f907fa0f84102882706123c2435780e7014e098c5228aa9166e2484491804910fa23645008d2d105e18bc31b875f16c208fc5a385ef196a03240c6845b0db61b5417a85830b121f84346800f090e1bba11fc87d1312))) (q (ReplayFast.packedGroup 6 0x33161068cc4a17317ec81250b79a8a324c80350b58416095a859c2190e1d2e8e2fd8ba2a1630624387870d0abe31222e5c2a1072d07260e4826682e31a0442481710b9542be4c4850d0a0a049c097805f179601b2856d0072157324c6594ccf9806254c42488450c2a0af42a38cce9437200c50d50a98a1a12ca654c3791951429e4c487410b16180475f86d106f20ddc02490a5950613c4237858ea1471d0430084eaa1432b8c1878ae097472e8c6ab509f8bbe198c35c5099868a249284bc59521232aa44164fd395ca2b8c1d28fd2a11f0614213506f8c5a18940a881309aaf20043ff88030ba617547b7880d1aae4224846908f0ab2409423984f3212e217c0c28c4920de41ac16482c32122033c0238a5b03aa07b41519098a12326242e984730ab217547b78811101a20043ff880321220124267801104a6189c0f58529213b016432f50979002174c2ea8f6f1aae423c2ac886d1d9e200c428909d01a605fc31387530c5e0e7c5778801163a34b44fd8981212d42763d7906aa137026c0984f6f9312216c83888569aaf3b3c84a8801100621b47b78d5713f5426642f8757030a0b248354f6f95de2cc47b78b5e9aaf3b3c4c08d56a0d7262400582de9aaf262484a85d5016a21b4400880315de2cc45af90971042394c06980cf160e355c1f083e320d62c747f482dea12f20044018b6715de2cc47d08abca12b190431b8b5ca123262416f8a5b2122037a849c0cf004a043a848d06f1191423e2ea87ff0c5a18940bf809b02a2197c0988537131220043aa83cb1fd215840078948a11b422c316862502a214bc32f508b8aa21494182508987b618b431281510a66197a843c20d067106e60db81b902a6011c0855085931209e46c3508382b20f7a840c369073e074c10e507f88462a72617c6a3185d41f61bc8458a0f712942e947bd8f7a2f3283cc989001a003c00589cea0ef13bc278852d091541ce4359073187d41d61618258a0e726242fb86910baa215c2e99071830a2f8a837c989084a108c624800d001e002c52d82df102e0cf2836c25d0eb941ae351885b10be203c2b085d2a0d3011c12d5067808e0962824c2cf1cf1400e06e85d49cf3262473c4fed93121a9453e800d00162a3401c80370681384e3fb8e1288070ed420140238626008a000c2250001081641f8204809f0c4c0274f35869a400a604c3071811196e4c4814d00bd196632c805b0cb536a670f8da888070ef42014f0b814e3cd2011c2250045000641f800094ef00cc53b45938bc6164a102c31304093bf64118efc9df7208c77d404f907e013a27ec4fd1fd91506184854098130d24604407b80f63c2a6bbc3831aed36064138d809967209c65948a386a6228a1d8c35107610eb641183ac8c6b20a431a4a638ac6298a7f2c82320910e9e3d08fe480ff01fc1d34239904a08e2524c8271491360e4138d829c6b0d8471a4e5f850a397a753c2c71d4d40962ac90249f9b07447e644cf8136133a832c55b0eb9418e277855309e541864c4800d0016003c4d4505f93120034005800f13c1323e647905c9f6f026c7db505d9312002c007800d13f131264c48c489cf3003473c505b91b6261a82cc1d708ee1bba82bc3f918dd41563208d7a9f5b3eb42e34d17868a345a829c5fd09e5414641183ab1e45413e0538349063941361d289eca09719c46345049875620ba823c3ef1fb141167c289eca08709ec3ab504184120ce281fc011004940f63118398a0771e5c4389039881a216281bc74709e540d61838330a067104c8064ca38f3a328a818c78b0f9537ce1838df2a05f348c423502d8c82357a815cd1b1abd40a633685950c8217046de8d5e931b2a0c4c684f09f430d4c7d050278c82334a755c5df1d5532863338ca0a04b11cc0265023990e282464650218b3a19dc66b501f909205c42e2501d8772406e3258830a033192423e85aea02f3d1c64550158ec60b843e350138c2a20b427a900aa0230d3405383b5060e1ef4801500f814e0c8a806c3611b0930de6418c03186d402e3af8754a01331847ba500790460e944175005876e10f2801c3ef17994006286862497271c9c5c94fff86aa285a7fec8e7033d3fee0c886ba848f0d04123833a9ff304bc1ce497992f215e27fbcbd51416339a7fac12f0c55382e2ce8e0b1f393fce6418c0309261e2c3f988449fe3043c086809701c93fbe278898d09e53fb63b884830eaa158423a4feb85fa1f9a7edc7271fb50f2e13d875a87930f241e5805e97971d341518bcb1b0d3fa620f8fe78f5e217a157c2af1ea10ebe41688310ec20ebc4564f319386320c79845a58a6e057402f45a38b4616927f2c72d128b083c387440387560eec201894511593f8e3528fe1882e216a7efc7b3082a2162546ca8d001a002c00789dc9fbb211c61c816905622e627edc72d0f012a162c5887d0db526e6542800d001e002c4dc4fd9860e0d141964fd78ae618fc7e24fd58332190c35d4fd395922bc45708af315ca27945714f2588c63c9251cc7a70e19152e51c854a9eab28e47aa42df94720b7a549ca3915253a6e51c8e9a9cf328e473c4a69947229a253cca3914f101b651c806c947b28e451e4a6594722992035ca3900d500de51c803680df28e40374039947200e252dca3914b500ee51c803a93f328e44fc4c6b947231aa6c3ca391b0d) (q (ReplayFast.packedGroup 6 0x2cda502c00f001628142455145892e45120a6c09b099e053408744e389c614b424651ef96620ed45774195832a4384877800ca3db0b8c59851eb859a09d613a81d4a3d3107c210800ca3cf28bc4138b24a3cb000457a51e385a21d528f0c87d0fd5477e0c481810c5147762128423001906562858755032a18928edcf09164947667848b1c829b05340984f958ab63e528ebcb4716ae17945b64c75861231d28eac10b021a054c01251478826451a8e9c86f0da147465c78b590cda2dba8e4d1c916a1473e5b4866d16a52df65be8497168947365b885df16b5472e5ab866d16d947263368b66a38f19045b351c5a38a177c2f18abaa38b2d3c2f68ab6a387249c5868ac31be62d5a8e0cba5105a19045974e6f8a5a121a05dc0bb11e20ffc73751bf80be141453251bd8eae1dac6f191bb8792439a8dcc18502fe0e7a8dbc2cd085d46d602d805d07b946ce43e90daa3630fd41fb8b98a2db00348b651af881e11728d6c2fd0e5a09628d5c7990f3641aa8d4c7eb0fca0afc149873905fd469e67685af0b2e2d32653c58b194d45ee105917aa34b1c3438a87270435468e06c85daa343174c2ea84b101a641aa809c9f71336404a8cfc7270e1d38860898e20a33b0b3410d519b87b613b28ccc4250d2e217a8a4c219068245242e88a6e866f0cdc38a519787563f948cacf61070d316e0888c5aa3270d8c19f4fb98f4a3ee28c8c04b04a1463e1068340a31b108c212800ea317083419f518786ce461a88ec7b1223946261088beea30f10948c2c0d1067d460e257803aa2933ea41a090f7229245dc01b4fa9884a3ea28c0c3b5087d45fe2588cc10832106c82e517da0921c4a8bdc7270e2545e606e8411068145de2578714a2eb101c1cc517384220d843969071201945c606e916aa2df0b0c3f5516d8016003c4df41958ac60624168800c814b0654052516b8f561ea483551698fda1f9414f82fea2cf23dc45851658d4a03748b1c70b0bb545862869104a2bf0b8c6c5515d895e12c4005803aa2b7003c005800d13c5456648283870c5e3a3a89ec3a5151244f44a6515784b2095c14d8302a2ab1eb442f515380b6054c8a8c0b10da5453e4fb8da2a29b1c3c10c8c8ea297154c25951498f621ecc8355147910e215a53eca7d0bb543ee34690fa91f71e6c17987e8856706f4159828311f5313e62786bca28b16544bf4f4d85820c0228dc51b1e993f761b18c5e9ee735bc42c87a320d50f4e31b861a87a30f4c1e8805e9763189c31281270a0a017a113c3b51efe10f418d8f73044e23ee10188fb03b91bee40f83ef0df61b745d84f03876a207c4a789fb14123cdc21f8cb919a60a247ee81431e053d261da894f13f610fc669818d1e912f6e49489110dba2f6a1e6c3cd1bc11a0e36d86830da12ec61da8345060e211c5048a07141e247449489f7114a0cb41978cd3174a3dcc18e8f81028e148c5d85143884643ca8a0c1a7084a03440c5513f93ee241289ec9f717f938a63878e290e2544ee3d7800c84ef09dc00651398e2a1c3c39284b2a26f1ecc42c5135842e08243a547df8fbe1b52899c3c50786017a898c725191d44be13d81d4a25b101c19c4f7185163dc2895c7990f36002a5fec60f14322ff25e5cb6d0c622d824c4c989179516964c485a48a9726242a54f5593123d5216fc98905bd2a4e4c48a929d37262474d4a69931229a253cc98914f129964c48a64801b2624006400b9312002a007c989001d29f64c48a7c98d726246354cc1931233026c3c9891b0d378e4c48de2997f262465f477d93121df2661c98919850f564c483d4978326245e042e993120ba2024c9890091012e4c4804a97c726245f1405f9312017a5dcc98917711dd64c48774877f0a3c1df5129900a20045c551279436449657a912390122dda890c5990b362e7288fc989072e0e64139812700bd44762538710a237262473c800b001e003401d871099ff0d9c67f5119854207aa88bc3671c913ba64c4800f1dd135a64c4869f0d4235a288ac989222a1a94351800aa22b262435286a3001a29f44e0511390b241241a0511197120fbc59a40e38ba2038a887c6d50db214bc05843c993120f223e8c9890e5e13b4275860700911f3e3e787d0810b26240078084a0e3262419e871320e21c3a886cd890f89442e0a890f09bcf06246f351098bca335a425c3ef10952d968848b8f10422d92884c81f104a2d8a883cb87103e2e22882c75b0eaa0b2c13e510393120034005800f00f14406164827c9f7b0ddc43c8fbca1ff1564239850ea1fb194431350fb9312141402f86510242189a87cc7310e1d2fbe3998beea1ef036c1a050f583c229ca879c7b310bd43c60bf909aa1df0b441648756a1db1c8438750eb8c6e357a874c7250e1d439e093839ca1cb09cc3ab50e38d1e41ea833c74520cd43860c481810c4d0516290828f028a3c3286fc87d1fd523ee47d88f2a1bb0edc170843ca1b706c436c50d9920e22b2780c61b0c2a05bc78050d78f46215a86ac7450fdd434e06c806aa1a317844fd898119d9433e0c2809ca0571fb43f385650ebe40ac35c498d931a09364c4824d00910b9e14082e6a19b0dec6f850cb8fca2a662a88a98a193281c2bb50c787f20c3c19950c5819601aa861c813101a1b42860c3691b09348640f8d20a17f0d9485ec18703120cea85dc29305fd) (ReplayFast.packedGroup 6 0x12343979226a557291c528861d0b1e49a496b4a47a4ce2fe4528861d0e464aac5238754a5572fe4391926714a21874955526794a22fe439a8533245f1d0424651058596499a5fcd22f002a004c528861d0cc214cc0ca8477172e2ed47ca92690f064b5c96c800f0d42061c0be92db220a016414b82930cbe139c95486e7091a1ccc40391e489cf441402c8a350f2a2014403845b091a009427284e70e8a041c10e834117f14b6e35086610c5e09cc5e08b8d1716207c4228a0913022db46bd8b56a45f48bc52852d98d321a7400752d78d121a3400752d5858e0ce2969c397057e115a968c2f508b54b3e2f085e315694b365a085ef157945165a08b51228a2dca965c2fd06c211523efc7df0da54b262ca8b5694a3294423892a6a3c7478c58e52c7961a0fbc59b52c59662322c58352c18b2a335a953c8831f2e4a96934800e85a70bc4169503d90d235ba51eca5b1479294681e8a51254a4a9a81eca51032a40f49608624a07b06545288d990dce40f47fa8948a5870f2c3118d32a583149c88f52bda54e188c699839f04e609e402f815913824af490452bfa07a4aa2953d2a70c554af60c3809c85a7081c169424b84120ce412581d4a46f1e944389236a57704b41cf52b98abe158c38a52b784ea08540065111a2222c2a95acb3307de2c22959c00d042609d2958c12d0d1a18a213ac2750019474e34591d2a55f1e5c8df52ad879601bc95452ab8d124aa63aa92690f694a9e1c9875aa54b1b9c1ed52619d4e1d5a070d26101c1290603a8a4095e3086419c4ac9a1422c741028af315e22b245568ae103f21e141a783f91a0e15da692d2691f2e34928f9c3ab04c508c66ba823112091bae56a8b310dd62c1a0d9c1b3054d38ee71d91f3167949ce9398b58a417482c59c52a3970e19045b5526ba4d62e026eec86b1bb929463738a50a54330146764d5996da2d1c5c691d716ae472c6ac8c58a15742ac482529f945e20c294ec9051926351294dca2f106248445938ae31a8e2c4a6bac1f91ae94a66418921115c6334c5895297a462365c2b0804ca4f7484493d8ae2a52b034483552938d0e189259ac82719662cd442252918fc21172947ce7920d60cfa946c343067d026e04d80369d433a84593528b964a190458d5289963e0fa45995261830e49828e5d1cb171949860bf8628a35349844224fbfa3521d5a7cbc50b1f2d09de13b81d49d1300dc01c8fbe966b3a2459a5287a0be440c659916ca50b0a741ee525b80e6496c34e8626a3230d84005820d1c6a0bc40669190a507142c3448624a42b1d5c82492150f694a061c2816d02353b7636e8edc85131f2c14487c4a4ff2d5c2f18ac292370e2c48d8386a48f208c923527d962e49cc696526380160494931527b876a2c4a6f5c14f1bd53f2e0ac8fcaa4f30164092806d04f949de70f8a9aa4eb2c8c56d8b7f170a2cdc3758b0ca4e719045a75271966a0f8c58551eda3da2b52937c30f161949b682e8a6f13f12fe65918b8d16ae2c3459b8ac30b2a0c3c5fc4097812e00da528c58f07b62944312526b8c822da2934c75505961d6a933c2c70e29499658e8577160d498e928805ea4c349843c28b0b14922c82930cb1f14922c22136c26d24c201b2528c58f09160f6c02d805d14a12a063d78a80a4c3081c0ea525f801600344a4525d83be075292dc0710f6a3a1292cc0710f69495e418925590462c72929cb211a5a2bca928c7af04da1d5a927c12b00d50b7e16f91f5841a0ce41a0836723e949363d9820f0e29492e58983ef15f549260d48a84a48f0eac1c5524584ee1d5a528c62b14a200448824e85824204ac02f8e8500d542866b690a0a4870cec19c8037042641aa68acc031a29490610c834085bf002c16f8e79068148fe5b685ed158548f659283f9161d48ee58e83e9166148e659283e9167148de17a87eaa41f002c09851e387c62cc27a3ca0d136a3d1c6868b28832b478c0ca84710eb643bc5cb83950c5a0624907523584e61d6a919c69b24622f8c42b4df396b22bdc5878df3158948c634d85d2832b0654917c6e70b1d48b6877827324571d5c3ad850b0f6948a60c2906aa3c71b9c8f15201a4022d6a913c61d0eaa158c3da52259e12440a909c8232422484c6964fd39fa62bda911cb231a5a2bd2613cc270015477e009850d23bd488656f8af904c62b1a90fcf09164d4876328805ea43716545ac521993ea300c4238b8c886301cc218521785a2215a222c445088e1b6290ac1d500d9436e43990daa41f158c00751e3832a483c30e91e30312163c00a8a63001d483e9078194a4170e8c90552139ec20e128e1c9f723862bd2908c3ab074a2b92907c3db0b1e004c8ef520d963a24145984f1b92522c8c56d8b7f1e362c328b7c2d122dd10c603a8430a4172c945878b3917022e1c4f28adca3bf18b40a881810261065637381949e8f2c2c56c8b351e8e2bca0cac19507b61d6c1ca862a940b1d0439787b4832b1b9c0ca83db23be478c5028a630c4928161ed8a050c554826005855b1fe9089e7c08226a32f0c248cb52078bb6174c2ff84cea3cb2c8c5c691e515b53ab62238eaca40b149c2388486a4072c8c57a8309070d480658b820515d147fe5a585e116b547f618483a3070d47ee03a8426a3f31a64007800b14b547de255803aa3eb026c07051f38bd62d3a8f8cb0d068a))))) (q (q (q (ReplayFast.packedGroup 6 0x22dc0ca5193824e18b28c8d1bb00bd201e4038af4a26b04bc87e8c29073e1a7413c800a8a930f2c6cc850522650e261f8854881d703ac5bb41c9871207241c3509b8a1a464a80dd133223d02160058084a00b3c2458d4f9f92ee15e27cbd1331b590f361e68bc09e4f0f2488f4edd97822ec216ec2dd200916f61de901a8a9340747cf44698a9216f4234849c9d1f21f46c8c1b1194d2fb60bb814b010524de203839681e702d407947d581b6128401d433f8b12017a125c575169503ae40280ea848f3a3c63a40eb81d62e32114c64b0c9222b2075c80921361cfc5a392ab16fe08a45c287850faa2c8c5c591e70e2e2bd4793824b16ae125c0758a09140e321c68189f7127a31ec38186df03de48ac1f0833f016a17846ec40eba1361cfc5a38b7f026208a45c587d516462e143c292ab15ea3c9c1258b57092e08941928aa714f6479c38b88471a8a21147a98fa707c20ff459b8661239622cc03485e1126e245c075875f243a1ba419c8247226a3b74744850b01ae4642075c3ab06121e146dc8ceb13f60b9448e8c871a060a1c5f683211b2203ac1ac4f2787560c245538a7b14860d0c1b08367166e2b0c1f489f19e4e3c0a125d2ab15ea1f545918b8b045204c41258a0713ee3f94911875f0c5e48746928f970a0a496c77490ef143a490a125d2ab21360c945bf8229170a1e143ea8b2323ce04c44238d45108a0f8459b8661143a4af44f8824b1d114af6286921d20024ad631681511525457e1d2915ea5572dfc1148b850f0a1f5459191e70e2e2c341fc85771412281c68189f7127a3674404922b96462e2c5c28aa714862bd491183ad1fca31d475285230ebe04f412e87570eb622d4285890f0f6a0aa4133509b84521f5459182051f17202457a4f6b819a00da78dc6dd0df93b769548d250c5a01cc328909a84273d9c95582132455137e2ed84df0ba908a65c688090faa479c3b38f990e6e1ce43db871717162d1c59182291e11289e44d897b0af5269e44989a684532bd4591830907562b6c5bf802309ee24746818f1b144e2d5c24b8edd06860d547a18ac304521e0c3ab92ab06722e9c8778ee884532bd4591830907562a9c52188470e06281c11489f7127a0c849118efd1b72051c7b54edd892e259c48e898106120eac5538a7b14860c7473e85e10b2a146c0508edd1221289e7c58a269e372b6c58683471e3513de49f8a0909ed4aae0e98f669d4b0eac184838495231b7c54846e583ee3a922bdc4d309aa14642bd41318dca04c2888c3ab14051f5637187d4a20f44cc8ba484ba222441c40f8b81161e2ce43c2884aa223212442291110f0a4ad214cc3c305320e5a933d2c7171948269048b48a45f36f466952098c822cfa86bd20917ad3e5634f90d68fab20143ea4a518836106400647d589121f549338a511f2a48bc87781891dd1499e1e5827b24321414285875703c6017c3da812721de34ca528d21d14a22702917cf952552143430e8505257a4afa528c12f21fa2f5c316922d21de1414285805f14a2002a90ec50d08ea1d542b092a8a4330f2c13d81d50a161d5c16787b4992b32544235193894211d287ec12f17ae1c241cc862d17f20574294865e9ab31c246ac44518da211443694d598a960e623eacb8d116e3e6439b87d516fe2d1c5c58ee9103e1a3434e8b6d16ae2e2c3308de7074219042ca88311b7a44223eac7370e722e2c40f88090fa929460c290fc8fab3e6445b8ee917162dfc57a87d516ae29442ca8f99116e3ba4096862d0a0a189c31791930a9643ec88f83e11ab1464e7cc88b71dd204b413992670e121d5c59b83e10f0648646694a51825a279c3ad91930a0a48745d847d59f3222dc774812d0c5a40945288d670fa948764f3919300be05741ce519385420e72774c00b1dd143f60ad809ca13b2fe45d84fafa1de36b25fcc64d24392f1e2fc91b294a33e6445b8655025a18b481285d31483176c069860c916f43bc37345cb8b9607a241cd0250bb51f563738655025a34c487e8709237d1b9e3cd90848cab003c8358fae8c9f101c8c944e788124b420f9c1d9061607cc45b44e58a0e003a271c05d213909be15083de84d718b4097826f04d600ec2558194891304c49708a510a6648ba0cac00f025a18b2098ca41032a138c0988bc709c604c45208a510a661b9c2458bf907b618b432a801325c64aaa098ca511482138c0ca88390dce0f6c528853309162904271862d0caa004c971813100e64aa437383db14a214cc2458a4109c618b4009865525c604c40bb80710c9e122424684e50ba643c45e08015032a2e5c5da87d5052e472c27352e38dce0f6c52884e3246a2f02271c6e71482065497084e31bba4222970c6e716ed138e52885330dce122c52090890ca20f6c3168013091a139427192e1026201cc0bb86d9146a4aa2970ca510a661b9c52090890ca2017c1ed9234a5bf2cdc1da8af4a5bb295c75050d1968e2c8c59b8b5721a2241296dcb8d16464a7459b5231987e1b2491852ab826201cc95452a5807600dc2ec526785f644cc153522f8e461cbc2464bf98e6a48ba520cbf914a218749338a410d361a64952872f25514a9652086990d362fe49338a510c3a14cc24687232551291e899839a94832904350869f14a218742998a47254a122a523c80117f129069338bf914a214cc52392ab1482) (q (ReplayFast.packedGroup 6 0x43436c8ff1030a4a42868c3650e821d0c04081b10c0a043408787df019a19440124f31839e00e276fcb31239242aa6ffc8031e110f661ec85d49483036439a8c910e862c7478489a790060362374c9fb1b7113fe2fb8c4107b3174c812812a85a7193427f862484fb0a6c150845a84e316243268dfe83670d1c57a4131a5264c8c095c625221618b206ccb77100a2e2c5bb827d170a03ac38b812b0dd22eb4138874b15b606cc3c187af01b23ba44048fe116da2e44320813084e303ac37486250c4e2eb4800812b17162ddc13e8b8516fe1c5c39f8b4705a61e0c3d78ee9082e20241388b571fc22db4320857507b10b4e282926315261d4409081251dd2270420a82d28dd304ac5bb827d01d61c5c0d987ad0f5e3ba44d3874b01b23f845c58adb0f0618bc5c28b6d17222024098cb571646208c5bf8aa714f6290c57a9223061227ec4fe89811a0639fc6038d7b1d6233a478b86dd1e3e3b7c5d940d98f5e1eb409886e901b1269e09580eb03661eb43d78ee9082e05843c1862f16462e2c4118b7704fa2e145bf8a7b148620fc38b860f0e7e2d1c1388b570b2a125c2f0880915ea488c1ec830913f627d42b585751302244479886851d621b7c36e89a687b317842ca8b2310462a9c53d8a4315ea488c18489fb13fa26044888c0719d2406475886df0dba0a245d9427181d61cfc26b8a4083672ddc09580eb264206cc774841710bd06ce075841510bd04ae5bb827d01d646543d687af1dd2434480086270c4a04ac09085050e9a1d4c4e0805f03c620241ec827103654346075827d16ee2e2c8ca87ad0f5e3ba43c18b23166e0e944118b8516fe2a9c53d8a430e2e18bc41889fb13fa27d448e8d03180e40549188b570b2a434456d880922be3c5c57a876106a20c2473e831d11e222c405086dd112148c65c58b7704fa03ac98a885b110e48c43648c4101ba05fc93a862d0e7e40928cacb3717162c8c13e80eb255e40045d686270c4a444c0888505161a46543af9262a55f2ddc9578b8b04fa2e145bf933121a14abe5c5827d01d649d49579327222543465ab85950c5e2c8c59b83a5104620c44fd8c8713022a9c53d8a430c1e1cfc5a390d1092e178423c847d0b8e17046748173224e4cde0458595074a208c41889fb130227d4184888f015223c436f8891111a238445888cb02361d8c8ca80c4a66303ac42b9331110e2fe43b9931b24a23ba299ac3e3188d498e74292631dd1466620a84171dd1425e3209096a32b0c3c41183a5200e0f8c8ca5113a55e4664889885e9cff39fc5ab51fb80e647ea999c42310bd4cc698a8d96a65f053c02f4271824204ac02f827100d52ffe21e843f0556058c5ff532d960a2b8466c8aaea65715842ae847500dd4ca64398cac9fc321cc7f053278f5a142c992d31b17f21892991c6c9188137f63d68dfca6272fe487d8624a56b1b7423f40d9a136137c835817f01b2037401b862d04421d4c0ea529789c64ad2520ca410caa138c312862702fe4c4a520c0eb0caa4c5495a804d14824a5a95ac50d20024ad48b04eed8dba1b7c4468a771dda1702931d24524c601b2990c50b0dc61d5298dc50b13d14abe8a3885ea54f0b4420b91d7801e497a8cbc00b129144fe28589f2a0f305ec0c2810c88c7118c37e48558a0a2152138c1df03aa09141384fe9882a105c83c4f8f85ee115269bc823232d305e29b86248fa72d644478af684fb03ac13e932301d62ddc13e87d3100a1e5c3b38c168fa72ddc075827d1f2a03ac40287db0fa64c8460bcfe923761d5c774827b1f7d09f65bb880516ee1cdc5bf80eb182e1a2c350869f04fa2e2c39b869b0d16475c5b68b570cc22c8c5a38871166e4b04320913f1315305e0758d3701d6305c5c58b2316ee1ce456d80eb10de21c45b68b370c8224144fd8929246e4c847c75237a6362dfa7c7d2371f1e1094774523788463e3a7dfc42121fa01aa13ec7970ece4a9c9578757248a3efc116923704f9483e31386d702ee052c9074ea590463a92991cd69116e378c0938bcea6431f6c7cc47698ed243ba98fc7a510b14c766f18f98a63735d45864c79874a208c4fb893d200e31e41c2511388463ba27b9c41d1ee6444a98ccb41262f2dcc9608b50a62b1a6c0c281810c5a4c4e26f8838a6230dd422e530f883e29e40364f83a4223e0a957cc170d3e1632953c05b00ba4aba904c50d254d2c565a49209162920d641a882f10464a2a939c69b10ad272e5ac92731656241458b4079939e272c03c890513c14c3606780369b5336a47414ee18f121eec7708b98a61705940cf53098a1641aa983c2731ff14c1616381d3044538ae4138e171c554c0e097806e9c2f209c70b530184f20e7297fc82707d20e8c18484f6a5fb174c250836125f728748208948a5f318bc50586d3180e15943e252f7881e47d297ac2a11f5d4bce3af922ca5e319342c286d0a5df1dac95e431180060c440df838507160f9c08d50e7a1ce049c16483988c23003c30852eda266102422d52eb86c2410450e8e88a5d3065c71152e795c632cc57252e59f324b8e971800ca2c300548b052e38f364912138c1df04e20a9a970c3750362117a968c50d13d14b1e95280cf0ba94afe58f890516652c5658a890516514af628283caa55714140ad805e939719044e5522b87c20e7a867d0fd219e002a8ddc50d1f32) (ReplayFast.packedGroup 6 0x28dc5388b75153e2c745a888a30bbe2af4758851b15aa0d44740451b96ea183c584851b0e322d0256fcadf163a0c2450d4adf8c824a644fd891115a316545a84ac18bf619540c08185107218b215dcc9104632b4415d8af304622b7c7e9423196f22bcc5b38b1d04624cfc993423186860d7c1b8837304610aee5b98b791006028c5688b671582221440e933d15a22d9c401932701460aea579c36d23a92b065b98b7915a2200c8ec80a3057632ec5bd8ad1163a19046578ac10f0a28446499262958342845798b0b1582494c1d583491e5132ee05185ff16120f62657cad10c822c7451791d91da632bc5ba8785142227ec4fe89f513fe28dc5388a9f16822af49668aef1302301c60189b50aea1c6405388470b6e2a5c360828908fa4ba2657c5fb0baa174c97e80dd094a1284207925e85772dec65d8b09238a0aea584c607008e422484684f2857719049908b51157a472415d8ce695bf0d0c5c08b8324d64a2495f90c3145e27dc76985ff06e6428460d8b0895a334fc6ff8caf239e4d041af83732662189c2fd84cf0ba908c63208ad116762c441188ade95a31904598890513f6280449488a515a22abc6ba8aaa9a7f37fc6578d3f16cd4d1e4888f029a7f2de49a3864123b20da41bd8d3ea68f0d7c1b986411a7d27c61a989f09c9f393c7814dff9bfe2d9a9a2c34518354a4659d929115f137fe6ff8803195e473c99e85d50c4e0f6404c90f102964d127e9d26b1fa537fe6ff8b78a6131654905ccb31c2f385c5034dff995e37fa748c93d1d2137fe320920a995f200c8ea8b67239e37fc65751dd8f06339a6ffc0a310f220742fd86270c4a4cc481285db01ba43c46f5840f261132be05191cf1006189c3128caf0c82399a657ccaf1cce36540888b1d145e286c43c8dff06120eac69682fd13ea117449d83e1070d32be50d88791cce2dec5178b1d02223c2418483ab1a5a0bf44fa8caf12760e1c6c183e1160e2e9c16f51cfa39e21e48ee8803101e20441ec85d5025614a432f815b02ae4d1658e8f091be23b028eed1cf0c5e2c7443c91dc9a7f2c748e28d3f16f54d0e18488a2a523228c56351cfa39e200c94880a3103a4d0658e8f09267f0dec760529190064a4499ec5ff1d814cee6308fa0a52318bc905cb1d23bb2dec76f8b78a39f200c05191cf23ab0ddc8ec51cf9dda0bf48c6cdff1639430e58f8b8117062da45999289157e4afc7c28a889a7f3b7c5878b5923a22b1459c830f1a7d3f4e58f8b811706473c8558b3281b314dc06c4eed9dda05740ab845e9ddb378c32f80d98a5e1fba051c0d90ffe028a760cb31163a2bbc5bd8b67157a0fa46234eb79e122c7a74fc20516f5028e06c880101462dca4d3c34706aa2aba40dd06b00164752051c0d91002028a26fcec118f5028e4d380a301b2430c40d8e9f1d6e1d1c26f85fb0ba63dbc4368fd31dda1bac5ba4eeda4162c9275bceb701b13a7e40d90c301463a7c5bc80d90e8e2dd48f986ea9d3f2de4051881b134e428486180d90e2e183c58e8b41160e2bbc5a883ab23e62cc41a2851b1bba21ac8fd88570f5e109c0bd910f0c0a2af405f84c49037430c06c89a70146183c8ca881b1d3e377443588c990ae109421187ad231a47748cb481b81b23bb426f85fb01b603742e984a509423dbc83592a51036108c4644eed81b20f6440c885b20fe30bc21286549d3f4a445bc8747146e29c45ba8a9f163a2b545778b6716a2471c598920d2422208c18485df0b2a0d444fd8a0112223a7c64388a501423a067178e8107ca3bb2948c71716f2146e71d8a3714e22dd454f8b1d16822bbc5b38b51238e2cc490685951046125c1848bf113f619bc4c08967190e2444674851b0b8e1b7499b50c381b24cec3a380a30e2e4a4427f923121862de444fca1b145e2c7451b8a7116ea2a7c5a08b7b16a24c842ca84970bc201f444f50c3a1864a0c058489f8bc218bc5fc8d2d04fe27ec4fa898112ce300c674851b113e211a948c0d926761d1c051929110260f6299dc0a3134e4c9a99ccad500022dea5edcb1d145e2d045838b7b16a24c842ca83f90bc2125c5838a9f14e228dc9328a0900fa2f6a998c6270c4a409490352f7945e2dd45a08b7b16a216542f08497138f350c03e8681138d483e9188627250602c4907807125ed4c9e58e8b7b26470814577532196ea1e145bd525980e6496298ac87b08ad4abe5928b8f16de2b1459c8af72472311a3e9c7d315894a4e29b8780a5232de465d8b7a95932b245bd527586021172375c6eb1639498e9328b7a9d6f0f6440c885b10ae4c5461782d10ca92f6e6438d0317b6171c1958702938f1e1458e8823153e29c451b8b3124760e9485b8d45253a271c3b187611412281c3258d03127a22b43818eb7070948c6282864d0c494436886882c9fd321b442d88570f5a3fa28f9c86d10b6215c20a84170f5a475a881c86d10b6215c20a84170f5a440a8cac86d195932ee71d8b4116ea2d9c8e391c917e22d42051c0a301b21cd45b940a381b21cd46488b7b0146036439a8b7894830c248f940a381b21d0452084ff0e6a32448f38743146e29c45a08a9f163a2b545a885950bc2200c5778309075632ec55e90d1166248ec1a88f03130224744889019063a39f436e80a2a1a343448854cbb9976098a8afc99112e9442e43b87410e8602041bc81b10c0a))) (q (ReplayFast.packedGroup 6 0x382a3dec3070f79430e34e91f8a133108c84c43d38b2e0f4a04ac30d012942be3d3927319ee315c42b86a5215d42e63d3886b10ae1a2c34a8859031242be624871520ba0b243ae90ef0a5643fa45dc54d117536a62ef8da8999f20946674389903e0e2227bc82709ed239640f88e4875f208c1d746cf90fa1b3a709c12f219d1bee01886fa806700cc7094835905620d2853c30924253fce33f8ff2804720fc0114bf18bd62fc2644c49b19112f364138bcca14b442c22250a388124b4a0a6c17f0299427e03891f4a1331ecc8a4506982b6454a3a8c751215d414643c90a69aaf41cc6ab4fed8d463fb24c4c27b13113f5e2ef8fd680030c4c00041fb8dbe07ea1e9c82107a53ffe318909e9fd30c248284fe1860e426204ac59b01293f4e2f092c09f9f1ebc9874fb38d2e3f820f9c6df03e53dbe09392789e930c249234f29a3be400263ac82318e93b4e34b91409d5b17947d94e9b8b16428a748c2191d353a061c192dc919310cc4644e718d1639c2735c83f23cd11c62388fce8b4b0a942d24e15861219044118aa91a5937fe1ba90689abb165466c86b90d8219bc0ce4d3f8ada1ae2004c4bd001207247464ce3a08208242119156998719bc0c986ba83f71e240fd86fe99771e247bf86fe995f1e1c5cc400983922c8c0e4860f1722290c53d8b7f16da2d5c57a8b8b25be16541848eeb0c82208c4fd89f513fe13144c08e7f127626d42338eb10b621b7c44b8893001202a448788e312b611fc02a851912361b040b1811a994f2e445218a7b16fe2db45ab8af5166e2e348e5859506120e8c41383e9196628245038a0d190e244449e89b51d561b7436f92031faa05ac76c8e1497b707245c88bdb16d9312e3b38f9897b7028c5ab8b8b171a165432088230f2e131423b8b770ece1bbc3ab8fcd0592217a0e4c7ff03912f361f48d451cd647f25d7c5d52172176a3eac5fb0baa1f542e94b3b8fde37dc2c641c990020722593c85710b63e543d28ac0958f2cec57c8b8f164e2dc49a18ac69747412412c4abfa4d62afc56fcd2d1593318444747bd814e0d243de43718f0a0fe44238a07127a27dc50483ab1406192c3248370938f181c866498d8c0a247a4b0c3a512c123961f483a5129e27ec504843d200e211c16a875f11c90dce302837310390dc677f8fe5115a2374483837092c3351494e8a070c5e3a4248fc37b103915ee1f4857a91930aec1a68aac8b5b24744b385ad0641227e24b8595123a321c48883212582171c36e86df014205cc4b046eb892e16544119299098a27ec23e84791302321c67492c10b8e05cc99b44c59aba4a621b6d1fb10bd0d7e0ab818a839307245bc424790ee162c48f881c8463200c57b41c98462028c26282470bee0d7c0e4887b088a200c40e836506ee2b220e4c231048e0d7c2628b1d104628dc5b98b75153e2cc41d28b7b264248ec94e90b71a8a18bc32586490ebe1d8c5039001250648c445a893d24b6497c313890f055204440e4435f8bee1754706886b1edd091e26282310146091c43d8b7316ea2c741af8b410e320db44018a1b232a227c907933886db2d045ba8719163a2c1c18791f317b50d7e43d860106be20745bd836d06ee4c8a222c87b0c0a0de440e435f90f6180440e837906ee01246ee8cc31fc21054756844509de15fc007858e848f13141188b7316ea2c745a888230b2a091c2ee860116821c6424b835f160e232443589c716f50d7e3028abd16622c7418791e3069a2632123cb73163a2cc4262882304620d7c4358b7b264248ec423929d140e18bc49e824714350dc6494830f1b0624441c2816b1cbe07fc863435f963a2cc41d284c516ea208c5b98231014620741a18371064a200c1b4835f13de2bbc56a8ddd0612098c1f0891d1e910dc61a18b31163a208c58386eb061e478c1bd8371157a2bbc5e689291e91232626292f7046223246ee457b874a0c244f8451b861e0d34671435f86d20d7c99344ff891e159427544c5846221dc28d83430af60d94853836d06f213fc8508b1d160e2d445778abd168202fc1d584c48af7146c1188877014615ec2fb85d509fe162c48fc91f0db21b440ab8179010515ee58e851b0af60d7c9088325146e29c454f8b3113de2bbc1848c9116f648ec4f8457b963a2dcc118851b0686028c51b8a71153e2cc458383e3061e15ec1b9837b15de2b546ba89291e0632445bd457b86862d442ca898d157a178c05f8bcd125a26442e384970af62d024c6c6010c0a2d0455e849718962f3248fc8770b16329c3688103214915ee43b858b0db21b440ab8bf9010601cc4c6876d0fdd146e58e8231014621dc40e851b19221814300804b0d5e200c3678b7314360eac18488230bba1edc51b8a71197a2af45a08b7b15aa165424b871d007e098c7ff83551912247c48c8479098a25a447880b90af61b7c5d746cf85fa096412d81cf223207ac22f82a30d9d146e11880a310ee20743028c9114360c244019211146e29c454f8b31157a2dec1f489f085770d141a48ab2846308c415d8fe904620aec88182310576286c1d5851b13ea471c92b451b904621b450d885b07c2215c49d8c75022218b42ae92a685773b3c401851b04620aec5d183d90bfe2d9c58e8b3115de4d0c55e451b96ce2dcc92a82bb0146190494c89fb1402260464388a515be1fdc3fc8aef1662) (q (ReplayFast.packedGroup 6 0x2d1a0b9c31323ca2c8c5ab8ac315be48c431790012506189c7db8e350f6a3ba47428121152501065c28b2307561abc5ab859514f6290c307883f10e64ca4586827101ce06c429f89fb12ce321c681827f0daa1b5c2ee86030aca2d1c24b87191fa6171c26a81730182224444589a511521a14020854d1ddd09fe3288bf9152649446fe8fb31dd109c61d5830916ae16545538a43158649fc053904f15be02fc1a48c090f7a2464324864b1e460fd464187631c9901865bb8d53171a1d9c43e8b23100a2e2c1d587f1061229ec5538a4316ae0c4c0308919123a300c4fd84f71f4e488c2de83e107f2008c77c8649161a2b6c5dd836105fa09fc22b877f08ba055402f406196ee354c5c6876710fa2c8c4028b8b07561b7c36e87f106122d5c2ca8a7b154e290c189806108f62b0c0d88d91168e09c424b85e1203232243fe90010dae189c243856502221bbc0eb88950642488c050888d1df231d427b893d113e16b450386f30aed225618489fb13ea24ec6c1889e8ffb18bc5fc85b11d6209fc5d9406192fa260449d89fb00c11f360e48b77100a07240e1800916460c245ab859516fe2e2c41183ab11e21ff448889f5123225043e68b8d105e1d7c03047cd96460c242ca882311e227d41d5853e8df30bdc0f28dfe8a7f21cc5918823105e1d7c6fe919910b511ee0538a3120b20c82030ca0916460eac411830914f62a9c52183130c1e20bc91185bd1f4e13dc3248e231df20ff4146828511be01820e1ce5d03850ec65038d448623180c0d386d4838707245bf81c316ee1b7c36e8b231716208c59b800916ae1654051847b0bba178493f8b470a7e2e141d88311026a02a4325901d152627ec4c0891d0b6a41641d443b196ee0c2413f876305c20eb45fc89fb13fa247460383b115b6011c37585650da613cc0d686f5890a017a375c7cd0de61f22188cb8517160e8c1848a7b154e290c1888b8d0f0a42dc6a28761141224742d9431196ee2e2c41183a3061229ec521860f0dd6192466989fb13ea2474494893b0622242c37a891b1fc204445868ed30df2142c6fe86290ca22a4a37cd1130f5e3ba2188c8f70622224237ac8e1121605ac48d46eb9716208c1d1830914f62a9c521860f0b6622644568919123a238c483888b0eee24ec4fd891b011220bc482811102d61d7c3178fe11bfa400458689c122263b4c89d453f83922dfc0e18b770dbe1b745c58b23166e0e8c004830914f62a9c52187671aa61bac5c692ff123a14fc324864b0b6514fe1f4929d112a429a23dc1c916fe1b7c36e8b23104600243578b570b2a29ec5538a430c1e11ec5c2853f0152192c66a901c8a7f1b7c36e88230b2a23bc3b182e1075a27ec4fe89f5190e301c49d86f50b8e170429f86f90f0a42da29fc54d0a7e1f2237cc1730d0a268c4d588df113605ac1f291fc8deb1bd437c901491df208c1d1830912aa19242d988ef12320fa4606495590460e8c184859519a627ec4fa8981190e24ec758889111c2242c48d816b023605bc2e248ef90460e8c18485950b6622644568919123a238c483888b1276320c4fd891b02d63b647e1895488f707245bb8b23104600245ab859516fe29ec5538a430ece354c5c68c8925fe260448e86eb08f602a432585b088f70e8c18485b30c924a7475890ab0f221a0423d46eb8ece072459180091aa62e341f48823061209fc5fc916112c248c431393130f06017c9728f6f0ead16ce45688b1111623dc188c0a1063a0c841a881dc838707245918b8b10462cdc1d1830916ae16545538a430c1e23c43fe89f5123225044178905203a070c29185ab063a0c841a8828d113222c447188f7062207720e1c1c916462e2c411830916ae16544ce898b11de2f543fe894111e227d448883a300121abc5bf8a7b154e290c307882f120a40743af85230dd63bfc5dd8899115a22c446588e3120e256497f85b312aa126c2a68fc30e0a05ac7a481c3123516ce1848595133a262c66b85b292ab0e8c411882f120a148c184895502de0f9e1f391fc8b670c242ca899d13161ff44a088f112fa25fc741849902d611fc8fe85b307ce0f8c78546eb83922c8c1d1882316ae165418488f113ea20bc3af891100122dfc3758b8d07d213da375cb850746208c2ca830911e227d441789050a4618bc80e89191c962b0c4ce898b11de2f543fe89410d5e29ec5538a430c1e20fc3758b47092e3f4c2e38173016a25542a6870503de3c341468efd1a2e358c1f0928d1619255634289a313562eec44d83e51df91bae2c5860323a500260e48b2316fe2d5c051860f1722433c5bb800908662f6c4028b8516ee1b7c36e87f116da29ec5538a4317160eac32088310dd627ec4ff8a93130226d409a90551d62222c47389551aba14642ba847e97b710cc5bb880516ee1d9c5b68a7b154e290c3078b8b0dd719041d586df0dba1fc4184859510622b7c4fd89f513fe2604643893b136a41548858eb108ee222c448888d0dde239c4aa88e103ae357428c803308fe171c44f856902d646c463a400983922dfc5c88b6d164629ec5538a4316ae0c4c3078009166e329c5a38e67107e20ac3208bdb0dd62e12885c0a90c8616c2715c7851c55440e05485b0a19f07245b68b570b2a2c8c70a8e66913f178444f49f1876a27c21d7c3ad075d43361c1913ca14f0c4c8534e0b904a) (ReplayFast.packedGroup 6 0x2b4603886a11f7e06562868194957f1ebc13c8fcf154714343ae4a818d3e3e4c28587ad175618b42719293072a1d624b3ce6712ce2a045b38b7b103e19045b98b3123924c8468f8d469503259c551868515022a548eb4aa3975a37f454ec4e325252a5620f87af21092a06350897494cf379c3849083013928ee19d9081068126ae424884507c21e0c53c49a3903e0c1c1f78345268d259e3ff8a1b12ce26ac4d18b7b0ab61984342931d1f32049c3af862b1c0e0e641f08e671383207c77991c09357268c34289a58a16464c98e49a392ce1ffc34289a30d56379c0c181870312381c1cf87090c560f7c0ac809d12d5268e34287ff12ea475c4bfc8b70eda378c5d88e0721cd06de0db815521cd25d6038812d0c4e18b42948e070cbe0e740ad8e1312d7143413d806a92cf1a1481e88691f2a324435091d692c318147f849559046209c5c7489f8012449239ec25b04ae0b04111461d8c3a2f0441d8a808d0b002489345ab930216c2066c42309a900263078313001219840208b5714862a9c5bf8b230b2a0c24066868d0d121a2c7748b8d01d6209c3428b77100a2e2c1d586c3170a1e141b88205108a2c341788e3506c22824503820d016a094c48e8c8713ee17140eb92230b560c82361c87d05ea1d9c3cd87e68d0b010400480cd0d162c8c5ab859516fe198434286dd0dbe2ddc4028b8d166e0fa41d1830914f62a9c5218b8b215a42ac65985230c962824503891d13ee24f477e85b28d0b2e349058b36819b01045ab8009172203345bb8b6d0b2a2c8c5218661062620145c5864124463c4434289fa819b01045b68b570b2a2c8c70a9129019909c61b3918a819b2ddc020c009008209c4030868b0d121a34330889f0e7a1ffc3fc8e990d86033440086cf8fee1fc45a88b75168217846a140cd86260334400804b06262de45a88b41157a0eac7e9898b1886098c3678ad48d8721ec18986010d860814472c3771b25227e3ff87f90fe21a2c344868d0cc2227c51d8aa320c22e0c5998b8105524a2485590ad109219243258a0713ee24f477e8ea5116a243c72f489f8cc21a2c3f8889f1d32200491d8b51168221245fa8fd2913f198434586890d1a227c74c8b351412281c48e89f7127a200436f86dd0ff21fc41898b7924762cc454f8a71146e28441d585bd1dfa19242d9489f8c0221dc3a0881d113e20041a187f916f22cc454f8a71146e15ec47289ef1252247e37d8d48913f45b45bd8767112909c6138873d90022dca39dc743123d09c603087ff04e11cd6300896a84e3002402082711ccd1b0e0668741113d09c641183130d1a1a24345866104e221ec39a86c312aa1cec4b08b510e7a48024b0c59512c217848ff8e2b16891cee68c873b1d3d255641189550e7a1d1c5a892cf12c11b0e411887b0cc211144aa8377103a17743618601009625848ad82f108ba312412c4961861216544bf849716fa38ac5a5495590460eac1848313040a3a8c61592208e6b208c1898271061203343e6859512ea26447e989550e6a1d045a04955913e165496789751322200498c489f8c02162c7de876980923fba066c87b088a06c41bc86050a7e1d0c0408ff1021e0434066906b004a0bd42078fca8d9f1d0c243c3770d9e3ef2138c30904e22a545ad8a2d14ce2cac5ac882721560fa41d186490c9632cc5048a07123a24444fb893d0b3616642d48efd070a0c8445881bf112109c62ca8309062609c4411897511e226744c889f5140e3f4c7c192870ebe1da444a84871d31225643b87410b16327a3b4cb2919662d2a262cb311c962af2020c00900821ffc3b48b5316d2177c58f87f70cc20c4c9358b81098a225475b8abf1e2234b426989fb168626046439055097e170244ac69f0d4221b42cf9060898b2e045b484c5163d1da63ff80610ed222544b087f10cc2227c5ad8b5516b21e1468f927c913f1da41898f090cc2227c2698954913f200444f4961862625843a088ef1e1125863ff866112ab200471d8b79238e4c641d58dbd253d23be43c837705fa37e435581891b81227e5bc91c715be2af244ac0610ed21ffc4008b7916f6471c76f47fd90023b023b4c69f0d421da4436859f0b591da633080610ed21f364008b508ed33b3c75e84c58fee1fc418985df0c824a642628f1113f60084342c981190e00cc2e040878fda021c3f345ad8016003c00688011291167e20a8a9c8a7f0de43038ebe89ef105426ac869263d134e30380470e8e1554355818702fa2faa243ce17166911ee005800f001a26f213fc76721dd09c659c8b5926122e3a020c0411d9d070e3b48fb882e714c41824041808201864008b1c808320045688e1516cd00f62cf849912fd00260e480a316fe00240e187cd00c22e14591860f16ee20145c583ab0dbe1b743f8843306122d5c2ca8a7b154e290c1898041171a47943c2800106e22c340b980e7007a1d7c7f289fb13ea24746018fa71ea6211c1fe8ef9117a223449a80a106b20c7201ec3ab04e2039c3078595154e290c1b88b0d06c21e141848a7b04fe2d1c2f0871900fa00f44fd84f7105e16f477f87611c4500f62f0849712ce340c44f870303ae07bc377825708ee00f4269427fa00206c41b08603008e1b4c6f88cab0afe034404b906b21ea4912138c5950c5e19445fc883115260bdc0f289fb0dde37fc4c08477178a)))) (q (q (ReplayFast.packedGroup 6 0x27dc4da88fa9aef19045708d25155d18463088e9897ff2ffc58846119006184268bd2070c5923ee320902d0d721aec3af8565033623ec4dc46119a2e20040db87ff077e286c62686610d321a747338d75165e2c1430883ef116e27063af89c09aeb1904598881f1a8e27d46018c8b10922a341f086e6989b25fc6264d25a676351a277cb07157a13bc5774d17836e0efc1b48c9d0ffe200c2e78c4c99ab173c1b48c150bb62ebc19d82090c5a106c624812f23ed173e1b48c9d0b9e327a626c9a512ea19522e7c369193a173a5ffccd515f12f3650389f70bda2ab48138ac49537075c12a4a6d8bd617b455a42498ba6175481282488ffb28cc5368a9b165e2dbc5828abb15da0fbc18389f089df0c1c451430589e213bc2968304836f1ff40db880123192c565988b071aea2b523fec1b7162a200c3fe8d190ffe221258ac80116f61ffc30783bf036e07243308d25179a20045b3884b140e27dc58a85eb17fd2f3644285ff06f62004401881d16ce1c5c5e68b7a97ff2dcc9908b75157a2cc45a09265033615d46264bcd96622dcc5ba90a1163a35dc5048a07141e24744948d03127a229457783e9104e1e141d18bcd070a2c1c66f8fe11a2e36741a28199011e3dc45ff4d25836e34946c9c80310024c9a692c7ff110a0efc0db81c90d3a1a641b488011956475c106833d01aa012c19c82c905860b44877875d04a20a8c3118bb29a3f39e48ab4d079e122c4a66ac307252132ae1b48d9a81e703cc2ed45cf8d321a742e78e791829327e34c869d001a430a64ec419210d32160f286ee94ab174c2ea84730493133c31641b7900606da109c4190836475a0dbc1b710023b3c4158b67077e084c2fd8cab0492252452a8b7b190a198434c869d193a00343af8d24990b32ac2ea907b1a3e034c8358b83153a18943a88626970748647d78b33854207b252ac3bf0bf62ccc54e8d930baa41ec312862701ba1d448354213836e2004767882b16ce0efc6428b8314aa252440b82130d321a740068d250ebe2a7464f8a512485084e1df8ca72432084c0f684e32661329e54e86270c4a04b428587510ca9084e13d821307961d5c19c850b05a21ed252ac3bf10023b3c6428b83036e20ac5b38641226a04bc6148a1b102e01346838b7b194e198452a884b076a3d1a653c3bf025e30a499885db2346329a642c801036e3b3c4158b67077e092466a8c850ebe2a7464f8d5d1b271a6434e92b31b230a8c0f64d5d8ba64094312424990023b3c5c183be836f3b3c415888510020efc0db85fb1a32366c1b48b831956296c13d8d1f0d321a74006820724ba075469287810a6214d41244d25a1de4b0a68fc5d520f625d406f4caba26a04bc6148d1f0d3a32ac0054d1f825e30a42ea8bd712ea329e7038a9d1f5e41aa52ac82b103e348c42541b79d9e20044158b67077e06dc0258b831a3e295440b88131a4a329c13d801124320f2c3ab8f310a161ed46a9c2c504b1349697d82090832455a52ac011077e321454e8d2526621a6434e804d14a9349613d836925f60824528925d0d322ec268fc94919aa44d40978c29102e204c683873d004e44647fc4d0781b6106420d8e7906792e0e415850d17062a74800862b25b2049c13c875d05a20e5c66bc2a507bd33564a49135025e30a402685d30bae1a748358cab84f243bc7fc87bf854a2eca0dbcecf105620045b383bf0bfe0dec0db87bf18563214653c75f153a327e998866116f63276415902d13ea300c4254c8584f60f2c3ab850b204a1ed416892c30ba530ae06a8c9c836f14345c18a9d200218ac44192d9013206dc08485d113d614d424647bf8f7e2522599c3bf17062ccc13d921907961d5c0f6850b25ea1ed2599c5fb12921f54861841922692a46624833c950300dc01c833c8f7f033c09785d7185201320dac45d08ae05540da464390062ba21dfc3bf0f9913de683884688071efc41843bf9006190c1df887910021a1420184f71f2a2ccc8eb440390022d9c32183bf10021ffc2018b7314362de432085df10f228dc5388b0716f62a04183881f0cda0bf43a18e1b23ba40aa540c6410bbe165451b8a71153e2bbc5838b7b15aa0c1c40f866d068e322470d8aa519ce355455e8791117a14fc98c9145132624bc54844038c861a14203836506720cec80d805b00ba1dac95e91bf1ece46ac3a188ef1a610efe40188010d0a1ffc54086430ffe20043428e6316f62d9c219838308060c94203836518be406c05a8511077d100e5b98b0716ea19b440f86410f0a339c51b8a7115de0c1c70d43bf8c82177c40f866d1d56262c6438c0513ee26c45048141185a40b441892770d76339c62c83bf02d20af42014c0d878a2a4a5e2c27b178a46f43cc800d025a0e7497783c897bf16546424bdb815e032c04e4bc58f3609e48de4bc190aa017a5d9c78125262f7a5c1c50d1a4a487493492272111190e401864297031c647224b7d8616386244ec81f0cda19042ef85951a8e22744fd89f513fe26046438c03136a3ac476a8eab1916330c70f8d6496a70ed4720449989323c6a5a2c127073d247e1838345123e268a599c6a112cf108442d46439002259a0cbc643032e1aea4b3c7ff12cd0b6e16d87c692cf259c5774ad188422b42540ca81163e2b448eb8abf957e04bc5e74ad1825a34cc5684b1f883e47a4210800f232d) (q (ReplayFast.packedGroup 6 0x3d3c4dd842e964f193428292b11e9e36942174b099fea48249564af38e3633c21dfc42f0d1a04b474983bf26252b5e877922d085e2fe43468bb09583207c4238a0713ee47bc6dc40e18d1a0382546cb2b15fa2acc543c5951ef526e687e8075150201b413ac27511a3279c5a2826e88f71a340da40859372456c23d9061150e2a3404280bf0bc6029c1a4803f060e07e44684aa3a14a1a344b0448790ee1d0c243898d0095278e40f8849192636e24f0c68913bb1a348eb49cf903e40ba4dfc29d072d26f615181ea93770b0c3f649a98ece22da176c2ed25d9268e43d844506f206c43028ff113131d24127845c92c30de40d88960909709cc549875a8d9f2c1c4258b51103e28242ca8aef060e24443678b7292570da460a8c4906751bee2ca8b008dd32de4317864d17f244cc1e0840b0812475c2a4c3e1245a44fc3af878316f6114640f8c9487832fe49838d99142101de5eb9001129201e45bc901b0a923664298875f07420f042288b7b0c0a2af4374891d15de00ae183904e80332f5c31292831762284400689891f5e0a8490c40179376273c4ee89bd002e006401589a913c6278403b89bf0e321e1424b859507de0d144d186fb12552a06286900117f2169491a4a1192921434800864d091a27cc4f5932b096927060b4843e877f48b413985a5073906de1838345080506d60ca812d21fa34cc035419580e201cc0ca40e1825a01c420d8a3b073e1c2487e80d117f225ac0704079877e01e434d81c915ae1ffc40181b5036e21a4593923310b5092e206885a836b1a6c3ff8d570496203c939885b083e10745f181b51581092e0398ad0836f01cc4ba41b58aba345a03cc3bf00f206dc0e486610d321a743ff8803049617ec0da88790a7e1d047de922523b6487c78482f5200a4a2c55885ed0f3640aa0dac80110061ffc3308af323ae06d45bd8b671cd646a450389f71cce19045088b1c836b17ec47d840f06760ce42e8820d05820124182880d0369092e4008803077e06dc0e4869d0d3201e412591d910f20ddc7de82fd0e8617fc043804b1745092e4008a1b0ffe0efc0db81c90d3a1a64330807915e6475c5b389c1049629562f58b409383103c50e833924860b1c1678aa284972d9c5bc8a2f0c82092c6968b1c849727d44ff8c03136a46a435c824b17111ff605383208f6b0d2427b461180b601643c045cf859e1d722a5ca3714e22a7c5de4299807600dc2ed41b78ffe06dc03c83bf0a9617ec14c853f0f6a1a6434e8bff0b9e184452d47b58baa41ec52a84cf0f6a3564008840b01bd0a661df854b0bf61ffc3fe807905321a6434e85cf100620048eb840904f2421480d904900ba14140f6875b04ea14d484d8a3c853317ec2e985d5094a12843da827b2372200c40091d708122e0c842829903da29ca3dad2a5012e44d42048e128a971ffc3fe81b700f20efc40087b50a961a6434e8bff0b9e2524308c00d08121b9a2e7c69d0d3244d4204800a8a970efc99884e30c22173c00a827b178a26940f6804d03aa481c110854b2601173e1df85cf0a0a1dac68b91bb00751ed63ff880100f20efc4e087ff0f69173e1df85cf26611ff61df87fd100201e43ff89c18d3a1a643308b6723ae2a04204908513824b0a3fec7fd10020efc03c87ff06ee06dc2fd874720f63afc2ea8b09099e3564205897f8812475a3fec3bf00f21ffc1bb81b7266225fc3dac80100f20efc3fe8ca704f60f2c2a487570a1610243da4ac795ee2c3c1838af7161e2b14548c3491a212a065b391d7081209e489a89490a1a2ed43ae89c18ebe1e0c5bc86411a422dea4bfc87905fa1d0c77647fd877e42240db807926622a7490e89490c2344d4097840b081230a432a45cf8cbe049c3168baf0a1a00da0dbc079080e0efc1b28c5f01ba0ce40db8699251e412484241b780f2101c0db83650672406c02e8505176214dc1e58f66836f0efc03c836518be03742038a1d0672173c64e90411cf23a2428384ab0c5a189409387ff0cbe14cc4f54079877e18440e4866110061ffc3fe880114361a740db8e67145e01e45038a4d16f501e651789f7127a470494d875f0c5e4a2c97292091d023a9403c825d22561d5a3fec7ff1006286c1df861103921a7434c897f23b623ec5638d070ffa401247dc0d506d623ea4bfc7ff1006286c1df861103921a7434c866106d22a04106833907c22a044bf8ac7255e27048774a81885a4a3a179c2f3041a09624bfc0d511f72a4472447fd9e12206c5584611836e0efc30887ff1436200c40088fb0ffa1ffc40183bf150217ec4bf81b691f71ffc40181b715020efc2fd88fb193e25fa5ffc50d25b21e6c7af4a818c2206dc1df87ff1436200c4008a81189a1ff633086990d3a2dec5bc8d750ff92a060db88030ffe0efc62686990d3a23ec64f92d9001a002c40b8a8091f7106437347ef8fde1f9416282fe9037190469247fd903e2cbc5828ad3202e2bb2308c7fd16e20efc0db861110061ffc66a881b17fe2e3a3fec3bf036e1d0c30885fb100620043ff8a1b19aa206c3fe897f0cc21a6434e8b7911f6417c37388b707c227024bfc97f20f617544ba906a90371ffc2fd880306f6011c6cd897f20f625d440d4d9b808e1a6434e881b0dce0bcc624906699ab17ec1b485cf19aa327483d8bcd81ba41aa47dc81f1aee322c5038a0d179a) (ReplayFast.packedGroup 6 0x273c5bd426b8e161fa210ac05b1c09037e13582150ffe005c39480df0f2a09ec1ca870f0eae09d4105876708160a6225acb6f0bbe2d62135c21501be1ffc00b8729134a005c13a840b04d50e5628587a917d1085610a87ff002e20046fa850b153a189210ac0df042a0e54205840900190e5600b83950e461cc410a87ff0533005c4018299001a4adc6c88fba872b037c3ff801704ea102c14cc80312e9085606f80170532102c10a8274853312d410ac0170e5e1c8c3ff80df053204b40978395042a400454e8bb48533005c39787230ffe037c31686270a52143454e865f21de056c709806b042b0a6410a44b58ffe037c00b827504d704b4135427580f231245f1870e84d7005c40186270c5a381c294850d0cbe00e40ad93011c25037e06f87ff21fa005c394826b0f3e1c34256827484df47445b78b5916722c3c81185c084d7005c394826b0f2a0722135c7ff002e1ca41354039807200ec389426ba1fa091c3ca8de313f2049c60940df802e09bc3ff90fd04d612d403984b10ba6176c2ff80df06ca0ce44008813042e4224995870c896b1ffc135880121fa005c25a8a9d0c4a40043a68a79053113964068456896f12b45cf42eda3a22d645878ac518122bda137c017100209ac13782ed153a37d400b826b05da20041378a9d096b43f40da8fbb079b003c006829885db005c13583cd04df2f5c312862704de12c425a855d240e254414c426f90061ffc3138127025a18945eb90010a0a0a6488f826f256d09ae1358801002e0bb46fa83cd15390bb613582ed002d12d603a807309ca18921e0caef060e2c1a176cbd70f52400413aca7900dd09ae40080170ffe09d4397826b153a091a13ac7ff100209d4135c7ff04d5091e87e81b51f76003c006803b048d09d654e90fd1002005c0da8fbb001e0852135d0fd1002005c0da9001042a1cbc123803b049329e43d5800c848f45f49364215896649b4109c7ab23ad0726387821503a64aec88d408596a22dec8e48ec880f31c4c824870c80ef1ea464740418aba156438640198e1e15843894017802e200403c868b10d6215c0e48ddd0f5a2c7a00bc0791436005c02086870391005e03c80170d0e17dc70685d505da006443d808520f641ac2048076810b1a1c2ea82ed1aba40943268bf9226609ac1cb84070812092432a81b10aa61b6200cc079002e1a1c2fb85d5100200640428741048d021600b80790bee1a1c00c907b0baa0bb483580851002200c3ff82131e9e038484e922d13e6016466b827484271a1c10942ed825a06146ac408590061ffc3ea8cd501ba294495989e711a20e5a00cc079002e1a1c70690250c5a04b42fb8d5d17f209ac32885d5170601e400b86871c1a4094316812d0bee35745fc801917c627a200cc7ff0d0e20044018212802f200450d8079002e21ec1e080190cc21a2434680850c022c1c8eb82ed0ed2205485183a12266193436d81b116890216400897f1002286c04286e723ad021658391d713462d4455e8eb31811006600b807910f6200440187ff003218048288077081610248eb857f0da21b643178bf903622b2200cc0170782200c03c84b50102006455189a5213a1db403b88b70816021203bc0e120350066400801707821ffc03c8b070dd200642058076896b005c40088030ffe01e424384b5081600663748018896b01e400b83771ab2049c070913300be0bdc98a43c180f221ec203836518be0ce425a83c10d121a3494743c186ca101c03c887b096e0f040d8860325e244cc22c44b5858e0b041cf845d03623eda1e0c365080e01e443d88011006356425b8099088a06c430290d11312043a00bc0790782198400b88010ffe27845bc8b7b0dce22dc1f0875f1bc6278c1d090e685bf0b7c25a44b79ab23edc19d44b5a0d624aa1e0c01710021ffc03c89a5213a09cc3b688b70eae1e0c5bc8b7b23ae04b40da8627073a0f8431783a1139d0efe43b8743131909b63c189ce802f01e4136801685bf0da464e426d90021a343ff868923ae200c1368279077e2c9c56b8f4f05bd0efe1cb839f024e187c3118cd71611005e40088030ffe01e400b80e104260efc56b82d105bf1e0415289f304eb1d44980421381c2356487e8127223e2a0466b826f24322522070c05d0c9a2ec200bc0790ffe20044018ecf002e0f8410992830a1619345fc89f3245a1e0c3af8ac116f5005e03c87ff01c2005c40088031ab2049c04c827505be4a0c285864d17f2447c66b923485bf475c13c9085072e41244dc42758c021d1c1b482df103a0cec94186cd138e3eda00bc7ff1002200c03c8b79002e1984344868d16f6475c367826d8832421413c904918da0d0419c836b1455005e03c87ff10022de440183c1002e12dc25a85492001005e1368275164e0efc56b848d04f21e0415182a513d647ac7fc801684eb43f423d8a110032366453c8549209209d2136cba3164e0efc56b848d04f21e0415182a513d63fe41364ba3a1fa11ec508801904f629e45fc8549209249721e0c0790ffe20045bc880301c200643288bf904e6152410983c121fa335c1378a81242915265fc82730ca2193431785490a160f0466b875a970746ac6f1875895934bcc5648aee8ed321ec30088e5088a1da2176c5850d8e44cc17690e700bd2d165a88c0915792b265bc8b7b16a22af45648d5e9377))) (q (ReplayFast.packedGroup 6 0x36f441a461d8d362e1459b8b910f5e1a7c403907f04321c5430e8a8116ed201e34d8b570b2a2afc59187af0cc22c34551894b100e2b0456d4807957e201c5914ac1841e2ac68cf8b76900f0f8c71788069547320c3bb8b57161a17041f1848f1f2249340f78e3315b520de41b875695031dbc874920909650f4622b845d22660f44152815507b929be3208fd5198622e41db88ac94cf24a4643832d19323b2252dcb1b0bbe2c5a2e1c5950b8529465b48b3f1fa62d3a4c4c07100ea09d46d047dd8fba262251ec211223928ae10c8ca294230d9c02382f293db2c5458e435796ea2d9c55e8ad523da0d5c59849e180e6142c83749499292217a4eed1f115e9147e1ba8e028323064453a45198a3e146435c49b9894611d24d2cad11dd1268e80086250c4e14140908de31d0926368008627009a05fc600403d8dba00f24c4c2bf0ead13261d68f8521b903ce24784c901e525fe2b28cee85f30be412d82a30fd125d622c928508b909c62118270854f105c82e41c98f4e072428684b31f2231241638cf70fb61d5a0e4c1c9146a0b2467b424185ee115412082a69293215c20a8886928b21c47ef492b96522bfc4f68acc91df2c948fe8b388fab06946a74707841e467a374c4a309d50db63d8836c8d9f1e745f046cd9ce601aa007c69f0d42003a0dbc3b5036d195668f90491aa5188e8fd8427189241d22e6c32f187646022a4c69f18a913963d58944896f1ea489f439384220da48388d8484932b8c5898afb20222ac20e4c7ab0eb9037e00b80df03921a842108da08393037c00b82490d361a7c0e4872f09ca12dc1c944e5802a003425987b314dd0e4e06f8249002e1a7c55f839285330a645774393801e39e401d8f908393037c124869f002e07241c984b7957e002a0e4c00d23d21ecc0e4439381be092434f8017157e003c01c424981be005c1ca85490726139400b87230492152400b80df072a12dc3d3905c896f037c00b87b100de12dc6b090888a93005c06f8395025e309a1cac41f21e50e4e1c9800d072a005a1c9c0df002e00e41c9827521e6003a1c9c7b1095a1c32124c0df01c342e400b40df81be0e4c346801704921ca4070869d11de06240968071217e1e546998f208727005c06f82490e5212241c9852f999200321c9c0e1002e0924394887901be122403c83930d56200425782750d9e1c1c4a4439389120e4c006854887271e8417a8cb71b861b1c976424981be09240c4812d002e03840be807107261cc4384880d102a49d21c9c80101be092434e87ff0d1a01cc33083930a5e123c25984731106138c94987550f061732297c0df04921a3434e83931c7606240968d33002e1ffc0c386610e1a1e0c297806b18da02746f38753013e0e84441862f0caa187c5ad8b711712188c5a54655970e2d645a48b6f0c4733a46388d0a8a5f143423a848d11050e4e06f82490d3a03840c4812d1a66005c3ff8ba90d1a061c330839300d602746f3901b0e12027c0ac83a10a0a2ecc05988830eaa134c317858f0a5e1e0c3e8848f0c46187c5ad91cd17bd188e5ac84b517bd187e40f8d231089173671d8b7b16f2207c42280859412321c042448d8a6612321c9c50d01be092400b80e10312220c25184750a66406a124c7ff01be005c12485cd0e46188c1c984e5872a00321c9c01701be03843ff82490b9a1c8c31191d70ffe1c8c31187312572156c2b18df52636086c3ae8a151766101c1b2839309c91736244827500f21aac25785cd226a296c40086cc8493005c3ff868904921c8c31191d684931a2413a807904921a2432a40e181be005c07087290912187c66486e9001909be25a826e8c3f005c06f80e10e5212243ff88030f2a329410991bf024e187c34687d491a32ce41f78b0e8f7f2c0437d85c08c3f09d430f911a8e0f091c63644898abe158c38640e18ffe005c06f80e10912200436686e9825a062469946cd8c460032244c0171006038406f86cd0e461efc31191d7025a1ba4035850d11062a743aa84890e0e27aa3dfc0170d9a1c8c07080df13ba188e7dd87ab04f21d7431187bf26011b3636680e101be005c46886ab00f209d489a918291a31b3400b880301be04b43eac1890dd200e428688830ea3381c1cc46e9830e062453346e7a3de20c2367c6ab22ba01e2366c01701c2037c346807904ea19562a4861f8f5609e43ae8c6d0a1a00ea2a4c68d25ae002c01c42cb858a0b043874247858e0b2c38740e18ffe005c1ca801701be157c2b18e270e1a156c344807500e6204c6fa89f3153a14d486b84b71479037e00b80df048e0382294c4b11c1911ee222887b0c0213c4472804885330f0426242478a161ea499240e181be005c0708795213a084e139876d0ead038606f801701c2084c39787ff048e42744068813221e05ec00692b705463eea123c1b50491084e070827b01be1ffc00b909d00b2200410983e104ea04b4313839d0c5e0e8414c8bb8842706d412382a3256d038600b85290e5e1c8c06f87ff01c24274058847b04262f5c983800b0b4a3eea109c21313f214344f9447ba13a016440187ff00e2065423d806b1c2605ec059880d0c0a1b62294c0df0ffe005c070909d0a5209d487e824700721dcc286800f0f5627ca294c0df0ffe427402c8273032a11ec03590e107c24c1c31783a11772200414cc7831cce) (q (ReplayFast.packedGroup 6 0xd343118ac3008e03f41ec40e9961a2c8c59b8b570012146c57a8ac301d2079c5bb4819801a21944038b2310e62cdc5c5886f170a0c3c1f187af0fb625348268adb0d16217c0388c491561201e55f89a48edb1db450987e6869700343458c3f0696002c0c281811882300431685f5204904c6006868b02611e963d290068fb7208c2a447a58ebe37f23bdc809227d1b2628587ad001a1a2c5f4909d0c5a4b44981469f801a1a2c0e4869b0d0a0374005469b9b42108c3d24685801a1a2c6208c010bea1b24800804c8c13058c09b8e688a930034345869a896f107442d436d8ec23b121a5d217187d0c8e38b86ee81cb0c2c0ee8322801f0694988400d81ca2004072800d002e1e9c42b886d1b421b3c1a580df001e1124550908f06da189c2ea84b710321c3a1b6c0e501be003c00680171b421e9c42b886d06961b3c2248aa106da1cbc3878627096f138c54e926088931e942858df5182e12da1b6c0e5001a005c3d3885701be3684794836d09662034386436d81be005c2a4886d06d90ebe23984b28697039400b800d1ab50396007800d01ca2db434f8b231d1a2e2c4118641075e3ba41a58c0101ba034c5868ac3061e18245bb43af8f5a0eba1a5c44916da3a345c586410d3e2c8c41180e5001e0034774868501ba109441d8c6315ea0eac1848b7706962b0c0538c5108051a165868b770d3e2c8c187800f1dd211245b68e8d1716190441180e5001a0d2c561860990122bd41d58349014e100a224cb6d1d1a2e2c320869f1646208c072800f001a36843d390af09620f848cc87a5166e221c5868905074a0c3c4fa893b070a09743ab876716ed111e8b28fa8879b1dec3f443af98522eb44f08125100d0dbe390870c86972b4406982a71802263494b804c854f034c72a40e986de094a005c00b07990396006869f16da1a145918da10f4e215c1f080e900e6142c6fa931b075e1d743af8c171d4e440438787150022129c3048e5d1716221c3c091471fb61904411844708920394040882d101204348e140e98d3e00343428da11e520f843d3885716462d5c5b68b91001e3ba43d282a7030a05ec5868b37061e39745c5888718f219043ed8927120a1c3c386851b13f607bc2598ac3130235cc67483430696027c07443af8a162f9498d8a351d4e1c3a1d6c09f1b4d08a61d68229075d0a9e6d087a7054d20ee42f8d2f10b51f6e3d3872b0e5a1f6c25987571f2220de0e9821a8f4b36843d3842520b91a7e007800d0d3e20dc4d2469f8f4a3ba42108d310d3d20de3d6850b175618b427181271781201e42a865e8f4b1eb442b850b17563b7441d82730eb11c8e6ff81cf04451a8608d838a8cd7126c335469f8842217a174cb93042219bc8c382e88cdf08448cf466b8cd63b2201dd1e3160d003e006803b002e037c87987b305922f846b08857001e2624877875d0e46206454e852b0f021754313805921e1003e00680710076005c3d980df21e60b34007807513122f4c7c8403b801a00ec20a8fe6807700ec006866f05a2252413f8b768cdf216c42f87a5110d00ee006803b16ae1ebc3378d968d3727dc49e83a522b119be42b82c9106d00ee2dc803b157e1a1230ec1e500bd169e337894289ab422c8cd41c98f5e4cca01dc7b3001a43cc1668071072a003c01d40e99b4e2b6a01dc0750b721ecc166913916ed003e009871508e641ba006c69f0d4203a40078e790016003401d81c91f22005a0e4c0e91ad1070e3cb8a2281d31a6c55f87af01d2005c0e184d519ee21b443085c30b4e072471d8a5b096a1cbc123875710061d7c7c18a01114a18742ef8b2b16022d548268ace8c3b2cbc30e8b6a8b4f005c0e18cf70f5e0864406870e839303a400b85c3038633dc430886d09aa1ebc55f82a90d36198440381c90b4e2cac4e58b0116aa2b3c1d290448b4f201c330869b05522afc3d780e9002e070c26a8cf710da21840e485a7165e1904495848f1d92262c4fb88669257389c59845a7802e170c3d785a725462c2c56c9271120a0c3c1a58a6713f5169e1d280170b861ebc30e8641120a27ec4ff8a011302321c4da88a520aa342c35c8477125615942d387d0906b00bc6b2461d960a2b4c18783e30c3a41320e4cb1b14ba2a3c5908b13162e4a2c41a848f1d92262c6438c0513ee26c469f81c8906b389c58e480781d2005c2e181c319ee218443684d5157e1a6c3308b8716b22ce45928b0f15ba0f8c403848f1d92264c4528e2f1435201e0e1801719ee21843d78e2716f1187663c894c8b871cc427241c3802e1ebc350869f0d360b3416482751f221d7439790a881d32afc34d868503861874219869b17221ebc55f82a90cc2251453d8aa716da2d5c5c28b8b0c8220d41928f07091e201c4fd89ff1302321c4da8ce90b861ae435d808b02ca03a42b68d6490cf34b48934835957e2c8c41186410d362d5c2ca8a7b055219845868835131626bc7418cf50d721aec061856d00f6050409f85aa906b2afc4fb8807a246488a30ec8670b3d070e34d8abf03861a120e4cc2d16362c84592928b1faa415466186b90a3229d453787631069070e34d8b910f5e2afc350869f0cc218740e18b6d16ae2cdc5918b8b0b2a190448289f5154628ac10c81c90e1d187634d8b91157e198430e888719ee0b348778f910ebe123c5ab8b3716462e2c2ca85c1074a) (ReplayFast.packedGroup 6 0x31863c28fd098b32cac5728afd154a2aca329caed169e2aec44786531ef53146210841f1539313662b885b226e1a9454e4c4b8f5a2a722f8c5750be130fe3338d20987744cc1cc4a91860e2a425ebd00117ae01aa3edc0990fb5294664389811c7615245284c33a01243aa4d4c27b073925ae62587671352084c3aa8757153a46fc4b58bd71dba056c7094c318c663d8c6d14c278dba394260bc417082a2a72564d15700e219520efc1df1592497260ad2db171530462578c0b8ba61a3c52ec5d714ba174a604cb57158617a45a34c01a2d61d547dd850115392f963928be1891201e25edcac30bde2d1a5d1c52b21fe2e8a5e9cb7b177b2d9c3338b5e9773165c63085b4976b165c5af4bb3830e3fc25d7c40b072d2eb63d487ab15392eae88082c91753102c54e4b198bb61754254860c80df2c64422406d8312359a035c06b00de01b454e4ba38e9a1c325cfc7950ed61fa42928754971344cc205845a970f06c4301851e970708443968bfa96e318dc5b047a18f421e7c54e4b698dae1b542c5860a96973d542ed47759852142c34c862502a21ea46fa89e9263a1dd49494a5f894e297a5a4c821127e267c4fd8387070a185441981cb08da145c1428e20968b2e2c30f8b8c86030a4c180435d86ba3922551c603008e2a8a59fcf9d17ea3e9251ec423084a28f454e4b2792a627d20dcc0471ca6035467f817d03712c86337803904222e4c5f18185067929660048a590eae1d54880805d21fd296600487710ee643fc880875c80631a943518a9c805f00bc018903514b10af642282bd10912c6e394873104092c5e1ba8c32962b15d4319910c96273ecc435859f162330c454e4b0b90f62072584c425153927b649489ec95f747ec42c856310b52b8e03a842e95bb011c81b4ad99806254c7654ad790da167c6178fe30b5917c60cd85f10d812b4e28c85ae944f00fc513435b86b63c22568c29f06052b3e30d851710592b26149825495832a5c55fc07b0d752ac6318859718152a8e2c5874509e12a8617e87451b1d2a762d68ee8932326442e24a8f9f4a19dc71c4a8b8b3a209433b8d429503260451f40fd860e03f2453c663114d29be3a18c10932b18044ca468587de0d141838684932b1d044ca4a6d8ee643924a4cb6f0d922522533c15d0cb914b629685330dad033e06980cf0a5e00da52ec5d1030e01e252dc5fb146b12a43978a2b8ba6122403c81870bad288e1d08f7880732e4c25782110e4e006433790f7007210ac87a8bcc9427282442640838da21b640ab808293f321ec30088e4828b27dc60288210b2e3de441681450b5d15164108005011a0f4c117854509f5278633686631622002458149cb903e1e1438c85e5139619b43fb8d4293973fdc63d42499516288452c8aaf15fa2b842f1857b014e09247ba80df160526961d0861e931b1c8c55e44ed8ab613b24c4c46f1a8125265628b39161e2e3c5b1819b0bda199c69a8ca0928b19b462c8bf51d91250e75180090d152196259914b00ea2192495cea11d02492a492ca1f1699227e7ba8b7890cf2c0c1f78b2c90cb1e7c8b4484f956e2d3c67c8b2a90770b2c65b48198d263cca07ad05b01e9201e0fc84950f0e1c0a3edc70921060e623d2cb050cce2c0a3bdcd812496211a391c0bf0bce3e6a37ac491092a2e6a364d09516c618c45b746ab94da2cfc2f78aba8d4f394c19e833b0d261a3c6244685876a393a1c9c7310725173e75385ce89db061c34d42a38df21bd214ac25904ae0bdc0f5426b98ba2e4c2088be28483128c24084ec8197011c1ba868505fa46b46ff8e79034a032c15182950542090483c8ca50e16137417c40cb808e109c17e8375235a37fc105826b034a332c342805f03d6032c79884a3090213b4353800f08be06140ac81048d4f1f5c8d240cb86ea02b4065426b80b601742c381eb090a31ac13584ec8d3f0dd4023872304b11a6e35380090d5503ae00480ea8a931a2c2a485b08d17165c2ca8b4c8d0b083c17882588c473e6c5a84557a12a495a2a4d0950c622d8a224c07500e20bc412c8c4908a9109e40191228197032c0d28da687b3155c2b186d886970c4c50d42d39a521712005c5d501a6002a161c3b505c63da421e41e7876a0fbc6a38f031402247449488a506363d046a4413186a60ed431b898481fb0d4c1f78f3501d324a478140e196463fa457a40a3909e21440c5400d82ce05941974009801a0384006868b01461eb428586c91ce20b4c42b886f026203a4004877b15e903a605186c9164600343d68e7117161a2c03a885710e62cdc3d28a01114a217c039842710de2e141f084490cde2b6c7178f8a8147028c006868b1a720d2c42b885b0f5e3ba4210889e8147003443288070d16028c34d869f113d028e00688651716201c591882310e62cdc58683e3061e028c77480e901fa1a142a480b501a6249c492834d158503f60068865100e227c074c0a3001a219440388730d163684550908f01d23eac62040e9801a21944038b2310e62cdc5c5886f170a2c3418783e30f4e1f6c4a6904d15b6249c051868b1b422a847948ee916ae146c56180e90e1e07bc1058fd913f22f6c57a40e98e4e2dda051c00d10ca201c5918b0d061e21cc59b83e3171621bc5c2868b00e21ebc42f87db18920b0c493894d209a2b6c40c80a301d21a1405a89250686)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dcc4f28b1304ce1b7436f8919123a24a418e831b1fc2022c4444919904224fc4fd91fd19962e92133c3450992293c4ce891111e207fc0fe894d127e27ec48c8cdf070a2e9418e813f04ce1d8486c4b1380122ed24e4d0b90d5e27244008cbc939321ac588880113912b9631b89048f7b0e8c3de4ae190062b924e4c5f71b86018441f89430c0218145a08b73160e2af424b89c9132624bc28d8b131661269e4d38aad069e2b8276cc0a7157134be0fc8d2e9dab21ac81e8e269da703547a58c6501013b1641f8f089d8735e40304ec18e623172710ce211a5935a66b4885a828b18dc0a24eb7854e2a726e7c3f31b9d3406349900293830fcc4e0468380b616242998682942317f40238a111a020694729855515393ace43e82fd0b1643526eac63d1ba93a8e4378d6f1697332442b47d9835221f43ec85891711254631b8bde8e2325446b580db0e2208645a54ea18b3a18cc91785c09d3f056c32f4e938d3a1a6454e4e8d90fa1e847d187a1153a0bd43f34c1f86ce307a5f0c5d70ba6034c5f040cf895e12c40674e898f421fa260fc0d5183d3a163018a849d031a0480f4e79881e104454e4c6985f6017a04dc09b02fe004204dc09b02fe04ca3c7cc690f1e3db2739d071067139c60b481a09cdf1e543b6cbfb0eda3a9a735c67d07e6212258bc1b110fa2c5a734c3b51ef1387e2548e1e9cc7162c43e883b0f42323a72cc0a71ac939568578cf70826298a585c3651615229e2ce88a6986b19fc61a4db7895236da592c63117e12c465888dc0963b06c41b1845c94332c745928955001228622d3cc831806169c3f98dd08563153415888b88a8b165c41086170c2a151408c806509f5349e1f98d269ca31e341f888469c9f01845914e4d90da465466ac41310b242fc66a4e4586d635cc2ff80d51c92005c2eb8e530abe06243544e4181b6176a71cc6731ff538ce393826b2019051660281451ee92c764028b1c83730d9c2fe81b89c570c34050831e9c532c4483f8e279992216a0b7c16f02ea480a711cfe51c433d847524e1f8bea302a70bc4bf098e16ba430c86110b103d607a85b0917739f445d40e9868a03a2137c83f04dd173618385cc928b177c4a242c386a20b0a4c4c0151311384e1878f1298f30d4c63c47dd80123a62335c5df0cd50b1616287dc832f17b40cb4e0d8bbe40a2097c79514c9048e3d3875480d7048c035411d823a01aa094c12900d5036e06d806a815b02b403540af815e01aa044c12f00d50096044806a8027004c0124133802604ca008c011026538162128c489c072ae47bc8ac49c0340247bc4dfd83c20944129873f009537ce0c686d289d715fc25284ea9bdb01d4038869b03911c06439907f0e0109261248b0096b72ba45a68b5b156e029c6194da596c62dbc3318b588bd317a4545415582aa052c4d44991956a2aec6d28e58925b1a2c5b18b0f1be62b145ac892d017e178c33b8990971f18dc67948d191a22e3a4b3c597165916b601889670b59105e436859f10ae216c3d684170b5937760c68442914f179c4534b11a0fe10945884dc390d63704210841f16213706435885b10b21ebc6644dbd8cee2c041f78b2a9b4b2aec3338ab89b37190466c47d3908a2824503898113ee20b43e94ca389ca01da5fcd23d1be5287650e904100d528be5fc8ca2824b0494035495592aa28bc5924d978baa176c2fa804c8dd312043744d918362180c369407780ee2a7214fc53708b2115c0ab829f00bd363e8bd91a48d4f03543534d819e32282261fc633187d03a60748fd89af3081450d4abf8cda25f46028981180630dc4d781411aaa0af455f4c6798ce0c6a6bacf03076a37b26b9c36b0bfe394c5ca8d75143a35ca6bac5ff172a12c4729818911f535ce8c185d108552b460c482748eeb200400b8d250eea170c54e44d584b6095c01a82c106062b4402e875b21fe135265bccb7052907ae4de81eb00ba2cea15dc2bb155e2b841a98afc93c32c144f08b009a4b17fc0698fb098a734946294d6b895e1c326b4c4211539359e166822083cf0d440f34d65a12a40246694d5d99b22af26adc07303521a4c8874d5982f6443a6abc94d1d2d354e3b183b719d5353e68d8f789a832cbc66c8ab295ef2ce45628b0f15ee2dbc99a8b24962b208458a4d3f8f5a1ebc54e4d35860e2ac2464ca3f0b2e3d7215dc8c905762b925f7c20b17dd298e67b87a71a72062434d8afb14c6157c4a846578cae0f52698cd79153934be1f18a4e81af2c042ce8b02813b0274035403781ae00da5e4cbc919b108ce1198b5e93db27b45b94d29859e0b043f34d258bf61cbc2548ec30ac62972691c86d2071347e0d8887d08bd345e41089f7133620c430b83a102220e6a688ccd510b1341e22a8cff05260e5a67fcf4d067132b617a91ae8e0332b47d98cfe838b1b7c4ce81c50e01064635d81910d7120f643a883c99ff1a5454e4cf9985e41fc6b58a9c97e3198c5f84cf1925248da677c4d91cdd332634a8cc899ab158c34d4ccb8ec23882664c6971539330e1b39184996f00547144ca78f321e6c54e4ca3a1f6220a64fcf63105931be31b8b5e95c701cc5714a4f861e293c637455d8eae15743ad4c998f52380264ac7570eba14ac2874c7b83122a7263cc3b5201d287e2e085c70cc6287a636c36118bd236620c88d898c70e741cb8181085d) (ReplayFast.packedGroup 6 0x1f7430980931339046e06481bf170a24f46218823075620ac1848313070604d4323813d1b962db41c3834310fa06c41f0897481270a144fb8fe5051a208c1d588310a4625c400f88b5121e2264471893d0612246c049811b00c605b473140eb837e03245c289f7019203ac7758b6c81d703241d5830901d62b0c621826281d70324561863d01d620ac189838315b60bcc586834912690bce43e836105e524d60648ac318860eac1848cd08c7b0324561863d15b61ce45bb463d98862902075c93501920a1400f81bf12e227dc41183ab1fca20c4291828d01d62d8431e8f0c81d71d7c6fa80ea926b160c43e89f71fca1d7c3cc87e48f9f0414084860301011a860d8838b1a3d0bce17e8e7908ba37040d48eb3153a012c179438b8b0637dc3f68df90b4a1f3a142cc4306120eac190801d037e25c44fb88231fca20c429181471e1a310c18483ab064227dc4118831028e3f946b18b71019224f41428efd071605b404686370ffa046c4708935171a0fe41f4802306b106fe4fb89710192290c5b887b70452241c46e88230b7a2e345fb83ab10623f9449e8c43061200040df83210b520284509899d0d420e1a0dfc01f13ee3f9441183ab1062148c77f8971127a0c2444c88b50fba238c47c890f133a07746e18093037e4a02509c9f7104616f41d588311fca24f418485a90142267408d816d14251a861fd83fd1cbe1a82509cea518ea284c72f461393ee208c1d588310c7a3f942918971127a0c243098c4a9cc73b947524dc390460eac18483871e920ad47724c4b8fba26725b8c9f710460eac064883100122dc22cfc8730b3e312a553c8730f4e2a9a625c873154e3ecc6254dc188ae46d41e84b9b94f6290c5cd4b138f2e1d5a572c7391fd5184e30985a3037e3d22565c9f71046002441583ab0d9220c23eec28d22ce00b2064cae501921f72555c48915a1269e18989a715960d245554a1380c6046a064c9f701923bac75e476d8ebe1e543b687568193284c572801718863704400831301921ca43989322819321ec40083ab0612111440e8abd0c022c4c3fe826300962c1c0eb80c915a937061d5830906860de418e80a71d0d284e5098eb895cb2fdc77a4a1393ee351c49e83e918ea04f465c85231d4a0c2477e89711886208c1d58a13003a023445a88ad121e237457285a90236018c72f899c94270c741908351003e06fc45a8a12954f167c5a5497192e22a9a6dec2f510fa06c468f845d0b4a45ba6b4c05d00b219725bdcd6916f535ee1c980169ad320040048b8c98834c346204d619f762a726acc0b300263dac19d4d2f974e329a5bec56d0cca1ae25b2ce7906752a36986809c950f30144fb85bd0fe6442a509c8f903b927b644c88b111c622442328f0093772bc494a833a932b181c27f4277965609dc5464867908a219c42348d184662af45838a8716a1146e4aa8b39158a23445878b59108e02fc2f18a09151e24a45b1851b099116ae364868b0b5628224aacb6501be25524c4cc9321d5219e6de88668fdf161424284f289ff35ec2ef84770d7213fc7644683941a26d45048c87130235ec2ef8c2d1fae3c947588b7d1c35173e78480608b1f01844aa83ab080514de069881889d306a45c4448b8e5e180407d858b0a7e200423d80491cc6128c279858f24910dce22283790362117422c91b5053a017c0ae81590db608fc274808084ef19dc59641ed8c6e19dc30f4103872e03fe20d8419153902f630084f309e211bc05e40fb8e8221dc2c580ff01f6017429a87ee81f703fc34186010e8221dc40e858b01f61cd43688103034e06b42aa8995153a11bc44a8c6b091503ee07f86010e8221dc40e868306d6162c3ff803b1002163c4c4846f002e26545b28a6701f6040c2eb86d913da01d41ec916881ff1d0443b858b01fe20ec3ca916881ff1d0443b858b0c0220743418a8302061b6c29b88011d361b642af80fb01fe0dac1b987ff0076005c5b290ff14ce197402c815103da27b42508693013a2a744dd8d330b9e09da4f6c6610d5a01c46f3916916f61e0c4f6453780ba14dc3f749ed925627b450946838b1621dc3a0860100922654279846f0d0602f6400848a817302f405c8b9a947b28f48604cff9d924a844c548619ac22b444304cdf90da332e42c90b110ad32be2af8d6098cb1c3425885d510be061413a4b4992fa320c7d247bb8cda3f1435d87bb0b2627ec8164b1f891e3722589c3ab00552c464fd8981176a16c24d1c7310b86326c7498a9d0f2a268a57dc801238d2a7e3ca875694e31e6c3ab4a4f88260d8c0d88b1d08b20a7467f46798cea19e445e4a1989f618524e4c24721761fa248ccc650bfa12a4782872501a6174c2b1917c883f215c42c841f006121ae1f08da08e7733246b444c981be018201dc801007510563c48cae863701cc6ac426787420eac1cb806081170b44914403b9b8200ec20a8cc9082d00ee4358b11011600ec76a8ea30f462c7a01dc08b0ffe2de440183c1166200245af826715de2724435907316262bec5a8863702622af439d803b0e52308456886ce80772b5401d80610ffe2de48f78aef16622c1c1a283c1146e29c454f800916be2dcc4f68d2f1efa2d22133c8291b862862045cecf10062cc48f78dc3007642e45ba8dc300c2200c5778b07068a13240048b5f10420f0451b8a71153e)) (q (ReplayFast.packedGroup 6 0x1c340f787830f522a7452e806d0bba17dc25d81530d923cbc0bc8bb5034608c42ed86611902357475e41a39bce481c1cc417980c235b40bc83ab247a2c3c3da8ac482f3068c0bc80b513ea176c6018c2284630e843648659237244cc5da874f0ea614e423b85af130e30144c08923135e27ec4c8883100562c3a0d1c6c900c205e44fd89ff125226d48638aaf15fe2c143d28e5682f335b47018557247a1ed4587415398321a742678c1321a504763ff80d712aa0e4c4018a1b10023a642e18731023a329438687a9153a05e46298a5d0bee17fc11881530d3a42244f541798e62047438687830e2607bc1c980d70ffe255474c834d140e27dc26a411d8ffe035c1c988031436200439881a3023a05e2124cb01155e2c0c05385e30cee25420bcc2bb12aa3a640bc87830e1e07bc13780df096627ec4c08929190e09dc8238249161d09be030892b1ada09bc59c8b0f158a1ef45ac426f92e203244939057005e2bf451089f1155d05e64aa851b069a281c4fb80c909920f6a08ec1a30b861cc425784b118a62a74025811d02a61a4c2fb881921a605e4105910f1022455a0a9c39301ae1ffc401873118a6012c15d89551436200474c85c30462037c0a98d6d15ee49ec10581df15f6319c1818a9a84631aac36489490dce27fc58889b5014e26420a9d0d30576255406f924f1ada2bdc93d809d15f6027c201411d8b862a741c987ff01ae1cc43ca8bfb0416434c40c811d01be1a744d1924f085221541af865e823b1ffc86988190f2a314c40182bb12aa286c3648949046217544078153023a29946f190ca82a7021c16a809d0166016c0a9858d03161f941f0875f238227ec5008981114a3cdc4b38d408463200c50d87ff2162060c04e809f0fb635b42c741a3891e0e4c06b85c30e620dec0d182f30e1e07bc1058231077e09bc6b5915d0bfe349406985d5030605f404e810d015a090c5328b9f21fd09be3ff895510023a6471d826f1662286c2e689271316411c4f087be8b9b286c4fb80c91a8e018406f90948463286c4008e99046213544fd8929160e411c59844d58ffe25544018a1b100212cc06f80611256399c064892716623f6458344b387b62d8c59c8b0f16b20c1c1a28d08846308c48ae42f3891e1ffc4aa88031436200474c87830f2a1ea454e823109660d345048a07190e27dc49e82f301be018449580c904de23bc96b811118250bce1ed82f311ae2d621edcc6f0dcd0d3643380df0ef509be90d826e84631ffc2ff80d3103a206444241a386f61cc402384a3094e068c3ca870b1591068e023837b0c0e1cc42e1807720f2346440187ff1002035c387820b218a2fac08581a3034e1f6c4428a651bc60f6c3ab8add1f9a1f8a06bc5c30e62002401d87a719be1c34387848f041628cc43080d706f608c44008a1b10060d3426a85c1804e26f43ab434d907e250c004803b1c762de41a68b50872317046438b671362342c5a0434d9c3a17044c589f716620ed47bc8b5e846321a466540d78e621e9c43085c31d821c3c51981ef0e1a123c01d8009144a035c5ac8b6f16c62c3c50f823081af289401d87310f4e337c760870d091e1c3c0f785c31466002406b8b2d16ba2d344928b03069a200c575434d83361fd42e6866110d5035e512803b0e621e9c66f8ec10e1a123c38781ef0b8628cc430800907220d3406b89e115fa2c1458086330336179c35d89af13ee266c30a84f51b461d7c091434d944a1cc43d385c319be1c3c51981ef0e1a123c01d834d165e2cac50f8ae0869b289401d87310f4e337c760870d091e1c3c0f785c3146621840048391069a17c45a7859d14261cc42e187a70e1e28cc01d8b4f144a02fc386848f03de171c4c9892f206a286a2f8ca25069a00ec39887a719be3b04386848f0e1e07bc2e18a3310c200241c88633114e4714321884f0cc2368436783e116aa17c459e80770842433403046438c66229c4d789f719a6190a512c03b0e621e9c66f8ec10e1a123c38781ef0b8628cc430800907222acc55b8abb15722b143318803155a4714750439187222ae44108ac4872328944108391165a0d345814a2596b22dbc59c8da5161e02fc2f3834d1451287e33187f490c31c3465788608feb179c6df43918fea1fcc4108391169a24945818ab90bce289450f4a338f4e00c4857880f18c9284e39887a719be2cbc2e185dd10061ffc5768b6f060e0d141da86c9036e319c5ec81d706f6200440e886909aa38ec4e6c0312341135602384d492eb25c45ae859716d60d245198b6f0d923dd42018c3312fa261c1de876111e2248c3ee8a908b9b0d142e6479d8f3a332a3d1d3050ead1cee4378ea31ade1e8c39d493585fa0dd4833482380d6017a3a1c1b106c2180c39f8b87008e37c437c80d10fde017c0ac815b08922a742bf85551b2117be39c877e84fb029c2f78cb483d309f40f4463d9bd6026a309c767153d148e15782e485e72d8c6e48b58850b1a343448a9c83d70ddc43c82fd0e8629bc401825b039e07aa0dfc5f51b6d04f60648b71171a046e4fb80c902363f9441183ab1062148c142828d003e06fc4b8893d166e0fa463a813d116a2734146876484c717e4964411b837e03ac142801f12e227dc41183ab1fca20c4146852302363c32049c9f71fca208c1d588310a460a14146801f12e222c40648a7b0612) (q (ReplayFast.packedGroup 6 0x27c21b8c97106e11e961248971123d15ee12489710af51e0612489711dc11dd64b8824911850e26124897107111d3e4b8824923611d364b882491e0502ee124897101751cc64b891208e1709244b88cce8b4709242d1407f849201fa367c97114ed127e4b8849e8d93092475446ab8492396a345c971049222ea329c24912e23be203dc24900f5190e1248a748bef09244b88e0e8be3092444b45e78492224a2f1c2491119173612488908b87092444545c1849225c45cc45ab849225c445e458d92e2092445c4557849225c444d4549849225c44594069849225c4034452b92e2226228dc9711169015e4b880568a0725c445844e192e22eea26ec971115913561248e1a89a7092444444c992e22e7225ac3bf0a7e03ea259c4970bc22f7a0f3c97104922bbc58383c1146e2cc456a81e716f1113e9378b228723209c8d4438d8e66328a1bbc6610d261a3c4248a9d04f22eda176c1b10bfa0bb4542435f834a034c084434d88120e6a182c5fd0ba50c0615f83008607092415e8141158105ae1c2838d027605aa179c8730d221b52176c58b236636f415dc68f0d262a72145cfa506523e72142c1b11d0909be1b08b2084933bdc53d41eb974e077e3d0914c83a31ccc25485fd17c106ee4d786b882a7216442b90ef006104ae1b184131c9104763cb8c2f182e2162071c3671855024e4b888210c66368c41886150c2e0a3c28b813b1e19021e6c08c60810b11946be40778bf2436a036c27b04e604a408f850300bd00be75880c1169100ae06b8e990b861cc440087ff1436200c1c9811d005600bc4fc807700e60214043880f00da1e0c386870f091e128c1058093238a054c05980e30d1633f4364812b00ba09bc3af8ba30eba2eac1248ea6825743fc4f940e381be493c04e80e30256189c282865e82a7047401787310b8601dc043880f01ae20043ff8a1b10060e4c015808500da1e0c38684a30e1e082c049805b00b21e041374093834a431428f406d93f2255474c809301be01b42699089211a2b72049c9f900e60ddc4aa8e990e62089467e88451412281c64388d1008e069483c830502a6271c28f84a3013e026404b85ab073206ec81f84b500c204d404940878ffe047401789f901ae0e4c01589551006286c4008e990e623464043870d0f0601b406f8cfd108a03ae5048c8711a101b6030806d1412281c49480c917f1021e398811d06ee20740178d190ffe27e406b80850b8601dc1c9802b12aa200c50d88011d32138414287830e160a5412b81df03ae0744145875b09ea021c06f806103d601b40758a06810f47143458cfd0d92211450385ab1336021a145c7830ebe1d34949888319fa1b243e94285805e128c247802b023a27e48e287ff01ae021439885c300ee01cc1c983771006286c4008e990e1e082c2e0825b05ee09bc3af92930f0214ac3ae888317563a9c3458cfd0d920926094839907420bb41248b5b1c1a194a137c7310e1e082c01784a3091e00ac08e89f9238a1ffc06b85c300ee01cc1c989551006286c74c87550eae13d45d58ea701be04a43458cfd0d920e641d082ed106209244fd89f50ca626044a98549010f185476c4085805e04741bb87310f2a3afc43c8ca505fa13743f6402f823a200c4008731005e1e5443c8ca505fa121c04385530fd900be398811d06ee00bc43d84450096035c1c9802b0ffe200c50d88011d32170c145826f050a0212137c26f247a24b2145c11d00561cc4400802f088a035c1c987ff14363a6406f8b7904df2d445af863704632c1c6798abc810b32dc1059231010a1ea454e81a9145e0bdc22f911904b50216386913f075e27ca017c02b1002035c74c91c90e62035c74c8393023a10cc015802f0f061c342478e3b100202144c58ec916a102163ff80d71d3225541c9802b0e620474219802f0f061c3424780851092286c400823100c2032491e42319c76037c34586c91e5e065e1c88b50810b00ac71d80d710020212017c7ff12aa286c400802f01be01840368a070192399a036c57713c22112017ce3b12aa1a2c67e86c9108a28245038a0d1302321c4fb89b502f2469c2d88b7901ce3cbc0108b67015220c41dd8da916a100ae08e83770ffe035c4aa8a1b10023a642e1873118a600ac22285ff17c21dd425886c9153a034c0d285d5021a04243308ad1005e01b41d08de700c20eac733406d8c3e2de2017c09f0d921e0c38782430faa0e847338831162229545b3402b8e62314c08e839310061ffc40080d71d32170c025806d095e12c454e81970056037c34e802f046209bc3c1870f0416493c3168627013a141474f426f9cce018450d88010192281c932423181ae2004401811d0e62314c025819700da12c42e18a9d1d320e4c015869d0ffe286c06f8d6d00c212bc1bb8955099e434c313820b0c5e43e412b878303ae07ac1d581a314062aba0f5d23d181e2b1a0d1cd2d075627ec48e87fc805f06a40174197890e07aa015c02b03521a4c017c5f710f6443a015c7ff12aa286c40082251e5e068c3c686c90d5605e44be8987180a1ddc49189af1322029c5de8b07060e0d240158a9112ea2fcc017828b032e06420d1c7ff143620040bc897d18062ef442241798d922ed46ae8b6682a7113c12c825b04164462036c73118a604743ff80d712aa0e4c50d88011d32170c5f38ca50e26) (ReplayFast.packedGroup 6 0x343459e868315cd009e400802681d7023409c8118804f009c0c88ef501d62c1c75e8e990cce165c41589550c82074c5038a0d13ee266c4da8d5f1062185430b851702760a3c01741d39d7a3a64333859710562554320884914920f8403081d312fa26044a9834e83a73a6475e86671056255442281d306250d3e4fd86171062044461e431396e61e145ba41d39d7a190474c8667105625546e882bd0b2e1edc5a08b730bd6406482585af0b8211e44b789b709f6185461889a10eca27fc147883081d73af474c81911dea199c2cb80eb004e20ac4aa864110060c4c0e989f512a6185427a88790e5200ac3ca8ca517f61d543b58e251076086c5f485ce83a721e43948d5f0ebe00ac3ca8bfb0fca34a454c821b03a61d62189c8031d32199c4158955069e211415e831316ea19044188d5f051e1e2c1b68b0715de37446eb854a86273a643338641062627fa1a7c641141a0c4e4da8b751a1a2d0214ac80315cd03ae75e802701d63bd40c8c0df00c2259c00b40eb81d63a6441589550cce4b12075c641140e27dc0c880eb1de9064641589551062037c401927a81d720ac4aa86411d32281c4fb88311abe0a3c50689b51336165c33386150c2e145c09d802f968228dc6868860804f200475e8027005e005c77a85971d3220ac4aa864101d62c1c56a8abd069e200c78483c115de01840538cd9080625f41d08ad881d703ac74c8017105614fc401888481d73a6400b8ef50cce20ac4aa86411002200c5838aef060e03ac0738f2f15aa0d1c5b9878503f222bc6908a370c3e211427b87630ec20ef450683ff080221543218ee281d72c1c18386670b2e190455e89a70bda029c66c8bf3156230cc201897d180a0a341de8c03135e06445ba402f8e5e314c017872f004e3af474c882b12aa19043e6880312a2037c14a84a7094603ac42289ab0f061c3c64a8279043503ae75e8e991002009c401895101be1f34397864101d6181c27f8b50852b31dc386871303a61e0c3d49049134a2eba017c801004e3af474c882b0c82200c0f3402780560a5475e8e990722037c77a86671436200441589550c82009c2198b0716a2177c679802f16e5009e14a8ebd1d320e4406f8ef50cce286c18988010e8e20ac4aa864111de181c1bd80470b2e009c00a89ab04f641dc50384b915c6345a013c73d223226f40138882852b3af474c839101be3bd4333859714360c4c400882b12aa190452d86fb1412281c4c089f7133628fc6698d5f1ef218543af83a109ea0f2c3a38abd16620dec02382951f5e088a37dca5b1d7a3a641c880df1dea199c4008747097a20ac4aa884510921e0c1f089ab0df6421479782230f0a3a5237dc82b1d32255433385fb1f7a4b121c8ca1b1d7a3a64415895500c2032450386fb0722199c77a8a5b002d0e462fd8e9907223ef4526439180c23a6452d83908df73af450d8e991dd627ec4c080c9140e26bc4c583130e8e19043e68a490df64cb44ca8b0091df0c4c41589551d323af432087cd18b2334c40d8d7713ea23bc55b4191857a0642461c0d7118527866b28ef4891727e424549c78056005a27fca0909fe28324d1c1290731264673582bd0b8125d64ba819e83eb1e340fa84f6931b31142c68f9e92eb152447649718086015c4bd41bf837e005a461c0090f4e1c3c38684a70946325441bc2c7106d105e43688c3082d1e7643487290f3911ae235845892cf200c0158f0892a33b1403049499b1220c2445c0a10152222a3e6cebd0f9a19b43318e9900123bd24a1c72f191d24f62b887bc8b0f1d142c384f2925b041c0a5809c82ff088c9828a7082ef05dc0bf810c89d347842c1858909d22a7231ec36518be101c31e9174924b21ec0d8907c923f1e2c2e044ff9302321c27f48ef9806323246bc3ff1ea122f623988bc91a3138403f45cb93ce172a2b1c1db09b9033620e88590ac603347b98187030628ea45dc4b7192222ea461cad70076335245ec4ab255122ee83f8857085a216a100c5ab11fa080245cc99b131520f61ea883c916b32b454e48b380ae256a216c42d0f5a22b2216d259085922be0fc88ae91632d7c4c68b068d371a6c54e921710b522be6508d051a910cd619a809c915b108c58448a799361e848598a9c91374b9c57c48998ba612c4887427181aa09c488a42db8f120b6a44bc4d510911c8e5b68b572396198c0048b6083672b6c0d98b0c89ff26d427f43039412281c48889f71336309c36f882d106218542e683bd0776145c281403d93620c0a017c02f0b3a3224183803d0e461fd461286df09aa17346aa82bd0b551c8e2ce8e0b133a2444200898b135e281c39183028bcf179c4714893977e134a448c45d06020e7a446c3450e9a24a43d2488b8b861372444c58d09b9221663781e691073ebc631486ba266115a433c97117351f764b887dc90c325c4786485592e236aa124c24912e227b233cc24912e219e2341c2490d0505164b88144817309244b880b8906b09244b88cda882b09244b88414856325c412482b08fff09244b88c7e81d309244b880e88ffb25c41248d748feb092455f4191849206423f6c971049239ea37ac24912e21bd2342c24912e21a123f1c24912e2289a07ec971049203f2304c24912e21822114c97104511f4e4b888348b6709244b885b28f7f092470c47bd92e222ba3dac24912e2)))) (q (q (ReplayFast.packedGroup 6 0x5e40b289111c2a03ac18585e6827720843208cd316e628dc592813a832f20045a8819701ae3cbc400808d004e002477a8ebd1436099c5b98ead13162cc4565903b00c1099e5a0853f1661065e4008b5114363af42ef87cd004e002477a88210b2e190466983b513c23a844fd89f513fe34744c08c8712a626d40c990550c2a185c7ff8d710a32150c13385791c2a25dc46e80ea8277177c41085970c8204ec60289f713362a1c2d78eff06da185423288b308fd04ee2ef88210b2e19044c589af027616c44c0814193f6050477f8da88277177c32089af131602a46d483bb0625035e50d802700123bd47438ebd147e25f46418085100222c45a8408d9006200404680d70f9a021475e864116a22c1c55e8aa515dd035e0138ad7010a023475e8803100202ae2778b30811b009c046872f010a230a046c0ab004e002477a8ebd1002035c3e6813b1e5e02344068cf6827721a4610408d8b2e1904046848f1471035e0558027001217fc62684db139a20343d982471ad63252055c027001202ac2ff89cd00ea1ecc16682c922ee3252055c0ab1002009c0048ef50b2e3af432087cd01ae21a4428880d1e5e1c34247808c81af009c06b80ab1c761f3450d8801010a009c0048ef510423af432080810276205440990790d363fc43d8818d1dce347403083b51a462cc209dcaab1a7102ae04280270e5e230a046ce3b032d021601380850156023420e88531ca90236055808d06d6021409d880d091226ea09dc02719ee0212055c085004e1e9c0428027027622b462a80270276104c7c4808522863af43208393015627fc4da808d004e21a47978ebd010a35cc3e686411a1a109420983e100123bd4410894316522b3416182948277217c013408d810a009c046813b03a74264018413b804e021404680c58276031442f413b8f621ecc2238a9c818b22b425883370bb502ae400920c811b0d2c0138e4d011a002477a8f79100247ba046c0271c9a0214013808d0f3a3cba046cebd0c8227fc4da91c50f9a213c35c85650d76009c4fd80850aea002477a8597130216bc23b8c870b263b2455a848f0e5e28f43e840858276203c04288170275021601380ab010a393475e8641011a107403088031002286c93d8309018a27ec1a740c5923a1312046c0270156074a042c027011a04ec3038085018a105c59440c590060ed45734085815604ec303808d167a2d0c07385dd0f9a0c9401380091dea20842cb8ebd0c8220ac7bc8d1d13f627d44c08c8714a2254c2d78e830cd6168430a851502ca031404288ca811b04ec30385dd01561f340138ebd0c8202344009319131627dc1a743578c82353c686408d8276177405587cd004e3af4320808d1e5e34344d88c8710024c5a046c08d00c20eac50d434f80123ddc77a43139042165c3208f7913f627d44ff898112a626d42d7861516fa1464686846512d9099e5a881798bbe3b2461680331ffd04ee01380ab1c9a1f340048ef51042165c75e86411006200450d813b02f247bc7bc89f51276254c30a84f504ce0f8420e885100c241b47524267867602d413385df16a1099e7bc89fb190e188a0bcc13b0156009c13381d2827720044018027015639340bc836b06d204ea133c027143605e40558e4d1d7a19041f0841d115a108c03090a704ba22ec216906483a7216c85e8d1082f3009c046806110d22004055832500123bd450d81790e8220741a1836b238a15044f74179804e0184565898b10021f3471d931882772cc401380091dea3af432080cd1402229457783b506ad033641086e6815702ac4008a1b004e002477a88211d7a190441580cd232a05e44c089fb19a62cc2066c0cd004e286c0048ef510561a8c01888ad06720b1c1338f7913f626040bc40cd804e204467c40ab804e0dac2ff80d51ca6392419e86a31c09023643480cd096d01be5048a07130230940a2402f8b2e27ec4fa89ff1302254c4da85b10c2e344c7ea808d0155009e01780271d7a3a6441589550c82200450d806f00c2037c77a866702762cc40c8c6670b2e19046a383b513f627d430f89811806254c15e8e6b0c2a185c2a385c111be25bc07585b508ca34ea0a5c6671806254c42482bd2096185c0b687fe8277018406f8ef50b2e0c9421988790c7a0e847bc861f13ea300c4a98849057a185430b816d0a8e1ffa037ca1b005e1edc0138ebd0c8220ac0648eeb140e27d4037895314360c24400880312aa3a647848e7711e235ec77a86670c2a185c38582bd08da045c82586df0b5628dc2e6406f900601ba017c0271006052c030802f00df165c7848d7b1de900be75e86411436009c01789fb13023364797814b00c20eac4fa89531d3220ac4aa8803100204ec7a98f091cee35ec5e98abd1dea01bc65986351c8a1e2c03d8b510bbe34720a5cebd004e00bc4fa89531d3220ac4aa88031002286c09d83250c820e0c06f8ef51e5e165c33386150c2e13d40a58849108a0af40b687830f1627cc3ff84330429052e74c80df1d963bd2017ce99105625547978a1b1dd6018406f8ef50cce2004320883107760e846eb8d5f10061b9c1b6836518be101c8ba863d04ce044404c809b101e08bc0a5899f133611544c089af060228fc0178df1157904ee3208a0713ee266c064883100c20e8406f8ef50b2e199c30b86e7022245d209cca0d136a) (q (ReplayFast.packedGroup 6 0x258443d81b106f241e40bb8890819302ac05e8085005602040138605100200ec74c836b0d4e3b0c0bd912d080e249411f8217078a3562055c0bd1e5e00ac0738a1b1002021441580270076255474c80170e922b5477a84450c6e0f6c59889f505860fbc4f78b7318060f845838c611c922d42015c0bd004e0efc7978801138e3bd41bd82250c0a286c042882b0076255474c8b41015603240158b72819343ac4fa8c0313fa301c4fd8d031252260451b86370b2e4c8438c823918c2114442287c50f8e2d440ba8e17055e1a9c37e87030b1a0f0458386dd12261e9426483270a4602841dd8f22815702f401383bf1e5e20044e38ef506f61814042882b0076255474c875f00562dcc99080ab13ea300c630884516a2198435385d30baa499481288bd07964c32055c8010056271c77a8637017a009c1bd860514360214415803b12aa34b441886e700c20e8443d84450362428c49292e10156102c1278961153a1a3c1ec85d3204a402a05eca1b1002021441580270076255474c86af017a271c77a85970c6e2d0455e92cd014e30cc2d8875f12fa26040158c03190627ec5b98d2d1062408403083a123de2d4465e8faf10f6121c6ad8377153a174c2b08559201502f650d8801010a2af49668ad5014e02f44c0891d1eea3bd406f8a4100c102f64008ad514362af41aa80a7010a2d0401f92cd1056009c01d89551d321abc4fd8a090b7a0324219887b017a0f0458380cd1dea2ed46378c33113e3de407a8cf30b1e1d7c4c38c05074205a45a88cbd1f5e236c0d08c1b01e2239c1ff80b50b1a206429d8a9c819b200456a8a1b157a0d54053802700763a6400b80df00c22c6c7f4876d0409032641580270076255450d89fb0b7a253c49f8801146e3a645988e691a8e32e477a864901be018491d83091d2e3bf443040bd9436029c4008365015631bc00b80df00c203247f488d30ebe03c46fa80b516c902ae50d882b004e00ec4aa8d2d106201841d080df0c79021640080270c0200ec74c808500c202ac25a88770e82207450d80c90756262c05e80fb06d2295c06689c71dea09dc79f817d156d033601380ab017a06fc0668ef4817b1d042c584b513f2414406b80490d1e1a4c05e8e0881570214030802700763a6405589f91af102ae013803b010a018474c8a1b040a02140308a1b0612009c0ab81bf1dea20ac01d8601100649ec74c8f7913f624744fb89551662392c55e80ab06f61a9c58341579436009c01d808502ae3a6403080c9011a281c015801704662cd20bec3090af60d4c0108a171459055e013803b010a27e46c9408d80c2081474c4085804e037c042817d02ae286c0cb89f910f61804585872f0119065e013803b1dea18dc74c823116a1055e013817d13f221ec415803b010a055c40180df1dea18dc2cb89551d321114797872f15de08cc5a88ad516e602346308b0714120f0451b834703f224a419880c1060505f6013882b010a055c401817b804e00ec74c80df1dea18dc2cb882b12aa1b9c4fa8c0312a62d4433b8f9d1fa2185430b83e10f0613d408887550732184466b41658c6e20ac0f3415781be180425a858b10ee200c06b81650da21b640418d6917da055c0bd892082cb180425a88770e8220740b2880301be00ec3568de702fa0854533873482cb162c03980831bf209342aa40d78e82162c245905108f6157c3b4408581be3bd40138601010a12d42c588770e82438c06688e520a201243498a83017b02f454e853511290336013803b019a286c25a88031d322cc431b8d47076a27ec48e8298819b18043a08877103a32ac1b280fa810b20ac013880301be3bd431b86010076255474c808513f22bbc5988d4713ee438c0558b071a020b7a055c30707de4d12042c0270c0228d450d80df1dea18dc25e882b004e00ec4aa8e990d5e02ac598808516e902ae013860121c6286c06f8ef50c6e165c415803b12aa21ec0468b07060e2b541a380cd01560de406b84cf027726a41cc839d04e62eaa06bc0df1dea18dc2cb882b004e00ec4aa8e990baa20643308377153a281c20482791a2d02ae43d86010076207485180ab10322a72066c3a1226620c42018c670a2227ec00e80a901421fb448886dd16e502ae8518a05153a2854658409b843e08846b382cf14f102361b284070c7a0cec19c83c5013634cc46c821c810b351c4fa8c0313fa301c56a82e305862dcc99083f307e21c6c57982390b1a1f2c3b08f56804f200c4008ebd004e002477a8085011a035c2dc8a1b015621b441085970c822dcc51b8b0707822cc40668345036e228c4fd89f514020284494891112a6229436e86df0bc6173446588e10276185c0b2800d07da46020b2c0c71fc203aa09dc8cb0cca19a42e080c704c902ae09d80d7010a009c0048ef51d7a05945a08b7515ae30bc8f780ab06ae17fc3308ddb10ae022c2ea416582ca035c0428ebd0bf6239468c80aa82cb059406b813b010a009c5838ad516ea2b5c61791ef16622794030841f0f5e16b20b2c08d16e504ee01380d71d7a19040048ef50b2e21a40048ef510422b5c64887970cc200c420f815310b20b2493d875f0eba20cc27a8f6281af023401380091dea3af43e680d701ce20040cb8b5115de177c41085970c8204ec4fd89f513fe26046438953136a30942d890551d623e6c30b86bb1e4a) (ReplayFast.packedGroup 6 0x42ac72787b700de21241f08fd10f0626ac15e859519120cd444e88c716ee00bc3b38831058b01b461e42bf8772066468e427f894a0c12004c009045a00c413f8279179e0e843ac8111106213d45938618807700ec38642a9802e202a13fc03110a636b208ec017023a2dda138c745008e180c7f741c3802e2dda08ec11d10de1e5c0e1827f1695070e08e886f17a1054e1e7904304f22a740188350823b005c3cb8271023a2cdc0e1876702a6005c4318b8b06d62b0c004822d247e39648934271802e070c5618b6d0f2e1d9c3aa84f5001208b45ab859d1796201489382c71afe33620e1c01714861e5c3b3875509ea0aa400487b704e21cdc5e582bf17220b1472e81c306d62e2c1638871133e268459b898113fe05d48d342c5802e1e5c3b382a90eaa09c415f8b5716da13d4004822d0aca2014163899b135e3ffa15fc737001204742fe82bf0a4a154487f847101221bbc40489e6857f17f43f482bf05260bfc02384f109e612942384271802e2db43cb87670eaa2d1c72e82c50bd609c2162c017168e2db427a8009045a2d5c391859d058a2dfc88488b9058f005c004822d16ae1674391836b171629fc30a42c586de1c8401d4271802e1e5c3b3875515320aa412e800904e204740a98b0d166e218c1b58b8b14fe0b740188279058a0b1c591844f0fd243b41f183a5070a1ce449f8cf115b50b763cb87670eaa217c16e827f1c9e10848218a9d06a314242ac930d0bb50b7600b879710be04745ee8b8b166e0e94586830f07c20dac41889f512760e1412e8b7705531d9c5894271802e1e5c0048b4716da035467c8863171629fc138885f115a2ddc3b38a450ea909c600b8cf910c62e2c1b58325023a2cdc41f8a430cc200c4429827105520d7456d8af525be20c468e8351073627ec0cc8193129a26bc48e856f0d7215a42c6854909ba251c723840505b90e6e00b800906d627dc09e8e4f0e7629fc41843938dde20242e5436b802e0dac1168821171501b60368756872302b404e437b881a0c947c48d2b0e0211347f684ec8437005c42c821b10bd0de600b8cf7043636821bbd2d117810dce25788bc830b06240c2862d255602721b5c36b103e39921b5c00916f508d600b8b57046a33d21b4c46b08b90d9609e8a0719cd074e004822c818b074c062434f827a281a1a5d0af14c50d1e488861b038211b42e64345906e46741cd433f8b3a457c2e2415d82ba0f7a19bcddf00bd0cd611c8990866313844bc423787e2373c35d8a97087616342b182368203035472985db095e45fc72483410856040419a81291d210c4e2528a9c86070c342e642f3881a36820b5cfc902d50b7e1088c991cf24032166c6ff0e061b7424e42c985721ffa161c75515321fa214cc7870f010a562b98a60823b21c408e428f8ad61e1c3e242019f02080213bc55713a5089e3f386c50fd103a61da80e9060e089a133c3631375099643e8de51079093617e85ee80db1d5413c827300da2a742808509104508fe2048ba884671d8444442299ea6163411442319b2a4b2a116cef516c1088615d8f44843f0bf468f40c181821b3a10ec3ed0b81086e6648886842b1f2c3e3828d0a3a13820f3c6df0b9904161ba80ad020907563d090ec837f078439390b482cf18ec0b3419786020e6a0bdcc6b045905de46f80ea82eb20b4418901d051e148443041679042267c4fd8ace82cb10f40b3844282af184c3ca89c8820f067c22140fb8bf206c41794017802e3b3a07ac7af0061037e1838264817b01a448b40ab978a2f5a046c3751bf5021617e92e080c30fbc074403b80820eba00bc803002d00ae1708d52804f26247ce4017810a009c40080bd0c0a00ac040808d10ee018405580170e5220741b580df0e1e1c3401d82c710ca11cc3ae40df811a1e5400b403b8e1e1c3410d801510c9005e0138085100202f40158081011a018405588770c0a20ac01d8e99002e3bd40b2836b103a033406f8ca700ea160c07a8de3035a043c0ad86da81eb1d5c85d87ea81bf03343568a9d01be06b43cd8de321de4b543ab40df821e1f7c36c8d6902b60cfa066c1a701a20432055c8770c0a11140d88379021a02ac0669079030e11743f091b2819b0de40d88877116a2582055c60503620de4086823f10ee01cc2c1896123661b6c2ad855f091a056c23a903f1ed50186013808d10ee02140158081017a200401d8e990a6e018400b8ef5015603540b28379047e033406bca9d0b061a3c5e340cd8362035417a8d1f08ba2ccc0ac8d6705920754064c013261902ae03080171dea009c05e8537010a00ac0408605100200ec74c85d50d1e23ec654816480c3009c05e8537011a21dc042802b0102181450d882b0e52326c3d08445103a302c13a8a9d0e1e0d0c067883b1a521754363875f020e027c3ed8fe900c1023601380bd0c0a02ac0468537019a2a7406488151822091c3d58cc718823252064c027017a023429b80ab019a032454e40cd8d1e14a2064c02700763a6450d802b01561eac0649085040a0182064c82b004e021405e802b0156023406680c90102181401d907915c63d3c8db8429085e45dc06f82c919290336040860510f606c46ad823f1132043404c868f0ba22a7488280cd0116312438a40cd90f618141cf8372811b032405e80850056020401386051436200401d808d02f6))) (q (ReplayFast.packedGroup 6 0x152e1a4812e8a8b185475a86ba8a873b341bb85eb030a24640ca453d953a14bc123853c802b005465f84b9114d04160d581048a7f3b345f98191076a225a29ec089073d14de08080d52482148a294c12d073114960ae85d28a4712e42438a9c8a330d540974517816a03547558190866b294c19a82dd1f6a05221bcc4e506f1143e31b8597202514362bf860321b5142e2cb8aa91ef104261ba845f02b204220eacc4903a9141e10b8e728a0b1f1c28e87ca8a030a3454e44ff835a129c36944f3896a13be24583de8493198c1244371903e0dc2175c52305d5055e3908156888f101c223406da08601b2217c707085d13b602c884a89d7183c32e40118c1e0042099c60f0265138e307865889b7183c287422d8c5608b2264c6270459131e927822c811302241164125824a08b2262c507045912fe310822c824304841164127824e08b2096c12d045912e634e822c896f1a3411644b58d1208b2257c6870459129e328822c891b1934116448b8a1608b2243c699045911ee286822c88e71414116447190560dac6eb446f90560dac418446b90560dac6694015802a12bc63b42498c6205e200ec01d0491113e31b8544874717b43dd40f3898e03ca10ac3ef1119055e3b3815682fb0e8c0be401f803e08520fac3ff03e911363fc8892888f0d8c68344459042327a060c0c30181068e18481a2888321f435041eb8e5607aa21ec3631a610a3e38c828e8877007444540b997e602e218dc189063510e64398a4e886b1d14508442f8cde363a216c01f0fd90a8e39f82a281971ccc065442b8e36201a214c825151d008601087be881f103c662427f8d4609fa133ce7904cd109e00f87dc853f169414f44258e4a1ba2211c5f509d5105e3cf8a5e880b1cfc37c42418e4a0902135c72704d50a362fa90e2805b0a3401643f388de33ba048c48101210fc63d08fb487bf189411643db8c5208b21e7c62d04590f2620d833a8783427411643bf9e8a0aec10680d506ce0cf21dcc1b91d9a01bc5c08194876f209c4244391a61a0e4208dca490236281a00bc01713b906ce00b81b2876b005c39143af802e2c621d2c01710cd098e00b826282df005c0b7439d802e30521cdc01716d10e0600b8b4486ff005c604437d802e2f6a1bbc017247d038600b80e086bb005c73f435b802e499a1a8c01725bd0cd600b91f08663005c93f4305802e488a173c01723c90b7600b8f428047005c01142c7802e0e02162c01711010afe00b8b3684db005c1be4237802e0dfa0f9c017161906e600b8b84836b005c43f419b802e221a0cac017168d064600b8b56830b005c5c84175802e182a0aec0170c1904be00b8ac2815f005c3a5406f802e2dfa02ace35081e0d6a017c017086604741b587b716da2e2c7688641005e01542ee923f0bd62d1c7368b7f00de2c8c60a90ab07d20e94482854d0f22198435a867313f627d4500858d1ca624a449d88a51226113c91b844105ce0e12037c017005e2db402a811d247e17745c586411da210cc1b587b700de08b42cb8667015e04bc50389f7133620c430b83a102220e646f393010d5210bc2af8b94825f005c5b6822d0cce0e0c6508849161a0f841ae819115e902be00b8ed1015e328474540af802e3b443338597148602ae50389f71336024a037c01716da2e2c320811d1da20dac03792df106227d460180ab1ca60574933826c815719847498bff1356212413c8089245501be5e2806f17fe02240578a8c80df2f140ae80ab194e138c0374055802e00bc5b68b8b0c820474768843306d601543308667045a04bc3c18ca7182a06d409683e10c5a189c4e785050ea6138c8c892de825f005c1b5811d08662db45c5802f00aa3b44333822d0cc2190409789fb13ea260448e893b02ba3054213801717162c8c1d2811d1da20fa45b68667045a1984219836b15ea3c249018fa10d16044456189dd0c5a304c0718b8301b606e441c415d832a05d45eb818502ba1d420bad04314d209ec1098127073a16945d8415d97ae0614271815d02e906560558bc509c6061431685051e4e0f240ba4185824e0ddc044417598524c046098185153904be00b8b6d023a3b44333822d0cc22e2c32089051c9e25ac5bb406f836a04b40ca818480ab005c320811d1da210cc3db90ab1c9e01bc6458dcf108a212415e89ab161a1e0c1f0812f00d20b1c2e0890f13a21e4c0ba805504d2066c89192de8337005c3208a43106234744fd89f513fe066c4c089b51586146488b835d0b5e2b6c57a81f30d9105d600b8c8b161a21241f082bd1b9e0afc52184dd076e20c468e89fb13fe066c21c8903136a2b0c35c80d5222e0d744c6834115b62bd438e81ef046d04be54b89af13ee20b4418875f058901be00b8641057e290c3db8a07141a27dc4da882d10621ae41db851d10c100be00b8b6d1716190408e8ed114860dac3db8b9116ae1c8c2ca82bf2156393c017822d03260edc037805b0a22141426e812f16fe32241638a09140e26044fb817520a90b1e6e782bd0b19064e2ca8641106234744fd89f50336064c4c08c87180630dc2d885c50b42322c15e87d280df005c3208a4308664b7c1db8f2707c221244a28a09141a26044da90550a321ae425f853d066100be2ca8641023a3b443db806f1b9e2124017870b13ea26b421a8830805f005c320811d1da2) (q (ReplayFast.packedGroup 6 0x398461c86610b56062c47e80b51f920cca130ca93002e0d0c0f98a53069204bc0d881b3003201dc76881b90ede0dac732817300e21d7c1318a0704c217e415d80b120d20d7a130c19104c215dc7e885291c9d098e52989f7027a393c875852884c304d40b08bf30f1a1e2c2e08261140e27dc09e8eff1abe393c270863b0a5109860c8826107f22e84727426190923e7433084a702430484264417382c20c1c3af83e1047e0624727813d07563f9469b8e23140e278c4fd884718723d4c730891d0f0615242e0806f1526238c48485cf026a3b940c883210cee39d2058c0d3011b17f428f4077900a005c00c8c1703660d0c03b82fd0ef221c41e840779cca005c00c8c1703a607cc5298349025e1d7c0d98343037201dc76681730c66368c4ff89b5011a02c4330803105e234340ca873f1bfe1bb40e540b181621d7c0dc8343002e06cc00c81f314a60d240978c1700ee3b340468e6503a6368c4fe8c0702e6098416a82f705e2114c54e80d30316098c29a81cb032a15d46cf87c884c7196c6d08da710be1e0c1dc42618ebe0d0c00b81b3003207cc5298349025e305c03b8ecd011a1dc41308fe7153909860d287d501a60a94997818a84bf1ecc38341cb808e1cfc82940b18ebe06e41a18017036600640f98a53069204bc60b80771d9a023442d8e650ebe074c6d189ff136a18cc60b866100621a94178845708ba0f440c691b50d7a107c2ba9049032a011c39f8258811b39940e98da313fe26d44fd8c87130218cc1b581f314a60c1c0c8859d0492424203bc1b110e6117414f82f1153a332418886d70a6202c200cc75f03e6005c29d87670032074c5298307069204bc402836b1cca023434a88730a1a06542cb86370f5a21741f0840d1c9e0eac41989fb13ea260449d8387070a045c08a825d04be436c03b85dd032233a42d79019122211e40e5843b04c20e9212fc5510eb902360f98a531cca0dac1a481b917e6005c0e9853b08663b340468195049f15d43198da313fe26d44fd898113fa17ac2cb8d0d22163dd42d78eb120321b043348319062e11e403d819d10aa239c16b85c304be0a42046c1f314a60d240978307002e074c03a807303661cfc04687b1226102363188597008e368c4ff89b513fa301c4fd8c87130201d4037869f21220b5412486eb0322159425285fd09e100663b381f30366005c1a18ed10032294c1a4812f011a06543b786af0ebe0dac73281b5205a27d46018a930356093c4248a4907c2393c1e28458849f1abc33083b50cce17f42458df102b60f7a046c1f314a60d243b381b900321abc768875f002e0d0c549876f06d639940da808d0cc2199c24583cf02a20f7a046c575026a14ec219808d0f1a093c6af89f513fe300c4da8dd100f61af2127c62f0c66122c2d6822d086237aa046cc3f1a422114245862f140e04f42d68e4e80b3011c39f857f0c0637c42aa8dc480332a4c766801703e6294c1a4812f03621d9c0dc8ed100e61d7c0d9834300b2023416a880506d639942e8819100323fc42ee860304c60654121806f0e4e1ea4244832907aa19dc7d2850f1315090e5f98a8b06e2129c25a848b07b5006616a8047049e090c0ca801900de1e1438c87c713aa300c63083d4810f19dc2ce8497010d174600b81b31d9a2014732836b03e6294c1a4812f03620c1c768853b0b7217e434783d700de1e142e883ff080216ac4cb83d50b2e43ac31b89fb13fa42444c08c070dbe1b743e383a50e3217cc75845d1908e1144505862f180e1b4c2b287c887af1c9c2588be0811b07cc5298349025e06cc00b85d110ea0f5c04645d18686005c0f9805b14a60d2409781b11da217ec02c8135060e1d9c0dc8bf30ebe06cc112843306d639942e887170e7e3f6c0ca806f0f0a211c5048a07141624a468189f7180e3bfc3e387c50ae21ef40ff87030666123c24b80b5032217e434785d88ba30d0c00b81f300b6294c1a4812f03623b442fd813517e601d40d98225086617fc0c884890d3e01bc0ca87190f0a125c4238a09140e282c68189f7180e1c0c77f87c70f8a07fc49e448989121ea40c881f314a60d2409785ef0c06009c2e845ef8f52064400b81f314a60d2409781b100e606cc1a18ff1008e17bc5038f9d0ba117be3d4801703e6294c1a4812f036206cc4fb8d5f0c5e17bc36945ff80ea17e434785ff0f52173a2ffc1b10d3e01bc0ca87190f0a211c97c845087b70f6c0938e4e8bf70f841fc84552266393a2f7c553085d174601d89e90b1e0f7a2e7c7270bf235ac8cf820b258d0f562c784f2878f12d41ef42af8bf2304205ec6730ce2210442187cb05120abc05e82ea84cb21f41ea83d7078e1df432b8589086245bc63d8264821b04345d986d48b97424c28f40c9a07e03222e2c48b0ea90b3e49a874505fa0b3c34f879f019516063a282fd00ea1604744869e8b5b049c1164105808e120408282a285ff1c6c0a440a5832a04bc1be803f01490a6e578829a8433176c1a0821905750a6e5e6833a81130224264402980ea01cc3cf872122620dbc33787e9095a0bfc14d80290ddd168633b8fd280bb017402c84ea8b271c84453458f891a129c02f424d90fa09322bcc23f08b115be09684b7099115a62c184b50dad0a4e14982ef18c5158e2738a9c8abf162c69e45598e7221f417e81a90efe2e222a6c5e10329) (ReplayFast.packedGroup 6 0x3b440dc8019037e06cc00b834306661c64032433383723b441c285710ad639941b581f314a60c1c5f98019037e06cc00b8343066621141c08a09140e0eec1de8d031336019428180571b3a309c4b985a314310cce0dc8ed1070a15c42b581f314a639940df801706d62fcc00c81b3068619dc33e81910bf201941c38333138a2f544fb8a0b1dfe375446b88d1108d0e1e19381ff08a2273c2e08763077a1382199c5970cc215c41838703091e385c2ec897d130202d4601877713f60ccc46b8eff1baa127a032c06f0e4e01921c2c1f314a639948888e4f037e005c00c81b306860d22156c1f314a6399476881bf002e01441b58195037200640d98343037a1c5c38c81c300cb01bc73291111c9e0dac1838bf306923eec10582ad108a0e046908a09140e0eec1de8761133614ac02b88e300c9082e0f0820b225d01964b9806f055a07ec0c8859d0c2a185c488846d09f6231403282af800604620fdc5f9057607ea156c6610cee06442fc81fb855e4b1a0ded1111c9e06c45f980e7044a10cc0e1834903f606f45038a0b13ee301c79e8830837b235c422867d0cf606f20fdd10d2222393c3b18761060e2fcc21983e1047e211c4e7853b1412281c50583bd1252340c4cd8c0709c214ac28180570f96232c47189730f7a0ab403183330aba09ec1c287550f5201bc0fd8c270b46173427d808f0c350e1627a8509004a0464063861b0b7e186217bc2f7078637321a4c1b1046608fc19483c31f1d0ca60d8858f05ae11cc899809700bd0b5e9348a9d096e0f7a119c48b09da0f520ded10d0ec61d8403485c1122e138417283bd12921f2a028ced11cca0dac0ca81b903e6294c1838019037e005c21981b306863b342ba82d7032201440de86610cce19cc3388233065217041ff88d71412281c50689291a0604f44da8e4f0c821b042ee832300de1c640ff8db306650ca67328ecd0c82005c00c8a531cca3b4476681b303e606fc219836b05ae06441a18051037a199c1198661037206542ba8bf3044a0ca438c806f22220c8c7274329a21a1d843b184e1077a11c44e789fd13ea301c60180bc86473eec19087a9047e2a740d280d3025a062a190cfbb20861d54245847b08e608fc54e8245a266268a119c6730cce19840dc87831086063c3aa8757091611cc12e82331c42393c036823f187508ce5f9862f0c8e191426484e1022201b43b18d371c9d06f60dc81951d9a15d4732836b17e6190409f418f8f1a247a0a1c8d71ba2247c422413f827e1af462789af135a1e343c589f718063bfc6af8dd1046504fe23886471de101460c881b51d9a39941b5830701ce0894219818d048a01441de8471031e050c09b813f13f627f44fa8981123a24a46038c031276254c1908d831c9e06f41c088490f060f8422c8755226613d430c8472837b06e40ca85750d6a300c46b86710b5623dc46681d70386077400181bd018e16dc1998477064602f2122cecd1cca06e45f980e70866091435886730ce201ec3c683ff08a21d843b18854848b06d47668e6506d606540dc80e7086609141888a0d136a06e40ca8ecd0aea3ce2188c8d71ba221143c5807a848b0634732836b01ce10cc2ee86b7062201bc1228831070227d43c6878b1806374403d424587420eac22c845f1c9e08fc2588c99048a2f82188c36b0f0a0e0442283a11416117c60382d517010b5e0dc819517e6039c112866d05ae0c4433683290bca26bc4d689f718063fcc2d38eff11ae339c2e087b91b76138216bc66d065217942ba82d70d7e26bc4d689f718063fcc2d38eff11ae01a42e0891709c20bac3b0864513b50ca678a8d1b08e10b5e33682d7135a0c463208d0a85af17946018ff30b4e235c03d42d38f521712048c1b10c060242065c0cb00e61602152c755042611cc02f400b8576002a148c12d194e01b2131c05900ed0986422897f0d71006600c81c2837f07cc2a58a528377064476683b51c760b4c35f41739cca06540dc8ecd076a38ec2ba8633229e06ea0afc59f1d99056642f8a95006104862ce86310bbe3a0c2d880b50759025e09389a902be02b423d822c8123011c6f8851f037e025c25180908193033c5f0408d8a522a7203bc5fd008e0234058810f153a03240ac844880331d9c0f98a53069204bc00b801903562a4a00cc76f00ee05cc0da8e6506d6294c00c875f002e0d0c0908a0713ee04f44178e4f074215e2090c76f00ee05cc0da8ecd1cca0dac0dc8ed103e6294c18380190366005c1a18dd104c20bc454e8263053e116409083f9181a393a090cecd1092198433381211525098e3af83e1047e21244238c391c9e199c3c685490b820eac7f28d371c462a4c471890913f63b9409a891d1d750986766836b08be11742d282a507c208fc42483dd0cc2199c0a784c882e71dbc732807706d606e476881f314a60d2409780190ebe06cc00b8343036205cc54e82f104c6281c148845507c20982148c343002e1d7c529876f06d601dc73281f3069204bc0d8801902e62a740d982f104c6281c0dc8ed10522393c1fc82608523303400b426393ee04f44178e4f0742102422a4261908e1e0c3c2870700dd05ce0f98a53069204bc00b81b10ede399403b836b03723b4418380190ebe06cc112816102e609841d08db913f627d44948c030ee22a4c899814f1c9e0fe471183b71ea6))))) (q (q (q (ReplayFast.packedGroup 6 0x5fa01ececd032219dc2ce8bf31c7600f464380ab0515022e0288019037e06cc00b8343043e2c5c1c7825e807b28240c8867710423b3471d86331ba200f2026c013032207cc5298051023a3b4433b811a8027014408e81210366005c0288019037e0d0c0a681c30bf22c5c43e81b102820bf439c8ae50d861104653808b05760d7c2ec8109002601320a6c343002e06cc0df801900a2048476882fd14a607cc0a6800f801e1ce40e1415388f61d52007c2fd001e1fa20a6ce5d1d9a39943c18ca70f3201dc0d280d31c9e08fc22a83a1029a062c09686330cce0e020a6cecd1cca198425c86330701003e72e8e6505fa294c54c814d00b615f40078e4f00ee1e0c532400f85fa08fc5328ca70fae003a0a6ca9916761f5c3aa414185fa1cb40a08ca5173e38946a641418e5a0bf458b90df08821e8404586931ec904860d9801700a200640df80fb81960b3c3d1893480ef04f486440678e8a101402f81ab00ed014600c81bf0366005c1a18051008e019c76880fb03a2070c39f80b11a7e1d5c3aa8153260a095c12c82f11f9902c60d280b081f739741a18017036606fc02880671da203ec76681d31cca18dc1b581b914a62fcc073843303220ed40c2810d1eea0c5c4188d1d13ee06344c58120821b25f46028981190626bc0a040fb83a6011c0d8860310e637c407d810d1fe2056c27586970b0a436a07dc603036237c407d815b04b9019e72e8e65037e06cc02880470032005c1a180670cc2073431781c30c8218dc76683490362180c5c3814d099107360e180671cba014400c81bf03e606cc00b8343039a074404883b4839b1cfc2028e65037220fc1b58047097a294c5f9834300de1e148888e4f039a211c1f081fd1d9a06d41da86670bfa09a40d582a300be418c23992a884d311641e2825c83fb1cfc20280470362180c3f7834900be318402c8077032107361838a09140e340c4fb8eff0b7a0db441884dd0a060c5c4ae8959056a11a43fb86ab03fa1c12033ce5d1cca06e441f836b00a212f40f98a53060e2fcc00c81bf0366005c1a182ab0b7207440e1806f0f0a21145048a071302340c4fb813d1dfe16f41b684dd0a56140c46e890712ba33344cc8959055a3b343208381062e0c5415a87f70b321aac0fe81cd0e0a09a4033849c856b260448892b50b690ab6727899b01ce1abc1a485f30b2e18dc613844f0b610aae0c882ab056a070c02881bf1cba39940dc8a5317e600640f981b3002e0d0c048806f0b2a18dc1b882ac856b01440df82ab0c0606cc0238343002e06c47f88e5d1cca06e441f836b14a600640f981c3012201bc92c8785222221147278a070a1e0d22155cecd0322397473281b906d6294c0df80e703e6005c21981850b2a19043fa85b122160c5c68e883119260c4212fc55d047d09762fe80470b95093e1399235047e12fc523424b8bd6209433385970c6234344d889af135a26044cd8c030b5e1854422814308fa11e42a38d7c833b0c847dd87a9011b08fc0464113891608fa051c5eb0aea1e1438c89d913be26046818065136a3ac40548d0d0d8219cc15b88eb0339019668189810bd61e1438c8eb10b621fcc3fb8e3d0ce60aaa028ce5d00a2070a004c1d31cca0dac0ca81b91d9a05cc3198b150f06107c42f8661001101460288065002e00640df81b302260bdc051416f82de074a051c06f03a639940ca81b9014606441258ecd0c662fc2125c0f5081a21cc71340f584f22f0a051c0a3006203d470840a3881a135c0e9824b10be455469f84bb034a034c051811f00be20e41e58129090605be27185388227005c0288065081a00640d9825f0e4e1e9c0918da1006200ea032c051002e167c0dc8e6506d601440e18065002e057c089876314a6393c09e89af03a606545f981bf01ce10cc76686330a862df4127415f9cca294c72783ab03a62ff45538ecc8227294c72783ab0226005c0af81d3032a06fc07380170866165c319857513ea24ec4fd891d1302294c727813d135e0eac5f985eb075240641ab86c102de2152089c1b30e4e074c5298019002e075c18c86ef08ee2a9c766864117723de2032ce6514a6393c09e89c500a2074c1b58195037207cc5f98019002e01bc38c80650ec21d8c08982b50f061d5c12e82e51e910ad6727813d138a0eac1838d9d05ca3d2463a891b056a0c9c1fb89091e5a1702172ce4f0756074c4a08a0117fa057a15bcd9d05561b742e642ab9b3a1bfc37e81ff0de9044e38c81150226045c2708503082a36742e686dd09221bf2032c1b9032a01bc38c8e6514a6393c09e89d7075601440e9836b03e60c1c5f98fe5051e27ec0328e231a6e0b9415b82ab1b150b9608b811507560b942d5406594a6393c7328fe513ea24ec4fd81b9027a275c0ca806f051e1c641d5805103a60dac0f9830717e600640d98225002e10cc1fa83f70b1a16ac48980651e92045c172c2810dbe142a140c5a314d61732032c25d0eae1e0c6c5828105c901460dc8019037e06cc768805100ca1e0c3c2806f0666070a005c5f900150cce3938755240a1bbc0f084e503f600ea032c0511da239941b58019037e07cc0d98017068601940e18637070a0ccc4234385836606fc00c8e6514a6005c1a18a07027a0ab2199ce650c6e0fe4156c3491c9d01fe46b884500fe211a032c051032a0ab40e181f314a6) (q (ReplayFast.packedGroup 6 0xa4420f839f0f061d4c22484a2883f0a4469987570eaa0a940a9827909160f1420f4231880e103c11892eb09fa44ca241c40f04624bac89984c50956120c23a445b86c2101c207910709fa2872118c4071f1a08c209dc291079e122c09d43378ece0b0a109c213066d10262038f8d22ea0e5c6ca830108b5083e10787ab081209e471f440f98da103c5e64345a2ea0d1438a8c9922ee457411f89a286730ce4464431386720c4a132c33904c9043619c810c856b0ce415a407f867201fa2e8c33911ad0c4619c831082870ce40a1416f9cba05ba09fc339027d151619c854485030ce414042618672098202ece5d00b9173e19c8c7282e739740b941bd867206f229fc3390a7d002672e800882bf39740af450b8672142a287c3390a1d13ae72e84ea805f3974017421b9cba086a1a3c339068d04e619c813882970ce40a541f5867207d22e5c3391839172619c8c348b8b0ce468e42eb86720baa00ec339003916f619c86828b5b0ce441a45a786721e3a2d2c3392095168e19c8e808b0b0ce44a245818672319a2bec3391a4d15e619c8e508aef0ce4613456b867238f22aece5d0fb50e7672e839c838b0ce40e243819cba0e0215ec3390579156e19c877a87a339741e8436d86720db2201c339080506de19c81b689ef0ce427b44df8672137a2aac33922190d7619c835c8aa30ce484b454b867216f22a3c339123514e672e92388a6b0ce462740bb867202ea0b8c33902e114c619c901c8a530ce46a1452786723e1a28fc3391e3905a619c81688a270ce477f407d867201f2117c339045d143619c8ba48a030ce464444ef867230e226ac33909a913a619c891089cb0ce447844e38672267226bce5d1c0d133e19c8dd0897f0ce462244a38672211224fc339108d0b1672e82c4893b0ce430b449186721852244c339109106d672e81b4833739740cd447d9cba2d6222fce5d0cbd0f7672e83dc88bb0ce44164453867220ba208c87d0821113e19c86330295112633083ce8883148c24583ce886b148c1e74421883a427c5e74411a3c213a42c48f9686f321f465387e50fce160c208421d9cba1ccc1c6842106f10326064821c88630b4c6b04429807616b21f7c3ef01d1107e4d18a9c86bf06bc1af441185ea2a720c9c1850325097e72e83391cca3b3432083b5030a0fac12f43f7867227020f3c3390b2e079a1facb8105990fc619c8e708327397419c8ed11d9a39941da8193032108c6118917487d739747328ecd0c820ed4552819087cf0ddc21a8184844321f40d88cad04410f9618483071c9e3e340f943db86720ef432580a908050f561de864b0152144a1e3c0d51c6a0882148c1271bc60a42154ce5d05510eb62578f3a86bf0f141af438f90fa0bf41b0837107e10e1e096836b8ade1c242c743399cba0daa160c363163a0b0419c43859502267a1b9c1910b3a3b340c28e36867f209433b833e86e306a4208845c86bf08fc22d43158bea0c521a0c8250cce092c51f819512fa34546da4313952e1ae435d898d00a601ea127c24f091613b2187c0d5061e02c471a8312861f17f45ca41bf8a4606fa0b5c8271cc2415c716830f07f205aa195cbef1d5e0e3426790d308f60f3a0dfc4ef037d0c9e0968a9c863311ec1b98474862b3404280409186ea0242181c001038e415a10cc71122e20862178c825064a10cc33b8e811f3a0af41f087ff201a0812172c52709b5099660282651d62179a167c5e3059d0b46334800d0d750b3e46585c1018e037a0f3cc2703ce2672156c5f9025d0aae7e98f2500410a862478dc6852f184c1d38fcc851718fc56942658b2e3014132427b83de43b20a0ca531da23b341f48f09188e0502132c99b0b6203ac117425f86221aea12cc5970c72440a128cfb504221e0c3d08341198602d41988428840f16142428206845b0afc1a982dd025e0efc0a4421f895e174a10ec4af0ba9080e2bf84f0838f071c10141cd8a0a0732103c4730a7107f6093805e839b25c43e541bf953a04b426441b386160c0a0aac829022a0f9a0a6c3e51eb5050660f812e824311cc148822c81f72ba433b889a8197106c0c540ab898a0f1a046c3eb0439022e2c18a6917d209ec0aa83c50ab6230436b40518e4a12a463b404d825e07cc0df8d3514a500f612882530e8a012a00ccfbb0119004e3c181b90f0a0c84037400f802e06cc0df801900a20bf4009804d001e02ac71d400f8366005c02882fd003206fc05580cb002601341da803d03a63b440c8805103e6065400787831cba1e541b5806f108a125c5048c871a06022c2e4400f809a00f40e9801700a23b4400c81bf03e6003c0d940cb80a200640df81b3002e03ec02881b30386032c39c81208197013401e81d3032a1fdc3f88013076a3b34768819100a21e0c4228a09190e4424065412180a2005c00c81b3009a0bf4161404d807a014400c81bf0366005c1a18eb3043e01342c782a1052e1d6c9028ed70385013600b80510366006443e804d15ca070a026c01700a20d0c0d981bf043e06c401e81d3162e09947328a53009a44cc727813d140e10c41b583e11da21e0c168884d153a19840c084c881971e54037408b86561c12026c87d091a46d42b4823e807b399c00981b3002e014417e87b703e600640df80e708660474768804d1c9e022c01e80ab81961d1449a869f040e) (ReplayFast.packedGroup 6 0x399c097837d0a8101d60378ed10d5e1cdc033812080771cdc03340298bea162c43e8a850da206bc15d8c6b05ea157a00ac01b055201d47338bf314a63b4401d8015047600a40c882bf025e03f40bf403b80363b4403a803b025e399c5298e4f17e60aa42bd8141057d00ee154801b00ea294c01d80c3032a05847338e4f027a281c4a683091da21c8435780e7019206442f0859507aa05ec15f83e91e6e32cc1278d448187399c727813d129a0eac1848ed10e420eb42c58191018618bc2c78985025e052c15f839d07d23cdc3c182d50799030e1d684b71da2399c0ea812f02fa0afc43e81a9073500ee7338a531c9e04f4503894d07560c247688bf3055201d4390801b0d5e030c01d862f094e31ac74682bf073a0f6c1f483f71e6e32cc2bd824fa3020ac47fe403b80ea1e847338a53027a249c76882a90e42006c12781f321662a741548721193600ea127c27b20ad030e3d08e671c9e04f4503894d124e0eac76887210de21edc7828191229a07cc1fc8e131c5a415c09780c302960afc2ad84ef1efe09da0eac58b1cce04f4503894d1da2052c30182bf07d232cc8c086611be500ee25a803a805308ec00a8721005212dc09681d5079e3d6465241d5834e04b425b87210b16180c27f86d318d6163c384841b049e3532014c7210f4207540148a9d04a6129c2c78c6b05de1f9c36587e884a71e843908a9d002a00ec214872118d60b2c1134029847600543908583096a00ec253858f18d60f34014824f853a0a4a01dc03b07bd07562c58603084a105c0ea423b8476102c1c3423b90fa1c843d0823b035e093a11dc87d0e421e8411d824f98d61f943f3858918d108ee43e84a7078a15a42b1422390fa09348998084802b1c8464d8223002a07542b784a70f2a1d9c15241d58e42075429e42238e42326c25783ad074e2a74096856f079e129c2c7920518d63212064c5f9019105ee0a082a88297162c43e8e8f050a12dc253858f0f4205ea0a0c87d0e4239bc309407580360aa403a8e6717e6294c768806f02820afc0a581910b2a08540bfc1f301ff1d9c1488233116e03fc1b58a9c829701d400d814b0551032e46c8a9d096e069c06880ca82cf162c138414b8ece08cc14884af09920f3c253858f08f60a941398ca72372365a0a0c07500360aa4049c767046608fc20f8ca70ade1234127858e80eb3b4400d86af14a601bc727812100ea06442ca8e6714a604f44c582a9012606542f0806f092e3f4c34084930281038643e873905fa03820a0c2a90ece294c049819510fa399c09e8a0712ca249c184806f0d5e1edc0a0849f0f061e4457287550292122c38e8bbf0fc607cc0978e79058210f20a0c87d07f2008c0f981490e720bf41b080e186e2019a03ac4af0b720aa45298e4f0126399c1d583090d5e04ec0f98f45025e029c07084030ebe18bc03a413b827a281c493830907f201dc28f8dd30b590486733813d140e25341d5830917e60afc1ed857b07d235141fb843f09de1e444ba409390fa1cdc2c5876700ce157c0d484b705f6163c36b4075895e13cc1ef902508f6176c06e92e301b5019e3b38378803700bc00d82a90126019c7668ed117e6399c154801b0e420bf43b385430445019e7668ed114a62fcc733801b0de2190403382bf06a211ac4fd8a01123a22941f781f30326050403a8e4e80cf0aa400d806701273c240208e4e80cf019c15440418e421e54309876706421d544f380410dde2e5c172406785fa1c843ca87671a9a019c19082970dde136466e40678e421e5419b401b8552019c7848a531da200bc727801b1d9a399c3208e4f17e6024c5048a07141a26044fb8a87136a40b423783a107761472049ce4f0ece10cc7668e670c8201bc2d2808f03e60c1c26783db0242024c0c8853f04a6339a090c5970cce128c15e87830eaa13d42a28491070a01ea049c29101260f1489982a508e61e6c21a4093827605fa047c5a508660c9427e85970cce052c24482bd135a1ffc0b486ba80373b345f98e67030a17b42f583770bbe0f940ca8f8d0e6e006c0498a06803707cc0ca87371cce05240378bf3099e16940fc83db086619043db80931202249c5df903507fe16342a488a91226233c00d80c71d8e08ec2cd808f08060e841dd812109ba199c0b384a30de613a2049c6410f6e27dc4cd846f074204842cb866701250486090813b82760bd429140758522236422084d680cf3b44033802f805e0afa033ca530552019c03a82fd1d9a399c320806f17e61ce43b381cf03e60c1c111812103220ed429f84d50946094e1f08783083d088e3db8223028a281a111c6670c82128c13087830a1e26ba090c76702fe0e8489985810242075c29986ee82ff0a4409d89a9090e148c0bf823f0f3636c20e7c76705fa3b34733864117e61ce41188191076a16540e78a09141a13544c08c87136a0c2c186905505160aaa0e7c325070610cc2248261089e26b203ac2fd1d9a399c3208a5305521ce47278309075604f43598403124e262c4d78a0703ae029c09783751bfe094c0f7905703e6145c766876704c219841da85db06762e9c5f182c280cf0bf476687390bba06142f58377032a0dd449a8dff008e0f9c0e7822300ea019c24285868a3b1edc430851d0a421ae42d786610b2e04ea26bc8d9037e2a7426b841b073113f63b38449880e))) (q (ReplayFast.packedGroup 6 0x156203886a807b21f417e8015001e2c5c04281b11cf20e2c39c82a8807700a400a800f1cce294c768806f1d9a064401d812f238a0d541a98149057e0aa43208adf039e393a01dc0291cce00ec15f8351032500ee1548029076a0644766806f1da2294c00a800f0076065471d803d1e12393c7338015001e19047e98bf5011d00f603784970866039c7668e670b2a190425981cf0b0a140418b80a91c9e0ff41fd807b0b8900ee15480291d9a01bc7688a531cce0054007803b1e12393c0c286410f6e00f40478055140d00ee25e843301ce0ed47668ed11cce1edc0c28641039e393c1d5803b0f220e0202acbf3028900f620387671a5e107a014c015001e00a4529822d14a600540078343044204bc1aa8149005f03841544029802a003c52982a9005204bc1aa835302920afc1188ecd055200a40178e670c66294c0978305150227ea017c0150686003c529812f06aa05241a982bf05fa01d439c8ecd1cce016c72786410346075c01e825b041a012c29180490bb6037406d8a9d098a006a014c2a900de3b445298015001e00a4017804f81ce3b34733832508663e34727804f1df604f411283fb07fa281c1ac85a50b1a24c2014c343005e3b447c680551c9e00a4027405581aa3e3402a8e4e80eb08246fe405b880e120a024c4a1094a39e4975403b827a281c4d78ee702d20c4a014c0e305fa1ce406a85230bb6392473c85610956154c3f48c6b024a0e4200ac11d0029006e2508de8802b3b4400d8049007600547338a53057e06441ad8f3e80373b44024803b002a006c7338a53025e06445c781f28037016c014801b0552088c020405b809200ec00a805b12563b447338a53057e3cfc0c84049807600a400a801b055201d403c808b032202cc1638049015a1c84283858b03be090420d86cc81671c8462e8b9319820944768408b80f201d4014803b0552005400d808b015b3b441548e6714a60afc1a88195032239a42f081ed13f61e0c6438b1f06dd022e390808b013b31745c983671982361203cc03b00ea3b4400a807901f6393c04e85391f3a11f204ec2bf03220fa479f408b8b16055a03cca0713ee399c31b929a80eb0aa400d8029071e010402d407194a61504097406b923a0c7c529405b8552006c0a0802880770aa40148015003600ec035807100ea016c163810914a62fcc0f9835b1cce3b4415f812f060e1ed202dc2a9003600a400a803b00d601c403a87670f2a1c8464d8d6b1a9604a4869809d0166016c26d875480eb0aa400d8029002a00ec03580710d263cec045407180e21c8464d800a80d70aa43908c9b0f422a742c9807904ea14bc7828d6b074e0b2c123808104da01d404580ad18d601ac1cf40ad8e421fa41f983928117294c0618e4e80eb1c846b585f9019e042c2ea80ad18d6089a01dc01b00520aa401d817b0ab20102039c1d70b0100ee43e872119361e8454e859300f209d42978f051ad61c3c41d82f5074e34a42c4808118d60f447e582370bf2033c4964029802a006c15480731cce294c7688029057e0d443b3803b032219dc2ce863703da39a43c189f50eaa254c27a849080771d9c45b806f17e6399c15d85971cd208544fd81f3130200ec03a8d010bba17e47ba80a7025d01d645b8ca7153a410c3aa90250a12390201dc767116e0c52014c06f1da2294c5f98e6700e60e0c00a801b055200a40c886770b3a18dc01d8195092e17847e984b319fe262c4c780a708f2266c5ea812f0922088c27a81490e3a0714132876702c2329c3aa403b9cce18dc76881910cee21f45298737007604bc447897d0ece019c4a98eb3035208bc0888074807721f474781b1044600ec0c1807588161cdc3b38d3303d21bbc2428481048901764c484a28053006c43e806f1da2294c7338073002a1abc15487b70052065431b80c9025e0df40538f7512fa260c4c389c312a622844b488db0ece22dc03a82bb02c206a42ac840b01b21b5c0a4805d0e3a00fc07880b50316044408f822f07a6017c33d84f50a5a03f41e5848f08ea04a203ac9530b2e21f45f98e670ece019c03a8ca70e7214ec109808b00da1d540a483c522ea13d4284827d03e60f4c0128163060e02ea064c767116e035c20580c880b31cdc2c5860302ce2a8c02383670ac21fbc17c805f035a0162084c0dd079103f63f1803f03ee08f438140d9881606a443e85890fb244cc0368459220e08da064c693035221f42fc80d3178e1b540c5858902a213aa03acca710fa2a7411f82f506be31ac208402981fa1cdc43e802900ea042402482ed019244cc22580d8821300a42fa87370b1621f427887ef094a13ac54e82f506bd032643e8e8f0362139c15d4075805217d443e824d05fa2a8427581af07b20d7a039c01b0d5e294c768806f1c9e04847278e6714a604f44c5806f1da201d400a801b00e6065406485a1032103260d4887d1cce04f4493830900de3b4434980c30bf22f1c06980c90daa162417e810909d501ce0d4887d1c9e399c529813d124e0eac184806f00e603f40c88637130a04bc1428e8f02ce01740c38189029238c40f983630f9e11640ad83dc81fb06a443e858b0d2617d436c407580361abc5298ed100de393c09082a9003600545298075032a399c09e898b124e0c240378ed10b42064406180c90e72019a064c149010238c47a581f28187) (q (ReplayFast.packedGroup 6 0x3f745d380550ee23002009c01500d60b9c0a48ecd1cce00341548ed10372294c05681f30026035409780a3074207cc0a48ecd1cce190402881950aea092c38f85550ebe0672028cf0500a22eb42058d9881ab399c32080151da206e448c81950aea092c38f85550ebe3eec2918322802700540dc87831e0a0654125801315260f1409389a9019f0d1413c834c815b005403582e7036a3b345298e671f1a04bc05183a10811028e053864108de100c4fd87fb1302366a035cecd1cce190400682a9002a3b440dc8a5317e610cc0358191076a061403181f3060e0fac29f83db09aa0ffc2008311027e17141dd864280d7003415487271d9a399c3208015036a3b440dc8a5304de07cc183806b00ee393c051812f014e100c1d080ad032a05741258a2b096208fc1cb8399048e0c9a056ca53002a3b4476681b9025e07cc1c6834109720caa051ce6714a6005476880771c9e19040dc81d1032a092c1ba820f037e148c191875f053e0f84228406b8e4e3b3400a81b90f063c146a58707085e35ac0ca915d0496434c25c84c7075e13241e7839108e6117a031ce671f8219bc727878306c9003676680151da206e45298e6700de1e140358015001a0b9c78481491da206e40378785036a3b345298e6700c604bc1bb8641014e028c192830703f208dc20184f707420f8422c84571b2a065a051c0a71d9a399c32081b905fe3b443c281b5086607cc05184090742100a051c6410ff21fec6cd897d180a300c4e189af0b4a127c37f8e390591018e2dc8015001a0b9c0dc806f05fe052476887851d9a294c5f98e670866039c1f28f8d03e607e40fa84f7080219041ed80630ad6028c3388f1f052a2222031c1f90f0a018c5048a071a0627dc78b8d0f0a260db436e843b019d018e3c285a500c616ac03f890d013327ec68182cc801b3b4400a81b900de1e147668a531cce0034035c191076a272c67380658c8216f2006c22500de0aa47668ed114a6399c2198641001a04bc1bb80a70076393c03281f3008228fc2cb844f12f9019652980a71d9a399c3208ed1002a06e4037878517e610cc18383db00d612f438c856b00ca02b433989d913f60262035ce6714a63b343208015014e0c1c20183bb07b63b440dc806f0f0a2fcc06a876106da348422889fb0ce619c41ff89811a0601ac2ab8d9b1d62134c4b184690e621c1206ac4e10a06018c4ac8a0913020ad42db859908fd033e3208785019e1d842b98554819f1e1426e84e10a06018c4ac8a091a060ad46ce86aa80770c241d58402801b3b347338641044a3b4400a81b900de1e145298bf30866039c1f283db001a06542ba87190ad617ac2aa86730ec21d8c42a84e10d8224544d989ad180e300c049400d86ea3b3473386411da200540dc806f0f0a06d41548a53061e10140f980771c9e0034288876100be11440d583e104d100367338bf314a600540dc8ed11d9a0aa403783e5061e07cc01d878500ee393c202873f07b60dd40738641036a10cc00689f51806127c03183e109c209a41dd81ab0b02017c15181d71bdd00361ed86410f0a144c03f902d09ba1f040318a091252003442a85350ce216340ff83ff06590036339800d027d018e26780ce80770f6c32082250f0a10cc03189d7140e0a542e8803b0ec60eec67582870b01018e25e83db0c821e144fb851300fe0db426e850312b2018c0678a091a06367435584e3056a1b7421d40cf8ba216942e04063808e1cfc1ba82250866018c26784010f7a282450584f71252301c0f7832f0f96095c05a856503c204140e540ad80de06e40ca87191d9a15d45f98e671412281c505892913ee301c05684710a260ee414a87bc81570d8c0d88c5f04ce111c8969133042e12340558f6a81930844337826b19862eb2061cf3b09521a4c5f240998ba20262005c5f907ae002a059c26f1da502b66e98dae8133144c03f836d031e00ea024c5f50092174a04bc5f50092087a049c28905d61f2a047cc03093d022e2578f44810b170416c81cc80ff144c1b6854b09c101ee2b784f3153901e622383c507862a4c119832880eb0dd40d883490ee62a4c2c783c5012d016e1ba81b100b5019e34083fd076d016e39f826304b901661b08c9d0826103c0189154803711ec00d4041880e103c9758487098a12ac00d8524807b03d42068d990062217c8aa8d3f034a034c15389a3031629f481284bb0b2205bc08f84ed00bd00ee27087bd00fe1f2a017c63708ba27d44a9849c8053104c1ba8e48804b07f488340238a32294a00ac023002a00943ca8334804b0054011800f22e605245298355025e0aa40118721002a003c8b987950c2601045fd876713ce3a9c37789e903d64812011c11d002a003c1a1803b14a6008c097835506a6052401782be804700a40c8806f1da2294c01d8015001e0d0c073802305ba0afc0a482a900b216540ca85e10a02125c1928767007a262c50381710b42171c07f80b51c9e35143c18791067a054c3e98209004900f65f98e670f6e04f40a280ff1c9d008e014819100760aa402d806f032a3b442ca85e1092e00540078343007a21f40d88cad0292294c3b380671316281c76485c70b42198405a80930f9e393c04c8023093e1e0c3aa848b153a39e40c5406797e6399c3db813d028a024c727405b802a003c1a1803b05521cdc74790bd00cd) (ReplayFast.packedGroup 6 0xc1c0fa83db006619ec33e85c100fe13844fe8c071e3d00fe3b085710aa900ce31b85970de2017425187610ec62824503851b0a5613a44cd850f11c608bc2488bad08da058415788be805f3b44061802f010e2eb433080dd22c645e2002ced1002a003400882a90032009406181950b72009c0a483830de21abc0dc8a5317e6399c21987830f1a1e2c2cb802f03e60c1c1ed8003108619f40c7858d00d201fc47389fb13ea235449484e918060cb40f888bf07e2001413e85f680070c1c1ed86370b2e1e2c3c687830a1e249c503851f031e01a446f807f13f627d42748953045e124408c846d000622fa017ce670c6e165c0598407025e0df453c80a7186616c43af898100da27ec51180ce804f009400c82a90022003400a8ed10372294c7e081f3007e06442ce867700ce06540138fd11412321c11a812f06ea16741838fd1141213a464389810cee2fcc73386370bc201747648ced0ebe00cc26181bc804f06540c886770b3a08941c186f1002a06e45298e670f061e343c5806b06661d7c2f0802f004e30cc0b68177031d01ae0ca81910cee1674183812f06fe02fc11a8b3f067e264c200892f00d240d447f81c680cf399c0488b8f025d00fe5298011004a0064154800d002a3b440dc80c31f8207cc1838727044a399c107820b03f604bc1be859707b6029c7ba8c3312fa261c3b084e51246109c18f402580320aa400880151da2294c73382e71c9e04f45038025032219dc7e8811b0f0619bc0f940259cce04f4493872704de07cc03b8c9720ad00661548011001a00fc012913300ce08cc00c4067804a44cc3b98a930b1e01aa01fc03f03220aa400886f1002a3b440dc8a531cce0b9c7278225061204f44938a0700ce3d4c2e480690a9223fc4718e3303e6046c716830302d616fc274893e807f0aa4008800d0d5e00547688a531cce16e402d82e71c9e09bc09d81f28023005476881b914a62fcc733806f0f0a00440c88595007e393c03a8c610cee18dc503805d0702266c3af87610ec60ef4248808709ba13d40f98ccd25520c1c29d857709f501d6529801503723b44008803f1c9e01bc0e1800d010a06440ca81b90b2a1784294868100fa125c38c878517e6399c0098149004a02640f9830703f207d438185c1138a27dc03f4025891a02ea009c195037206442ca85e10a5219847338075002605d42c780bb004a017c0f981af0486454205dc77108e608cc16b4085897a294c00a81b91da2004401f8e4f032216540378785038600343578bf31cce024c0a482ff008a02640f9830703f207d41ed85cb09ee1b7c20080bb13b227ec5048f1f00fe172404240bb9252340c81a80c10e050266899802504e624da022c48d0089024e009858f008a44cc02f806b824e4c0403d40458ee2081a01fc19100de2fcc7338309027a0eac50380671ea6172411489fb123a0d7418e86dd0dbe02841d240119da200540dc806f0f0a070c0068a5300d601140a482ff0022065402d803f1cce18dc2cb8ed10f0a2fcc18381f903ea0f6c2e584f70dba1b7c20080930cf617041d2807f014227ec4c08d031eea16d426087028127399c31b8ed10f0a2fcc251838100ba28241dd87611a061374215858c807f06541c18ed11cce10cc0f98f8d010e04bc1be867b0cfa029c01f8f7512fa260c60188a1093e1b943ff4011802a06e4037804505fe052403585b90386003452984bd00b6024c00881f28127165c768878517e6399c18381f903ea0f6c2e584f70dba1b7c20080930cf6155c2e08963013201fa049ce670c6e165c768878517e6128c1c0805d14120eec3b0843b0a06256415a4011802a3b440dc806f0f0a021c33085f51a0217542e9828d062a128413c88d901b6040c0a78010810f399c31b8ed109460e0450383a1133645d4088822e80b702b402d811309d9016e05683c31bc101160358015037201bc0e1800d14a6016c09780a7044a3b443c286af17e6399c2198013015a165c31b8045032a0df438c85b112fa260c4c389811806270c60388db13f6128c24f82390a9601fc330867d11d224542e081a101260ae40798702808b165c05382251da21e143578bf31cce10cc25e80d503e60c1c1ed80870cf619f406b85490b56170447688ab00fe068402289fb13ea235405d80b701dd035e0ff83ff09ed035639f840f080e108c24092ea815b12bc1e0405b844a01ac2dc8015037201bc0e1800d14a610cc07383c700b60f940f9819500ea1c6473383db1da21e145f985970c6e021c33d867d015a2824503891d1252340c27489f70aee36741b690eb059e109c71540ad8e321e142e880690b56170448b807f13f627f44c08d03180e0adc04980a11d62132c2da40879cce18dc2cb83db1da21e145f984a3070201745048a0707761d8448e84e90a06109c71581e680d73b4400a81b900de1e140068a531cce0b9c727813d00ee281c0f984a3093e0f1c1b0866107c204bc50e80a7007618bc31b806588f60f7a028cc611412340c3c28497010e1c0c05a81ef03f2193c0f940138ee60bda006c00d055200540da8ecd1da206e45298bf31cce10cc03582e7002606441da805519ce01440f9830702860f6c03f8d1b04bd01560c88e670c82005476881b914a6019425e813880a3101c7338641002a06e452987831b0e0c04028812f111e31c41d1405186c6)))) (q (q (ReplayFast.packedGroup 6 0x522004c2a90012064400a80050002000c00780c905ce00340554009800a0004001800f055202cc1378008800b0004001800f0e02070c0378001000600540dc8a531cce3b44002812f0046052400881910662165400c81950bd2006c0098e4e80371c642808785061204f426f898b138a281c36e86df1bb23d4c05c4019800a04bc52980010006008c0a4801106620644037801503723b443c281c3001e12f400c8e4f012619dc043401980de06442ca85010f0a2fcc7338309027a2b7c4c58a070c92168c24f82290ca627ec4ab898106ba4ad45184011800600140118149025e01bc00a81b91da21e140e18001001e0d0c5298bf31cce00440ca87190032101c084840f18da44b450e853b016a0df40f78461014e016c31b8f75186600fc22d897d130e1d8c08881331386254c1e98095026a1bfc36f8a4a8033070c037801503723b443c28003000a008c0a48011032a04bc00086af001e0d0c5298e671c9e04f41d5837d12ca275c50380a7093e3d4c1f083fd143a38040dc8ed10f0a128c38c85b90eea12fc24a828f09a21d7c23b83188023000c007800114a6399c06a80971c9e18dc1d583810cc20122002c0151da2070c03780010006003c0dc81b1000a065438c8011032200640a482e700a201e200cc06f000a06540088191092e00540dc871901ce3b443c28003001e0c945298bf31cce10cc1128359126624e42ca85e100fe140429489fb13ea1a046818c0300d21c0c15c849e802300540008003001e0f1c0084005800206c4037801503723b443c281c30006003c733874305ce3e342238191074244cc0f68001008a070a000c003001e294c00a80010552001400c801d1c66006c004401d876a3b3473381d30c6606e40ca8e3b02e615d43af8f1102461e9c6f68e4f00da0dea00dc43314a600540dc800503a6000400c80e7097a06141da81911d9a399c3198bf3021a001a002c2a90006003c0008ecd002a0d0c0dc8a531da206d4002819100c605241738023080e44b462f826715e2085c05a8f6b06d212b40c681ab01f203dc00d81950aea06ec2ce8a9305a5006e3928d8c8033000c062800e800b0004001800f0032008c002401980020054001800f183e00467c682e68013008c0a440019d9a005400181b914a62fcc733843300de00040e98633001206441da8bf1030a001c4be8c05021a320c4d78f9b01da1aea003c1910b3a3b347338007027a38544c589af04910026001800f000204ac7668e6703a618cc001800f14a604bc0118a3f0292260402c89fb060900060378ecd002a06e47338ed103861e140008191076a015467340019d9a399c320801503723b443c28003001e294c2198019001200447278195027a0eac00085750e3215ac4eb8a07017a273a00ccecd1cce190402786670b2e04bc5e484a280233b347338641002a06e476887850006003c1a18a530012393c17383ab139e0f8400d8a1c8013000c0078f8d004601040a4400380060024553800300121e9c15481d31cce3b3431980150372004417986610a1e262c4d78d0d032a1c94782870d0322061415040118006074c2cb80090f4e0aa47338ecd0c6600540dc8a5317e6393c0af8309027a0eac70a86b3007627ec493898b135e028c0e080a1130209240c88f05018a06540f985eb16fa0b442d78479059d0026001859f00de000c0e980150372294c5f98e6708663b343198019070600240c883b5030a2fc4003897d021a254c55280a30b9e07cc1d08c5a800f06141da81910b2e399c766863317e641541b9910b1d62001c8a78445131626bc28a817908ca15441858020800f1d843b1805712b611fc0038f2511720072004c0030b72006420681d30b2e399c7668633002a0aa403781b914a62fcc004814905fe0044097837719b225f44c18c051302270c60389af13f62df46d1807f0ebe257c14c80f50062217c69f81610b820b640fb83f4802300540dc806f05fe000c20681d31cce3b343198a5307ca3e3404d8011004a06540578a950062217c8aa87831a7e2c54069875f0bb616441c9402584fe2a540188eb68013006400181d30b2e399c7668633002a01bc0dc8a53044a01640f98307001204bc1bb804d0672028c66c86df077625f460284d303ba1ddc4d780b711e60b445be80df0b190026733801514a60064001805903e60c1c1ed8225081a074c7668633055201bc0dc8375004a065438c8027007a00241d087610b02109c28540278ebe1dc45498da3226606ac4fe8455180e0b546724025881a02c469f81588033000c0e985971cce3b34319801500de06e45298bf31c9e0c14184813d07561acc01d8e1513f627d41ed898b135e275c05180a10dba1b7c4c0893b049204bc14085e30322242c00c814905fe076c2168547052a045420a401997e601bc36f86dd0be223e42f18e6714a604f44eb8ecd002a06e41128029005a134c0f9828705061bac752856d0e9d00466cc912f074201ca002c2df0291000e00a8ed10372294c5f98e6700221bc41548019004a0e0c00281910cee00340f9830700060f6c019400d9da2005473381b90cee16741c18a5308660c9420380870f061e343c590850a1e262c5038f9d05e21ffc2f0816122620652002c027004a00641548011001a00540dc8a53000a399c76880c3032a052438f8637007e0e0c5f9802f03e6) (q (ReplayFast.packedGroup 6 0xb9c10282e3001224044a689d7140e3cdc0b284430af20f8400285971ef218dc4fd8981003616ac00c88fd132e066412c80a90dc2390c2f984cd0b69006e00a81b9097e40c200cc0150002399c1a88f7913ea254c4fd891d0c6e165c0dc82bf14a615242e088e311da006424e86671086067c00f8c788033399c000835114a603ac08c830d080500160008003001225340a4801503720afc5298e67000a04bc1638b5305363b3425882d30dc60862004c001057e294c73389f708d600243208ecc802f294c73380030cde00e4003878307c2393c1a7849e802719bc1088b931982123c7d6400d883a1e9c00c40078cde2e4c6608038800b040429b84190a45000e00a80010006074c5298005002e399c5f982bf06a206e403781f3060e39a431b850b07b627ec4fe8a01036e160436e86df1252321c60388a50142029c14085c30bc623ac47988cb000e003438d86f709a60cb481a8ce107da0234063866b2615003636f801303ba113400685268027437480a800d8f0e0232003c7610ec610ea002c00314a6074c00a80011cce0afc0dc806f000a004c1a182dd06a60524097801b001a070c38b8719032a011c6718e6913f626040038e290c06033400e86950d8a3fba00ecd3f0392217c54e8a59040500360018a53000a004c1a1800105ba052415f8353025e006c7278309032201bc00a81b91cce0d440e9850b1cd218dc36e86df13f627d45008981123a24ec4a98155001a007408b8eb1012a16ec117401d9cce000415f8015037204f44eb90150dbe1b745f985c309a60ea426e876105b615542b383a4801b0c243c48787001a35441d2401b8002005420e84210676086c0688d3e8027000c002819100de00540dc8001057e399c52981d300361c6417f81951cd218dc00989fb1c9e260420e888f000e157400c812f1a7e0d9c06881a71b4d006e002819100de00540dc8e6700020d4415f800314a6074c734863713f627f450089811a06301c452888f025e004c727841d00321e0c69f8499202a0584068801b0676142c20183670dbe10ec0a482e30a09006e24c87f906160c3465d86fd09360e9200cc001002a421410d40138006074c7338637000a0644529801500020afc73489fb1302223c50088a513ea24ec643859d00de06e41a88bf3064a0c2401d8155029a142c05086dd0dbe0a0436785e30cf2232c787400d9cce1e1c20a83a51212045c7728f48800b01bc00a81b900020afc0018a53000a1a44009800d06a63d1409740138d221c640ca81c90629003600180050d2200047338a53057e074c73489fb1a0624740378351001a393c7c487831a7e3ea406e81ef0dfe1c0c3fc848f1c960ab42eb400d800a1abc00a80011cce000c52982bf03a639a450088a513ea24ec4fd891d0c6e01bc0dc835117e60c2473e803b02aa142c72580a10dbe04bc14083bf11d605241718106800b000c00a8001033633e2001c0150002399c5f98a53057e0d440dc806f1da21e140028ed1002a06e403787850386000415f8a53000600341a182dd06a6052409780190322004c38b8719032a011c30187ef019a006c4fa8c031a8a127c72783e10aba043c0d6805f03ca096c01a89be8037399c00082bf06a207b400a81b914a62fcc229807f0ebe0044503813d1c9e08cc065865500d9004e00c8191001a3b4400a81b900de1e1400082bf14a62fcc73380030d5e00ac00989fb13fa27d44c08c07180615e47e3849f0b9210dc2c685050f9625dc26e80430c9602a467d401994a60004006822d000500367688015037201bc3c28e67038600041a882bf14a62fcc00186af058a0484727800d0322006438b87190e360bfc0ca801b13f627f44fa8a01130224746038c03114a15e47e3849f0b9200441f0858d0aba239c4bb801d0a22014c324888f025e067c02383670c06110c08782d5035a187412d401d808600743b182e10f91007647a84e1076602a4072401b9da2000c357806f14a600040908e4f002a06e43c28e67057e0d440f681c317e6114c289836d00fe1d7c3e187c1002208cc9548a0d141e13d44528f370712126c33f854e803306447688015037201bc3c28e6700020d4415f8a5317e6004c4fd89f5123a340c60184990af23f1c2e485ab03660d7418e86df01421732009ce6700020afc037801503723b4401581910f0a0d445298bf30a620db403f85030022282448e8d03093206cc1ae86df0b6500462bc8fc70b921702006c01503721e14733800106a20afc529800913f627d45008981123a340c60188a50946127c1fb866107c2003438c82ff032a445c2fa812f1a0231e404181d70afe2a748c785d309424acc06d400d802a00040dc878509460afc2bc85b9064a399c1a88a5317e600ac00686370b2e08e42e085ab002213841d980a90ff206cc23185b4802316ac4868761007e149c10082cc801b16e4357808b0eea04bc2d387f91c9500267338001057e294c2358e690c5e12bc03284af015a06fc0448a6d03c629ca001c01500023b447338bf314a60afc1a881b900de1e14001800583e60d6c10a86850b52273a001c0151da206e403787851d9a399c0008351057e294c0c9881b0c8204bc23589cf070227f41f08661180e445c79583b905c60522000c0150006003c0008005001240cc0a48439004500260028003001e0aa400480231c66) (ReplayFast.packedGroup 5 0xc48c8c57032a31446ed8356801b00240f98003000a3b440e980150372000415f8a531cce1bc4727813d07c6249c4a68e2f0c6e1acc71082b31fb100260028ed103a600540dc8e6700020d4415f8a5317e6000c154800d1c9e0c2409e894d018a05340c8859d1ef218dc1ed813113ea00ec359812f1276254c05082e902aa052417181d908860024357819f11ce16342e1867509f21242006c00d0005002600180051da2000400a819b0695001600a81b91cce00041a882bf14a6000c41f80050552004c003801102920b9c171871f032a064c00b8a07141e27dc452850d1cd23cdc221875f07c2063421884b70011005e00082bf1cce0d44002883f002a004c00882a9000e064c35781b902921c7c17182e70322294c5f9857d0b9215e42e0807f13f627d4500898112a6229479b844307c2063400b86770c6e223c304822e802f0654001801709461984004c009175a04b40c58d33073e00dc3a984811371005e3c18008802700140c8883f002a06e400082bf14a62fcc73380030de207cc1ad86850e9a247449480e91db625344a589f71806143423585130b9215e400d4011855220fc002801500020b140dc8e6706a20afc5298bf30006001c0a482e705c6064c0088a071416283c4fb8c07114a14342358e6900fe0594221875f0c5e063c0c684310f9612dc63e401180020afc7338351000a20fc1548007002a0b9c0c981b902920b8c529820503222fcc2be85c90af2155c2c685c112f601fc4fd89fd13ea280446a8c0712a6229479b844307c2004433b8637003204dc11740118d5e000415f801503720b8c0018bf31cce00243c187a9175a3c7c28287cb025a137402180cb097a0292004ca6d210a163c03d40078006064400a81b900020afc5298bf31cce1c9c62e8783000e393c04e83310b2a004c4c58c8713ee282403f8010800f000415f8a531cce04f41d84005907e000415f8a5317e6399c00186f1000a001c0f9835b060e01843a687fd03de247411581490552467c1f78783011e252a003c0150002001438b81b9057e294c73380030386001c0a4871f002e06547278e9d001204bc4a68b531c3e3b32002c83f002a06e400082bf14a62fcc73380030de200140f9835b060e1a143a6891d12520fbc4a6894b13ee300c286846b0a2615e4277851f00371d840a38888802f00540dc8001057e294c733813d1aad001e0018015000220fc16282bf14a6399c1088c1f0cde1c9c01c8007231204bc5d683e11556393c0258181027a25345448f371d9a0b5418d82550bba0794038858f0991001615483250b7220fc00a81b91cce00041a882bf14a6000c37880170292))) (q (ReplayFast.packedGroup 3 0x27ec4c08637001a000c112801308ce33b410e854c8027294c00481f3060e399c0008351000a3b440e986370b02002c28581c1057e3de44fd892903223b6c00886af036e02840538a01114a0f6c5f985e30b8623a4479819f19c20772005c01114a60054000800903e6399c15f80051da2074c31b81b7014e04bc04f83511ef22804452800d055206e40018691123217e41ca800b029209b404082e31bba043a008c0011cce0d440028ed103a63de44ff89b513f6321c4c08a53001207cc1838ecd00220644124850a80233b3400080150336294c00481f31cce0afc0028ed103a618dc0db80a7025e003415481b906a2) (q (ReplayFast.packedGroup 2 0x1c1544005802a06e4733800106a20afc5298bf3000a3b440e9800903e60c1c00683830b2e3de431b83db13f627d450081b70b0224a44a988a5014e028400886af0016064476d801302920b8c221819f11ce23ac46e80eb068d004e73380051da2074c000835114a600240f98307002a002c28581911ef2) (ReplayFast.packedGroup 1 0x70c40480010006294c002800705ba052400782bf06a604bc17482a8800f294c000800505ba05240078003057e0d4c0978c1f1da2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444370 : (runProg 6 (evenMask 217) (s2444370,get4 s2444370 0) p2444370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h50 h58 h59 h60 h64 h117 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2444370 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R u122 (R u121 Z2974 121) 122),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z919,Z3879,Z919,Z919⟩,Z1553,Z2266⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3312,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1060 6),Z3978,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1722,Z2401⟩,⟨⟨Z569,Z3509,Z569,Z569⟩,⟨Z1212,Z4067,Z1212,Z1212⟩,(R u117 Z1881 117),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z726 71),Z3710,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1427,Z4156,Z1427,Z1427⟩,Z2043,Z2805⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z3111 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z949,Z3909,Z949,Z949⟩,Z1576,Z2311⟩,⟨⟨(R u42 Z431 42),Z3335,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u70 Z1100 70),(R Z4002 u50 50),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1774,Z2424⟩,⟨⟨Z610,Z3569,Z610,Z610⟩,⟨(R Z1294 u58 58),Z4086,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1924 6),Z2674⟩,⟨⟨Z763,Z3739,Z763,Z763⟩,Z1481,(R u57 Z2080 57),Z2839⟩⟩,⟨⟨⟨Z162,Z3227,Z162,Z162⟩,⟨Z979,Z3932,Z979,Z979⟩,(R Z1611 u64 64),(R u42 Z2341 42)⟩,⟨⟨Z490,Z3388,Z490,Z490⟩,⟨(R u71 Z1142 71),Z4028,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1801,(R Z2461 u64 64)⟩,⟨⟨(R u6 Z647 6),Z3596,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4106 u50 50),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1968 7),Z2690⟩,⟨⟨(R u1 Z802 1),Z3774,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1508,(R Z2191 u59 59),Z2871⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3291,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1006,Z3953,Z1006,Z1006⟩,Z1640,Z2382⟩,⟨⟨Z522,Z3445,Z522,Z522⟩,⟨Z1178,Z4048,Z1178,Z1178⟩,Z1834,(R (R Z2511 u50 50) u53 53)⟩,⟨⟨Z686,Z3645,Z686,Z686⟩,⟨Z1406,(R Z4137 u60 60),Z1406,Z1406⟩,(R u71 Z2003 71),Z2767⟩,⟨⟨Z875,Z3833,Z875,Z875⟩,Z1534,(R u42 Z2225 42),Z2904⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u122 (R u121 Z2981 121) 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z926,Z3883,Z926,Z926⟩,Z1562,(R Z2270 u106 106)⟩,⟨⟨Z368,Z3317,Z368,Z368⟩,⟨(R u6 Z1073 6),Z3984,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1742,Z2410⟩,⟨⟨Z576,Z3519,Z576,Z576⟩,⟨(R u57 Z1223 57),Z4071,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u117 Z1890 117),Z2630⟩,⟨⟨(R u71 Z732 71),Z3716,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1452,Z4164,Z1452,Z1452⟩,Z2051,Z2813⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3124 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z953,Z3914,Z953,Z953⟩,Z1582,(R Z2326 u125 125)⟩,⟨⟨(R u42 Z440 42),Z3351,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨Z1110,(R Z4010 u60 60),Z1110,Z1110⟩,Z1780,Z2432⟩,⟨⟨Z618,Z3575,Z618,Z618⟩,⟨Z1328,Z4090,Z1328,Z1328⟩,(R u70 Z1940 70),Z2678⟩,⟨⟨Z775,Z3756,Z775,Z775⟩,Z1487,(R u42 Z2124 42),(R u117 Z2844 117)⟩⟩,⟨⟨⟨Z188,(R (R Z3234 u59 59) u64 64),Z188,Z188⟩,⟨Z991,Z3938,Z991,Z991⟩,Z1623,(R u42 Z2346 42)⟩,⟨⟨Z500,Z3422,Z500,Z500⟩,⟨(R u71 Z1150 71),Z4032,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1806,Z2473⟩,⟨⟨Z656,Z3613,Z656,Z656⟩,⟨Z1378,Z4111,Z1378,Z1378⟩,(R u7 Z1976 7),Z2696⟩,⟨⟨(R u1 Z809 1),Z3789,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1512,(R Z2195 u59 59),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3295,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3960,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u1 Z1655 1),Z2386⟩,⟨⟨Z528,Z3470,Z528,Z528⟩,⟨Z1187,Z4053,Z1187,Z1187⟩,Z1844,(R u122 Z2582 122)⟩,⟨⟨(R u7 Z695 7),Z3656,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1410,Z4141,Z1410,Z1410⟩,Z2016,(R u117 Z2781 117)⟩,⟨⟨Z892,Z3840,Z892,Z892⟩,Z1538,Z2232,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u122 Z3091 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,Z3896,Z933,Z933⟩,Z1566,Z2280⟩,⟨⟨(R u1 Z383 1),Z3321,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1079,Z3989,Z1079,Z1079⟩,Z1749,Z2414⟩,⟨⟨Z580,Z3531,Z580,Z580⟩,⟨(R u57 Z1234 57),Z4076,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1905,(R Z2643 u113 113)⟩,⟨⟨Z746,Z3722,Z746,Z746⟩,Z1457,Z2061,Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3181 u58 58) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z965,Z3921,Z965,Z965⟩,Z1586,(R u42 Z2330 42)⟩,⟨⟨(R Z472 u106 106),Z3375,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u7 Z1120 7),Z4018,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1789,Z2439⟩,⟨⟨(R Z627 u69 69),Z3581,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1346 u59 59),(R Z4095 u50 50),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1947 70),Z2682⟩,⟨⟨Z784,Z3760,Z784,Z784⟩,Z1492,(R (R u42 Z2140 42) u58 58),Z2849⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3246,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z998,Z3944,Z998,Z998⟩,Z1629,Z2359⟩,⟨⟨Z506,Z3432,Z506,Z506⟩,⟨(R u71 Z1156 71),Z4039,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1820,Z2482⟩,⟨⟨(R u70 Z668 70),Z3619,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1386,(R Z4125 u50 50),Z1386,Z1386⟩,(R u71 Z1988 71),(R u117 Z2736 117)⟩,⟨⟨(R u65 Z824 65),Z3824,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1518,Z2214,Z2888⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3299,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u117 Z1037 117),(R Z3965 u50 50),(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u65 Z1673 65),Z2390⟩,⟨⟨Z551,Z3479,Z551,Z551⟩,⟨Z1194,Z4057,Z1194,Z1194⟩,Z1850,Z2594⟩,⟨⟨(R u7 Z703 7),Z3666,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1416,Z4146,Z1416,Z1416⟩,Z2023,(R u117 Z2785 117)⟩,⟨⟨Z900,Z3866,Z900,Z900⟩,Z1543,Z2241,(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3095,Z35,Z35⟩,⟨Z942,Z3904,Z942,Z942⟩,Z1571,Z2300⟩,⟨⟨(R u65 Z399 65),Z3327,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),Z3997,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1760,Z2419⟩,⟨⟨(R Z601 u5 5),Z3563,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1283,Z4081,Z1283,Z1283⟩,(R u6 Z1918 6),Z2653⟩,⟨⟨Z755,Z3729,Z755,Z755⟩,(R (R Z1477 u89 89) u125 125),(R u57 (R u42 Z2072 42) 57),(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u122 Z3196 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z974,(R Z3926 u50 50),Z974,Z974⟩,Z1593,(R u42 Z2336 42)⟩,⟨⟨Z478,Z3382,Z478,Z478⟩,⟨(R u7 Z1127 7),Z4023,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1797,(R Z2456 u64 64)⟩,⟨⟨(R u6 Z638 6),Z3586,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4100,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1952,Z2686⟩,⟨⟨Z790,Z3765,Z790,Z790⟩,Z1497,Z2170,Z2860⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3259 u123 123) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1002,Z3949,Z1002,Z1002⟩,Z1636,(R Z2376 u106 106)⟩,⟨⟨Z513,Z3437,Z513,Z513⟩,⟨Z1170,Z4044,Z1170,Z1170⟩,Z1826,Z2486⟩,⟨⟨(R u70 Z676 70),Z3635,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1400 u60 60),Z4130,(R Z1400 u60 60),(R Z1400 u60 60)⟩,(R u71 Z1997 71),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z847,Z3828,Z847,Z847⟩,Z1529,(R Z2221 u123 123),Z2895⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3308,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1045 117),Z3972,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u42 Z1695 42),Z2395⟩,⟨⟨Z560,Z3495,Z560,Z560⟩,⟨Z1202,Z4062,Z1202,Z1202⟩,Z1863,Z2606⟩,⟨⟨(R u71 Z717 71),Z3690,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1420,(R Z4151 u50 50),Z1420,Z1420⟩,Z2034,Z2791⟩,⟨⟨Z907,Z3875,Z907,Z907⟩,Z1547,Z2256,(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u122 (R u121 Z2976 121) 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,Z3880,Z921,Z921⟩,Z1555,Z2267⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3313,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z3979,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1725,Z2404⟩,⟨⟨Z570,Z3510,Z570,Z570⟩,⟨Z1213,Z4068,Z1213,Z1213⟩,(R u117 Z1884 117),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z727 71),Z3712,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1428,Z4157,Z1428,Z1428⟩,Z2045,Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3112 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z950,Z3910,Z950,Z950⟩,Z1578,Z2317⟩,⟨⟨Z433,Z3337,Z433,Z433⟩,⟨(R u70 Z1102 70),Z4003,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1775,Z2425⟩,⟨⟨Z612,Z3570,Z612,Z612⟩,⟨(R Z1295 u58 58),(R Z4087 u60 60),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1925 6),Z2675⟩,⟨⟨Z766,Z3752,Z766,Z766⟩,Z1482,(R u57 Z2081 57),Z2840⟩⟩,⟨⟨⟨Z163,Z3231,Z163,Z163⟩,⟨Z983,(R Z3933 u60 60),Z983,Z983⟩,(R Z1613 u64 64),(R u42 Z2342 42)⟩,⟨⟨Z493,Z3390,Z493,Z493⟩,⟨(R u71 Z1144 71),(R Z4029 u60 60),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1802,Z2468⟩,⟨⟨(R u6 Z648 6),Z3602,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1375,Z4107,Z1375,Z1375⟩,(R u7 Z1971 7),Z2691⟩,⟨⟨(R u1 Z804 1),Z3784,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1509,Z2192,Z2872⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3292,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1009,Z3954,Z1009,Z1009⟩,(R u1 Z1644 1),Z2383⟩,⟨⟨Z525,Z3446,Z525,Z525⟩,⟨Z1181,Z4049,Z1181,Z1181⟩,Z1837,(R u122 Z2578 122)⟩,⟨⟨(R u7 Z688 7),Z3651,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1407,Z4138,Z1407,Z1407⟩,(R u71 Z2004 71),Z2768⟩,⟨⟨Z878,Z3835,Z878,Z878⟩,Z1535,(R u42 Z2227 42),Z2905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u122 (R Z2998 u106 106) 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,Z3884,Z928,Z928⟩,Z1563,(R Z2273 u106 106)⟩,⟨⟨(R u1 Z370 1),Z3318,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1074 6),Z3985,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1744 u106 106),Z2411⟩,⟨⟨Z577,Z3521,Z577,Z577⟩,⟨(R u57 Z1225 57),Z4073,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u117 Z1892 117),Z2639⟩,⟨⟨Z735,Z3718,Z735,Z735⟩,⟨Z1453,(R Z4165 u60 60),Z1453,Z1453⟩,Z2054,Z2814⟩⟩,⟨⟨⟨Z88,Z3158,Z88,Z88⟩,⟨Z955,Z3916,Z955,Z955⟩,Z1583,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z442,Z3353,Z442,Z442⟩,⟨(R u7 Z1113 7),Z4015,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1783,Z2433⟩,⟨⟨Z619,Z3577,Z619,Z619⟩,⟨Z1330,Z4092,Z1330,Z1330⟩,(R u70 Z1941 70),Z2679⟩,⟨⟨Z777,Z3757,Z777,Z777⟩,Z1488,(R u42 Z2130 42),(R u117 Z2845 117)⟩⟩,⟨⟨⟨Z189,(R (R Z3236 u59 59) u64 64),Z189,Z189⟩,⟨Z992,Z3939,Z992,Z992⟩,Z1624,(R u42 Z2348 42)⟩,⟨⟨Z501,Z3424,Z501,Z501⟩,⟨(R u71 Z1152 71),Z4033,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1810,Z2475⟩,⟨⟨(R u70 Z661 70),Z3614,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1380,Z4112,Z1380,Z1380⟩,(R u7 Z1977 7),Z2698⟩,⟨⟨(R u1 Z811 1),Z3811,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1513,(R Z2196 u59 59),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3296,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z3961,Z1032,Z1032⟩,(R u1 Z1656 1),Z2387⟩,⟨⟨Z530,Z3471,Z530,Z530⟩,⟨Z1189,Z4054,Z1189,Z1189⟩,Z1846,(R u122 Z2584 122)⟩,⟨⟨(R u7 Z697 7),Z3658,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1411,Z4143,Z1411,Z1411⟩,Z2017,(R u117 Z2782 117)⟩,⟨⟨Z896,Z3841,Z896,Z896⟩,Z1539,(R u42 Z2234 42),Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u122 Z3092 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z3897,Z935,Z935⟩,Z1567,Z2283⟩,⟨⟨(R u1 Z386 1),Z3323,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1086 70),Z3991,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1751,Z2415⟩,⟨⟨Z590,Z3545,Z590,Z590⟩,⟨Z1269,Z4077,Z1269,Z1269⟩,(R u6 Z1909 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z749,Z3724,Z749,Z749⟩,Z1462,Z2062,(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3183 u58 58),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z966,Z3923,Z966,Z966⟩,Z1587,Z2332⟩,⟨⟨(R Z473 u106 106),Z3376,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u7 Z1122 7),Z4019,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1794,Z2440⟩,⟨⟨(R Z628 u69 69),Z3582,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1348 u59 59),Z4096,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1949 70),Z2683⟩,⟨⟨Z786,Z3761,Z786,Z786⟩,Z1493,(R (R u42 Z2141 42) u58 58),Z2850⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3247,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z999,Z3945,Z999,Z999⟩,Z1633,Z2363⟩,⟨⟨Z507,Z3433,Z507,Z507⟩,⟨Z1158,Z4040,Z1158,Z1158⟩,Z1823,Z2483⟩,⟨⟨(R u70 Z670 70),Z3620,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1387,Z4126,Z1387,Z1387⟩,(R u71 Z1991 71),(R u117 Z2742 117)⟩,⟨⟨(R u65 Z830 65),Z3825,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1519,(R (R Z2217 u105 105) u123 123),Z2890⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3300,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u117 Z1039 117),(R Z3966 u50 50),(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u65 Z1679 65),Z2392⟩,⟨⟨Z552,Z3488,Z552,Z552⟩,⟨Z1196,Z4059,Z1196,Z1196⟩,Z1851,Z2595⟩,⟨⟨(R u7 Z704 7),Z3670,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1417,(R Z4147 u50 50),Z1417,Z1417⟩,Z2025,(R u117 Z2786 117)⟩,⟨⟨Z902,Z3868,Z902,Z902⟩,Z1544,(R Z2248 u60 60),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3096,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z945,Z3905,Z945,Z945⟩,Z1572,Z2301⟩,⟨⟨(R u65 Z405 65),Z3328,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z3999,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1763,Z2420⟩,⟨⟨(R Z602 u5 5),Z3564,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1291 u58 58),Z4082,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1920 6),Z2654⟩,⟨⟨Z758,Z3733,Z758,Z758⟩,(R Z1478 u125 125),(R u57 (R u42 Z2074 42) 57),(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3198,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z975,Z3927,Z975,Z975⟩,Z1595,Z2337⟩,⟨⟨Z480,Z3384,Z480,Z480⟩,⟨(R u7 Z1129 7),Z4024,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1798,(R Z2458 u64 64)⟩,⟨⟨(R u6 Z641 6),Z3589,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4101,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1958,Z2687⟩,⟨⟨Z792,Z3767,Z792,Z792⟩,Z1499,Z2177,Z2862⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3260 u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1003,Z3950,Z1003,Z1003⟩,Z1637,(R Z2378 u106 106)⟩,⟨⟨Z516,Z3439,Z516,Z516⟩,⟨Z1172,(R Z4045 u60 60),Z1172,Z1172⟩,Z1828,Z2487⟩,⟨⟨(R u70 Z677 70),Z3641,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1402,Z4131,Z1402,Z1402⟩,(R u71 Z1999 71),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z856,Z3829,Z856,Z856⟩,Z1530,(R (R Z2222 u105 105) u123 123),Z2896⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3309,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u117 Z1048 117),(R Z3973 u60 60),(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u42 Z1698 42),Z2396⟩,⟨⟨Z561,Z3498,Z561,Z561⟩,⟨Z1204,Z4063,Z1204,Z1204⟩,(R (R Z1875 u5 5) u53 53),Z2607⟩,⟨⟨(R u71 Z720 71),Z3696,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1421,(R Z4152 u50 50),Z1421,Z1421⟩,Z2035,Z2792⟩,⟨⟨Z911,Z3876,Z911,Z911⟩,Z1549,Z2257,(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u122 (R u121 Z2977 121) 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z924,Z3881,Z924,Z924⟩,Z1560,Z2268⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3314,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z3980,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1731,Z2406⟩,⟨⟨Z574,Z3512,Z574,Z574⟩,⟨Z1214,Z4069,Z1214,Z1214⟩,(R u117 Z1886 117),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3713,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1450,(R Z4162 u60 60),Z1450,Z1450⟩,Z2048,Z2811⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3117 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,Z3912,Z951,Z951⟩,Z1579,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u42 Z434 42),Z3339,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u70 Z1103 70),Z4007,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1777,Z2427⟩,⟨⟨Z613,Z3572,Z613,Z613⟩,⟨Z1322,Z4088,Z1322,Z1322⟩,(R u70 Z1935 70),Z2676⟩,⟨⟨Z771,Z3753,Z771,Z771⟩,Z1485,(R u57 Z2083 57),Z2841⟩⟩,⟨⟨⟨Z164,(R (R Z3232 u59 59) u64 64),Z164,Z164⟩,⟨Z984,(R Z3934 u60 60),Z984,Z984⟩,Z1619,Z2343⟩,⟨⟨Z495,Z3410,Z495,Z495⟩,⟨(R u71 Z1146 71),Z4030,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1803,Z2469⟩,⟨⟨(R u6 Z650 6),Z3606,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1376,Z4109,Z1376,Z1376⟩,(R u7 Z1973 7),Z2692⟩,⟨⟨(R u1 Z806 1),Z3786,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1510,(R Z2193 u59 59),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3293,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1015,Z3956,Z1015,Z1015⟩,(R u1 Z1647 1),Z2384⟩,⟨⟨Z526,Z3456,Z526,Z526⟩,⟨Z1184,Z4050,Z1184,Z1184⟩,Z1839,Z2579⟩,⟨⟨(R u7 Z691 7),Z3653,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1408,Z4139,Z1408,Z1408⟩,Z2011,(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z884,Z3837,Z884,Z884⟩,Z1536,Z2228,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u122 Z3089 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,Z3885,Z929,Z929⟩,Z1564,(R Z2275 u106 106)⟩,⟨⟨(R u1 Z373 1),Z3319,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1076 6),Z3986,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1745 u106 106),Z2412⟩,⟨⟨Z578,Z3522,Z578,Z578⟩,⟨(R u57 Z1226 57),(R Z4074 u60 60),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u117 Z1895 117),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z739,Z3719,Z739,Z739⟩,⟨Z1454,(R Z4166 u60 60),Z1454,Z1454⟩,Z2059,Z2815⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3179 u58 58) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z962,Z3919,Z962,Z962⟩,Z1584,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z448,Z3372,Z448,Z448⟩,⟨(R u7 Z1116 7),Z4016,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1784,Z2434⟩,⟨⟨Z622,Z3578,Z622,Z622⟩,⟨(R Z1344 u59 59),Z4093,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1944 70),Z2680⟩,⟨⟨Z778,Z3758,Z778,Z778⟩,Z1490,(R u42 Z2135 42),(R u117 Z2846 117)⟩⟩,⟨⟨⟨Z190,(R Z3237 u59 59),Z190,Z190⟩,⟨Z994,Z3941,Z994,Z994⟩,Z1626,Z2357⟩,⟨⟨Z503,Z3425,Z503,Z503⟩,⟨(R u71 Z1153 71),Z4036,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1814,Z2477⟩,⟨⟨(R u70 Z664 70),Z3615,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1381,Z4123,Z1381,Z1381⟩,(R u7 Z1978 7),(R u117 Z2729 117)⟩,⟨⟨Z814,Z3816,Z814,Z814⟩,Z1516,Z2201,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3297,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u117 Z1034 117),Z3963,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u1 Z1659 1),Z2388⟩,⟨⟨Z533,Z3472,Z533,Z533⟩,⟨Z1191,Z4055,Z1191,Z1191⟩,Z1848,Z2586⟩,⟨⟨(R u7 Z700 7),Z3661,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1414,(R Z4144 u60 60),Z1414,Z1414⟩,Z2019,(R u117 Z2783 117)⟩,⟨⟨Z897,Z3854,Z897,Z897⟩,Z1540,(R u42 Z2236 42),Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u122 Z3093 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z937,Z3901,Z937,Z937⟩,Z1569,Z2297⟩,⟨⟨Z391,Z3324,Z391,Z391⟩,⟨(R u70 Z1089 70),Z3995,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1752,Z2416⟩,⟨⟨Z596,Z3546,Z596,Z596⟩,⟨Z1280,Z4078,Z1280,Z1280⟩,(R u6 Z1912 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z751,Z3725,Z751,Z751⟩,Z1468,(R u57 (R u42 Z2067 42) 57),(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3184 u58 58) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,Z3924,Z969,Z969⟩,Z1590,Z2333⟩,⟨⟨Z474,Z3378,Z474,Z474⟩,⟨(R u7 Z1124 7),Z4020,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1795,Z2442⟩,⟨⟨Z633,Z3583,Z633,Z633⟩,⟨Z1356,Z4098,Z1356,Z1356⟩,(R u70 Z1950 70),Z2684⟩,⟨⟨Z787,Z3762,Z787,Z787⟩,Z1494,(R (R u42 Z2142 42) u58 58),Z2857⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3257,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1000,Z3946,Z1000,Z1000⟩,Z1634,Z2365⟩,⟨⟨Z510,Z3434,Z510,Z510⟩,⟨Z1163,(R Z4041 u50 50),Z1163,Z1163⟩,Z1824,Z2484⟩,⟨⟨(R u70 Z673 70),Z3632,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1389,Z4128,Z1389,Z1389⟩,(R u71 Z1993 71),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3826,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1522,(R (R Z2219 u105 105) u123 123),Z2892⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3306,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z3968,Z1041,Z1041⟩,(R (R Z1687 u105 105) u113 113),Z2393⟩,⟨⟨Z553,Z3489,Z553,Z553⟩,⟨Z1198,(R Z4060 u60 60),Z1198,Z1198⟩,Z1852,Z2597⟩,⟨⟨(R u7 Z706 7),Z3686,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1418,(R Z4149 u50 50),Z1418,Z1418⟩,Z2028,(R u117 Z2787 117)⟩,⟨⟨Z903,Z3873,Z903,Z903⟩,Z1545,Z2254,(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3103 u123 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z947,Z3906,Z947,Z947⟩,Z1573,Z2304⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3331,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1097 70),Z4000,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1768,Z2421⟩,⟨⟨Z607,Z3566,Z607,Z607⟩,⟨(R Z1292 u58 58),(R Z4083 u50 50),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1921 6),Z2657⟩,⟨⟨Z760,Z3735,Z760,Z760⟩,(R (R Z1479 u89 89) u125 125),(R u57 Z2076 57),Z2837⟩⟩,⟨⟨⟨Z141,(R Z3208 u125 125),Z141,Z141⟩,⟨Z976,Z3928,Z976,Z976⟩,(R Z1609 u64 64),Z2339⟩,⟨⟨Z481,Z3385,Z481,Z481⟩,⟨(R u7 Z1130 7),(R Z4025 u50 50),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1799,(R Z2459 u64 64)⟩,⟨⟨(R u6 Z642 6),Z3591,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4103,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1965 7),Z2688⟩,⟨⟨(R u1 Z795 1),Z3769,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1500,Z2181,Z2863⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3261 u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,Z3951,Z1004,Z1004⟩,Z1638,(R Z2380 u106 106)⟩,⟨⟨Z519,Z3441,Z519,Z519⟩,⟨Z1174,Z4046,Z1174,Z1174⟩,Z1830,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z679 70),Z3642,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1404,Z4132,Z1404,Z1404⟩,(R u71 Z2000 71),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R Z868 u50 50),Z3830,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1532,Z2223,Z2900⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3310,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),(R Z3974 u60 60),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u42 Z1704 42),Z2398⟩,⟨⟨Z562,Z3501,Z562,Z562⟩,⟨Z1207,Z4064,Z1207,Z1207⟩,Z1879,(R Z2615 u59 59)⟩,⟨⟨(R u71 Z721 71),Z3707,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1423,Z4154,Z1423,Z1423⟩,Z2040,Z2793⟩,⟨⟨Z913,Z3877,Z913,Z913⟩,Z1550,Z2258,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u122 (R u121 Z2979 121) 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z925,Z3882,Z925,Z925⟩,Z1561,Z2269⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3316,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z3981,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1741 u106 106),Z2409⟩,⟨⟨Z575,Z3517,Z575,Z575⟩,⟨(R u57 Z1220 57),(R Z4070 u50 50),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1889,Z2626⟩,⟨⟨(R u71 Z730 71),Z3715,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1451,Z4163,Z1451,Z1451⟩,Z2049,Z2812⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3118 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z952,Z3913,Z952,Z952⟩,Z1581,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u42 Z437 42),Z3341,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨Z1105,(R Z4009 u60 60),Z1105,Z1105⟩,Z1778,Z2430⟩,⟨⟨Z616,Z3574,Z616,Z616⟩,⟨Z1327,Z4089,Z1327,Z1327⟩,(R u70 Z1938 70),Z2677⟩,⟨⟨Z772,Z3754,Z772,Z772⟩,Z1486,(R u42 Z2121 42),(R u117 Z2843 117)⟩⟩,⟨⟨⟨Z187,(R (R Z3233 u59 59) u64 64),Z187,Z187⟩,⟨Z986,Z3936,Z986,Z986⟩,Z1620,Z2345⟩,⟨⟨Z496,Z3413,Z496,Z496⟩,⟨(R u71 Z1148 71),Z4031,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1804,Z2470⟩,⟨⟨(R u6 Z651 6),Z3610,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1377,(R Z4110 u60 60),Z1377,Z1377⟩,(R u7 Z1974 7),Z2693⟩,⟨⟨(R u1 Z808 1),Z3787,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1511,(R Z2194 u59 59),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3294,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3959,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u1 Z1650 1),Z2385⟩,⟨⟨Z527,Z3469,Z527,Z527⟩,⟨Z1186,Z4051,Z1186,Z1186⟩,Z1841,(R u122 Z2581 122)⟩,⟨⟨(R u7 Z694 7),Z3654,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1409,(R Z4140 u50 50),Z1409,Z1409⟩,Z2014,(R u117 Z2780 117)⟩,⟨⟨Z886,Z3839,Z886,Z886⟩,Z1537,Z2230,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u122 Z3090 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,Z3886,Z931,Z931⟩,Z1565,Z2276⟩,⟨⟨(R u1 Z379 1),Z3320,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z3987,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1746,Z2413⟩,⟨⟨Z579,Z3524,Z579,Z579⟩,⟨(R u57 Z1229 57),Z4075,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1900 u69 69),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z743,Z3721,Z743,Z743⟩,⟨Z1456,Z4167,Z1456,Z1456⟩,Z2060,Z2823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3180 u58 58) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z964,Z3920,Z964,Z964⟩,Z1585,Z2329⟩,⟨⟨Z450,Z3373,Z450,Z450⟩,⟨(R u7 Z1118 7),Z4017,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1786,Z2435⟩,⟨⟨Z625,Z3579,Z625,Z625⟩,⟨(R Z1345 u59 59),Z4094,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1946 70),Z2681⟩,⟨⟨Z781,Z3759,Z781,Z781⟩,Z1491,(R (R u42 Z2138 42) u58 58),(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3245,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z996,Z3943,Z996,Z996⟩,Z1628,Z2358⟩,⟨⟨Z504,Z3427,Z504,Z504⟩,⟨(R u71 Z1155 71),Z4038,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1817,Z2479⟩,⟨⟨(R u70 Z667 70),Z3616,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1383,Z4124,Z1383,Z1383⟩,Z1979,(R u117 Z2730 117)⟩,⟨⟨(R u65 Z821 65),Z3823,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1517,Z2203,Z2887⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3298,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,Z3964,Z1035,Z1035⟩,(R u65 Z1670 65),Z2389⟩,⟨⟨Z548,Z3477,Z548,Z548⟩,⟨Z1193,(R Z4056 u50 50),Z1193,Z1193⟩,Z1849,(R Z2590 u113 113)⟩,⟨⟨(R u7 Z701 7),Z3663,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1415,Z4145,Z1415,Z1415⟩,Z2022,(R u117 Z2784 117)⟩,⟨⟨Z898,Z3861,Z898,Z898⟩,Z1541,(R u42 Z2238 42),Z2911⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u122 Z3094 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z939,Z3903,Z939,Z939⟩,Z1570,Z2299⟩,⟨⟨(R u65 Z396 65),Z3325,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z3996,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1754,Z2418⟩,⟨⟨Z599,Z3550,Z599,Z599⟩,⟨Z1281,Z4080,Z1281,Z1281⟩,(R u6 Z1915 6),Z2647⟩,⟨⟨Z752,Z3727,Z752,Z752⟩,(R (R Z1476 u89 89) u125 125),(R u57 (R u42 Z2070 42) 57),(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u122 Z3195 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,(R Z3925 u50 50),Z973,Z973⟩,Z1592,(R u42 Z2335 42)⟩,⟨⟨Z477,Z3380,Z477,Z477⟩,⟨(R u7 Z1126 7),Z4022,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1796,Z2448⟩,⟨⟨(R u6 Z635 6),Z3585,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1365,(R Z4099 u60 60),Z1365,Z1365⟩,(R u70 Z1951 70),Z2685⟩,⟨⟨Z789,Z3763,Z789,Z789⟩,Z1496,(R (R u42 Z2143 42) u58 58),Z2859⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3258 u123 123) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1001,Z3948,Z1001,Z1001⟩,Z1635,Z2369⟩,⟨⟨Z512,Z3436,Z512,Z512⟩,⟨Z1167,Z4042,Z1167,Z1167⟩,Z1825,Z2485⟩,⟨⟨(R u70 Z674 70),Z3633,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1392,(R Z4129 u60 60),Z1392,Z1392⟩,(R u71 Z1994 71),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z845,Z3827,Z845,Z845⟩,Z1523,(R (R Z2220 u105 105) u123 123),Z2893⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3307,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u117 Z1043 117),Z3971,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1693,Z2394⟩,⟨⟨Z558,Z3491,Z558,Z558⟩,⟨Z1200,Z4061,Z1200,Z1200⟩,Z1857,Z2598⟩,⟨⟨(R u71 Z714 71),Z3689,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1419,(R (R Z4150 u50 50) u60 60),Z1419,Z1419⟩,Z2033,(R u117 Z2788 117)⟩,⟨⟨Z905,Z3874,Z905,Z905⟩,Z1546,Z2255,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z3106 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z948,Z3908,Z948,Z948⟩,Z1575,Z2306⟩,⟨⟨Z421,Z3333,Z421,Z421⟩,⟨(R u70 Z1099 70),(R Z4001 u50 50),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1769,Z2422⟩,⟨⟨Z609,Z3568,Z609,Z609⟩,⟨(R Z1293 u58 58),Z4084,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1923 6),Z2666⟩,⟨⟨Z761,Z3737,Z761,Z761⟩,(R (R Z1480 u89 89) u125 125),(R u57 Z2078 57),Z2838⟩⟩,⟨⟨⟨Z161,Z3211,Z161,Z161⟩,⟨Z977,Z3931,Z977,Z977⟩,(R Z1610 u64 64),(R u42 Z2340 42)⟩,⟨⟨Z484,Z3386,Z484,Z484⟩,⟨(R u71 Z1139 71),Z4026,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1800,(R Z2460 u64 64)⟩,⟨⟨(R u6 Z644 6),Z3593,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1373 u123 123),Z4105,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1967 7),Z2689⟩,⟨⟨(R u1 Z798 1),Z3773,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1502,Z2183,Z2865⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3263 u123 123) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1005,Z3952,Z1005,Z1005⟩,Z1639,(R Z2381 u106 106)⟩,⟨⟨Z521,Z3443,Z521,Z521⟩,⟨Z1176,Z4047,Z1176,Z1176⟩,Z1833,(R u57 Z2503 57)⟩,⟨⟨Z682,Z3644,Z682,Z682⟩,⟨Z1405,(R Z4133 u50 50),Z1405,Z1405⟩,(R u71 Z2002 71),Z2753⟩,⟨⟨Z872,Z3831,Z872,Z872⟩,Z1533,(R u42 Z2224 42),Z2902⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3311,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z3976,Z1057,Z1057⟩,(R Z1716 u50 50),Z2399⟩,⟨⟨Z567,Z3505,Z567,Z567⟩,⟨Z1210,Z4065,Z1210,Z1210⟩,Z1880,(R Z2616 u59 59)⟩,⟨⟨(R u71 Z723 71),Z3708,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1425,(R Z4155 u60 60),Z1425,Z1425⟩,Z2042,Z2794⟩,⟨⟨Z916,Z3878,Z916,Z916⟩,Z1552,Z2259,(R u122 (R u121 Z2973 121) 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444370 ok2444370)
