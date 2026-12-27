import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2438095 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 4501501008774590709802) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 12214902838) (lf 15235113123) (lf 15235113123)) (lf 33539064487963) (lf 8855378520966094717072)) (node (node (lf 385041) (lf 132507192090855) (lf 385041) (lf 385041)) (node (lf 97318121808009) (lf 11275477032) (lf 97318121808009) (lf 97318121808009)) (lf 69823216672799) (lf 5973401625)) (node (node (lf 1237015) (lf 8389615675) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 119858847760436) (lf 12819226795) (lf 12819226795)) (lf 97926090784102505085681668) (lf 1794207)) (node (node (lf 1946378261) (lf 3277079) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163571348) (lf 125358956118106) (lf 846777897163571348) (lf 846777897163571348)) (lf 58829979623499) (lf 1892455))) (node (node (node (lf 1089541) (lf 59930565189677) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 15436128358) (lf 125905692565667) (lf 125905692565667)) (lf 846779546229620890) (lf 14430134467)) (node (node (lf 270353) (lf 9372026984762366017742) (lf 270353) (lf 270353)) (node (lf 10994736874783114616866) (lf 14630920282) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200551866527) (lf 1794139)) (node (node (lf 118209782161559) (lf 16980476092) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030849705) (lf 131953610063926) (lf 132503030849705) (lf 132503030849705)) (lf 8412670172896167501956) (lf 1810593)) (node (node (lf 14832345237) (lf 3260721) (lf 14832345237) (lf 14832345237)) (node (lf 135802505339063) (lf 138554169589866) (lf 135802505339063) (lf 135802505339063)) (lf 1053955576194228418) (lf 131407143297191))) (node (node (node (lf 1368199) (lf 139104127639757) (lf 1368199) (lf 1368199)) (node (lf 56628540153895) (lf 11275395112) (lf 56628540153895) (lf 56628540153895)) (lf 106115557187757) (lf 121510330785989)) (node (node (lf 10403094675) (lf 1085498367919587536) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 102264782405656) (lf 3288703013) (lf 3288703013)) (lf 7121298999747529801888) (lf 990912328639266970)) (node (node (lf 3246879176145877762056) (lf 1040449) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 3691405347) (lf 117660629778496) (lf 3691405347) (lf 3691405347)) (lf 127008023060679) (lf 15504023779)) (node (node (lf 12819095703) (lf 3342667) (lf 12819095703) (lf 12819095703)) (lf 3825655861) (lf 15906480331) (lf 57731273269289))) (node (node (node (lf 630789) (lf 62129856929895) (lf 630789) (lf 630789)) (node (lf 8486322021408760414342) (lf 14630838362) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9298023808194401632412) (lf 48384350765078)) (node (node (lf 83418980732527781374738436) (lf 1859795) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8707709976289488486564) (lf 109962437656616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13624729795) (lf 121510733455565)) (node (node (lf 50031738707987) (lf 3227913) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834789) (lf 139651399532616) (lf 33538661834789) (lf 33538661834789)) (lf 3837319128084159971336) (lf 468429893160960036)) (node (node (lf 7084274890716363292816) (lf 3187075) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115288719541) (lf 1695947) (lf 132506789388457)))) (node (node (node (node (lf 548899) (lf 130307900137643) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 12885991488) (lf 55528088969251) (lf 55528088969251)) (lf 4501284810151336230938) (lf 5704933443)) (node (node (lf 1302673) (lf 140203907735783) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 12215001142) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691405487) (lf 5973286937)) (node (node (lf 30238650343447) (lf 8255266907) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 131953475846196) (lf 16040583343) (lf 16040583343)) (lf 125907571876035) (lf 2089167)) (node (node (lf 6241394717) (lf 3211553) (lf 6241394717) (lf 6241394717)) (node (lf 1499191) (lf 138553095848026) (lf 1499191) (lf 1499191)) (lf 12175256455500821782594) (lf 495453140528414758))) (node (node (node (lf 565253) (lf 62129722662957) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 16107217008) (lf 125906229469349) (lf 125906229469349)) (lf 33539064504365) (lf 8043744303020015894674)) (node (node (lf 1319057) (lf 9372026984762097385646) (lf 1319057) (lf 1319057)) (node (lf 102815948431523) (lf 15436226662) (lf 102815948431523) (lf 102815948431523)) (lf 9371810785588751483038) (lf 549489738181656650)) (node (node (lf 118209782210711) (lf 2089087) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607917) (lf 109963645616186) (lf 132504104607917) (lf 132504104607917)) (lf 47834058006599) (lf 14832771233)) (node (node (lf 2214846487) (lf 3277107) (lf 2214846487) (lf 2214846487)) (node (lf 105015642742935) (lf 139654889193596) (lf 105015642742935) (lf 105015642742935)) (lf 5167996997) (lf 9076843046387410583718))) (node (node (node (lf 79790579942186610048679940) (lf 132507057823917) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 12214919222) (lf 96218610196643) (lf 96218610196643)) (lf 103916399665309) (lf 121510599237781)) (node (node (lf 12013723795) (lf 1085498367650955440) (lf 12013723795) (lf 12013723795)) (node (lf 7315234853) (lf 117657945423896) (lf 7315234853) (lf 7315234853)) (lf 869299194036617376) (lf 51133398294557)) (node (node (lf 88520954912905) (lf 3162371) (lf 88520954912905) (lf 88520954912905)) (node (lf 92484965266054652776169490) (lf 128655746220096) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 127008023109831) (lf 15772475619)) (node (node (lf 35736342749209) (lf 3277149) (lf 35736342749209) (lf 35736342749209)) (lf 31339772715033) (lf 14832738501) (lf 7047258153))) (node (node (node (lf 9887797121271134814212) (lf 62129856897103) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 22542605918217) (lf 15436144742) (lf 22542605918217) (lf 22542605918217)) (lf 35738356244535) (lf 14564384979)) (node (node (lf 117108257235091) (lf 17114783975) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449485359) (lf 125355600674856) (lf 7449485359) (lf 7449485359)) (lf 15235375299) (lf 139103053766813)) (node (node (lf 102815008792731) (lf 3260685) (lf 102815008792731) (lf 102815008792731)) (node (lf 270246767524986900) (lf 126458065109076) (lf 270246767524986900) (lf 270246767524986900)) (lf 114912455614601) (lf 128108474425509)) (node (node (lf 6644080675) (lf 1106053) (lf 6644080675) (lf 6644080675)) (lf 106115288719513) (lf 1958095) (lf 1080992019110461608)))) (node (node (node (node (lf 1597573) (lf 1071986469458493610) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 14228168788) (lf 55528357437477) (lf 55528357437477)) (lf 105016045559979) (lf 5839151123)) (node (node (lf 1433735) (lf 140203907735727) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123400) (lf 12886089792) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691372703) (lf 14564384969)) (node (node (lf 47832446984211) (lf 8389615725) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737416622121) (lf 105565330604086) (lf 35737416622121) (lf 35737416622121)) (lf 117111747322053) (lf 14698602655)) (node (node (lf 10805813403) (lf 3227941) (lf 10805813403) (lf 10805813403)) (node (lf 279253966913945622) (lf 131956697071716) (lf 279253966913945622) (lf 279253966913945622)) (lf 129206509478091) (lf 495452590436827174))) (node (node (node (lf 1613957) (lf 110016824881924623630434348) (lf 1613957) (lf 1613957)) (node (lf 8412526037914533249156) (lf 17046741118) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723570860061) (lf 46734814781461)) (node (node (lf 1543675923) (lf 132507192107241) (lf 1543675923) (lf 1543675923)) (node (lf 129204361715875) (lf 16107315312) (lf 129204361715875) (lf 129204361715875)) (lf 2398355985748246003744) (lf 14832853203)) (node (node (lf 7896026205551422750854) (lf 140204310388927) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8855301943827497320592) (lf 125356808634426) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 56630687948871) (lf 7181475939)) (node (node (lf 279240771163602966) (lf 3309887) (lf 279240771163602966) (lf 279240771163602966)) (lf 9076653869361651925142) (lf 7315529805) (lf 62129454243941))) (node (node (node (lf 6198790635083801870468) (lf 139104127590573) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338443943) (lf 12886007872) (lf 127005338443943) (lf 127005338443943)) (lf 106115557138605) (lf 8117540287063797563540)) (node (node (lf 29138736029715) (lf 1007667) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992683) (lf 128653061865496) (lf 12684992683) (lf 12684992683)) (lf 5033730115) (lf 68725718556701)) (node (node (lf 7969714099905612644488) (lf 3227907) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12148170899) (lf 116561655005256) (lf 12148170899) (lf 12148170899)) (lf 8486466157489704943750) (lf 15772442787)) (node (node (lf 106113677910173) (lf 3244397) (lf 106113677910173) (lf 106113677910173)) (lf 35737953542169) (lf 5436465223) (lf 7047028777))) (node (node (node (lf 1286277) (lf 61030076833839) (lf 1286277) (lf 1286277)) (node (lf 3837174995301750325256) (lf 16107233392) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 35738356211743) (lf 14430036119)) (node (node (lf 99516339658901) (lf 16577781943) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 138549740404776) (lf 7449468967) (lf 7449468967)) (lf 55530236715075) (lf 16980353229)) (node (node (lf 120409073885339) (lf 3211535) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447603) (lf 139652204838996) (lf 103916265447603) (lf 103916265447603)) (lf 128106595131529) (lf 130307766132901)) (node (node (lf 3615787041520735256611) (lf 1187973) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 101716973658265) (lf 114912858317001) (lf 1925227)))) (node (node (node (node (lf 1335443) (lf 62129722712165) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 14630821978) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015911211163) (lf 14698586323)) (node (node (lf 1695919) (lf 140203773485263) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 14228267092) (lf 58827831877675) (lf 58827831877675)) (lf 105015911309487) (lf 14564368537)) (node (node (lf 100615582834835) (lf 68726792364093) (lf 100615582834835) (lf 100615582834835)) (node (lf 91882494649641645491191824) (lf 119858981978166) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 7822338331541218279556) (lf 17114521759)) (node (node (lf 10805813397) (lf 3162411) (lf 10805813397) (lf 10805813397)) (node (lf 105015777091763) (lf 131956831289446) (lf 105015777091763) (lf 105015777091763)) (lf 129206509461699) (lf 131407277777063))) (node (node (node (lf 319495) (lf 132507057873069) (lf 319495) (lf 319495)) (node (lf 30239321546787) (lf 1187975) (lf 30239321546787) (lf 30239321546787)) (lf 68723570810925) (lf 396363501956268052)) (node (node (lf 5570224147) (lf 132507057856721) (lf 5570224147) (lf 5570224147)) (node (lf 1053937981860438178) (lf 17046839422) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691389105) (lf 121510733373595)) (node (node (lf 48932092846103) (lf 1040509) (lf 48932092846103) (lf 48932092846103)) (node (lf 3959857203) (lf 138550948364346) (lf 3959857203) (lf 3959857203)) (lf 118210990497987) (lf 6913024067)) (node (node (lf 1319071) (lf 3227975) (lf 1319071) (lf 1319071)) (lf 1515577) (lf 3984911095072614334532) (lf 7584161895))) (node (node (node (lf 368657) (lf 9298240007368015970476) (lf 368657) (lf 368657)) (node (lf 127005875298467) (lf 14228185172) (lf 127005875298467) (lf 127005875298467)) (lf 139101174472861) (lf 990910679573102740)) (node (node (lf 46731190542357) (lf 67076786634802) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906250925) (lf 98967321215016) (lf 15906250925) (lf 15906250925)) (lf 13356277955) (lf 14832853205)) (node (node (lf 7969822190145161560200) (lf 3326211) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824099) (lf 126457259802696) (lf 12550824099) (lf 12550824099)) (lf 40136939708425) (lf 59930162520101)) (node (node (lf 106113677893785) (lf 3244399) (lf 106113677893785) (lf 106113677893785)) (lf 3825639449) (lf 14027448519) (lf 132506789404873))) (node (node (node (lf 1679517) (lf 69826438291503) (lf 1679517) (lf 1679517)) (node (lf 128104447402149) (lf 17046757502) (lf 128104447402149) (lf 128104447402149)) (lf 69823216705591) (lf 5973401685)) (node (node (lf 6641530511650192507012) (lf 729145) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702695) (lf 105565196386356) (lf 11879702695) (lf 11879702695)) (lf 46734412161093) (lf 9298154428528259072156)) (node (node (lf 837756402579759250) (lf 3326223) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447573) (lf 128657222615126) (lf 103916265447573) (lf 103916265447573)) (lf 8560262138234951729288) (lf 1062977070778040484)) (node (node (lf 15235063971) (lf 11275378728) (lf 15235063971) (lf 15235063971)) (lf 833265998702641304) (lf 14027432137) (lf 4501501009324950700074))))) (node (node (node (node (node (lf 548869) (lf 131407546245347) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 12482723845) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 34638576115755) (lf 1728595)) (node (node (lf 647185) (lf 140203907735787) (lf 647185) (lf 647185)) (node (lf 128104984289445) (lf 12080021521) (lf 128104984289445) (lf 128104984289445)) (lf 96114251527134608856825886) (lf 5973385289)) (node (node (lf 17044108140563) (lf 8523833451) (lf 17044108140563) (lf 17044108140563)) (node (lf 16040452267) (lf 125356405981236) (lf 16040452267) (lf 16040452267)) (lf 97926681079912863791333380) (lf 1761487)) (node (node (lf 4093878299) (lf 3244315) (lf 4093878299) (lf 4093878299)) (node (lf 828761849185206420) (lf 126458467762266) (lf 828761849185206420) (lf 828761849185206420)) (lf 50033081278531) (lf 56631493189671))) (node (node (node (lf 73733) (lf 68726792478797) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 15704342533) (lf 125906229436579) (lf 125906229436579)) (lf 855786745484361882) (lf 14430134419)) (node (node (lf 401425) (lf 9372026984762366017710) (lf 401425) (lf 401425)) (node (lf 96218878664867) (lf 15301640209) (lf 96218878664867) (lf 96218878664867)) (lf 140200551833775) (lf 51133398278219)) (node (node (lf 100615985488019) (lf 16980345020) (lf 100615985488019) (lf 100615985488019)) (node (lf 132504104607919) (lf 138550679928886) (lf 132504104607919) (lf 132504104607919)) (lf 1630279) (lf 1777873)) (node (node (lf 14832607389) (lf 3309873) (lf 14832607389) (lf 14832607389)) (node (lf 101717107859607) (lf 139653681234026) (lf 101717107859607) (lf 101717107859607)) (lf 1053962173398221003) (lf 9076870068535266394310))) (node (node (node (lf 1630343) (lf 139104127639725) (lf 1630343) (lf 1630343)) (node (lf 56628540137507) (lf 12080021511) (lf 56628540137507) (lf 56628540137507)) (lf 106115557187741) (lf 121510330785941)) (node (node (lf 12013707411) (lf 1085498367919587504) (lf 12013707411) (lf 12013707411)) (node (lf 4094042157) (lf 105563317338136) (lf 4094042157) (lf 4094042157)) (lf 869299194305118384) (lf 1810525)) (node (node (lf 88520954929301) (lf 1024113) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691405331) (lf 119859653066816) (lf 3691405331) (lf 3691405331)) (lf 118211393151171) (lf 15772459235)) (node (node (lf 1302679) (lf 3178833) (lf 1302679) (lf 1302679)) (lf 35737953558569) (lf 14027432133) (lf 7584161893))) (node (node (node (lf 368669) (lf 69826572574827) (lf 368669) (lf 368669)) (node (lf 8486322024707295297670) (lf 15301640199) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9298010295745849426076) (lf 396364601467912214)) (node (node (lf 83418980840616371454885892) (lf 1859763) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1433647) (lf 116559507521576) (lf 1433647) (lf 1433647)) (lf 14161600707) (lf 139103053766869)) (node (node (lf 10404224882845128286226) (lf 3178765) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834773) (lf 117661971955796) (lf 33538661834773) (lf 33538661834773)) (lf 3837319128084159954952) (lf 486444291670442020)) (node (node (lf 2617548835) (lf 3219847) (lf 2617548835) (lf 2617548835)) (lf 101717107974313) (lf 16040714443) (lf 128108474212521)))) (node (node (node (node (lf 9518817198302440767492) (lf 131407411765419) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078338083) (lf 13422362629) (lf 29140078338083) (lf 29140078338083)) (lf 4501275802401721630746) (lf 5704933395)) (node (node (lf 1433745) (lf 132507192058063) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123428) (lf 12482723857) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691405471) (lf 14564384981)) (node (node (lf 47830836387863) (lf 8255266875) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 138550545711156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 117111747289283) (lf 2089119)) (node (node (lf 4093878293) (lf 3244321) (lf 4093878293) (lf 4093878293)) (node (lf 30239992635415) (lf 139652607492186) (lf 30239992635415) (lf 30239992635415)) (lf 12175328513094859710530) (lf 4058752127208773959718))) (node (node (node (lf 1122437) (lf 68726792429645) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 16912449541) (lf 125906229502117) (lf 125906229502117)) (lf 33539064504349) (lf 1744981)) (node (node (lf 1450129) (lf 9372022478413690945710) (lf 1450129) (lf 1450129)) (node (lf 129204227498147) (lf 15704342545) (lf 129204227498147) (lf 129204227498147)) (lf 9371810785588483047582) (lf 549489738181656602)) (node (node (lf 6715326495144419672198) (lf 8523735103) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607913) (lf 116560715481146) (lf 132504104607913) (lf 132504104607913)) (lf 56630151028807) (lf 120960776274080)) (node (node (lf 4228128799) (lf 3178813) (lf 4228128799) (lf 4228128799)) (lf 135802505322647) (lf 7315497035) (lf 9076870068535266164902))) (node (node (node (lf 79791760533807327459983364) (lf 139104396091597) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100616656707747) (lf 12482723847) (lf 100616656707747) (lf 100616656707747)) (lf 139100906021045) (lf 119311307415701)) (node (node (lf 14161207443) (lf 1085497268139327664) (lf 14161207443) (lf 14161207443)) (node (lf 7315365933) (lf 119856968712216) (lf 7315365933) (lf 7315365933)) (lf 869298094524989600) (lf 68725718605901)) (node (node (lf 101715631349909) (lf 3187075) (lf 101715631349909) (lf 101715631349909)) (node (lf 12282405043) (lf 131954281152576) (lf 12282405043) (lf 12282405043)) (lf 7896134315035445444742) (lf 15504007363)) (node (node (lf 35736342732825) (lf 3342685) (lf 35736342732825) (lf 35736342732825)) (lf 3825655849) (lf 15906480325) (lf 57731139051561))) (node (node (node (lf 1286289) (lf 62129856897071) (lf 1286289) (lf 1286289)) (node (lf 2066251531580122365960) (lf 15704342535) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 35738356244511) (lf 16577667287)) (node (node (lf 99516339626131) (lf 17114783959) (lf 99516339626131) (lf 99516339626131)) (node (lf 3154468903) (lf 126455112319016) (lf 3154468903) (lf 3154468903)) (lf 8338874188302428700867) (lf 14832804045)) (node (node (lf 120407194837147) (lf 3293453) (lf 120407194837147) (lf 120407194837147)) (node (lf 252230719546621972) (lf 128657088397396) (lf 252230719546621972) (lf 252230719546621972)) (lf 119311039013061) (lf 130307497681093)) (node (node (lf 2886000675) (lf 139269) (lf 2886000675) (lf 2886000675)) (lf 101717107875993) (lf 1712209) (lf 1049465172316979368)))) (node (node (node (node (lf 1204359) (lf 1062978719843958954) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 14362001413) (lf 55528894308389) (lf 55528894308389)) (lf 105016045559963) (lf 6107586627)) (node (node (lf 1695879) (lf 140203773485287) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034107016) (lf 13422362641) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200686117047) (lf 14564384921)) (node (node (lf 47832447049751) (lf 8389501021) (lf 47832447049751) (lf 47832447049751)) (node (lf 62125695688745) (lf 109963377180726) (lf 62125695688745) (lf 62125695688745)) (lf 125907840344261) (lf 17114554575)) (node (node (lf 10537361557) (lf 3309861) (lf 10537361557) (lf 10537361557)) (node (lf 252231819058266134) (lf 138553766936676) (lf 252231819058266134) (lf 252231819058266134)) (lf 120410282221763) (lf 128108608643239))) (node (node (node (lf 1105927) (lf 132507057873125) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 139271) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738221977645) (lf 51132995510293)) (node (node (lf 1812111379) (lf 132507192107217) (lf 1812111379) (lf 1812111379)) (node (lf 129205167055019) (lf 16912449553) (lf 129205167055019) (lf 129205167055019)) (lf 106115691421881) (lf 14832853195)) (node (node (lf 1253401) (lf 17114783935) (lf 1253401) (lf 1253401)) (node (lf 8855301943827363070096) (lf 126456320278586) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 98530627489893313900199942) (lf 6778806339)) (node (node (lf 10805829787) (lf 3350935) (lf 10805829787) (lf 10805829787)) (lf 9076626847213796245654) (lf 6241755205) (lf 7047274597))) (node (node (node (lf 7379382255801213173892) (lf 9298240007368016167116) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875314855) (lf 13422362631) (lf 127005875314855) (lf 127005875314855)) (lf 106115557138589) (lf 990910679573217428)) (node (node (lf 46730922074131) (lf 811091) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218155) (lf 131951596797976) (lf 15906218155) (lf 15906218155)) (lf 5570601027) (lf 12839352759550854397980)) (node (node (lf 7969822190145161576596) (lf 3260675) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550856883) (lf 117661166649416) (lf 12550856883) (lf 12550856883)) (lf 1646665) (lf 8634112179769926238370)) (node (node (lf 106113677910169) (lf 3309933) (lf 106113677910169) (lf 106113677910169)) (lf 4362543157) (lf 7449747535) (lf 132506789404901))) (node (node (node (lf 1417349) (lf 69826438324303) (lf 1417349) (lf 1417349)) (node (lf 3837174995301750308872) (lf 16912449543) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 69823350956087) (lf 9076770979996205891734)) (node (node (lf 117108525703317) (lf 16577650871) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449600047) (lf 139649252048936) (lf 7449600047) (lf 7449600047)) (lf 46734412128323) (lf 16980353181)) (node (node (lf 102815008776339) (lf 3244303) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996995733) (lf 119861129461846) (lf 103915996995733) (lf 103915996995733)) (lf 8560262142083443769540) (lf 128108474179749)) (node (node (lf 11208532131) (lf 10200743941) (lf 11208532131) (lf 11208532131)) (lf 106115288604825) (lf 14027448521) (lf 59930565173291)))) (node (node (node (node (lf 1597587) (lf 68727060930667) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 15301640197) (lf 99517145063587) (lf 99517145063587)) (lf 855787295844221098) (lf 14295916739)) (node (node (lf 927837191354318982) (lf 140203773485231) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831894059) (lf 14362001425) (lf 58827831894059) (lf 58827831894059)) (lf 105015911309471) (lf 119311307448473)) (node (node (lf 118207768879251) (lf 563017030879117372) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751783085) (lf 125356540198966) (lf 106114751783085) (lf 106114751783085)) (lf 8412634141899923931268) (lf 1144034166482518174)) (node (node (lf 12684894365) (lf 3309867) (lf 12684894365) (lf 12684894365)) (node (lf 101717107957927) (lf 138553901154406) (lf 101717107957927) (lf 101717107957927)) (lf 129207314800843) (lf 135805324288199))) (node (node (node (lf 581639) (lf 139104127639781) (lf 581639) (lf 581639)) (node (lf 56627600613411) (lf 10200743943) (lf 56627600613411) (lf 56627600613411)) (lf 68723570810909) (lf 414379549934518292)) (node (node (lf 3422773267) (lf 132507057856689) (lf 3422773267) (lf 3422773267)) (node (lf 1053944579064430763) (lf 92369177608216) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115557171377) (lf 14698569931)) (node (node (lf 3246879176145877778452) (lf 8523849841) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 3557187619) (lf 139650460008506) (lf 3557187619) (lf 3557187619)) (lf 127007083520195) (lf 6913024035)) (node (node (lf 10671579287) (lf 3342663) (lf 10671579287) (lf 10671579287)) (lf 35737953558581) (lf 14027432139) (lf 62129454243913))) (node (node (node (lf 630801) (lf 9298226494919463764140) (lf 630801) (lf 630801)) (node (lf 127005875364007) (lf 14362001415) (lf 127005875364007) (lf 127005875364007)) (lf 139100905971885) (lf 1761367)) (node (node (lf 46732801155093) (lf 2023651) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992677) (lf 100066832859176) (lf 12684992677) (lf 12684992677)) (lf 13624713411) (lf 14832853197)) (node (node (lf 1269787) (lf 3350935) (lf 1269787) (lf 1269787)) (node (lf 12550824083) (lf 128656283091016) (lf 12550824083) (lf 12550824083)) (lf 3837319128084159971396) (lf 59930162274341)) (node (node (lf 10805813401) (lf 3285391) (lf 10805813401) (lf 10805813401)) (lf 4362543145) (lf 1712335) (lf 132506789404841))) (node (node (node (lf 1679533) (lf 110620845065368920025317422) (lf 1679533) (lf 1679533)) (node (lf 101716168335497) (lf 10200743953) (lf 101716168335497) (lf 101716168335497)) (lf 69823216705583) (lf 48934106603545)) (node (node (lf 7822122132367603810436) (lf 8523849851) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819243183) (lf 109963242962996) (lf 12819243183) (lf 12819243183)) (lf 55530505183301) (lf 1794263)) (node (node (lf 981871590655615122) (lf 3178773) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101716973625493) (lf 131955757547606) (lf 101716973625493) (lf 101716973625493)) (lf 8560262142083443769480) (lf 1044961022799544484)) (node (node (lf 11476983971) (lf 12080021509) (lf 11476983971) (lf 11476983971)) (lf 864792845495894168) (lf 132505178579145) (lf 4058770143806306730026))))) (node (node (node (node (node (lf 286739) (lf 131407546245323) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 12483338298) (lf 1351717) (lf 1351717)) (lf 32439015923739) (lf 5839167571)) (node (node (lf 385055) (lf 132507192090831) (lf 385055) (lf 385055)) (node (lf 101716168319113) (lf 12080783412) (lf 101716168319113) (lf 101716168319113)) (lf 96114251527134608588390430) (lf 48933972287513)) (node (node (lf 30238247673875) (lf 8523833435) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226791) (lf 126455917625396) (lf 12819226791) (lf 12819226791)) (lf 112713432342723) (lf 2089175)) (node (node (lf 2214830101) (lf 3277083) (lf 2214830101) (lf 2214830101)) (node (lf 846776247694688404) (lf 128657491050586) (lf 846776247694688404) (lf 846776247694688404)) (lf 58829979639883) (lf 61029808136231))) (node (node (node (lf 172037) (lf 68726792478765) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 15704563818) (lf 99517413531813) (lf 99517413531813)) (lf 1548349) (lf 14698569923)) (node (node (lf 663569) (lf 8855513644349823500462) (lf 663569) (lf 663569)) (node (lf 102816082665643) (lf 15302008932) (lf 102816082665643) (lf 102816082665643)) (lf 140200551833759) (lf 51133398278171)) (node (node (lf 118208171532435) (lf 139104060407996) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751766697) (lf 139650191573046) (lf 106114751766697) (lf 106114751766697)) (lf 47833655337027) (lf 1777825)) (node (node (lf 8117414157133615939732) (lf 3326257) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015642841255) (lf 138554572243056) (lf 105015642841255) (lf 105015642841255)) (lf 1053962173398212802) (lf 9076870068535266394278))) (node (node (node (lf 1122313) (lf 139104396091621) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 12080701492) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472891) (lf 117112149942421)) (node (node (lf 14161191059) (lf 8892402629997261095088) (lf 14161191059) (lf 14161191059)) (node (lf 7315267629) (lf 109961363914776) (lf 7315267629) (lf 7315267629)) (lf 869299194305118368) (lf 51133398294605)) (node (node (lf 101715094462613) (lf 1024065) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840803) (lf 125357211287616) (lf 3959840803) (lf 3959840803)) (lf 127007486173379) (lf 15369789635)) (node (node (lf 1564831) (lf 3211601) (lf 1564831) (lf 1564831)) (lf 35737953558553) (lf 14832771277) (lf 62129454227497))) (node (node (node (lf 630813) (lf 62129856929839) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 15301927012) (lf 1384489) (lf 1384489)) (lf 9298023808193998979228) (lf 48384350666774)) (node (node (lf 86321931657363) (lf 1728691) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719399) (lf 117659019165736) (lf 3288719399) (lf 3288719399)) (lf 15235342531) (lf 121510733455517)) (node (node (lf 10404368998033204142098) (lf 3195149) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 29140480991253) (lf 119860995244116) (lf 29140480991253) (lf 29140480991253)) (lf 114912455614661) (lf 486445941139210276)) (node (node (lf 2885984291) (lf 1105925) (lf 2885984291) (lf 2885984291)) (lf 101717107974297) (lf 1695943) (lf 132506789159081)))) (node (node (node (node (lf 1204357) (lf 1071986469458690250) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 13422862408) (lf 55528894275619) (lf 55528894275619)) (lf 4501284809600976371738) (lf 6107619411)) (node (node (lf 1695889) (lf 132507192058031) (lf 1695889) (lf 1695889)) (node (lf 8560081976655523119240) (lf 12483436602) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200686117051) (lf 119311441764553)) (node (node (lf 47832447000599) (lf 8255135803) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 139650057355316) (lf 1450033) (lf 1450033)) (lf 125907840311491) (lf 14698602703)) (node (node (lf 6241361941) (lf 3277089) (lf 6241361941) (lf 6241361941)) (node (lf 34638307581975) (lf 126459138850916) (lf 34638307581975) (lf 34638307581975)) (lf 12175328519692063703115) (lf 468430992672604198))) (node (node (node (lf 1220741) (lf 68726792429613) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 16912523388) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570860085) (lf 51132995625029)) (node (node (lf 1712273) (lf 1974385) (lf 1712273) (lf 1712273)) (node (lf 129205167038635) (lf 15704662122) (lf 129205167038635) (lf 129205167038635)) (lf 9371806279240076607646) (lf 4501419935184131276826)) (node (node (lf 7895918115861830975622) (lf 69827176546366) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7084346957107568115856) (lf 117660227125306) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 56630687899719) (lf 1859683)) (node (node (lf 2080595991) (lf 3277117) (lf 2080595991) (lf 2080595991)) (lf 7010591510958326464662) (lf 5436448837) (lf 9076870067985174806694))) (node (node (node (lf 79791760605864921497911300) (lf 139104396091565) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127004935774371) (lf 12483354682) (lf 127004935774371) (lf 127004935774371)) (lf 139100906021037) (lf 121510330671253)) (node (node (lf 7748434236364146507923) (lf 1007715) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686315) (lf 125354526933016) (lf 11879686315) (lf 11879686315)) (lf 1597507) (lf 68725718605853)) (node (node (lf 119309428007061) (lf 3195139) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550840499) (lf 138551351017536) (lf 12550840499) (lf 12550840499)) (lf 8486430125394151096454) (lf 15504007331)) (node (node (lf 10625473221738958618640) (lf 3318163) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 3825655833) (lf 15906611405) (lf 7584161865))) (node (node (node (lf 1417361) (lf 69826438324327) (lf 1417361) (lf 1417361)) (node (lf 3837174995301750325284) (lf 15704580202) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 69823350956091) (lf 14564384919)) (node (node (lf 117108525670547) (lf 17114783927) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243499) (lf 128654135607336) (lf 4228243499) (lf 4228243499)) (lf 1613893) (lf 16980353237)) (node (node (lf 102814874558611) (lf 3326221) (lf 102814874558611) (lf 102814874558611)) (node (lf 270245118056103956) (lf 131955623329876) (lf 270245118056103956) (lf 270245118056103956)) (lf 128107132035269) (lf 125909316706469)) (node (node (lf 3422871587) (lf 1187845) (lf 3422871587) (lf 3422871587)) (lf 106115288703145) (lf 12396576851988690042896) (lf 1080992019110232232)))) (node (node (node (node (lf 1335431) (lf 1071985919098699946) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 14362386518) (lf 55528894341157) (lf 55528894341157)) (lf 103916399583387) (lf 6107586579)) (node (node (lf 1433759) (lf 131407411994831) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 13422960712) (lf 1400875) (lf 1400875)) (lf 140200686117039) (lf 119311441666201)) (node (node (lf 84022336846697872777953286) (lf 8389500989) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62126769446953) (lf 116560447045686) (lf 62126769446953) (lf 62126769446953)) (lf 125908377215173) (lf 17114554527)) (node (node (lf 12684861595) (lf 3211559) (lf 12684861595) (lf 12684861595)) (node (lf 279253966913847318) (lf 139653278580836) (lf 279253966913847318) (lf 279253966913847318)) (lf 129206375243971) (lf 135805726957799))) (node (node (node (lf 73735) (lf 139104396091627) (lf 73735) (lf 73735)) (node (lf 8412526040113757855876) (lf 1187847) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738221977629) (lf 414379549934633028)) (node (node (lf 3422724115) (lf 132507192107185) (lf 3422724115) (lf 3422724115)) (node (lf 129205167022243) (lf 16912621692) (lf 129205167022243) (lf 129205167022243)) (lf 106115691421873) (lf 14832853147)) (node (node (lf 13745439023113) (lf 17114718399) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466419) (lf 128655343566906) (lf 1466419) (lf 1466419)) (lf 98531217785703672605851654) (lf 6778806307)) (node (node (lf 10805829783) (lf 3227973) (lf 10805829783) (lf 10805829783)) (lf 9076653869361651826838) (lf 7315497029) (lf 57731273498697))) (node (node (node (lf 7379454313395251101828) (lf 9298240007368016167084) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059360931) (lf 13422878792) (lf 100617059360931) (lf 100617059360931)) (lf 139101174472885) (lf 972894631594852500)) (node (node (lf 46732801122323) (lf 811059) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686309) (lf 138548666662936) (lf 11879686309) (lf 11879686309)) (lf 6644342851) (lf 12839492372788972978204)) (node (node (lf 7969822186296669536392) (lf 3285391) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12282388643) (lf 119860189937736) (lf 12282388643) (lf 12282388643)) (lf 44535120453701) (lf 1876069)) (node (node (lf 10805829785) (lf 3342701) (lf 10805829785) (lf 10805829785)) (lf 31339638497305) (lf 5302214727) (lf 128108608659657))) (node (node (node (lf 1679493) (lf 69826438324271) (lf 1679493) (lf 1679493)) (node (lf 97318121824421) (lf 16912539772) (lf 97318121824421) (lf 97318121824421)) (lf 34638576148527) (lf 1777753)) (node (node (lf 117110136316053) (lf 1144050110474928310) (lf 117110136316053) (lf 117110136316053)) (node (lf 4058562945784431853606) (lf 100067638165556) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 55530505150531) (lf 139103053717709)) (node (node (lf 120409073901723) (lf 3260687) (lf 120409073901723) (lf 120409073901723)) (node (lf 99517816152213) (lf 125358687682646) (lf 99517816152213) (lf 99517816152213)) (lf 7969930299079227113608) (lf 130307497435301)) (node (node (lf 11476967587) (lf 10201636888) (lf 11476967587) (lf 11476967587)) (lf 864792845495992488) (lf 132505178595529) (lf 58830516477995)))) (node (node (node (node (lf 1597603) (lf 68726792478821) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 15301910628) (lf 125905424130211) (lf 125905424130211)) (lf 855787295844221082) (lf 14295916691)) (node (node (lf 1187857) (lf 140203773452495) (lf 1187857) (lf 1187857)) (node (lf 58827831861283) (lf 14362484822) (lf 58827831861283) (lf 58827831861283)) (lf 140200551866551) (lf 14564270233)) (node (node (lf 100615985504407) (lf 139104127525053) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030849709) (lf 126456051843126) (lf 132503030849709) (lf 132503030849709)) (lf 8412670170696942895236) (lf 1810649)) (node (node (lf 14832378013) (lf 3178801) (lf 14832378013) (lf 14832378013)) (node (lf 105015777091751) (lf 139653412798566) (lf 105015777091751) (lf 105015777091751)) (lf 129207314768067) (lf 128108608413863))) (node (node (node (lf 1122439) (lf 130307900350669) (lf 1122439) (lf 1122439)) (node (lf 30239724216359) (lf 10201653272) (lf 30239724216359) (lf 30239724216359)) (lf 95509714830349899919622172) (lf 119311307530437)) (node (node (lf 3025491222364862709779) (lf 132507057660081) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 1417261) (lf 98966247473176) (lf 1417261) (lf 1417261)) (lf 106115557171361) (lf 14698569883)) (node (node (lf 3246879172297385738248) (lf 8523849793) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 3557187603) (lf 109964048269376) (lf 3557187603) (lf 3557187603)) (lf 118211393167559) (lf 7181459523)) (node (node (lf 12819095707) (lf 3162443) (lf 12819095707) (lf 12819095707)) (lf 31339772813353) (lf 13758980293) (lf 7047274569))) (node (node (node (lf 237573) (lf 9298240007367613317292) (lf 237573) (lf 237573)) (node (lf 6715398561535624495238) (lf 14362402902) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 139100905971869) (lf 47834326425623)) (node (node (lf 46732801187861) (lf 2023635) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218149) (lf 102265856147496) (lf 15906218149) (lf 15906218149)) (lf 14161584323) (lf 16980353243)) (node (node (lf 50031738724379) (lf 3178761) (lf 50031738724379) (lf 50031738724379)) (node (lf 6863008549520194945170) (lf 131954818023496) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 3837283095438648967176) (lf 486445941139456068)) (node (node (lf 12953329821) (lf 3309935) (lf 12953329821) (lf 12953329821)) (lf 4362543129) (lf 16040730831) (lf 128108608430249))) (node (node (node (lf 918828892453732484) (lf 110621361578709332567638062) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160359) (lf 10201735192) (lf 128105521160359) (lf 128105521160359)) (lf 69823216705567) (lf 5973401673)) (node (node (lf 7822230218758660702340) (lf 8389615723) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040468655) (lf 116560312827956) (lf 16040468655) (lf 16040468655)) (lf 55531042054213) (lf 1794255)) (node (node (lf 981886983952621714) (lf 3227925) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103915996881045) (lf 138552827412566) (lf 103915996881045) (lf 103915996881045)) (lf 8560262142083443753096) (lf 1062975421309026468)) (node (node (lf 12013854883) (lf 12080685108) (lf 12013854883) (lf 12013854883)) (lf 864792845361676440) (lf 16174948557) (lf 4501501009324950503466))))) (node (node (node (node (node (lf 548883) (lf 131407546245291) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 12885426181) (lf 29139809902627) (lf 29139809902627)) (lf 4501284810151336230954) (lf 6107603027)) (node (node (lf 9961593105864873607174) (lf 132507192090799) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160357) (lf 12214255633) (lf 128105521160357) (lf 128105521160357)) (lf 106115691405495) (lf 5973385241)) (node (node (lf 47830433718291) (lf 8523833403) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452263) (lf 128654940913716) (lf 16040452263) (lf 16040452263)) (lf 117111478853827) (lf 1761439)) (node (node (lf 4093911069) (lf 3178785) (lf 4093911069) (lf 4093911069)) (node (lf 846777897163456660) (lf 131956025983066) (lf 846777897163456660) (lf 846777897163456660)) (lf 58829979607107) (lf 495453140528414790))) (node (node (node (lf 303109) (lf 68727060930661) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 16107044869) (lf 125905692598437) (lf 125905692598437)) (lf 35738222026805) (lf 14698569875)) (node (node (lf 1187977) (lf 9372026984762365821102) (lf 1187977) (lf 1187977)) (node (lf 129204361732267) (lf 15435874321) (lf 129204361732267) (lf 129204361732267)) (lf 7084410014100092207262) (lf 51133398212635)) (node (node (lf 118209782145171) (lf 139104060407996) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030833321) (lf 105565599039546) (lf 132503030833321) (lf 132503030833321)) (lf 56629748359235) (lf 1712289)) (node (node (lf 1302559) (lf 3162419) (lf 1302559) (lf 1302559)) (node (lf 105015642841239) (lf 139654083887216) (lf 105015642841239) (lf 105015642841239)) (lf 1679437) (lf 8781695141208057757862))) (node (node (node (lf 40134926082057) (lf 132507057823949) (lf 40134926082057) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 12214255623) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 103916399665325) (lf 121510599237829)) (node (node (lf 10403111059) (lf 1085498367919390896) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 116558433779736) (lf 4094009381) (lf 4094009381)) (lf 869299194305052832) (lf 68725718605909)) (node (node (lf 101715094462601) (lf 925761) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959840787) (lf 126456722931776) (lf 3959840787) (lf 3959840787)) (lf 127008023044291) (lf 15369789603)) (node (node (lf 1318945) (lf 3342673) (lf 1318945) (lf 1318945)) (lf 4362543159) (lf 15906513101) (lf 7047258185))) (node (node (node (lf 630829) (lf 69826572574823) (lf 630829) (lf 630829)) (node (lf 31338833174565) (lf 15435874311) (lf 31338833174565) (lf 31338833174565)) (lf 1564735) (lf 47834259308566)) (node (node (lf 99516071190675) (lf 135255098540210) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228259887) (lf 119858042454056) (lf 4228259887) (lf 4228259887)) (lf 14161633475) (lf 139103053766861)) (node (node (lf 87421711769747) (lf 3244301) (lf 87421711769747) (lf 87421711769747)) (node (lf 270246767524986916) (lf 125358553464916) (lf 270246767524986916) (lf 270246767524986916)) (lf 128106595147973) (lf 128108474425541)) (node (node (lf 3422855203) (lf 1089543) (lf 3422855203) (lf 3422855203)) (lf 106115288719529) (lf 16040714439) (lf 1080992019110461640)))) (node (node (node (node (lf 1335429) (lf 1071986469458690218) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 14227767301) (lf 29140078370853) (lf 29140078370853)) (lf 105016045559987) (lf 5839151171)) (node (node (lf 1302663) (lf 140203907735759) (lf 1302663) (lf 1302663)) (node (lf 8560118005452542083208) (lf 12885426193) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691372719) (lf 119311441764505)) (node (node (lf 30238650327059) (lf 2072701) (lf 30238650327059) (lf 30238650327059)) (node (lf 26941189365801) (lf 102266795671606) (lf 26941189365801) (lf 26941189365801)) (lf 125908377182403) (lf 17114554583)) (node (node (lf 6241624093) (lf 3178789) (lf 6241624093) (lf 6241624093)) (node (lf 279253966913945638) (lf 128658162139236) (lf 279253966913945638) (lf 279253966913945638)) (lf 113813212455107) (lf 495453140528185382))) (node (node (node (lf 1351813) (lf 110016382146554406048989228) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 17046683653) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570860077) (lf 51132995624981)) (node (node (lf 1204243) (lf 4169459615997977296944) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 16107044881) (lf 102816082649251) (lf 102816082649251)) (lf 1581121) (lf 549489187821797402)) (node (node (lf 7896026205551489900678) (lf 17114783983) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8855234388183685070992) (lf 119859250413626) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 56630687883331) (lf 6913040483)) (node (node (lf 4228112407) (lf 3277119) (lf 4228112407) (lf 4228112407)) (lf 9076653869361651925158) (lf 6241787981) (lf 1908841))) (node (node (node (lf 110512261243017) (lf 139104127590605) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059377319) (lf 12885426183) (lf 100617059377319) (lf 100617059377319)) (lf 139100906021021) (lf 990910679573217476)) (node (node (lf 1220629) (lf 1007699) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 126454038577176) (lf 11611234469) (lf 11611234469)) (lf 4765294659) (lf 68725718556749)) (node (node (lf 6789122479188201341064) (lf 3219847) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148170915) (lf 139650862661696) (lf 12148170915) (lf 12148170915)) (lf 8486466157489772093574) (lf 15772442819)) (node (node (lf 10625612834976808796176) (lf 3178861) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 35737953542185) (lf 8707854109071898132676) (lf 7584161833))) (node (node (node (lf 1679505) (lf 61030076833871) (lf 1679505) (lf 1679505)) (node (lf 3837174991453258285064) (lf 16107044871) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 35738356211759) (lf 14430134423)) (node (node (lf 117110136283283) (lf 16577781975) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 131952670539816) (lf 4228243495) (lf 4228243495)) (lf 46734143692867) (lf 14832803997)) (node (node (lf 120407060603027) (lf 3162383) (lf 120407060603027) (lf 120407060603027)) (node (lf 270246767524872212) (lf 138552693194836) (lf 270246767524872212) (lf 270246767524872212)) (lf 128107668906181) (lf 130307766132933)) (node (node (lf 3422904355) (lf 1089553) (lf 3422904355) (lf 3422904355)) (lf 106115288703129) (lf 12396716465226540220432) (lf 1080992018976014504)))) (node (node (node (node (lf 1597575) (lf 1941613) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 14630469637) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 105015911276715) (lf 14430150867)) (node (node (lf 1695903) (lf 131407411994799) (lf 1695903) (lf 1695903)) (node (lf 58827026571307) (lf 14227767313) (lf 58827026571307) (lf 58827026571307)) (lf 140200686117023) (lf 14564368585)) (node (node (lf 87421443301523) (lf 8389369917) (lf 87421443301523) (lf 87421443301523)) (node (lf 91880723694654925561987088) (lf 117659958689846) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 125908377247941) (lf 17114521807)) (node (node (lf 14832345243) (lf 3227943) (lf 14832345243) (lf 14832345243)) (node (lf 279253416822489110) (lf 128658296356966) (lf 279253416822489110) (lf 279253416822489110)) (lf 129207314784459) (lf 131407277777095))) (node (node (node (lf 188423) (lf 132507057873101) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 1105937) (lf 1368103) (lf 1368103)) (lf 68723839311925) (lf 414379549934632980)) (node (node (lf 5570207763) (lf 132507191877809) (lf 5570207763) (lf 5570207763)) (node (lf 837765199746654370) (lf 17046683665) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421857) (lf 121510733439179)) (node (node (lf 31338296188951) (lf 140204243271870) (lf 31338296188951) (lf 31338296188951)) (node (lf 3691421747) (lf 131953878499386) (lf 3691421747) (lf 3691421747)) (lf 113812943986883) (lf 7181492323)) (node (node (lf 12819112095) (lf 3342661) (lf 12819112095) (lf 12819112095)) (lf 9076653868811560468630) (lf 7315628109) (lf 57731273498665))) (node (node (node (lf 237585) (lf 8855504637150434525356) (lf 237585) (lf 237585)) (node (lf 127005338427555) (lf 14227767303) (lf 127005338427555) (lf 127005338427555)) (lf 139101174472877) (lf 990909030104334484)) (node (node (lf 29139004497941) (lf 679987) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685025453) (lf 139648178307096) (lf 12685025453) (lf 12685025453)) (lf 3615931174303144902723) (lf 12839492372788570325020)) (node (node (lf 7969822190145161576584) (lf 3293443) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12282388627) (lf 125357748158536) (lf 12282388627) (lf 12282388627)) (lf 57729259987013) (lf 59930162520133)) (node (node (lf 12953329823) (lf 3211631) (lf 12953329823) (lf 12953329823)) (lf 3825639465) (lf 7449731143) (lf 128108608659625))) (node (node (node (lf 1417373) (lf 69826438291535) (lf 1417373) (lf 1417373)) (node (lf 92919941079177) (lf 17046683655) (lf 92919941079177) (lf 92919941079177)) (lf 34638576148511) (lf 48934106603593)) (node (node (lf 117110136348821) (lf 860249) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702699) (lf 102266661453876) (lf 11879702699) (lf 11879702699)) (lf 55531042021443) (lf 139103053717661)) (node (node (lf 120409073868947) (lf 3293455) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447589) (lf 126458199326806) (lf 103916265447589) (lf 103916265447589)) (lf 8560226109437932765320) (lf 1062977070778040516)) (node (node (lf 12013838499) (lf 11274616837) (lf 12013838499) (lf 12013838499)) (lf 864792845495992472) (lf 16174948559) (lf 4501501009324950700106)))) (node (node (node (node (lf 873787397950718084) (lf 59930565189709) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 15435874309) (lf 99517413499043) (lf 99517413499043)) (lf 855787295844155546) (lf 14698602707)) (node (node (lf 139273) (lf 140203773452463) (lf 139273) (lf 139273)) (node (lf 10994520702001000833058) (lf 14630469649) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200551866543) (lf 977398781112287384)) (node (node (lf 118208171548823) (lf 16980476124) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751783081) (lf 128655075131446) (lf 106114751783081) (lf 106114751783081)) (lf 8412670172895966150788) (lf 1810641)) (node (node (lf 12684861589) (lf 3244337) (lf 12684861589) (lf 12684861589)) (node (lf 105015777091735) (lf 131957099724906) (lf 105015777091735) (lf 105015777091735)) (lf 981897982156300482) (lf 131407143526599))) (node (node (node (lf 1237127) (lf 130307900350637) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 11274616839) (lf 56628003282983) (lf 56628003282983)) (lf 106115557187765) (lf 119311307530389)) (node (node (lf 10134659219) (lf 132506789224625) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 100065759117336) (lf 3020251173) (lf 3020251173)) (lf 106115288670369) (lf 14698504347)) (node (node (lf 3246879176145877778440) (lf 1040497) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 3959873587) (lf 116561118134336) (lf 3959873587) (lf 3959873587)) (lf 127007486189767) (lf 7181459491)) (node (node (lf 1302683) (lf 3244363) (lf 1302683) (lf 1302683)) (lf 31339772813337) (lf 14832738507) (lf 7047274537))) (node (node (node (lf 368645) (lf 1957999) (lf 368645) (lf 368645)) (node (lf 8486285992611741450374) (lf 14630469639) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7084401006900703232156) (lf 48384350765126)) (node (node (lf 83417800140907063963435012) (lf 2023603) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906349229) (lf 105564391079976) (lf 15906349229) (lf 15906349229)) (lf 15235326147) (lf 14832853149)) (node (node (lf 50031738740763) (lf 3211529) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 138551887888456) (lf 1482805) (lf 1482805)) (lf 3837319124235667931144) (lf 486445941139456036)) (node (node (lf 12953329817) (lf 3252619) (lf 12953329817) (lf 12953329817)) (lf 3825541145) (lf 13893198023) (lf 132506789388489))) (node (node (node (lf 253969) (lf 110621361578709332299202606) (lf 253969) (lf 253969)) (node (lf 101716705222821) (lf 11274616849) (lf 101716705222821) (lf 101716705222821)) (lf 69823216672815) (lf 48934106505241)) (node (node (lf 7822230220957683957892) (lf 8389615707) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11745452199) (lf 117659824472116) (lf 11745452199) (lf 11745452199)) (lf 55531042086981) (lf 2089179)) (node (node (lf 1286173) (lf 3277077) (lf 1286173) (lf 1286173)) (node (lf 846777897163571364) (lf 139652339056726) (lf 846777897163571364) (lf 846777897163571364)) (lf 1663051) (lf 1062977070777794724)) (node (node (lf 12013887651) (lf 12214255621) (lf 12013887651) (lf 12013887651)) (lf 1531963) (lf 16174948553) (lf 4501492001575335968810))))))
set_option maxRecDepth 524288 in
private def p2438095 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9c682c2530521319622c8c649a07171c2e187769a03223412b87a499ff0f9c1d74cfb99f633f6378884f123d33ee63f8cf9923e24843798c6499ef303c2cf4c558a92315267ac5cd00fa1bcc42d4cf38b921462678c01d0a8e1e8c3d4888d04b933be2e4851e99d322344644ce599ca213c4288ce899db1d043bd4ceb99ca21344258ce997de01f4673c4591245339648f892108ae2fba671c3d519c3011c0a04bef8dd22fba66fc88f0bea232266ec3f303be055a66dc4550701336629f87a298ef1a3c63b4cd7911a306a66ac7d90f4932a60ce85cd1951334e19584c299a314243bd4c8f8e521962501ca03141d31ee192829298eb09241474c6384960eca62ac88b0f45280e33c8c8e84d70b6c03e413998aa287a02ec10100ba04344ff813907b20f744fd8a07197e280c517413980ba04344ff813904d623b46318a2e935f25d44ed89ae940724fc49c8a27140628aa635c8db13ef08a43f0877884d7017408689ff027204046358a0718c628bc2498c6d13f6009c012802306d60dbc0a08335084a071c1d883b707ce08dc4fb826b061a131a631c93f1272318a635c05d027225144a38c639456289c6318c8f141d318e50189fb004e00943768923084a0dba501c9ed0042280c37886f300fa31764268c4d88b62482501c9ed0042248c48f845d08b6334a4d0c7370f722f4a09bc74311cd01760808139142601744d089ff18ba281c1ec88f30052009c0128c6306d6280c19a88d71922121c31c83e7076e283c4fb8237026e31aa4d0c3d918e9017602e89ff19a2281c08089fb142623cc63689ed13ca124424787030135255611487e10e8620cc3bc41378f7e1f44626405d80ba28bc3828a1280bf0fb4649405d827227ec0848cd1140e0f34509813313da279402f805d13d6009401180210282071c49f8939144e28ac0e78455131a25544d08c6913ee014463d8a1f19aa31ac11e8319026d33563d787d114161a442ff85410af531a61f68c6899a7212c03e4cd198ba284a626cc4d143d333e1a6843f06fd31ee1208c7a98ab315450d497987da0cac260495b810e256c4bc4ccd885a1022665c8e3101d328626c854c82731a045098ca10272281a664c6ed198f11144914c39908e01f209cc1010e0a28bc3448a0b0d0e283c09c8675187223cc4ff8c7513f624e464c8a2a9873185c4f689e5004230e42f28707013624fc49c8a27145617fc19186ed0e56193c0ee85110ace01f442688ca998b14543bb4cc3908e232a660c84b195132fe476849318d932f64338cbb8e5e1e1a65cc52d196f1cbc3c64c91890e324265ac2530f4932ce2f388c8996315043d14caf860a026a656c873125932ae2ff87e506562322654c84d00f932866508a128f2321b43c84ca78dd63296288864e99470cfc1c74ca1994228ac382893d145d328633a89ed00421a1c3448a0f1416185c376864f0ca61444491891f033e0b7c03e4c9f869a107264ec1c50955326e1a98445083932663768c9788aa248a64ac45507c21312649c32b099132461a983b0991f00a40128c82991b223c645c5f7118d32263dc8c878e6e1e22642c51700f9320e30286389903142c3274c7f90a201f263ec889126d31ee3df8c6a98f31bd448f4c3b8052009461d4c778c2e19ca63ac027004a31ce19b836a98e312345e74c6f8696239a636c34b07c20ec2630cc6113f531ae013802304dd31a619584ca98cf21144654c6588ae01f262ec70518b9318e19c8c61804e00941b54c5f86960f8c1d94c5d928228ba62dc8451241316630188d898af0fb4114828a98ab1cbc01480270ec1314e295878698a30d5c1aa801e932f277c4cb4c4f866a2362626ca0b1897150461c4c4990762482622c5230cbd04de50f8237026e04345098c450f5e23bc3e487d11436282c3a08c478a821ea2622c027004609ca4dcc9df1371310e39b88d89883183461fc5310cbd30f61f08c349877181c31c4c398c2e1a343394c379112232261ac455099530ce22a892098630ce42168366985f13f43b04c2d8e5e1d7a615c5170c960e14229845100f930a64848c278c0e2362607c5bf181d30963bd87790b96212403e4c238ef61de42e585189827179c6094c21913e179c04d4c1f856a205260ec73110321fe260dc88b013530664408814982f18e43b080cf040a0e1260ac731103a1fda609c30901352006398880098230abc2114c0f8b82247a606c74711cd302e0898111179530260678636980f08141b34c05819e0daa601c1c508393006086839097ff09041c74bfd8b9a20325fdc41d11be24da5fcc7150e26026a5fbc8e917eb1d244734bf381aa18da5f8c00b042a2f6a5f7c6e700f92fb62278bd097d7203c40a82df0b8201f25f4c6950ce52f9e182820297cb25c44b2c069129e25925f1c8610f112f864a4800a97bf03745eec00b17b701a44a489e112c52f663e1875e97af148c5eac6750cbd2f4e296878697a3210c420807c979f0d3421f841c979b238c46f8bb89797090c1228bc98016021c4a689e312e12f1e4b88086978b0cfc46c4bc3867e2f0648688d8977f137c26d880c977b09343d44bbb824219ca5dcc2530f512ede07a8382976b08a43bd4bb396220f6c56d4bb196d21ee45b64baf962619f458b4bad975a2c441e98af4975b0f041e38af897572eac5c687b917212eae3d987c31731) (q (ReplayFast.packedGroup 6 0x6a40868a89029a14b429285291552002c478894d0766253c11b897104e20c44043414d808e1f2433a855f0ac216b40a64d3f866a0d2c5448bdb821a3542336c6491502084c542866b015e1f2455687310d8619b42258a8d1216350c5ed8d3e9a9302a40538089147203d41c1814f06a20d2c0984bdb8d86084c542820509da16cc5ed80cf01ea053453e4d438c22347e1a388d897b70e0c47286568cdb1d5405680ab015201bc0368ab510b6251449c894315222ae455884c9126a231a0a6c3df04262a1410482110cea28d44f6809d08aa2a4434b8a95008e13c40a0800b03962f6a057c66b0c922a043e48213150a08241088205155a1cc433a806b13e22a643028d4f1a4605346a4838306fe13f40678a950c6e1a7407d80af0cda2ad422a8d1f152105365568649150208441048213150a19ac3e48a991a9e1cc43028d23040a19d451a89ed013a0234037806b13e219b455a814d14fa352c3618d43070a305c07d84f7003602bc06280c1001616844a4894b12c601a436486c11541352e6a78d4b0c6e13dc6a34d43955a192454082110412084c54287c90cd61cc454c86051a9e19b455a844b151a242c46c834708aa2a443618d1f1a7f1d7440b891e9a3f08241088a3513da027427b800b1292252c4b180690d922a844a086ff157119b633a8a991a9e18143988a3513da027440e875d1a5213dc54a869d14fa351c31b86d100d2258c4a589490016041c330414d829a0f941c28d43151119ae54e8693153a2ab43988d3f153219ac55a881d1aad19ae3248a81042608441048a9d1a9a34fc54c8a8514fa2a043e48aad0e621d5433a80ad0156022c0448691152a34a427e88171032352c55886c31246347c463866b0cda1c141b8845508961fac25483fb0f320eda6aec6c31ab713b432b4d5984821e326abcd290d222a526aacd29153135366a6869314f9354e304860b17b9354623483909a9b19245408aad0d161f241098a85041208441028a991a9e353451c89f1019e351c1c184cd069e0d4400f4d4f8e62207c27f875c9a9b19d43488a9509fa18e430386fb1541352e398875d0c7618d440f86091a8d352639886051a4618e406783829a3f02b405588171032347a6a3ca3513da027406980d917b9350e2258a8d1a6b242c5e24d23866a0d3446c890b151919263248aa9040a2ab439880ab014e34d46a1828d04a62a246a28293156230dc55c890312822a441f68d47150a1d7419b87c711b22a5434886971a45351e05680ab102e232a6a2c73110321f0c3ae4d438e621ebc3ed875d10322ac269ac64915520814276875b1a69278e4f1894c97cb2f940434d418a46198a69ec10d0cc534e64bd80e29a6b2ab439880ad0156029c69a8ab10fb623241468293186e08dc12987a107722ae4544857712822a545488d2907da0fcc54c8a8514fa1a2c19b8a9d021a0e4a69acaad0e621d54037806d115a34d2324caad0e621d54037806d0c922ac469ac8571286251c55a8a911242247c22a84450dda1b745428a8d15322a8419c8c28932b0cdc1c846498f0208145568731015a02ac053808d01161ecc3248817103a208440f875b118e232c55a885f11561f94490891f132a34ec1444d239532181454e4c83815602a41e983c11a462a424cac425152a1ecc1328731077209f43c4878703c614b42938a9d132a1b8c3478aa114fa242464188d91a6a2a141f1844b15120cfc5464d35866a23ac19b833915122a3424e866d076d320e51a89ed013a235c30a800b1292252c4b1898f00d2085c5dbc0d706d1265636186751a722a623c5c0db190519261028aad0e621d5405580a70eba13b43c58a9509fa2a6432483b9051208dc3c483b9155a02b405580a900de01b442f886d118e2ae442d899515120f1c1e08a91186a2a124cac3b911da24dc24983a515220f4c1ee8a85176e29f2324caad0e620814276878b152a13f454c80ab014e19241448237132919265568731040a13b43c58a9509fa2a642788755015a02ac037806d1a86217c463885b0c9226566a0878c8c9321b455c886f10e2217c102867503c626545448d3508ce19241f683f3150a29f419b8d3d072134d63c2886d157221bc51a89ed013a34d44758a9d18161992324c08b0112119c2538d45150a112c1a689230c920e126a2ca89146a27b404e835f066e0fdc1c8868f18162a724cac265146a27b41c488ed07c60f9c1238937150a2a444ca8467093a253c546894d12160ce42138409001602cc1b44d438f0e35062968d3f8d162a7269eca3513da0274082810917951e2e05680ab014e1f94464828d0aee217c11b85230f1534ee11b87889a731b7431a8607154134de1e98339084e0d9a69ac85f126d34ce4a08a90986f02b40558c369a6320646944d2f9112231a696c96300d1345e481890b1a2e2ae2695c6051a4134a63e38d1097c3252c5f04d2792722ae2692c52d0cbd348e68d8a889a43036c31b4d1f91962ac268ec7c31561346668c8a849a37124c2644d19815602a44a28a91123624e4212842d1572131c68bc48d1519345619c8d1381b60da2688c4fd0eb91ade47384e719ee1adc48f4d0f85320a7435586a902ba05842c3858117b926f64f089bc9a1b136c2de851e9a1707cc1d1838298f33424632884b18f1342649189210dee3302661c5fd19850326064812a9a0f) (ReplayFast.packedGroup 6 0x18343304d9f908a231a6cec0af0ebd366e1c0838504520fea6ccc1010721364e102875e9b1f18346ae4d898c06239a6b0c42d123534665568883118d0e7e6c48ab51ac2363c54e839f0d8602ac054806d00d625144a18a9115621b64550860d11fe364c355815b1a322a241f4849314fa131c3408661020236641f084629b3323b4045806d06a624dc2118883076e07ec15c4d1991fe183468c86ab11b2056c19b833f150a31c45464d199a32365e444888315521cdc5564d19815a02ac46488c7102e365454a867d1aba29f41f78d189b2b1f643ef8aa90e5e2a926c9c8ff015a02ac05484c9099624d421288c71b23205c48d4d8f8e0a358655c8d891ac1363607a81589b17121c5464d898dda0e7a6c3c0ab0152346a6c2c8611b071cdc3c34c1f8ea2307a6c0c33706cd35fe1a9841a9afb119c49b4d4d8a4635326bac0cf1ae935ee07783849af3048463b4d7787ea03d41fd4d7589da195260bc21318590e7e1cf8705182d35ce10987609adf205c3ae4d6d81b60daa6b2c2410f11319e1098366982f2ae41cf86fb1542241454c86070e3a359436180ad0156305c5428941152235b454483370d5223642bf872d1ade2aa46ba8aad0e622a9449f8d7318ce2ac26bacd651aea20d46b84d75901a24fc4408ab09ae71f4c6b8c93f156135be396872f0e6e2a94556883b12422034222885f151a11e44964d6d8d8635b46908a7c9adb02a40538d6b82420fa40ab4d218d0e34826b4c7491019305e1cf86fb15422a646b286c31572241430380ab0152022c0448d691512250449f8a91156211546348921098e132c5408817108a20d425683ef154a2ab41a68a7d0e621f243438c170d5230a431b8d4f0ebe13441a082111a8d30d605580a907720f1c61a8a909ad334cc61ec0ab015230f26b2c39f00de01ac37d86f8873f0234044839f15721c6c36e8d60923b1814692439f873e2a6454e86050d8602b405480a70e3a247433c865f1a8618d429180cf09da05442ba8a7d152a357406d852d09fa2a245428aa9154a23b41a5874111cd358e46488cb1112211455487b31549358649c8ab49abf084c1b74315862a09c26adc78d09da148c2ba491d82022a6454e85578cf21ada1cfca9d0d8602b4053808d011228e4037806b13e21ac437c871b1ab61c741cf85570202032c00f84e309ba15d454a8a990cee1ade30286608aaf2a6433c8a990152029c2ab8a7d1aca05422abca9911ba239435b83b90c0a02b405386351a8613b406780db150a0e14102891d0cc2197c08681350a462a242ba83b707c62a5411b8a810aae09ba48ec921126a238446e8a990c0a02b4053806f13e2198432f810d0a462a241ce87ad155214b454a85750af61dbc26e851e8d6f02a4053815714fa19e46a180cf01b60e04542439f8d6201bc035871d0df20224046871b1ab6239447088dd15322a7430286c3123a0e7c6b08a7d0cf6358c6af867b126e023435b8605015a029c0458a3900da359c542844b06ee0adc4098aad0cc2197c086852315120edc1f1825f11121e6455887790af62a9454a8d318e6234c26b3c67b1a55357e1d88d5e9ac7022451c80cb0259358654c8a9d0c0a02a40538d611ac6054408086790cc1358654e80a9014e022451c86791aca05440ac80cb07ca04c21cfca99153a181405680ab126a231c5588d6114fa19e41cf8d65819e350a1cfc0a9014e022451c815102b20e7c06581309ac701ac4f880c501fd358633d89471522124c6afca891abb04343304d5b803a006435887050c51355e05680ab110620d44634d518c0a18d26a6c85f0f0d352e39888190ebd35263e38c2e9a87181431b4d3f867e34e630288d89a4709643d6496384b21ea24a7c6dd1245252e30386368cdb21b43c3466b867e0e42324c52d0f190c461ed8a810156029c1298288839721b43c4414d87c2132a057caad0e6219245408213150a1f24057814d039610941bc831115220f8422a843f15122ad454688fd103a34d43ae891b0c063572188caad0c922a0433580af029a072c34c8213150a0de41b886750f920814398808b147201b44f884af07f6251455a844b0576250455c86ed0d2e247c54a86ff102e2a843ae860d09da197c32b852d11c2187430d8aa9003e096410141cb8cea19ac3248a810f9205341dc80af04262a141028aad0e62072c53e80f507ca0fbc34d838515122a4454a833511ca0d346918a8d0c1a11a44a28aa107220e3c55a865d04d21b8c6ad855e839719d43358649150205341dc80af0c56084c5428209040a2ab43988a3513da072c1c283350696348c544860f0c2204341c9800b0cda09a44a4813f1296061469c41cb8cea19ac3248a810f9205341dc80af04262a141048211155a1cc451a89ed013a033c336810d020e2a241f08a91062205040e58697152a253c00589491296258c034881f12e313ec3ae494f89e214942af43118c922a0418880ae929b183c5f0466d877219d409e8311808e1a5c54a414d815e19ac32d86491502084c54282050cea352453e83df029a0dfc1c383350696033c544810d072609a409e414d815e19ac3248a81155a1094336814d156a23f440e891a829b19d43e4820504262a1432d8d4914fa0f7c1048731146a27b404e8089147211542258a91151a242c6a18697152a011c69f8383019e03bc0a0813d025a))) (q (q (ReplayFast.packedGroup 6 0x2c10c894913c2263a74ec6811ab939a61a98e249cc701ec2324e2d809e055a66bc5f10ae9120e2418a5915321224245809b1cd238b41958cd70fb6398a74dc5490f593a660ef872a9cd3120c2468b7114b22a64244848b0136119c5b48e2d065617dc49c8b6f1d3239a441a8e9a9cd324e45b78e9914b22a644638e691d372dac481892c9d33217c43688c7106a2daa74bc52d1ce13a560ee84ca9d2720d44904e9183b2132a745c5e91cc7176c4644e2f918617744654e2d890612345b8893f16d9306e2cd8749112a20325d8c0450521120e241832b064a2db454c8a111cc5120e54c8a111762120c4748b71127e24e47178b6c89072ec42418a991422306c5a887cd16da31f45b889391c5d306e24187af1762296454c8e2d16e224fc49c8c1b16d938b65d88a59153224dc44e889f1d252ec624187af153228445b48e8b16a23a445d885ff1c5a232c263844310a93a467488b689d271c2c04d4e9189061ecc5b34e8f8a821a442b94e8d809e056262ac8ef18a93a2e3de8482996323bc6584e8991de239a743c19109893a1647489369d07144c3bf4e7f907a20342de877697f306fc20e448395322844241893f12722db45b7832b17f139f63068b629cd3221c442809a9953248465489229cb320dc41c807c9cab0ab420d496f92de021a71ac5911019120e71a8b1509062d445b8870516c619f472a83f31cfe2b1a72ac48316a22dc43828b630cfa38d458a8a591532284472a8b6f12862db419584c30992109421f81df15fa2b1c02983370782043472c8e691cf9395622284c3064a3952740c2d3057139fe6ae860d0dfe2d9273ec7db16d238de2968e369b0714b46c14e7b85e60bc41c74e7981ae10ec1b44e77831a0da273ac8d7072539ce0fa841a92d701a44e6896a9ce3183432f4e6f91a61d72736c8c30b8e2322735c1b90991391619b810d077e0e4a60dcb6f088a131c2ff8e3303ae33a460d4e2f96de2fe62228e6b1241120e13284af1c6a2c542a98e2f07720fcc56383ed15fa120c5b88a9914222fe45b6832b0fca24e45b78e451cd711146608e4f83ba131a721c72f16cd2fe613284af1c6a2c542a98e2f07720fcc56383ed15fa120c49f8b7089070cdc1ff8a97141e295c4948e691c861a04086839307220bbc5fc88e916d2393c71b85310a5e39ac0d584829cd704fc09d804d01a2257c4f1c9e300152fe60868a59152e283c52b8a99126e3574332860f0c2218345b28bf9113e2da4727853100162f2c4a481ab13c204fc4ae804c9cd3217c49b88eb11d22d8c5b48681021a0e4c3c286649997332c20d49b593be26d2733c2e705ca0e3a732c94316dd38fe2128e3d819e0da2717ce35162a38bc54c8a111c7a2b1c0868681079a38fc195832516da398e4a18b6f088a395670989229c7f38d458a84c30992109421f81c715fa395419b83671c820e4a71eca11009e38f471f4e61888a2482720c2051c8138f634e81df02b238f42624e5f83ea08ca72ec1fd03f6106a72dc8e30e861d1c15c841a9cb30cdc60382929caf04345634e55808a013c563810d079a04fa71ec0bf1c79394e167841a9ca308dc1c94e4f84861cec3c449af90d221ac241c087135e120a726c2b50835392e2e385749c9314243bb4e478452333a717ce431c5d39162ff88ca9c871c145b14e41846e0a2271ac3e71c6a23b4717ce2f16e138b62ff81dd1c5938fe02781df0d3a055a71bce370f0d38f621f844301fd38ee2cc84ea9c6b0f9c1a983af049e324452c8a991c6a2dc449b85e90386026a71cc60d16c938de46986629c6b0f9c7174e338bfe2322718c837101938be49f893916da2dbc1958445098538b642a88ca9c57144c3bb4c398846106c0ca8bea90ab212461c485390a601ec42a4e298342248a713c72f10ce1e22712c253075d388e12c83b69c4301e403b8856876b1d0429f87a8875b0ed446f83ac996b23c465a4e1f8a5a199270ec10d0cc9258e3a688f112c5386e086867f0cc5386624d8c129c2f0c0c15c4e158dee1bd403e4e138de21bcc03e4e1180f201ec22f4e0f8f661e32706c38306fe067c07d4e0b892204741d84c2398463826018877a9c0f1cbc6884dcf88aa373a702c33f08d20e3a701c21d0ef132be0208cae9c03224424f89369bff0c8444888c89bfb00b401886549bf70b5c22f4df986720cdc5874df7803600746e84df58e5e1cc45cb496f93c225ba6f9c4db0b4137c6016819f198137be01680310cad37b619c83669b0f0ee461a8d87151137ae24e83b69bd30cdc6004de78f621d726f2c4251235378e39787b71ae5378639b886d1ac9377e1c28a849bbb0cdc1e0839098a327c451c8c509bb713f431d4dd987e613026ebc64d02a13756109836a9ba7349454a4dd186ba239a6e7c44b094d3736023826e9b97011c2af4dc989da157a6cfc0ad0156367a6e3c08b011a1d0c3a088a49b8b1a0c31a4dc386a2239a6e0c74104521f5c3bd4dbf88aa36f64a38a909b7713b431a4db9950a11546994d71908a35c26dbc019003a18a26dac33906d136ce3ef88ca9b6302bc6d7c7310ebd0e361c6878e9b5b358c3dc8ab0986b0ee46418c35150925ce4b980869b5714b43314da990be22246cb8aa90f7a2f4a6d3c467125936963e98776987b0f741e683d915222a2461e8a849b471cfc46c4d63815a02ac3d78d629b43) (ReplayFast.packedGroup 6 0x3d0e1098d749e831f445ab4d758ec235d41b54f3f8e7a3cf630988d89e7708fc11d8bc89e73081469b4f378ef61ddc16e822c9e6b21144604f3382420ec2798c429041e0d9a797c83b1e5e385448f4f2f90a21d0c49082db05a21df440788130a1e178c67b4f2d88f22ffa795c47907213ca62f3854a9e4f186c28784ea9e4b1d7c5e3881f12c93c8e19c8f218c1a236278fc42506cd3c7639888d89e37254c4bf4f1982c22f7278bc5b71a593c565188ab917462d3c67ccf0d0dee1bd45e88cf88a6b1aac29a86a89e272a8400b8013002a26a2788c503001626da787c33911b114d632f86610a6a06b446c8163067625444c145358e5e1cd429a4f0d923e248c22c8bd09e17303c27585cb0b92247a29ac03b0baa14d400589ba9e131cbc46c4f079e0e0f6c1e98ad89e0f2b7c1eb8af89e0b3c141e583d715e93c1656c83c115b50f3e21383ce9e07241c4828b2e9e030a9c4084eff8bb617942bd4efd8cc22b440868b1e9df703dc22983809df33be456d83df157d3be61e683cb15753bde58f881d16353bd60df817a9de70f7c02382729de32e543e48af29ddf215403e8eed8a2e1df2775c303060e080a774c2570f593b9e15a8e59101d3b9672c880c9dc702642f08ee1902a29b415b4edf8fb21e8a76ec90111fa2cd276dc5e50bc213aa76cc043007e19ca76bc1c3025d3b562f285509da723fc47e8b8483971cdc0e5446d88da11e45884ecb9d963b465d1881d17293b3e43087f69d9b06fc0bc4ecb97463b145ca4ec99bea20743ae4ec7946e276c762c7310eb9206e40d8b9f103a2e42704c02f1c1135665ca8af3173a2c943978d589d871d44760c34f11cd3afe48088fb16753af630d874f11cd3aee0e1812c9d7314442ba4eb78a0e15d275ac1c302613ace3a587a29d630e041c3834f045d015605380549037206c4138b8e9d5f0034007835c9d5b2b2c0868b189d5700740ff859f10293aa632a81a10c9d3a9e1a8861d11cd3a9609383b09d4723fc4808b2e9d430b344074e9f89b6142c65e4e47805e00b41c34e23808601043d64cf191b21e3432e8392997b2034536885c99371df4534c1f514d129e61c1838105b608ba53ac6190b3a165c359851b0c9d0f3e19c83cf18cd29c62ce84ea94db2034169881494d30b3c11643c3867e11a41e18bfe94cb2efc3a185170b3e2032530c211185929763a58cf094a319dc48e4a4d8f6232f200fca29003d292650a8a50948b28445264a419412292251eca01148928b65168a40947328c451e4a37944a28e250cca0d146d27964fe89e493c327d44f049df9442277a4edca1d13b527364fc89cc936728144d949a9943226a252cc8f11c4529562438c9a813727c404d49a793e2269a4d2c9ef134900f6015803c8067279c0194999804226624f4c02f1c8d0156015805480a300ac02840538056014a025c09f0095012604f8048809b027c026404b806a012a024c0350091013601a804c813727a404d4017802e026a00ac0150135004e009809a803f29c400f4a5194ba007a526ca59003d2926528801e948b292400f4a4194ea007a51eca79003d28e6536801e946f295400f49e5948a007a4f0ca3d003d277e534801e93b7299400f49cd9482007a4d9ca4d003d26a6530801e934f28e400f49a5946e007a048c091003d023e047801e8087010c00f40418082007a01ec03d003d00ce019801e9333279400f40938126007a01fc03f003d01a64d98068801726cc005499193662692043c9cd010d255e4e6895692d3276c4b4495993b625624a9c9db12a525464ef895092fb277c4c8497793be25f24b0c9df12c125b64f0896c92eb27844cc434993520d224b6c9a70691021e4bb808692d325d4043406992da01a24b3c96700d125664b4806880172564005495792ae002a4a9c953001525464a8800a9a1f242c6874c298e6230a2615c031185526be43389ae9c3f19f470f4e078f6a381a678c01719e1302e01b8c0a979700e45e54ca9815232a24a4c0271291383e3978e0e9cff1d0c73f4d0b86aa342a4d0c86113411e4639b87909c4f1ec47134e6991d231f270cc0431c310ed63ea83b49c470d547114e5f91e239a2712c8f11c49382e1f48e0a982f1edc60b4d018e9a3402641c3b9190530860218c208633028c18c4c198e9230620e7c0a1039d073605081cc81c3009407040e3804a038a18bc0a3062d085e01382168433009c10c4115806e0452123c039048d14ce01d85328a6b00ec29a45038052140a280c0290a0117b605285ec8097008c0254049804601222f7c0a50bdd0136011804c81bf009406f4c1591fa3052723c2cf1cbd37ce1f68e469943010c6504cf3806233ca677c03119dd032601f80c8989723bc6254551808615422a5c0430a95153e021854e8a9b010c2a6451d8062147202ac03d00a91806056860081f300b407c40fd805a03f207dc02d01f503fe01680fe865f02ac197432d81560cb2199c0ab0665078605481e080a300f40284053807a014a609c043182504ae01f812a825b00fc096412f807e04ba12ec04104b904c601f81308a3300c428c433181560cc211ac02f04690986020826084c70104131425f8082097a28fc0310a3d146e018851a8a4300c42904233805e08ca117c02f045d08c60178230845b00bc1164d0d8b7a37ca4c7c0311a19252639787390e76)) (q (ReplayFast.packedGroup 6 0x223c876c70b0135439e008800f001a1c14384870b142a026c86984a31479436e86d8a3121c6436c5188011001e00348738e46a1d727e4874c32b0525439e22a90e5927228b2871c9411411436e3828a1521b60d2c500802d0056003475a90dd13ea0554870c725029d437e448888f0135437619a810d079a0e4286dc34b14020d345028011001e003446f846708f228c449b88891122223c44189df0136289438c87150e6e28544d4860d1a6943663d187a9111a097286bc7330e6a2f827d6c02d00563eb286ac52d1b09434e302867b1ab9434612089cca19f1e340858f3aa19b2fcc10a820d21970374864c4ff09ee2f72863c8951dc143162f086c086bb003c0068455088a0d72815c68b2055430e10a8daea18320fc41e807ca17f090439c83930222254285ec07900ee216a85dc52d21731f043c650b78a5a386a85ac4e30bb21542859c52f0a622f22858c45b08ba01f2135c921123e1de40d1826aa15f11342278e1500fa172c48f50ad90662302855c6050cf64042854c4d90aa10a7e20e82d1084507ae17581eb053d429e64f842106023a02852c2290ef1428e3e28ec4a1431d7c84fc8d506cd42760dc81e0a137127420d5099845220fc41e837f0706067c03e4bf1841a2fc27a8c7491ea1425e39a833b11b142562168368a1270fbc6675091837604aa177c39105de0e4a847c60f0a4a198a846c0d1067a0da2642c6530caa068c642508b8fc6013c2bc4be38e6e2f8a844c7710ee6173a770c8e31dc1421e2888ff8a10b005400b803ea107077c0ac50818e06328283fc3391fdd41f644087a4a0f70f5c7ae5079805a00c432c50778e8622aa83ac4bb198541ce276864ea0e3145c6d2506f814a027c2b18a92a0db211448f506b8dda1bc41cf8a1118ca2cfa6cfc08d011622ac6cf506984261f246d750678bfa1caa832c1df07d20562831c6070d55418605f80f8a0bf1a247b1505d8652231a82dc1df098941663e18ae8a0af036c09e5055898a0be4829c2d7065d3d260ef8f48a0a319e47f44667807600dc3334f4987d23d221e8c3d11a25413e3028ae2a09b0b7c22f504b8ace136428d50498c321b6432950478312073a822c4251bd9410e3798922a0831cac2ed86009a97084c6a550279312073a786cf0d0de6409a81fc7070e063da281ec0cf0c7140ee01a803914c6084c1375039819e1a643294c7f909e31fa81bcf8304262a8a81ac1df07d2131280dd01b20671d0c41d802f00621df2818c02d006228443768658a05f02a4056839f0e5540b6376902b8c2e194a814c1df0d2635aa336c7370cd9409e7868f5908ae384a05ec607067203540b080bca04b1bb44915023807600dc331502192ba012a80fc27304de0b9418c501d8d5e1aa40b0815d0d8a2f7280dcc4908b233ea80ccc6512453f4e3a08fd2a02f1b1431a41158cfa045280ac6910dda185c7d5501381b63752808c0db0c71403e34b86d90c323eaa806c52d20171e1c469865e85d30ba41788270a0131cec11d8788a00f136c802c5bd0a353efe3ea8fbea00714b42ad4f7b9ef62362800c73d11b13ffe317896711b21cf44a84ffd8a4a3faa7fdc0cf0cad3fe630b868d0c9d3fde3a087ec9feb1a3c32942e785ce09c24dac9b50a013fce3028c449fe316f43604fef87aa344a7f6c5150ca93fae307865e9fd3181432f4fa587aa2edc7d24fe78a4613aa7f2cecd0d813f8e21283689fc320cc3bb4d7991e635e27efc7d30e8221143bc4fdd8a4a135a7edc1bf0d813f6612d87ac9faf064c06080f89fab09046514e77867239da7e9c7d519613f4641d89269cef10ac73b4fcf8a4615827e6c20706d53f2e41d877c976f0ce42158bb69f93257402485609f8f11f423d8bc69f8b20b45304f2b867e3caa7e1c4f90ac53f065428013002e00544f24fbf8e8233127dec51519d93eee1f48fb9824223cc1d841ab835e06ac09f4fb78e5e1edc3b046d38da625644e44fb5802a273263bc68f18ed0456332865f017204527d9c0b10c2219827d8c329119531de4798121076231dc1d6835506ae193c26c804080470094011805d02793ebe28a877e9f5b04840aa4fab8a2a193a798cded1e623ea61038bdc9f4f143c3274fa59e6225927d1ce3d0ca53e862eb865e9f3f20ac5ee44f392de13cc5e34f558dc6247c49186191ea93e763988b069f37248c490885117dd3e6627e855e9f2f1f6465844f39a5a13cc4f14f958e6a1ccc4f14f938e861de27c8c1fb056d36ee3618dba9f1f18145bf4f8d969e11a45924f8b86aa0d5c51c4f8991e204847c3c6950a8219ca7c2c4fd0c713e0e04f80a304e53e0627e87cb0c6a234c6174f7f85d20bc41364f7d89aa23625f9c60b17e513ce30484f30c693dee31a872d1ef313b43be4f7789fa1d927bac45f12453dce3988b789ee308dc0e54f6f867210ac7b6c0dd06d13dae0dc84c69ed3005c00980409ecf011c1384f5f8e8220cc7af4f658e8620fc3be4f63808e158a7b0c7411ebf1f4c3bc4f258e6221d47924f5d842637b27adc2130ec93d5622c8c65181e172c3608f550cad3d665e889209eaf17846864f5581823b327a9c4fd15f53d4644087a29e9f0f5c798c3391e6118c61b588d30c621d827a6c6090c162f827a5c7cb185d3d2609081529e8f18544a8429d906201a44ea41f1853a07c25ddc8f317753d165538a6717c9) (ReplayFast.packedGroup 6 0x28561f98239088a00b4015800d03be420c262814f0d26122c098423994020dc4502911f1e2e27d45188011001e0034516903103be003c00680111cc227941e0890708f20cfc4f789e7005a00ac0108391071e04040a7911502a20fcc50686750d26273450a8239047a18140898111125a197c2eb8525179140c60068011001e291434c90309e2f0044007800d145a28c423c833f079a3c5c522910b20613c5e518800d001e004451683cd1cc2279423c833f006200bc34380db071e449c78b8a1d108a3d843bf89df0fc24342893c011001e00345189125927e007a78bc36b046e27bc4f3802b0022003c010800d005e078c10a821313f20cac14687af0fca1f6c50689df09fa1cbc31c863b0eba3dbc7a68f16a23f0dc488ec9391461420e016802b21050dc688f8370a1b713442c44371801a003c0088a0106e224dc46e88e911d6277c50a8eb521b60044007800d0dfe26a43068d5d1a4a44744fa51238e0a2854890c60d1d39447e24a84970e12026a88ed1151431446e4868f20a2171a2c6008a14a20f0cfc1c9510599da28821b8c70b06e1436e018802d0022003c00686750cf2436a6a5c817084a24923e2c7c51a9537f606d909486e3280486e83031136227c1b88603006200b4008800f001a44046fe43718022003400789df144a44141b88c42a20b01d4008800f001a23f44858a2d1d5e26ca880c011001e00343038605220d43762f4809a9d5f1234222841a9cc301d4016802f1c8f11541c243718022003c006833f06e212344d949f191fa310a1b8c0750022003c006833f066e26cc4fe835d887e106a03ac0730022003c03a800d06e2007c4a3893f148228c41ae89f121ba391c88e8857092a125c44c809a93e30d7450e8011001e00341b8801f127e28c44a38a41220a0cd41a583531d5e281438286ff221628544d48e6117810d76008800f001a0dc400f893f1462251c520910513e2406c512835d06963abc384870b0136227c4ef873722350d76008800f001a0dc400f9101142224fc51889471482441419a835d12461b744d486071212391c88e8495092e026c44e8c4313bd44767239105001e00440068371003e251c520835d124624fc51887090e161c8404d82fd098d391e008800f001a0dc400f893f1462251c52088df1c8e24da88dc011001e00341b8801f127e28c4882833506a62814382890b142a398446c511985fa0cba757c8df1d5e24da88bc3d91a254456016802b03be1a740a851138cf2350a888c5ad0b5e3542887c18f0316350a886c0dd0c6d442e008800f001a1cc43978a3711262882884c6071a414376882835d1241391e8828eaf06ba4374723510794921c3c4d451058022003c006837121ff43fc00f5103849e123c1d651018022003c0068371003e2394018802d0cae1bb487fc943145943c610a843306cd436e32a8a449f3f0acc4074e6191ca00c40168011001e0034306860513522914207c6e30cad0dc62078a1d21b628c47308a090022003c0068335128a0dc451688350e0a1bfc5128a15135238263988f9e881f382420788df21b628c449b83991402119c1dc8011001e003419a88e3006200bc3bd87e10fa627345ff89dea1b73984871440f9cc2282487c8011001e003419a90da86e339845048e090022003c006807300e22514516892121e20dc4207845e9cc33824008800f001a0cd47308a3121ba436e4448891111e220c4ef809b144a1cdc86d50dd91be0044007800d126e071423383991d5e125450083ef0136278438b90dd14293986008800f001a43947308011001e00347048c97123e248c4f28817108a20d41ae8a1d144a0f9c83489cc9cc33984008800f001a382419a86c3127228b437686dd142226a43039101144a43fc4228f1d143943fe008800f001a43fa880ce090022003c006883521ff24841b8835d13ca0fa469089e09cc30044007800d120623ec4838a37145a26cc41a8e60a1cf22047cb475791b21d5c31a4e09806200b4472800d0022003c7048dfd948a195c38e8dfca1b71c6438a8a1513523e7e3068e6b92122362704d0db11be439c87f8a311c123abc49b8891111e22d4735809a9d5f12342498eae9c13439c87f8a311f3e382263ec49318f93e7e490835d092643c2704d10111c600c4017877d143a43fc51890e7001e003400890db13ca01cc0388a2d1c120f5c1e089f9147a0cac1a9849308c6130a704ce090022003c006833513de279c0158021005e0d9c1b48213041a085406a80dd13f20cac87587e50fb60a2450689df046e13f4397878d0eba149c7cf5101a1fe28c4873800f001a004486d89e511be10944908a2d085a26cc2468e01126e131444781b9013543fe8738e090022003c00690db13ca0cd44718031005e24e451690ff139a0f5c880877d124228742128c66a203205c41a8a252202211450e5101842636ba87fc011001e003449c8a2d21ce38244718073005600bc19590eb0fca1f6c14487e1141a277c11b8a1d09fa1cbc3ae81cb0f12205c51b885f101e398417f82b6a1fb077c26450eb805600bc8744e0991c600ac01787af1c1228743e490eaa1f717fc2be50f9928228c287bc7c904261d7a87ac1c5037e107a873d0db1412237c4a08a3121e2439c4fa90f50e12026c70084a31d5d43d6016802b03aa43ce0e0814ea1e3237c877c9371122)))) (q (q (ReplayFast.packedGroup 6 0x27d433c8a45206228b44a2908314812806500868714212806006800f002241e45168681127228045245083839a1a044fa83e9210541e633a86ed20f1455e3a488971f3d45564498936a2a727148a8c0471ec617442af514f837604b23e5c7cb2281453608586b688d7057c23581b0a293082c018802b2291452e27e8dcaa29315d42bc85ff0fd1451e21d80d706dd43ae3f290eaa28b24ec00f50dd839a01d424990dd03860ec286ec1cd00ea124c1d78937060e43728a1c6c70c69420e34c9082a283084c6ea88d5185d44fe27887330ec144f64f38021067a0cec5f0506ba0d607324b6c5f7118118be31788d9016a079c4b650ed839a01d424e8937075e0c1c876513b8202119c1d85129893a24da882c6050cc5437e2f4880ca067250c00f4fef85f60cc277ac49321dd28063828a3091630fa40908c90841700c4008800f001a00bc5008a2d128628a41058011001e00345008a2d128628a44a28a411dea073449c8a31092623b4018802f21be1df43bd88b1126d2806008800f001a073403a8031005e40cc51291391452280442289cd0efa3d84882872d11b6277c48f89212276290489484451fde28144858789046e0ebc2338493125a28c289dd139145207344a08a310e12437c835c4a3094a026a7f7c4250022003400789cd039a12bc7e5844507d2279450289e106723fbc8355139839a01d4008800f001a251c49f8a41146223b424990ed0e161c1449b8307075e0edc1f4812ca26f0c1412f513583be130286fc8db039a01d4007893721be22440e1825f076d44a642f81cd11b61d0c512886d1bb628c288fc425088a37b45024fcb839a01d4016802f07c20e0a77ac1cd07ce1f848754ddb892624da500c845223d27f606d89e0886b07b40f1836684731d0c7e5420b8fa633b20e6cddb14020044007800d1dea07344fe8239141201d4016802f128a25041c18a2d146244a4502833f086a27d41f89031139a082c7ea89de886b28040e689fd001a003c0088239141225145169129140a0cfc4a08a311bb63bd421a8390a2670d0c30588d88ba317442f7512f89de2f72896c4fd1a52234c31c4ddb8022003c0068ddaa25301d4016802f2203112c1c24ddb940208e45048469136607344fe8075005a00bc1c2844b1bb543b638490ec886b043421a420b8c5601d4008800d11d21c1437f9101041618a446c872d11cd3dd6008800f001a19e421a4ef5847228241e38a009d8f23ac4734eb58c0e1b1c31b4d9982023dd2689c7db0f492886159842292c325f410c41cd839a3b1c518446f866e0eec6cc41cd801a004400781cd086b1c14524420b80ea01c4008800f001a1c2438586ff1dea026c4d48909121a28dc4d982b3093e108a0e6d12f1422280432d8d1313ea0cdc11c8a0907763ad434e8a0d1d8e28c48948433225a10d42378e67071e091451088e9226607344c4898b12c2082a899c011001e00342588947084e28a4891d123136544b619b83bb08e2044c1c84435a25e284433c8d1313ea3ad434e8a0d0c0a27bc4f3843521f62f1a7d4c20f1f5110d611c8a0914020eec19b912f142219e432d8d1313ea3ad434e8ec7146244a42198a0d0c0a27bc4f3820b12ba43ec4b74433886a3db2105c67913de00440078021001a082c2128437086628b44b284f91aa21b0c4915129941a00443d787c70f7a1f3450e8a21145223a444487410f463f0e384854a841719e41b4836701aa27bc4f380212252278c103820b00923f0a894c9ef004213bc2928d510ab6157c2d7912d009143ee294865e9f8725948888fc29eeb071c0a84eb586be08e468989f50cb644a41fa912f14220044007800d0cf218145048947128225145148a31145a43ec5068eb503aa437c899807300e224cc39091231ee944ce008800f001a24dc47491319a4a277a75ac02d0056003475a8150a1f700c401587e521f544be68989f504722824008800f001a18ac8188ddaa25300b4015800d02aa05640da8130a1c71cbc4ef4d138472282450083bb21c61b0c19b835f141201cc0388031005a0044007800d128e25044a28a29146228b4884892308be448c46e86571a262842891c7091c0243b2884c4251245438e008800f001a438c5089123221226a2891c00d001e00448718a110d0e036c31b86050df62922871c011001e003411c8a0921c626a488a8ddaa1c72804763912314613b1e11c90e29bb7251451643718d0a376a11cc37114620044007800d047227f473090e4942b20747634239847228041b88a310022003c0068a1522524392896c20f12c944ae439896ea20b00c401787af0f7e4412894c3370022003c00689cd225244ac2228011001e00344a78f17135227d44828c27206144ae50e80310022003c006802f0e5a1df44229124a2530f0419b83ff095e0044007800d0f92084c49c8a2d088a44a44d5893f14520dac1b3818b087a0b2c8618e93146d44a61e08337001a003c0088a2d0f9244a410989e700423d6c3af836b09aa1cd45f080d101aa40c44fa5129801a003c0088a2d102e248250ac371146224e450a5127890204241c8511f806200bc3f0877e942b08e4008800f001a28b42228a151e2e278288ac031005a1b8c885c6190cad434606d868713de00846908639031e16cc4d6c43d12b226b278bc011001e00344a7892313521b0c37691091421) (q (ReplayFast.packedGroup 6 0x2aa4552820f0dfe2a82107c7410d8628d404e89ed1d6a1b2455a8923084a0da41b7833d067608144a8877b12ce1f5c1078a809c5318ac046808901163c4c306839f0cea196c34f8a7d0cbe19840838def81b6154c3068c831a421b143648639099e442451a809d13da0da41b7833b13f23c425ebc08d0112022c789860d17ad27be8668d428063003446f88e511c6010402189a7144a205c376803113b638a478687a913be3bd43d989ef003e37bc32b8df1124527be01889db13de3bd2786c00d1c5200c43768a2511ca269c4918ef50ade195c6f8819f17a23c3277ac6ed124638a40188a2511ca1a6478b8657033e3bd278bc5cb0a3538a6006803113b61bb451288e5134e193c2768e2919822f4400f8d45146d38a637688e50ca6067c49140318dda289442788450062007a6f7c00d11be238c020804309da15bc3ae87a921c527be0068755115a1bb451288e50082024401e89a71246109416f8f0d13de33e45e88bed13ca08cc5208e29033e26cc6f7865720f615bc14689cc9e1b0b7c47288571c42144432786570d363bd61b980f89cc302c45f04e5f8b7a167a714c2d7066137be4728653084a0cd4067837313ca0f4c1b44bf1832a05e2518c5170cad2896376891e9423209c61649a9859e0ada4a7c00d144a1154048894f13520fb419782d9124126a6006894f144a115404889a7192e24844f782d90b9a0cbc03e8857034208a41c3494f88aa248c0068455129e132c4d38bf11eb228944908c7f0b9a215c16e838703be1bb407d494f801a11544d38bf11eb228dc51883e1147a248463f8a1113b628e4398848d13660cfc485894f0dda26a46138a4497e300344d380771c26325a518c455098e1c8464b4a2588aa28944268920944b11545128922945306642634a25801a28941f689a719d626a422a8e15148a181c49089ef1982211451b81a113b608bc4848731189e0e12512c9a708aa289419583291242003466088451c523ac2512c00d08aa32a42654a1d87823602508c00d134e1bcc6609124941b24fc51c4a098e9223c43d64a058e9223a43d649ef906a007c4f7800d134e210c7094a0191de1eb24fec00d1e1927e627f84f717e127d63a488810f4d163661f852f0b1a135a4f7c943128e28b464b8a40841717fc3ec857680eb30b45308074839b08fc7bf8788836b042c330409b842201d61048bdc80e3181431c8213005613dc1b5836f11aa0cf4887875f12a20b2c4b34031801a269c4a18947145a4064520402f87ce121c72f402d801a010401f8335066e0ce451e89b311da37aa015c20d06760daa010c49300230f9c1d6400f821a04ea006c00d001e00440e6802d005e28c489c89411452290401083e721d50086007800d002200b401589f90cb627340108ed522910086007800d002201c40178a311282290473089e50416287401589df13ea0f5c60b82131f6e16d401689f913de008434b869d1422278406d84f706d60dbc89e910f059634b2015c1cd11e227e40178a31005a01c41058a1d00ea00c40158011001e003489c8941145229042ff87d91cc215dc2be89e50a7e1a5c5088605036a223444087a101362894248873112060edc46c81bb067229544d941b5801e00340088071005e28c44a08a411cc227940169139145217fc1058a1d1c6623041958817106a27348348a24805f07344768011001e003489c802f14523bd4520402d805a2824017c1cd128227f4017402d801a00440078071041628740e68e6113ca00b41dc83e907ce27844e68213223e3c5a016c02d00e240c40da49fd91da28c20dac011001a003c4f0820b143a01c473089e513f200b452291151352183489c8a29036a237486e8a310dda3c5c482891f088a20d45028a2513cf0ce478e41b580e20034008800f005a29143768dee805b28344fc89f5039a0044007800d0c0a00b44789130805b082c50e8011001e00344fc84fd0c0a01c44fa81cd005a18e40178a411cc20fa44fe89e4805f44e40178a28805b44e4514802d141200be4a08a310e1241ac877402d8022003c006820b143a27e427e860500e227d473089e5005a40444f0402d801e003400880711cc2279489c8a29005a00ac0ef814f020200bc0da89cc805f0734015802f06560a241d484c8836b082c50e87c713f213f43028071121e27d44f3802104260f5c7ad913f185e1f2c46688d50e6a035406e89530eae27242db8da10da901c6008800f001a28b40388945141101ce06d87ca80e300340078011145a4474008800f001a28040e688ed001a003c0088a2d041628747e589e500e20ee41f389cd042630c48914071839a124c47689f90cb601d40398071001a0ec48768463098a40d40da812c93f30034008800f14920044007800d13f2280689c801e93f307340158011001e00340178a0114823dd44fc83e706560a241278fad0e06026a7d6c1cd11e601d4248812907613dd6008800d001e00ac0e68a01148240a44f0820b143a1f241ef8705146224e47ba8a2d0d161a447308a11141a279406d91409eeb0044006800f00560734520902913c20f7c1058a1d0f9200b449c8a2d1cc240b44f28a110426036c1b5836f11aa235c19c875f05964342500c70521f127d60e68011001e003433a8a0113ea41e45248fad07d228244a28941145a28c47ba9030a0f30044007800d1402) (ReplayFast.packedGroup 6 0x314452c89a6841f1f5c5dc409d9a5e20ec556884515622a848c580890116023437f8f13102e40bc33a8a991aae1a7454a860d0152029c2ab865f1ffa040404e83b9186a361c641814f15122a44542837d062102760808425146a02a4053809d011602244f6808d1b7e3f0410780cf01aa03740a785b91a562a047988a8d088a36f22dcd1110b021b1427c85b8954334bc8c580890116023437f8f130c1a40bc5548aa1154a21145588d19152a1a5c34e8d57953238a46df8a8495432aa48c580890116023437f8f130c1a40bc33a8aa10d2e374a550caa923160224045808d0dfe3c4c306902f0cea2a8434e8dd295432a64554872f0eaa36b48c580890116023437f8f130c1a02b43828d2f102e40bc33a8803014e29f434f8aa1150a1d746168d5d0cbe13b410280af1512148c6ab88ed069615dc3f488e707c63faa8c7c383017e37ba88dc4e50a994256272855084fb0edc13e83b09b8f20d448f4d9f819e3ad26cec3392129362e40e875e9ac7022c044808d0d8e355637f8f129a3319f46924d1782ee1b0261bc0ad0156205c40e8d1897ab137c78b480397aa2ad44018ab9127e2ac461b87410e86367a61bc803157224fc558902f17aa2ad4552839f123e205c41a80af0e5a02b405580a70ebe1d8c3d787b30f8e13b44648aa9152a1e7c105480397aa2ad446d872d01160224036808d00de30dc55889471522462c68b839f1246247c64b86ff088a215c4018fc11e262a3449b8d8b2235345e61b8ab12316251c5488bd5156a236c0458089011a1d046e38743155224dc556839f0dfe345c2498c971e262a247e0860d066e310a61bcbd5156a30dc4228d2f873e247a61bcc3715522f5455a8d631aae2a941cf891f102e40bc0578c2c986f02ac0568889118e205c037874b0e822f5455a8d57186e1f6428d8a95154a0e7c6b188e10e5a34bc3278d549a5f2a943968d9c97ab02b4055806d00de243c49c8ab917aa1d243a0885b128634bc558518992862ac25eacaa912722ae44a28a91205e462c8c48a7d0d321a7454c8a95231614b43028bd5205d462e3828a9ca31340bc33a80ab0152022c044808d23122a5434b8a990c0a462c544849309920f8437f8fc11e2646363638d20a31740bc34b8a990c0a19d46ae518991b61cb43de852d0f0e217c49b84931c3a2a226c5c3370672362c54451879cba097221bc43706d1461633c9104934f239c30e89a69f9b0cec7e6434992a60d228c1c15902ae02fc09847ab91b61eaa8c0c3df008e04f26eac3d71ba945fe47888e6a2fb03d4329517b8ec223541b550a98af642a42be5179907a143440685e709d545de243917503262f3a8bac3e1070145ce19588c2a19b1f5c866517188b22f428b7c44b069a106a8aac8e922a945b640c87f6a00b2efc802516b876644dc1d85169834233cc8b3c01b01f5459615a8812a2bb0e0c1bf819f22b9458e1a6837f22c3111c224807ca2bf0d3c3a3838306fe1de43bd819f0b96457616f807c97cf1d4440282dd17ce30e28adc35906b628f28acc8df083a108c0d182d100f9433e805865f0cca21dc469860f0c22433a8a4c7470ef945063138625147944f62e681a300f93d1e3098f46a27306440bd4e8f8bfe1f6454488ef0a823a3c8a091392292147c2e591590e0644f28acc88d0f560be4462514995121f642a086910bfe3a3c89c914911de185c62581c30e0643bc6808a3d017e194a8a4d14115121f642a085ff1d1e44e42e48cef0dde312c03e81c30e0643bc18e8ce8a2831f643a08fd318aa223489ec70721dd44e6477801d09be3acc3d4888d1f3544c61a288d8a25b448c3798e13198244962268920a247248c48f844f1981447e5e8845d1245447632b8775070944563ed910984a21e924b8c82b12e143e644f8495126d43be54480150026005c51e50ed8656232a875c6d92055438e86e8b4d12822ea286ec93921a325145a74ee186a21d2446f834f1c460d2c1a68ee10b82136c27087a30f5a09746e090cd8fb62172862c6832259430607a8380a16b17fc39550b18052009c3b250afa2660d044a8509980d2275441747598eb2427a842c0ef01ee05ea841c619218941e60658ebaa0d729f400a80170026278281fc57d216a15e207ec0c501f940d64308b06a0632ddc7ea8b2ca03315bc679406b80da01ac249849d08bd19a640a88e709ce031431f86bb0cd218a27f5c383018a37ba68ecd631a393f2e2678fea801b00348574fad801a42c27cdc00d207d3dd6006908498ff003463f4f69801a43027acc00d1eb133e60068cf89eab003484c426b801a09aa642c00d19093cbe0068f9a98ef003463b4f0d801a3da277ac00d1ea93bbe0068eee9dcf00347974ee5801a3b9a048c00d01213b660068ee4811f0034047403f801a00fa049c00d0125010600680409cb3003476c4043801a010a711c00d1c4532a60068ca89c2b003470a4855801a2152709c00d1c2530e60068c3899cb00346724e0d801a39626f7c00d1c1934260068d0899eb003467a4cc1801a330263cc00d18f133ee0068cfa98cb00346324ceb801a33aa5f7c00d17dd30960068c2480fb003403e4beb801a2faa5e8c00d17a12fb60068bec9a570fcc6de4aa1a05e181433c808b0112023434e8a7d1a561b0c37f86611e26041c6f7865e841f350c30286390b66133c276852d09fa))) (q (q (ReplayFast.packedGroup 6 0x45728e7d0b9239b23541c951cb91b623748cf516180d645828e4c2db034611828e3c2df05ba0e1a758c0f107de3ac28e2c06b17a2203a7dac06b002e3ed2779c06b11e20ecc3d48ef30f49470e4a189451695470605f812a97f307145fc51bf91be238c3d48eb3237b0c1c12e51bb8ca6195c34b851aa37301ac37586ef00f946de8db8ba911fe2e2a8dbc8fb120a2e228dacba511f62e9a8d9c813101a0c0c15b51b180d600540098017136546b640691ad102146be03588831db2204449b91ad8ea246ae18082b6a35301ac88f891ea34f25045a451a592822c9a8d1c06b127227f458551a180d62114715826aa33f01ac28a8fab0eee1dec75485cd05ba01f285cc241217146763bb877f0afa1d1c027822ca337177c270859ea33300742cc82b8988f1f746235197824e0eda8cac21d1dd5464e00d812ca32306640f0518b92722c2a8c4c7d30f4945e63ea87a49dc71f94771516d879a2bd28b2c33f121a309a8a7c7e51195453624b84951f81445619484caa2231cc469451039d8a2c1a861c06b1186230419485fd1c2631944924125824a023a1cbc479067e0e5a859c117011d42be166832ca14701ac39381dd1c1a231a84dc24f19fd4246126828ea0e3096c3d250358bca320a817c2db08352f9e035859d0b2e05c40bb807d17ce0242816c75d122618d280ec52d0f6a32ea809caf7067e2bd27bac06b00263dd26f3c72f1bcd3f16584903516093e4628e85ce9f0f093c1d74f45833e119279fc4a31e77226c49b4f3180d6005400b801314593c9e2a88f0d8af215ec2e1851e9de707046094ee9809e0a4a771c04f05213b261838c7d80d631f2737c90d1cdd3aae1ea90129d4b20648514dd38e9e374a036c3c500d93a7e3f88ec89bd30efc6f44a118f6228426b1c8212185228e1ab8d628f5701ac0c9807c8f4f1eac3d348a19142026445145358c1a14d2737c607203938a646a90ae8137009c04d49f9804e27e26fec7bf1ac9379601d90b29bbf00e479d4dd38b1e45e26e7c3391bf9022626f80889b7f238c7554dbd943e3d126dcc73122d919ee33d914c9b63211c8384c778c2e31da530c7b714c136b64848f3e9b5317a47714d978fa23bca52ec8ef14b936563db8fc49b0f223488a4d8191de3e1a6b8c74d1dd1358e4798ea49aaf1d448b24a05912628126aac3e72205351e345902c9a670d4c84d4d2f8e8a3c9a695c2ff1f212f563b58bd4935307d44d44d27818e424268ec06b002a004c00b89de948301ac00a8013002e290266cccd9195d3356063914e995f01ac0098017002a388a641c06b195d31f600a8f0c98a3145432b4c3d87c2124c1d74c3788f2328a61ac019044637ba5ebc3bb1b012ee61ac88e6957323ac55ac61711cd2ac6068836a89cf139c2cf4aad869623cc09083e5076503e600c80f895530ce46214aa581ea0fc41c14aa191d2239a54ec1fd04b92a660fa822e952b112c4934a918d36194a546c2b5101d2a2612583ae950b006407f466b88d219aa540c3f10d3603d47464a7d8426428251ac883091a24da4f6c01903e637ba4d3ce6f0c69200e19b839281171cd404546b7892633fa334c8e911123352314c4ed0eb916e600d80f8814f1cbc3c4408d85260a440f982328117078c3af40898a1e3a7a035c0a7153201ac55a808b0112023481786750d321a2c34b8a7d153a2a5449c894512862ae45488ab10dfe3c4c3068d5d1a4a2a24554836391da31f2053c06b156a029c69340ad8d9e13e431a40ab878e0e52054c0cf02020542053c06b156a4624056918b014e40bc34e8a950cea02a40558aa90fa62a9427e8d50815702a405680a7205e1a7454a918b0cea01ac55a85b9015502b60358d63156902ae05580ad118e205c3028e07154a20cc3b88aad11fa27c431b891b066a033c1b184251bbd16e6053902f0d3a2a548c5852d01521ebc42f8d970f0d02a68c580a7205e1a7454a80ad015636a446440a78c5601ac55a80ab014e196c817869f128624e45588ab901522aa41d2c7d9111238ca054ca7d00d62ad449c8ab912862ac4053862b205e196c34f867b0116022404680a90f5e1f7c6ca87e5154a2a0461b8c2d0eba298410484f709fe351c75a8d54815301ac55a8943156224e455c80ab0c5640bc053865b0d3e25145488e3311062ab447e80ad1196205c0548d63126a3794263439f87ce3892188c223070902be2768776814f01ac55a918b1a4d027607d838480df0814616406d88e63002035d02f0cea34bc0358ab900da0ee461e8a7d0d261a7434c8a9d152a2a6440b80a9014e1adc080814f019e43146b88aa480db01b40358ab91ae234ba036c39f00d6248c55c8db9073e01ac4918425157234bc817806d088a34ca036caa5151a37b449f80af106a2ac2035c39f1246462c044808b011a1bfc789860d0e0a34bc40b902f10062a84474806f00d60ee461a8c3d1b0e320c5448a7d15222a1434c83db06962a0447382531c4a317c49a81190f5a138c314406b954a347433a865f0a4601ac6d88aac80d723a4401808b00da45544498a05046e0274035849d04b20e741d282531f2208bc3348382813b119c0458089011a2a246e7838f066e3f02037caa111d234bc8c580890116023437f8f130c1a40bc33a880300de211441d8ab10b46027434c8a7d128e2a445eb8f271aba198454481010926) (ReplayFast.packedGroup 6 0x6ec21152e98376031c09852e797361b1c5c152e580f201ec23152e38fbe3312970c67925bf1bec5bf52dd88ea11dc5e352db84520fb41c350438f721e1a67dd04319f5446e47087410ce6179488d52d9847e21c43c452d583be0fbc96a84cb06464b5e383870324f54b561f7869303be48cc22885fd20ce44f4383870324f60c8c264927d118d49ee00a927aa5a7170c2e4872aa5a30c7c967c48f09914b3619587db052149b648f926d124544061a69100a59718648418d0d0d813cbe37186191e5e247c41d8c7f032a067c84186c11a1a195a936cc971f5a2d3c425926ca593231c46082f7059a1f8419652c79aa218d43038b72a58b01f49199238a587086c84852c18b9248ca95fc7e123a14af634b92aca577239c1a7835100854ae64718382a5271d041269292a56f1d043d187ad0fae097295ac749112632c24d8c225070d121604389b109091a3e07a868ea5671eb43d387410fdd4ac63a087d70f493c660ae8f18a493150492452af8e321c5c63e52ad8e821f548cf52ab86aa023a954c121254f0fa41d652a5912224da951c24f07594a863ee853b17994a7e3ee91e4a4ef49dc32b529d9b9e2b3a8f2c89d23c94a6e4a3801ea53304741d64d139112344a94bc54700854a563438683158949f693c927c841f1d0410752938fae1ea2948c5470f594a3e395928d8e061802945c48708393f8e7f18924a513094c1f387db25054a1e6328924a50b312c093924ea5073bcc1cf528192862e9a93fc2fb118d49f60e285e9061249ee0098017147149e62f481c50612005293bc4ed1a8949d62488c8306960f842478f75076549ce44b88951ee949c6445888d1ee949be5a7926d928e2e9a935c0cf027949a646488c105b20cb24bec97d12cd499e1a583e31c4949962a385490026010a931c19b03c1498600b8013002a292292fc34b07c648da92ec9451735496e12d870918f949663e78aeaa4af2574026525583420b742e6807ca4a7068407d45d18abe17442b1433185220a3c16a83309f0f0d2c1f18f86a4a301f428b864ea49f1d343a5803e9bdf37bc07d8077045d37361ef8dcca49b1e9412d8cd8a4970b5419752498fba1e9a923c5d90a95491634c91b90ca5490e1118382a483227444f8f74a47f0fcc0ef8152a2570d441a78a38840320444068201056d21d643a912aa47b1f6c876523b9c0224dc4478f74a47303c41c0523784a623c41d94f33869623cc5568f331c161c0c64152358d8e1ab2919c45308a201f2918c8e1102a48be5368d2aa45b189431389dea457113472a5229a44e2b0c1e38abea44f0f741e68b10a13b427439552259216242459752119a124844490891f24471bd47d642bb85a20aea910c8e10c36187428a8a49243f08743bd521d8dde383290dc21b06fd4866491891f2423212c7d64f298f4a3ca43d451f584461df2664c617199247d45bf4cc98c2e33245be861d0c36292490c894316f6483e9088891241d486630b8cc9242f2df490ac9451681484e0288574a3e70ac400a4cc98c2e332467c8b41128e2dec6c9c8351449332630b861916e63324596890d0c062de46c98b7b1a121bb448f884510962dd47d6873123e5364e30b91f516fe187430d8a4911ca23844a38b410dda247c491881708b231fc5ba87310f8648442f4870b002a364c775521191ba24dc0e28709092a0052905c7ad0f4a1f542a551ff84b2092c3f64eeda3fe116c22e8eeca3ff23941c2920b0c8631fc4934cc98c2e47fc5bd894712862d046648b7ca3ff185c8fa8b7f0c3a186c52488dd242247fc5be52119c0225145a0848d126e483e447870b0029483621081bd02f5482e47280f707094826221844100f9481e4939205889e113403e52039246247c2278c7ea40316045f24eed91c201f463f8eeca3ff448c68491fd889a38526bbc37f1aee0e128fdd085070947e624383aea3ef2b941ed8b40a3eb185c49c893f12822df45bd8c79168147ce7878afea3e324dc18185e9002547be4428887002547b68f6874f0ea227328f6c80d10260c0c4428fb4952303a454851eba3d62ba43df8b8ca3d71ecc3e48aeaa2e32e4c3e48af080d701ac8b8513d80d644f28acc06b22b14576035915ca2c701ac8b1511f80d6447a896c06b2259448e0359122a2bf01ac8af49fd80d627f2006c06b00193eb60358fac9f3701ac7cd4c7f80d631fa7b4c06b1ed13d660358f5899f301ac67c501b80d6406a7aac06b1ea909ae035826a990b01ac6424f2f80d63cba77ac06b1de93bbe0358eee9dcf01ac7734ee580d63b9276cc06b1db100560358014802701ac009401780d6005a70ac06b1c29215603588549c3301ac70c4e1380d6384a61cc06b187133960358ce49c1b01ac7064df180d637c2684c06b1a1133d60358cf4998301ac6604c7980d631e267dc06b19f531960358c6499d701ac6754bef80d62fba615c06b185530860358c20984b01ac612405180d60142029c06b00a5304e0358c1280fb01ac03e4beb80d62faa5e8c06b17a12fb60358beca3d31ecc10a8c2d05960d9a8f3c7d91116479629f87a6a3c71cbc3d9875ca3c320d440851df80d61b94370807c8d1f185c3478654a3bb239430d861d0706086c01f51db8cfa36aa6c5c7311b15476616d8232a3af0b741c251d5926e3b241db51d38b96173432b51d180d608a4852877b0b96)) (q (ReplayFast.packedGroup 6 0x4b6a9a7c6dd26954c7e1a5931ea69b1a1c33c8ac8a67f470c5a68947174949fe19f8c42a4fb0f949bd51ad86964dca872c1c1037a023c1ab80cc9fe32ce45918b9b1faa2bc27e8d233070135ee184927e883305e436c8418952302642564a158e5a1eb46fa441982f21b7420c46bb927e25045a5441982f233bc98586ff038a4d349c744178c0a19e431a4179942a35ec0bc8767082e3f44226844f082201f42de8812882f071450a81790ece4cec9b181790ece35ec50a89351266106440786bb082e04da209d161070905e66bd90e50c3205e4493844d089e104c7f8807c82f31bfc9b290e50c3235ec50a8179061212248d68419200e15bc2b68a910ca603b484e50e59af628540bc898f038a345c8d68419126a49f42f4801721ca4cfc4098411124d1066406881111c2106436051ad86122efc0484d7b923e35ec0e28a150ece4cec9a05005a71646b428c4d7b923e4d3c50a83091af640142b686ff123e4d3617d830926994dde58d83cd159946b603d91b29af70c24686cf012359285648f8179142a1dcc6bd8d0d269f07149a0c6ff26c5343604c830105f64d046868d170d82024420981710a1a4d3a68bc6271a2d400e4a28f309af7247c37f934b142a400c28b85150c32143c37f9387038a1dcc0bc84ed0f5e1f843e99377095a0c2417d80911af61bec9b688c70ca61c9c06780e907f2132c212938316c22dfc33e89f29af748cc1a88d7aa737417403e539992722e845be8b9b262e2d7a4f9cb6115e62e745bf89f315ad4e5e5d08b231736378457850038dfe07149bb84ad05f60c2450a84ed26961ebc3ef87d30df6231c2f59003272b24e49ca50039b96400a9cacb6f16fa2e6c5288b5ea7271cdc85d53918fa64d2a801cb61173a400c5bf53778dfe4ddc9c3538f8dfa005a9c6c67d0cf22d426e5cdcb16e14e2e2de84db0a3140c658b903115c94e269198384a70f247c9b7534f85c201f26e5cb610cee2dfa4f9c52d1b95008e01189f2a5eb02642534a15a69e071497a92cb0826249c50a8489091a4d8a50ad34f25ea05e496581770826249c0e284ed142a438a85dc24121754e16436892c942b1ebc24f8713002e28529bccd0d09b6024a97ac91f0dfe4de497a537b86960e0a9bcd34f038a1bfc9bc84ad06120bec9b6937aa70724e459c8b2316160cfc9c0c3c106d14dfe5918b0b16fa37a456a537d964a0f04586537b8c324b2c9958652a6f34dbc37f9377838a123c9b15375972a2dfc5b08b9d0a5a32ea9b9c3e114f14dc699592ca8acf159c9b5536f8dfe438a9b6c723118d4dae26c854aa0d320748345369974221b45cd535b87e20e029a7c91f269e05e49ad53678026007a9add35b26cb07149b1c6fd26c349ec49c8f30a6bf28b449c8a38a6bb28dc4ed8d45003d4d6e0e284ed0f5e1c4c00b8013142b3cc451b8a1513b54d6659f83c716294d5e1a58cdaa6ab18943138092a69f247c9a75353a6a6241c4818b34a6a72cec4858ba2a69f4d3c37f92f589da4a0497a532b81824caa76ecedd1672242c5d05351867e1814621534f85f60c2498588c6a68318943138090a6632d6c3418b6aa61715b42e185209fcb170c4634ccd80f201ec23041798dfa071400a8ccd02f23f949658413124e1bf40e2930a82f31bf47f281c5002a0c0418481790e8e1dcc40793411a1a4b2c9988195124e005418482fb0dfe1c8c9a6c8c726974d2c940c93925014d2e98c8ba8a693077403e53418c320064965932b0ca54ce640d9341172505e60bc8ccd8ea24cea0bcc0951fca186400e8019259605e49958079199a146a7f2c6fd1fca4ce43a38773268e071400a534786b20c149a2c2af04054d0e24f84a100294ce67f286fd003a147c4c7851d00f201ec2e1856f0ae24ce29a0cba110322e9299cc1c5002a126424f8489055e320c1ac801921c62a5407f933f040608d414393390262055484e53398c3e4ce299fc8e12673249c20986c0a6672e545d18d45174d4c5654a90e2a6170054244849f21c54c0e98193149fcb007400c930b11c21d9c28f898f00f23f92985c6fd266615b42b7930b0ee64ce4686933b0e02005299ecebf120e2ce299dc3090602203a99cd331038a005464183010406239436081910e554c2e37e93330ace0074276851f131e071403c9331003200540bc8309101a1bfc36088dd1ae2247c6fa82050f5e4c2a98ad31517514cde5c9933592722e52970d2e116e14cce00e851d0a321d1c3b980790b7a4cc60e28019002a320c0bc83010d822394101532f894a128c00a532d86aa4c7c07b821f00f94cae0c981788c932dfc5ce864916c133362b7865295530ce466648fd91fa2aa2994c90b15514c9e0aa8157033203fa992cb6d0c0a2dea991cb6b0e6e2da2990c8610e6e37f298fd233263b0f841bf531b965a18145955319927e2e9298bc52d0cd94c5647d890317414c4e1f790c0a623207487b530f9d962ea2986cb8f10da2e32985d30b12721d845c9530b8ec22e52984cb9317362bc46f18b0aa60f2e640e58b9ea60b2e642968b5c9beb37d45c7873717194c0e47d88fd17454c061bf838507e203ea97fc7310ec14bf63e28ae2a5f72d045a58b3d168e26845a452f9866e0e3a97bcb0b12862c2297acba5174235145c9456b8ad64bce2e18518a5e30ee41e083b321dd4bbe4778672a5db2f2c1c752eb8382) (ReplayFast.packedGroup 6 0x2a5468b941b0a3e169c37d8701283e14743f2930b0dfe18bc03c834d26de42d421f81df083603ec37e8387097e231c18188aa8c5f0ffc35087f11aae47b452289df13b600cc4cc89a5145a28e4524872f11f6105c33c86050ec21b4431c821112ce01a469688d9138218bc2c68e28a83f27cc54a93cc8e2b0abc3898714a8371dcc4f98a9528363d849e65345a68a005238ac7150029506e4f9817926f22a54a0d87730fbe146403c86ff1a2e0274871541d96b219f45bb409d869a10fc849809ca83727cc54a817926f2345ca0c87ed1be64dba454cd57012620349f788a8a8331dcc1a687e30a264584209841b193e05c43d5939d055a0aa44e68a3713be007c9908a3ca6f30d342de898f22c21dcc20d8c9f082605dc3d582ad05524de2a0bc0910126023c8a2541584b60ebaa09d3d322d5219e433878ea7332b646b28af4a15f2d2458f8b9707862bb24f9c9f30dba27cc85786ff26961b643ef8cf2a1d7148c336503997362df45af8d831741401608e8f7493e7247c37f90af0f5e401438093cd0fbe1f4c3f09039273213b430c90eb272627cc49c941127914ef60868f2aa7272e8c5ce8af316c22c949c98b7ea7331bec3d786ff200a42bc9e687df0fa61f8481c939526c140e637d9038a71f2d341ed8af0a0731bfc85793cd200a4ef428b86190fa61f843ef877309da1ebc9c789f3a73227ca0a2c3af028a0eda4f9cb3b17522bcc5b08b7f161a10b419c83d70cfa0da481c89f2a7ab4f54344868116a5504634c917ca77b42bc9e687df0a32170c37f87d30e0240143b9876702f24ef49ca88fd96762e8c5d48b9d1f1e23f458653bda77a1bf4871834b07c2503c19188c71d923bac9e983aca81f31f47ba83aca8033e3c31c53bd869649f434f93bca6e317942a650eba6e243aa9f1c0c7007d4d865ce8af3164a09049b04f8d9f1a2cea9b0cba3173a1cdc32451efa8022cd27b1cf6315ad3e3e7c78b70a00b42bc3b390050a2e1bfc9e681790e02186486f90e323de203c9f1936120ba0b4419493df8e4e131a9b0c2b727be0c8c9b68652a3df221c9b05005a15e4f343ef87672716401440691ef102550360799244a1bf166c86f540b86360b82796c33f07963cb2a04d1f30405501e58683d3169d50161a583e306fd500e1b48b0ca8032ca45998b2d13422cda9ffcb771aba2b3a982cb5d15a62c849828e1aa7fb4d345b18681158d0a86205840905da0a829a4c90126913a1e0ca8e86a7f72cb458b8b4108d240c29fccb131a4a2c72514c19f145125f64a28b3e842f25f410b53f7969611a459053f59bea404c46c4caf995e35c471153f3822237929e9c0bf007d42be9e990aea7e30fb41c153ef901a0c0c40953ed87820f6455f514580263cc400a914524f54e06590938116114fae0098f311a3a00544ed801f104e478a9f4cb7d16de2c2c3c58ad4a5570d5c95550afa15e4f329f3c22506fd4f8649d8b20a79b1bfc9a553bf913e3a129dec383070a333425e872aa15f4f3485793c31b8d4eae5938473161d42be9e690af11c2186428f898f00f6203440991b323df221438091f2a15f4ef49f090af1fb6401c2b791af83ae42d2857d3e1279a42bc9d587e5065601e42de851d0d8246bc766865323de4db29a4c42d081542be85793cd2692221c4429360a6934f346b4856d0ade4f849df8511216a41749a453e58ce602fc72c53e38ea247cc40753bf8a3e263c03d880d10221d449df82b6a7c342bc87153df80fa0adc0768090a35f4cac3604d69a00e1fac4408d68a15f4f3444181790e2646bc2b690af126e4174463871511b60c8c4078015056d42be8d787e50ada4f3444193df11b6203c46382f7215d4f7e0bc93cd110624da8d7d3cd1106401c28d880d00f201ec46d91aea7bb2df45cd8d2516bd404e6fc9012a7b7239446e83b7075e0f9483c53d987620ebc01f82551ee94f5e23c8b14a65706fc99553cda79a4f4e9e1891e84f31e4c3f583e3270609e41d6479391e2239c3c983b6a79b1bfc3d793cd0ade15b43ec87e50df64ef49a984ed261e438c39581c703be37d449c8b39172628ac5398ab317362e845788b7d15aa21b41ef8681219e1d84053892d0a5e14c4134847d1bbe3ecc0a053cd8dfe1bec27687af0a36170c9e987db1bea4c3c871832b279a231a9eacac90cfa2b129e9c7010fd6438c9b193d1911a4efa9e7cb3908f22c8a9e6c85f12724f2e5af8b9b17a62df29e4cb3916462df456a833f08f23be460053c796362c7c77b8ec4a78b084c58553c38dc633ba9e0c891277f0c8c46353bd8db233ba7f8cb3915e22c8c5a683cb08d23fc29ddc21325fd4ee62348b4490c74ee44338863172d4ee65cc886d173d4ea61a693a8a76f0c0417d82e0a76b2c6c1e08b02a7670d4c8bf53b1928a2d129d7c2ad10254eb65b88b7f269a35429d5c7e10fca146a7b9cf7316e94ea61ac8230a74f220c4074413869a104a80cc2411c89191e3239018953b1d9c4748c1b0fae2fdc4498567153a1eb29d2c3cb17fd4e8e4738ec306a2023a20cc8ed18dd05e637f841902f21b749a581c50dfa1c7c6bd8016a69f1b7c03e441982f21b640bc841919e61f7c37f934ea7432dbc3028b7ca73f237c1a783511cb14e761c2837f07ca03ea9c7d31f21c54e1e0d081a307092a4604b8a90a7070f8c9bd5373965a04345605365a466))))) (q (q (q (ReplayFast.packedGroup 6 0x247c20a46bb8d7649ba387c941167a2cfc5a08a51168d1af657e821315c5105604e84db0c4a1b040b88fdb02f24f3437f90e326c60c8c14393d10b861c9c90484c6850f1c3c37f86fb26c64f3487183230f5e0a1c98588c710be1054282939526e910569e6936321c60c8c20a817900fa148490485bd0fca1af2143c70f0dfe4d8c9e690e3064605e4283850b0fd601f490485bd050e130a387c6ff0ee6143403e85bda1c64d8c90485bc8d7f458420d46bda752106a2dec2a52815159e5d983c707962b7a25fc67d1681105615283031fca01f213cc6251fb6437c9f7801681ff1d9c473409d897e05e44f980ff013a1af42b382790b7a345c3608fdb01221054408891f11064d8a2dec5bd131e0034904936e84f305e44f980ff013a1af43b3891f0dfe09e487185bd24111af649283f50d7a345c7ed809126811af61fa86bf083a107c1ad82b31016023c5fd93628acf355c35f824887eb0d6472642798d821054409424986b209e204ec91f13e603fc7ab86c102e23f6c25f82490dfe0fd41ac8567013a05e43d790e30dfa1bec00a82af0646106c220807d0b86231c42f86bd0fca4dd449c90388d7b13b43d7930912724c3a317c10d1005159e12487670ee60fd425f86ff13e603fc1ac88e702f23d5c3608fdb0ace0aa420d82d70df623d4317856b8bb617a4463456782e20d6403e85c31c51147619b911687eb03fc4f98f571a2e3f6c04886ff123e4d8a124c9f302f2092460d915707ea159c28e8359056a00540ba84228acf1f643ed8d688a3b092428e874901fe27cc0bc85670ad61d2446f8795124e48ac406844f0b7a01f22b5ca0d06b6239a2b3c249269614760bc915487eb247c07f824913e6455c3a493b327221c3c54e424981fe15ac4f983f50fb2401c7ed87af013a1f6c68b82490a3601ec11a86bc849313b412443f58ad627cc28e92cb02ea05dc2b383f48e2717942f487ac8acf13b4474870f0e26159c9ae874d002a227c657451d8ad603fc4f9809d09da147c28e898f00f61f7468b8fdb046a4d7435ec6fd06b21d349a2825784ae00522b8c2a9040515ae3e984bf8dfe0fd648f934a81ff247c07f424993ca276c4e693bb146d03fe30c80ff131e189c4f986ff0492355c9af424993e603fc1fa82490c32147c03d809d0a3a1f9411a930b1bea12fc380856a8adf4f14578456b91ca238471444bf8c3214743f2862709da1ebc4f289db1ae62732124c3f50c3203fc4c7862711c227cc0bc87e90dfe505c45488a10e021bf48a284bf055e0924141830a87eb247c07f86190a3a1f649e640ff8c4e03fc3e9891f21fe1af407fc0ff0ade187c33a86270c060fd450c922d1a4a29221fac9f30ee603fc2b786190ad61c043f640ff8c4e187c30c88e511ba180c04e817909da15c43eb87d500aa146403c80ff0e2a29144f28041143200fc524867707e91c562b886bd923e1f4c4f981792696239438a86bd084515c63b986270c3e1864301857113c2291450c922d14922a5633b8d2493c327cc30c87010a32170c3f6c8e511c238a44f987010fda1bf425fc8e511c212fa325d3f9162d15c630c861f0c4e180c276864b0ae2291452480cf0cf218e22b8c7e30ae2187c31388e511ba180c04e817909da192c52289e5008200fc524867907eb0edc31c80db13c205440ef83f5264d192e47289f302f21bf438086bd1822005213cc2b5084502764f98179069a027413c85c90c9a477c8b08e5308250de61a6843f262509e604e861906f215bc4f9864b1d4a146c2e1807b200e3f6c68b8a95069a05e4a08868b1d7609e48c086ff26961f6c9bc822f14f20e1421f83faa6f31bfc37e801527a2438a98acb45103a2d228c0c179013a18644f983790ade192c752834d0d1650448038d171d7609e454a87eb0dfe460410d93f121c5460650c89e113be28f45248e1f821a387a752c7730f27145c2094379813a186432980ef01ee033c8be89f3152a0d340bc931506f23a943ec87db200e146c7ed86fb0b863aec3c99379143227844e68a49147a4f540869180a6f31bf4a10801506464272752c17913e6027454a83790c32194c98a80ef1d4a401c3f78fdb0dfe1bf49bc8a0d941a007a9bcc34d0e9a086c12693449d4b1864329931501de03dc1a684ed0a22458403e841b055a0aa49ae43798c32194c98a80ef22fa4de475290070fd6014c7ed86fb0dfa0de450c809113c2277c5248e1f021a28f41f1940e86f30d3410d8015055e0924190841b06f20a22752c6190ca603dc1a685111d494de698a80ef01ee0d343f3851122c201f420d82a90dfe505a98ac0f7069a145c752d16100fa106c64f82a502ea4d0204ec9f302f202742e48cef19e645843ea87df193e05dca0c4333882e292204ec17913e64de468b83330ade147428c80790ee6027437f93149c531bf471444bf802a09249a24333a836147425f851f00f601e44f9817926f2345c1a68701283e0ccc21f841b1d4a024415c4ea5869a10fc20d8d1703ea0272199c7dd0fb213b419986fd2842273451b89db1d4a007aa10c34d0e9a005412b82af0616108c3ca86bd11cd507e4f981790a3a1f6454a91eda2aa4d2a714c015268a3bac17c88c68c5f005412a9344897f506c28f807b13e62a5428e8179283e1f9437f84bf069a08bc0fa841b087e438a25fc7af09da27cc1af817926f2) (q (ReplayFast.packedGroup 6 0x75c6345379888e0c9c156822505c14dd67d6892297bf0cf45ef536f90ee14c43c3536395ee43dc56e536191e622c27dac0131f694d7e1048272a67b4cf447d8b4d1e6248249aec8870646122485184c6a613107420d817126114a9e41b80ff254d4d3e1f0834b11e614f429c927511464f62538c74f14e14d1611f8879014d4c3e2db875ca61720e482e5309855a01f296ac8170ebd4a9e41b85970db6173a94ac03b00721e32945ca8307ae40da937c5970b9d345e30c86971a2d48b63d784ed1ade03fa54cc2cf153148ae27f882b0eb9460636e9218a2b7172c07f5141888a2492895c33711b114064db8500a17f084c6c5500d95d2359458d4fe58d16193a7cfd295158e1a245a84f55a4ea0ec276ecb290d062caa6e1c3db07ba2aea04ec09d19ca28e435d4c0787b62d2251cc8451fc9027604e934a93bf08a43a18f550ef9273608c803e91fb1dc441e915c8c3f03c41c345a18e721e1a1c6c67d0a5a0e3471b41ad95f60f04589409d8b4223f43f087df013a1d0c41981ad173a2cec5798b61139a1df411582232366165c2ce807d225628e47cf862702de03ac5b880cd0202277c30f8ecd16fd277e0808b9d164a0cfc12083cb072527365d487e1106623f45798b0d167610b419c87430efa0f5c60341ad91fa06b404e88330e861df411585a104461f7c3f089cd04461d0c11588332366165c2ce807d0696438c49c83e1246628b407583808c3f187c4798c6e939b46cc2cb807d0b3a08143d78edd0df623d480689df1e5a27343138dc293bf48b46e189de9f3f18647cf500da282370c51e4f9f81ee3e7a76ecb2916662b744d98b0f1dba189c1a8816f01d6090447380cd11ea046c1378047158116b64ad89c70b5906b62d0933d013a20cc3a187df0fc21ebc87191a3127228ac5598b9b16722bc45af833913e61bec5be852d201a217c4958877101e4f743328ffd052a234c308840d0f1a06b46ef49f38cfa456a4c0c42d0672101a4b4c9730ed31cec85f42e787ae0f7c55e4115847e0b9a04ec7df0fc222b42d087af013a438c4f98b9d16762e8c5798b6124560e241f0876916fe14b433e926f10de21c408a896915ae46047c78d2492d319f40858664822b2d845bf867d173a14b453b8ab712b625a44e38981022a011c2d6c55f0ac216b42f7526f9b062dfa915cb9d17461cdc5b08af314ee2adc25788ad27262c9496a83cb04822b5c023826f04e24b6485c8c8719460b042eb8477133927ce3ef87e10f5e24e45cd8ba116be21b450683e10ed227ca8c0c6190db250423b4c34b0c3e23cc63787450e8e1da4a0992b89dbb2b741e58b0e91fb1dbc07f409d8fbe1f842d087af1dba23f43b7809c91fb1ebc2d087e10fbe3b748c08b0d15e60f5c5d48b3b085a0ce45d18b9d13e20da430180cf0df6195c47e518192722e845cd886d16be360c8adc6fb16f93b7636186d91dba1bec47e4edd9dba24e45158a7315662e6c59c8ba115e22d7c5858b6f067221b439b868311b22fcc304866d2012278c29591599f8e24b22d0c5a12695451690490829aaf1104169841a8b43355c41987e10fbe21244238855117605c48719209210616841a68bcf18362fe424486fd0029420e1a9928a8b4348240b89145038a12248ac861923be1b0484180170b41456637d93952725451626184c703b20fe2881c33715f642ec56c50df91220c8c185503996be14b45be502f911e231a6abcd571fcb1b7448f4fdb8936126400a4d579aae4d2a7cfd1df0cad355e7cf8d569fb30fbc9624f9f8e86394c38093629d9b18148ed4ebb802a005c00992610cfa2862752c35322b5394e4438f9e9c9b1b6c9a74dd1a05e08b26abc7df0fc203fc6ab90e30dfa1bec380927b2726126419183531ba2180c7c786d90c9e195c34c872526da131c181843f1c533f5c2114dd1973a2d8468c8b7e9ae7121c9534d69891227926abc6fb0fbe1ebc9ca80ff1aae24e45cd8ba116be2df4436900c9aaf186433a8d178db2193a657caf107be2b524cec96f133a0c6260dcc9f08420c0415c4a0d92724e5a4f9cd8316f91fb63a28747007d11b62368f8c8d7f2b945bb8b79162e090464346b18e52131a323c413069a0b3c35f45bd91062efa199c2d110250c76904841e850f2ca45708b5916260f0c59e40ff813a1b7407f417986964e7207fd3cd0df61bfc04e85c90dbe01f4390871f01fe2fc4380864709be007400d86b10d8605e4276831d118e223419985210fca0a1c87187ed099248cc21283b90b7a0fa420a93ac8b7b23d46e84287813a172407f8bf10e3e1b7c03e831d118e22343808286866703fc19986ff0df6283404e85c90dbe01f43b986ff0e0216f2323c6d901390cce07f84df013a1acc9f78bf081ff027435a86b10b921b0c0bc84ed13e6191c8ac8caf27862fbc37180ff18360d6c5228e59066532be2e486d90a3e14643ef93cc98370d64154842297e31bf4380801697670d344734a9da2063b147ad8aec9493106c17b84c293cb0c8c263441592722ce45858b930ade37b204ec09d09b6189400d841513ca1b047ed8bf11249283687187af0ee61424287850d0fa61f849ca88fd263e4d824f2d3cd082a027426d8625003605e43608fdb1d9a2fc437f81910fda438a4f0c3cb162922a69dc8b30914323c47ec47ed8dfa131c19180168e2b2c946ae8ad6882b) (ReplayFast.packedGroup 6 0x442c53c8383043e477a953c78d0716236248ecb8d16ce24745ba526d96662cb4594931b1a49495e2518936a45b0fcc2644f3f91da3cfa86fc72f26c53bd6216907a84f31d3c2ce82789a2f203c47184229817237c1c04a71892a437a3c5c8df01e24d6a175c62514e1027608d803e80e31ebc350809d00e21fa43f382650aa6302c48782eb156e28bc53b8b9d172a1cbc35d86dd254e49b456b86fb161a0f645bf8681245a345c5b880db0f16359c01584ff09ee3bd45d18d630daa063c0c4908d02822f8492b5181884a11141b4833916753bd648787af0d42460440b8bd10ebe05fc10a86d49a2b03544fc42eb80e2027417585d5927e2e42175cc0b013a01c43f387e90f5e24fc35d8b99254e1b743978ad3272a345440b82eb0b13331c77a42eb973e240c4318b990e5e29bc55786a116da1a1c8f18d4f0ff21fdc983866d09ee0bac2ea85890df627045bd9325036a256a68ac6dd192e2c241ec80ff124a345c212844516da345459b53958dba325c584918119f24e5459b86fb120e0ce499288d8a3031b7407f9181250d4b2e39792caa72b2f44374933d97da248a965cc2d13f21d72960c2ff03f6098a953c3f3009e077c34e8cdd0df61bf4380918325a23dd26dac4271b6949be5a383d3160946062fc926e981701c49a549cb8d2a1a3c4e58507273d272e3478e4125824c4a36ac06913961b525efc2b5040524ee0cc819b070118b65b6893b16dd01d65bd893b16f901c603a86e300e218b43f28b61173a4b845b886fb123a2dfa316c071013a01d45798b950c5a33ac5a746519a1219266f8891e8c5b460458683cf17be2cea2c6c0b701c101d603880750fca2d845d4809d172a2e7437d8b7f14a22dc43168ebf1676438c36c86190dfa1c0493d83210fca2d845ce86fb16fe14b433e872f0f5e402c9168d250cca217c46b81010b1a3554586937d085a19441b48ad7019e1a6491f462d80ea01c437e870124f60c843f28b610df62dfc33e809d172a2e7439787af21c612245b08b9d16fe14b45178ab7201619247fe866510be08dc080830b00220acc5928ba310de302a2c6cb7f2822193c56b805326da043440b8b2507c618b203ac071175202743f58af3254e3afc59d90e3172a2e7439787af0df61bf438085ff24f64b2c03a922d1a2d01d65bf8b9d14ee28bc55b86a116e24b847c7872f11b2365491591e3068e163427b891b086201d2953d0e300e202743f58ba90dfa1c042ff927b06464b2c5798b95173a4a9c60b8b0ca5970c8c40b8ed1110e231a953c6fd0e0249ec2448b95173a1cbc3d7834d087e292499e83e10a46356274fc925099607646604e418d3645f2328c339085a1b6430c8b9d0e5e29dc5178ab70f5e0f6446c922d12e247a48468bb718620da4696820d019e2f84328860f0d162dfa316cb9d0e5e1d7c72086488b1b1cbc46c8345068e48ac3688d2d137a18b45f08e9f0b19347e7a68d1f17c118b627b862d11b20d1c1a28be0a40f212c48f51a3840a2f5a8adc0cf24f915c61ac85709e0314bc26b4d0d86b210825efc6dd224529d60e28f6a93e70c0420e48b98646221c8514415854a106a038c071082a1b8e3718d091b8e247c6608df1032a4b2c885441580e224e404e87af21c62e6c5c984150fd62d7c78086fb16fa22e45d093691b0522e638086fd1e621bec5be8b5f13e60cac9538887241248cc8518b0b14ea22e456a4a758a5a2f7c26492d108ce37a459148b98656221c85186d90d320fcc3958a75099222e46864f01a1c624e4038809d172610545af89f30fd60cac5cd872f0f5e4e7456a86fb0dfa1c045be8f310a5a2f7c26584c306124f2c851936897bf0f9c70e8b22882b2e6c39786d9156629cc51587af0fca17fc34b8af10df61cac5be81df15aa1a04867922d0a461c3a038c41519d601c2387c72503be484a038c6fb082a4604780809d12821ebc5a28b3f168e293c5478a0715f22d0439786790c0a2f7c8d3870f12061f9432f8f0715be14bc46c90971a9e01c25efc72f2302250457c9207234a28364838f0e882b027449c87af21c62e6c5c98b6f0df61bf4380872f16fa3cc433c86050646468c9818ba1272a197c3f285ff0a4614bc57893c9267a10945ef8a0d22b62c2c1eb8414a2b70f8491984c90e4a077c028915b0ae92f7e3028679156629cc5159209087e169c58583d711b2425c038cd6317be01c29e4c48f14194cf6263872503be01449168574a347438c37e89390e023cc41918b6f0df62df4302809d17262e6c3978f0112824a9c99e88872146506c59c93c90fd6236419c91a3246631a29e4c323283624e43f290b515e21a7456a93c907be123c263842524661052a10c6051629507e1028c2e9e031b74359809d12721ebc8718b9b16de1bec36f86fd0e021b6c726872106522df47988a5116be1f94a0d8f01141a123c26384c9084a48cc1dc84149e0338344438f00a837482424484c68c6318c446c5419803203eaa0bc3ed044a0a229d4c95f2751481e41a92a7240d504e596833915fd20c63b085b510612a261aa8a88a817029404f8a9b0a5a15829ecd20926114f161b28638a7730c9c9dc53c386560fb491984c2a54f17f495353b987da11442614d538c7618d406e8d52a6f320e49bc53ad888e08941a6837ea75301242b1539d87e64e4e0ef84ca94db1d3c2ce8a6ca723))) (q (q (ReplayFast.packedGroup 6 0x1f345ab5507974a1f0c5c94dd983a63762a82c7c70f922b82a81c2512561540612887a6a9ff0d342098447059e1082a7ec4a3277d30361aa8c0c9b33033c6cc54fb8e86467aa7cc33f28770434120943aa9ef401c4088bd5a00e2f5440a54f5959e2ddc59983c5163953ce85d852d11a6386a884c897221153c62a594c2a9df530427094c29bdf37bc53c54ed89fa3b12a75c897102953a604a808f06b65232680cd010029539e16682b8a9cb2d342398b22a9c717942f487a2a91b523421154e185fa0be43d254df96ea2c6c6f48acca9bb13f41098ae0a9b70ab441c880ea993362ca6454d98f422312731c0791cc5535e2cd8895183d53562f185df1a45534e1548420a9a3530c6418c130f49533e18488a6a99b1cc43fb54cb8082010c3d454c99eee2d6aa63cb03066e2c6aa62cb7116c22c345798ad700e62e528dfc53b237d530e3d48ec90f4553062f185df0f4552fe3d285e70f5152f690484c4a9772dd45ab8b8d163642ec57454b99c9e2152a5bc8df11b60acc61c54b585ba08caa59c01d1e6d0c6e18d941aa96307740d254af8e860ab47b48812a95b014c1495421a8422c5aa55c77b05ba1dda413cba7104e2e525f2ca2314d62aac5f254a99436298c5518be4877f0efc6b654a78642529612782908f6b2e6c5c9872f0f69528e2848f3697731d1c5dc49f393e61082a50c8cb11820bf41964eab866e3aaaa4fcb6f15aa2c2c5c9949d95e201cc5af549b903a2c1aa4cc1291ee91ed63da8c2e932b08dc102828c89bf15e426f8f0c8777119c1dd8994a92f2c6c58f8819164152561138778a9270b7c2324c638242318a290c5cb0a414d562cd93550d8138ae4238e2a90b301e403b8858a92301dc1158c24a91f17ec2bb4ea5869a45848b18381045603c403e40ff8efa03fc3bc4deb98fa005c7ba90ef1d4a37aaa46c29f0571168629785a0a91734541b3548989960bec26253e1a7c22c8a9f9c11327e518b63168b70a90f24044838ba8a90b08a48af948385260a3c17c82629fc31d0c7f0465d8cba1e32a40cacd1aba2c6aa3fc97b01bd51f61d7947b86ae04b2a3cc3231066221c461547787d64a8a1e8cb4f07a22b5a79dc4951e7528660098017002a286299dc74310664ceaa2ccbf325954bc619282271dd120a64148215185927be33c89ee871b1ef41c6427d9f0e09f2976cf7525e137363e88dcca3431f7c8d04eb188a63ac2910c7e3244148d63039234a32f22b4a2c4d2391e2348a8bbc357232d3cbe22491769dcf3cbc7734cfd98ba384c90c4cfb99f633f46324f258722044c08892ec90e721cc79249ef805227ba9f5c01727d533c63df8cf084fb0fc413e510391aa440a978cc7d25e1475647691d48e1f1c9c387499d81462672524c4891491306e1a68c1a97cf20245f351cf8482473a758c0771d61429e1a690a6a847508c99f53458f6e4d12323c07b0c8d4b6639b92d8a443185c9104f3387ca3cca91ac8ff246946fe00e91be9397185c4e55417864a505aa2cc78128b150564789414a873213482e534986724d22554c9011551344e4748d12a237236c88d4d238e9a348a8bcc74122f14b461f392d09e931a4c7a446b791da1ada8cac7472329465e4799196988f23bc6234fcd87ae3f328bbc34b22ed3b963a88ee488db0ffc23653578e8e50e296bc3e126ad083e478820ea4871c1496b5199869e490a8b4c0992331436e2d490daa27319348b450f991d243e26d8c7411b6141e60d991388cdf19bc83c4e5f89b6397a89ec2df22793ba61f98ee89f2720ec7c9433191da2a2412584a30661321e4388245190d51d605982a0a8e737d446c53ffa7fe2c72a38c5c110ad395e72b8b62a8df457c1148293051e0c7c131546d845250124a6c6111299457e111915ea8d717243bb4bdb8446308a1ead3ef1352204a1e2c33f078a2f6a039c3d500e551a616d807ca8cf232c17e88aaa8cb03040c980faa8c71edc6c5546181b60dc22e2c5cd0b8a232a061c2dd238e0dfc06180faa8bf0c14131545d8b9a2172a2dcb7116fe359c56b545990c621845d15367802a4d9a61ac34f1869515e9e98a78a8ab13f45b0545385aa0b5c1c2530780264c1aa0fc205019e4dea627cc4f283e0dfa827d04f15c93f561e48fd4a7af4f5c595530da61a2e52a28cb39289f2bc45a683c31645513616a82db098d512e33c8b6ca8930cfc7845423892a125ca119447802a004c00b9032a88b17f49195443966e250c59c5441973e250c5d0543f9732250c5cd543d821a50ee1e483929a2b037468a4cbd82220e425fecbfd197950e642882210ef950de115877ca86b2cdc4a38b26a8672de46008ad0a1ab2ccc59b8b29166a4354596538384524e0aa18cb49078e2c7aa17cb7710c22dea97ac09725e950b63978b46a61f16cc987542b96061cbc5825429812e02544525427819e444aa07c2271ec9277e1f689de9d9f1cdc767427da81e04741a5827c88c32fac1688460a84b0fb410d83869fa30fb47e84bfd8b2e2ff2a11c495092e3cc29e5c325098140c68188ae507962c5a9e4cfc1085a46c29cfc88310664e7a4c0c90113014e7e3a1933b101e26a43be539592163c3a9b1c495254948ee1a9923a99e30f2c120833f19e1376e4768ddaa6b72dbc33c8b7ca6372a9ca058a92a4771274476923b23a94c1e00a801713b529864108a60a217) (ReplayFast.packedGroup 6 0x2f228eec4cf0a65335e19b8c26889b248448f844d1c2531d686b873d105d18b6a0f86388bf750045b845dd85220a3c19282328a0b1d0465a820f0922304a26fc53b0a1215da1d5c04f07e656b419592cd1dd231f40e983ab05b6132a1d5c04f00ea0cac1f992cd1dd209341d581d300fa55e426581c1033e053a1d5c07900f617ec119851310aa53642bb43a991c62394275427d8506132a0a1c497098901d634e8074822f0fcc027956b052101d603a804f19b901d634e811700ea272c0a1827d0236177401f853908aa047c090804f07523dd418f939c875302642ed82630aea505c282807c84fb01d41d487e502f31c149a5414387e603c40ec8e8c80eb045c1d480710fca1a741f9804f2602047408c834b23ba137c06780f1028605e466b83ab09da09f431680750cf231d266bc5f30bf23dd424795ae8757013c1f9869d07524c0408c834b23ba137c078814302f21f9408085750a464b0c13ec8ed09261c2413e417988aa17740bc93d3044a0a0c03e84c10a0a0eac93a853719ad520e29b857489bf1a741f984dea3bb1a741f980f523ba19547e885c91c814c0634e83f3009e070c0ef918280e31bfc03852c38c5a461403a4f2788aa1312658c455124d31d631c8a818c0e18145b945dd84360d3c22a93008753045c34e83f3009e0ea404b811f023a074ca378a810bba007479345dd8d3a0fcc1d481d31d1a045c08e804f0382520c1be84c487531a741f983a909bf077c74643a9822e1a741f9804f01ea039c078814309be4f4c1d485790a6e14e47ba8131063e529226fc01d0436457c63a80152b4a14f478643a9a7a61414919807d064a0ea208bc69d07e6013c3ee92c32b5a045c7ba853f2b5215ec2bc80f501ce4f4c2ee850909be32d46588130822f1f741f9804f25861a7408b81c103a6023c746853b01e215ec2bc85c32b5f48cc9e5807cab5b094418f82908be314fc2f88576875356ac14884c10752098aad5c099012a0c7c1488c83098156a61f9804f1d1a15ec2bc81d90b86569e91989b100f901d603a8b7eab4b00fc098821b04960a3aad1c01b0261568624a84c895630f6419e8ab0ab3f1d043ea8776ab3b08141ea872d0ec1566e48f85c70e555666871959799fa1aeaacac0b503162f72a7dc607171548863788fac8f774884a7d44718f7611c2ac9c34d0702458c07b8dbf85ba01f20ffc1ff11c636fc40785c110295596812891f033e31fa916c7411d11398623381df2459339637f934b0d76339437d86dd0b12325c7309564a5c31cc48954e618dfe4d2c35d8ce50b121b7464b86fb0d4224fc5178a77156e2c945d18b9516e24b847c78b7f26fa2c3439888190f860cdc999875f1a9e358c33084f71a2a08348878e60aacb2e9c5cf8b2117222db45bd8b0912065592887d10f06d1162636e8588ab232cecac7c33f1e3956365a08679167d51565b8945517293a8641c8ea11185562e16c82df098d4d9e00b9366aa873dd463e95429cc31b546968e61222556263eb90a4ab0f25145a45351968e4d4458855858f7a2cf2ac1c4ed082d28de00b8013002a28daac0cadf07be2b0aabfcb6b0cf22de295dc741257555f659a957b9e3a2cc2abcc1d3245955de4489256aaeb13842a5557390922312ab8c7410fa61e8aab7c24d1a25522ea458634aab70404766486b90d6556a0fdc1fb04b955b6120827099132e846448ba4aad73ba40f98262aad32c5c1e08afeaacf2c841e08b08aacb1cc4aae5555aaaa34b24c1cbe112a234b44c182990852059420555638e6e54f2ab0c74d14f10b3e16782b8aabf08a41f8837eaaa31cdcaa8555d866e34e2aadc245014d556612992b0a20b00ec01b910514b5555e129929eaaab2f840888660aa6f0cfca9b5553867e551aaa8c6051a69553e01d8037230a296a8d8d2610026005c00a91b1260e3f043029535146d54ae3e687cf15c1416682c952b172141663e79058aa1354245c887c716b946263a09188aa131f0ca84554d965234c4598554b984a089c03e55498cc60e2c3c6554792163c72905c741241555162a587acaa873f0462f8fb4aa830ce4a9b53f38c0a236439d8fe927e6155a4ecc95113b14a8e1dc92a31e0d54fe26184c9241248cc16f819b08c5495e4769256aa7b2c9c9ca8af8aa7754545ac95398f8e2e32a9bc7311a7154d63989394aa6710945eb55018fba5402826c923209a247a71bce3716b21f345cc55318652230a69dc7b31a760a320a5c4c70296130a8f2c25323c954be44487d90f4d54b6541903714fd54ae3e48aeeaa53537c58154f5a9ea2d1a8ebd13d23ad32ee5c98cbb173539165be8ad516163914591521f8fc6487a8b6d3ed22da2af2a55c7d50e8252aa716c3f31c5945261119148882b127c20a47fd8e822a823fdc7fb0ff9549e2708ed4aa4b2e843988b92aa4714ec27555218e5a2a846fa54df963622a4a6f551f96121f0c581551d8fd2546e0288576aa331f741454cb996be2df465c8b929ecb08ac7b25517929a23626f5cdeb11da43ba92ed25d168d38de3dc87bd16b911c6296810d1c36423c71b88d311ae1844434878d180211c45e54327864e089414942218e8e08843bc55158f661ef45ab551381ea0e1aa88c32705260b74462534386b2005415793430835543e1f891d0a09b3884826550d801a248a3fdc8cd0ff5542e6418a04aa13)) (q (ReplayFast.packedGroup 6 0x37ae3eb87410f5133de67b95331e6133de00a801700260084520929b002a005c009803d148a1bb400b8015002600f452292111f82008468491231b8e247c4d98e11146e37c43988755002e46ec3019394807b511c93d86ff1e2600845208017002a004c01e86c30d8e28b44a3900326ce57344ed8cf71bd6490c6e391b099ef511c93d8017002a004c37f8f13007a1b1c51686c3123e0084a23927b002a005c00986ff1e2600f43638a2d20063f04520894726ce20d451b890918bf1cc466b403d802e004c00a944724f633dc51e826511da550c7ba8c7d18be18ac0aa803d248649846a18d67019e41ac1f590e1264d33dea23927b0dfe3c4c30380211482055400a80170026269401983c719ee26cc19f8945128e28b4382936724c233f47e084271a863964a4589da9cb3251451688450fc2396267bc021288e49ec00b8015002633dc0168fc12007290400b8015002625144a38a2d19fa4d9a67bc0211482511c93d86ff1e26005400b8013200623fc4848cf71459400e0108a412006511c93d86ff1e26181ca6c944724f6008452086ff1e26005c00a80132ba233de51b929b11061bfc41a95c9126e33dc490841123c1572646d95c8aba3181c6214bed97da1132a6ccd1d29b22362a99c02122f9511e010894114814bb600b8015002600b419f8fc118e226ca322c22927e100860108644a47717fc3f2857a8043055400b8015002600f47ba8c7d1e0649ec37f80211e2643bc306923b25da3f04016944711b2536468e8e97143254cc74e906aaa671a7466e54d991d21cb400a80170026010c63e8a050f5228dc3eb873113b5511e37f8f13002e005400988ff121228b44fe8a36a79333ec51652ed802a004c00b894f288e3cc291dcf0324f61bfc789860d1eea31f401090ef002e0054009803d065648ec3f287db1432347429692ed1f820fb414493c91c3641aa9e4c3ed03be4e741be814ea5db48ec3ed8d1d002e005400987e113b61cbc3f28a190a5a0cac781927b0dfe3c4c3068f7518fa0084877802d11b2243447f8e1b136628b48358445273948ee1958f0324f61bfc789860d1eea31f401090ef002a005c0098043007a0a4414683ed07e641ac086923b1432476c68e88890f4d48ee2ff857711961dd4a5a49f58fb627d25f6cbed29b13aee24983ac80db0cdc0364e598c6a13b43bf82052a662482320c017002a004c91d83cf1365055600b80150026055400f8641127e490a320c0150026005c0aa801f0cea00f47ba92610cf21a04522906b191e190449f927a991f03cc0ed81508c8319d400a8013002e055472c92610cf22914340906b007a010c75d8eb90c32239446e8f7502f601f4320857527d63cc49768c8f02a14bb600b80150026033c07a8fc125da00b41b48437084a4f24520848d08394fae81286ed05be247a320c0150026005c00f804318fa13b428a864113b6351451b8a0527d62f4448f4eb98bf23ae272cc0150026005c0aa801f0cea24fc4a1894724f628b45208e5924c219e43408a4520d6409437681df18ca4b4c3274e5991d63962ae7c6ed0ca5055600a80170026055452286790c89055633a8015002e004c0218f7502aa573c30b92ee82ab57440388675002a005c0098043007a0554aea8de38bfe15d20aac15520d61a04322d5d324c105562768d1d0cea005c00a8013007a3dd4aeb8de30c2e191475d815102aa1f7c3f2851103be076c83c89db1f6a290403e8017002a004c7db82131f820f94a7f90ef078626caaebc675002a005c009803d1eea1bb43268f3102a2077c8bec9451481378e2768675002e0054009917d1f82574c75d87df0fca276c6f18fb4aba35744aea4dd78e42375aaeacebb2ba73c0c92155d18cea005400b8013008600f42ff857aab9f005400b8013008600f475d85ff0fb215eaae6c94520da28b2ae5c6970dda3eaaae4ccf710193c0e0098017002a24fc4a0893926ce290451695c9225a33f44fe8ceb19f629144d98f031f8228dc78989db13cf181c4f355c9802e0054009893f12724d9c63c8a2ca003183c80055c7979e10fc0bd907900f2064c4bc859f08262a64419880ca37b1a647d35195869647427cbc8ef0ce2070ca6140c98696070c0644d81a37a1ea269bc0510af90e766c08f97023e49c21ccc39d0732119c69b8427067208142038369052a033c872874d040545de107854704a61f5c4778741297e55648bb94cb06aa29648ca9498ab8b2c9c4a38945166e33f459c55c391be236c1f691d0a23b237c46e80f72239570622a8c5aab7f332432944db8b0a21bc3fb4333a27a068c3a7877d0b92136c199807cab7b186c2878657227a1df2addc7c91b154eb61f693acab732a7c37f8ab6a75723fc86ccb250dfe2c627c7c29b080d37be8f38f7494f329e405f8dee9f1b1d2c26c90d89c733e3c37f8a819c722a045b1446d9f1a11b49d54ef79dee2c8aadbcca326e60e52768ced1175156d65c08b89103a2e12756cead16e556ce75a86392b632d7c27e8b929c732a0471c55af969a1b1c59f54e1a9c233a235bc24f0d6d3d1614f8f4508395436376950cab53240c4828b84a9a70d64a6955a5a7ce01f2ab5c2eb1a9a29b2a6cc9231086384a33fc0db0d0a18e2238c67f08e152965928b9d0482200aa0fc22b00f950060f98f28a603094c62352c3908a4b8a295c5270a56) (ReplayFast.packedGroup 6 0x6940de84c0983333e471187d70fb60fb48e3874928ba217460c85cb112a1e5432b80131d4e239430d93f10436023a711c7d70fba1f6c1f691c70e92026444b82511c46517442e85cb0cae237430d86172a89388e8e3874900d6210470a8cdb181623943d6904b0cad30663eb87db07da471c3a4945d10ba3b842e593f10cae086c46e861d0c36388a3c5c0791f5a1e2a0b5c16b0d8127d641b85fd118127a63a490212696438c44087db065632ac8b98e6d119220cc70688390bee07747ba89f50f4a23bc2a5801d09c2306481980130602276c02f805313d20a32819c09520d60ada7bad0212696438c4408cab0fb645cc4198e0d03ba0cac46485f7107239b47e08ba9046e0944009906b167634ac870913d033e40cc46e88ef17aa2dfc32b870116e251547ba8416a0673f0444087db22e63834229937d161a067c89e832b1cda077446485f704a2004c8358b3b046e32ac59287490f4640cc918907d13b62b5c6e78b7120564dac32b50e1964a0cac9c884c726fa41f62338ca2a0d7482424584c6a0671c048cd50218e92408444087db1d42384c6e3502193fa1aea801c1df0d3a38b27e0c8f104a61f6c7814fb588aa21f27bac93916e21b1c5c54f27911a222c0094a3598ca1312389c749111623a451a85e10e2648bc60c4f138a7e3b7a781c74920f939663a48ed8859b0b341974e4191a6199a6f8cb2d067e2c5a6efc3e51f71376e34b8faa9a3b3c245a24cf7866e0e32649c69d009e48ea63ecb410c1a0e32628c1f304b9304e07a8be38d32573a54ad1df1c8129167908b409483241c4868b4f0dfe2d0a51ec4a3094a47940094a3787e2013c3f182292a1e457ca428ced11be0d4428494ca945b23bcaac917704a6083c60981c10766151c9554a19806e00e44018a4694230fbc79349db87e6324a4ecc161054126ce3848012935b181c54a49a5889a31fc379844f124526663a1883b123e1ddc135c5c904d5253e252801290fb248c3798f5889d320445f588c709d217dc2cf47aba5ea17a449b46418b96193a253c0f717a100f632786530b961eaa00fc34d089648348b740159e52138c3d440138026005400b84a7003e00f44a38a40807b00f49838015002e004c9e48043802e004c00a84a7206500f600a8013002e129c87f803d1f6a005400b80130086055468e8c7d1e0649ec5028a37094e007c3e28a2d1f81129e01e8fb518fa3c0c93d8015002e004c02181551a3a54bc50c87d111d22224ab889db140a285437f8f13146e24242538f31128a362c40e92431482081469492611bb6291430690ef13662362253c1551a3a3c0c93d888911d224dc00b80150026010cab889db007a3ed443e8a41200644b47e08641094d21f60aa8d1d1e0649ec474888918fa005400b801300862814ab88a150dfe3c4c51b8909129e31e46ed848d148a404c613478986d60d9c0c582cb1359056e02385ac82ab00b4781927a8067235419d833d12a2377c4b988790f1100b637f8f13005a18343829260805b005c00a801302b6276c39786ff1e262f8c79888ff11b200b47e08929007a3ed44cc80331eea0554a318fb7142221f451e8cbf200521f639787bf079609046b283430682073465b85d7099e276443e4155802e0054009815b13b61cbc37f8f1317c63cc447f88d9005a3f0401e8fb51b2a1efc0aa89a5133200cc102820918a2291467b90031367005c0098015067e26cc0168fc1066a1bfc976843f23f533de7ba8017002a004c51e8cbf22f9314647f86c71d6a48ac31a84f70eb6565448d4be3802e0054009815b13b600f47da8be31f820f5c0168213182e0d9c40b842512412f8e00b8015002628b64a7900292d3247c9108920871b2424621417d87960904651847508ee0cfc620896919e1045612083cb0f7e1e2446a8393071e06bc39c878f20120e3408681111bca2f84810811482b700f47da87bf1eea005c00a8c7d002633dc5208df102b63964877824102fa28b463c8cf9003e2f8c51b417d807a3ed43df8cf71482004c63e8015002e3dd46f8815b1cb243bc12086ff0e0a49848708fc120d623549768d650f1a05f40bd908510be14b424689370dde286446e8c50a0d743847e086ff1e263dd40098c7d002a005c01e8fb519ee29046f8815b0e0a4984306894326ce41ac4f88a371066220c53250e182aa1bfc789803d1f6a33dc520801318fa005400b8f751be2056c3829261188218344a1936711fe39648778241134a2664019802d10060e3c4f888d9035e28dc396876912e620cc73d92e3071a286272cc01318fa005400b8f750dfe3c4c4948cbf11da124c7e083b7005a00c449b8f312486250c93093670c1a220c4f88a369be30ee41e58ebb1479056e00a8017002629146f88f3112864d9c37f8f130d8e23fc3038cf7148205547ba863509da39647e08cbf21de41ac976815b20c541ae01e8fb51eea32fc87782410dfe3c4c47f8017002627c446c838f146e1cb4233883311061df440795c71351396600a80170026291437f8f130d8e23fc303802d13e2236451b872d1066220c406857f0d5137c667b8cfb148133de37f8f1302aa005c00a8013095e25144a38a2d26ce5734422912d20061b0c70986ed124226cc7e08a4505b6243401686071ef500f600a801700260084520803d148a33dc9838945128e28b437695cd26cd)))) (q (q (q (ReplayFast.packedGroup 6 0x128424f8012a0431c640094d57883a355c0cb807c81db03b404743bf866e0efa7e8c6070d0a3ad431a80ad01b2034c8974d0d856a343279ec7391e79055624b849502a93ef630e861b011e23847cbc515243d3c3629d8e4b8a0e15ca677cad30d022dea63dc74b0a8e03ee3818f9725dd032605f867501f61f549ea86170191201e8dc925081f702fc33a80fb255a03249ea427b8ef21ddc115851700f9078607b86ef0ca503264778741245a3a9c06440fb8c3a186c30b808f27aa088c7de40bf8cea4ff463d88ef1f3e02fc47088e50c42188c047827b0faa088c61a92931fa6258c676877907f6014428981e1271215ec07d88b310b24ad49a5427b817e19d49fe8c7b1f3e23bc47086210c46023c13d87d9050a23944034ccd95a61a1c5b64807ab3207849a542858e0a4ff213dcf0d0f52093402842778b8e215a0f0c455192e248492991d71c2502fe7cf93fd11de31ec33a867303861c0c38280bf0026493c09580c91eea22843ec8897299e50541f086ba817f3e7c13b87dd00a219d463d93fd11de19cc0e1801b017e392c0f0880726961aec22a892519de1c7c2ba42778cea31ec9fe88ef1f3e19cc0e1801b017e392c0f08351100e3c34028827b050a09dc1c0924924824d2c910891e84f7006c63d93fd11de3e7c33a86730386201c78680511eea1d2405f8e4b018e0d448c7838527e209ec93192490bd2490400994cf0606108c6668fad267d333603d85f9199a3b86709872a9c97201c3ec8f271eea3c343d3805104f609dc95c41e1a7fa23bc33a8c7b0ce63e7c0e181e1100f1d043ea8f7483c300647cf8c7b0cea078416e8feb100e1f7442b85cb0b8e15ca0f0ce4b27fa23bc33a8c7b0ce602fc1a8801903863b844038e2110a607841c2913d2b363eb2770c12706a200641fd8a789c97006c00c93fd11de19d463d867303863e7c77080511fa21f547f590210b96392a810c0bf06a24e227f5c2dd045d3f467ba87411e193dd6a7194c29dc30d4400c83ed0112201c42980918fae0242403d3fd11de19d463d867303861d249398a0104a23e6a064c0c9100d3a7e4728fea98f74ff42a08f9e90874a5c2a48013087e122c0b98c9e908342c450d478b8386460a141c48b08350a068d5830103b3122c00941d180f201dc22980f125b62172044c3ed08aa022474f8c7b10822f4442181d90f1603c47ec8387284a0d341a8808f0996131418f8283050243cc0e84e9f88aa0fb41958cc118d2067474f4c7b8112115464b85cd1832068496d8e20983301f4192939c811311541f6808907da30648e38e13192d30660189253192d02261a88cdb06fe03ac16e808900f92f5656b83cd1649201e47788e5069e4a5c33946278c4e1894047480596420f3456941d18e92004ca7790c681231d048e8403187da00c402085cb0b82173440281d108aa0dfc860821b011e1d2c30d952309d6014c2a280912b5a004c0eb81c509890ea65928b3b17462dfc193c60d2b1d074601880410b9617344028dc107da0ea4193824d04361d345528203114e214c40381d111ba1e943ee8053051212d48f648a78fb60cac145480581de187432b4327875200c402085cb1b8217041f6808f0e96186ca918f7501ea0df402983270fb643a2253c8f124ea499a1d4c0310082172c2e083ed07020dfc077821b011e1d2c30d84eb075202463cd88e6811f023c04843a98062186c02085cb1b820fb486085c10e96548c27580532b5a15140099391064f214c0e8cbf72695024e306866280d7261c0e7404187da3bec91995a480630fb447188df069e0d4401894cb03a20104035850f0b9642f4ad380f506ea2f52035c0410062074446f8351069e238ca6588e507da3704429832b00d617042e695230cae03d41ba94ac80d7010401881d11b82214c19590bd11be0d441a788e3299623941f692332b4e01f407a832700a6548c40294ee808300c40e888df06a20d3c47194cb11ca0fb463c80411b82388404488572b4e0b7407a806a8113173464b406b90ae0c94149828b00a6094429d95230f46530445386ff0b4501061f6850f0b96388442b95a705ba03d45ea403187da1f6c3ee87d70062172c020806b1c42569c07a9139192d01ae253806a80831f743eb85cb0a361f6c42990cd011201ac3cc80f500a6505a018c7d70fba1f6c1a8834f11be2394471803100f617042e6865701ea0dd40298c9710a601041d493a30123024c048801280831f5c3ed885307da1e743cb8289063e3b82018c7d70fba1f6c1a8834b069a0d3c1f692330082214c71088570062569c19280f500a6505c3ce83a9183231ec2c485a298f72a442614c1991ca238c37f8edb0b45010691987dd06a20d3c1f6806b01ee03d45e8807d00a60c94a0b82510f3a01041d485990026201626581b72a7d07460358375069e237c47280f717a203d4077874907da532c5ea81d100fa0c9414980530a76548c40287a297ab172c283807d00a631ea0e8c8df0e924424472807b0b823b8427595230f42014c147406b8e9230645ea8f7511be442403591d303a13dd61f683811fa244f4711c5cb0cad2f5646e88e50c3a186c9f8821b299507461f691c726ca3f4442e88811dc101ae60c83ed238e1d2441d8bd100d6210470a8cdb070e302ca12959311ca0d4401889a90cae141c26c8bd50f52225413a8ec903a2) (ReplayFast.packedGroup 6 0x1962a56cb7d0aae2dbaa43cb7d0c1a476c5af545d8226155a820c1dd2081511ea728ba8a7f34ffc9fc86611a4a043456249b39e7e12944d954298446080a753cea71d7a023a973d2e716d1473e26591cf09894fc647988a31512023a0b7c16f011d4f5e8af80eb07013afea438ebf16714f261028a1ca4f3092493c8c1ea4ab1bfc41d883326950d6e1ac835aa3e3004c44a8cd899b747c466d8b08a3e30ce419b8b37164241e62438445198e06744904cdba0f2336c590833525ae11548f84cdb866a0cfc19b8b371612111466d91f1992e248492a837ea0f30cd49a586ff27924f5c590833f066e510c5848bcf087e131420d81d720f247c40608c0aa7af4d2c9e4833511da0ebc979d2f3126d0be647683af05f2138a9e4c493091a2c8419f8b36833b173426284c3033a0b6403e53a388aa02244905391992e1734490536786d618e47e58fa8a64f03c496b51cf85f6492a85cc3cb022a473c85c811311a623543b48fa11cf625ca986c0312b11180639587090c0146d65d288ff236a1bfc5c3530781ea49f2979c70b0e123b22976c6ab0d5206042688bdca59f248c37b8f58a57704046d0524f891a131208dc11b249d4ad60e294d0a54b3c9c3d34351869e0d42901c5471d6544960cf82db06fa117a699ced3254a2e82452c42113e60ae2227d2031c2a214489240c786a6127449b85e9285222948ea83031a66108c22780c702f54aaead48ba312122e2a952c90917114a6e44c889b002534c66988b54a533033c9c15297849a311a1a8c34b06a24a5c6c052018b0a4802806d30d201919fe55d84fd0cfd4a4e3788c64a4f732a426541f1847607c2938cb170c1a2c62930cb7f0c1a2e2a929d3d716e134266fa921f11b113a616882d709d1192668486ed0c92573a928c097012a22aa921c709247655dc4a7524195ba0ce456c40cd819a023a91dd2a509c53e767ce8b02a463071449b522f892e131a091cb3b06722c3201fc123007d487e9128b35121a2e12880d4fb16e1319e57a8b1b18ce2b6a135c26b123d064e18382f91185007e1a6844b220210840608193003d481e24b80129c571f7c71551fb840247ec5798939127e481a8fdd1fb1b862b7c77c82010772124c9068aef12862bc422a917f09854836abb84e2a3f708048fd8adf128a251c903caf119fa2bba8fdc2010772077c8fd8af3127224fc5788aef222a45f44228cb0a3f708040ef83b923ca2bbc4a18af108aa325c49084cb23db0b6470951e583be478627191df864656828e9d5c11d6233028d5caed103a2ba26abc5cd227a355a88ad1151c25080656c83d915763c1c0ef8f05077246ac5798939127e2bc457791b123a6004c100848715ba0ce48ef511588ae44528efcc7915c633ec57485f70dfa17a457394391c26413c41a8c2915d9413e49284b50ad508061dc8f051e0e2b641ec8abb23562bcc49f8aef03be46c449c8af123a6004c2fb84c5146a111422b86f11096419c56e91770d261a6457085e10bd22b94827820121862bb468c8aeb0fa62ba43988a0ca3a7077c2488a350de2481a8d8c323259d46ae0ef919b892613248bfc8ed09261c2c49b870905fa004a8bec1df07de115463484cb1d620ca46608e13196145de0ef869d0e5544be3768924a1ff1d248bf4d819b021e8a679c7790efe1d1467989268c3f0fc430f50e583fa517a825c45d209543462a392ba97b700743a38bda9b4b1d046d24f8b869e0d440474e199966116c22e8c7f1b6b384c48f4cb39242248c4288e1281d703ac0474c598aca4bca271c709081d12a626284cb05f60cba207c70b00250d6e1ad808e8733152c9238cb284ff17940e1801284671f6c4788253081e3e2c271811907d60f9c56b8233076e040413f924f024e048c5bf92710d021e9c29190e30cc638e430686e3171509fe7c588f1076e1e940e18f268467103c7c584e302320f9c5a78b95161a3f045d1873104a623c43ed82330f521e94a5f94d11c322cec9a98339077231641cc4233881e3e2c271811907ce2d3c1dc8b0d04a61f6c470874d0466479c13f8013064217fc674427fa1ca126c0678db5167508ce470840f1f16138c08c83e7169e0ee45868fc10466126c59d9353073108ce271840f1f1604641f583e721a22ea4029874d04a61f6c7938233051a0c8489684a884671f6ca5a827f1185046612987db1c4a48dc0e08ef324e2493c3a687a7024e046487f924700a65444119828ea1ff094c3ed87a723ce004c19094a72a3215a4a5a88c489c7103c7c582530fb60f8c92f926703823bcc938924f0f4e0464acc92cd094e14fc029440f84a61f6c3a5840f07c60d2c7799266881f1f6c47882530e961ea42a3853b0f4a3c9c26c84e31b0e00747e08b95161a43fc2078b4ea2470fac94c50ff84a61f6c19583e70bba1244453805323b23762207cb7f17461cc425783d321a22ea487f8b3b06724e542138e390c1a0da45c580cf081d43fe1a98e19076e06eca464f29803a1d3479450f3a97e1ea4794936b2965221e4428887002543be311922c89eb278c27a8964a1d30d3421050e19b9e2dc2866c33f066e2ce42248b0a8bc7203c2f188129d37225474d45c1901e20542e0859e8c47188c310808ea18f071400950b19fae1072510c499144141f607981a30ca52f365e69236837b108420d81bd0955412e7108920a067)) (q (ReplayFast.packedGroup 6 0x99e99c83b9195e301c5d08cb91da2099c7b8811d1e62077c8d84f719eaa45c46d388f117363dc41d64f55891e12440094da786963d523f6c8f324ea1fb2133ccb904ce45c481e85e91b4d40f699c82670bea32bc603834b102e040409085e916fa575482e88c100e23f64ada8da126b61bac8bb4da7a6723b4498183b91742205caea8b9b26d2072c11b8da7075932e699c83b9195e301c1a5881711da382c65c809909c532e679891df0e4e4f02133ccaf180e4ce41dc805504ce40a45be834b11e2382ca92881719725054636801302022d7c33e86fd1b4256d265ccb5f16fa19f41a588f11c163c9c8b883b9172649d42fb88c7096a43045b793a12b6230bc1dc8205207a0e1a133c055195e301c8148b9b077232bc5c98b5f22e20d2c5788b7d0cfa14b41338b6f260e03d41028fb709da442c73895b484cf2e6c5af8cb904ce1ed2603d38f2356301c1ed8b44980f46ac40e8c06a937526c5814caf995e46ac1ef95db95a2207456655d9a466131426181dd2baf0ca403e55d58fb217d44604e859112123474253e391d222243e98f612312064c62841bba7c606ec00c53e3a7c606ec00d55d38e3e193c2b2936aaba3075c91755cfa782138aa74c5c90a3526ce4d98936a7533bcc1d7406780ce16dc2d794e91eb64ea2ae6c4fd0f8e1a0c46987611a52084c10a820d1e9a257469685b70b6218ec2b180db00912eee3498bba90ef21dc62955c987d24e4aae3c7db22e556b634c8658ab531adc27155a583be276a865d1130c6a2fcc86555a1928a2c9aacac9391675564e7de919eaaf70704096552f9d86023aa42c1f3045951f68ca938322be50d63a2808ea4474b3c91191a8a1bf23543c183929d771f8ca424df9841a18c484b4a119bf254bc59b8cfb1662138c87c8b330e0a125404a8099166a20645088b0f22fe23b492b8ec923de437c3908923097a51f475d50dfa5a2325486f51ef83be0fa42644a119bf2138c3828b2d0dfe2cbc3068cfb1662125459a873123de2b049a981df142244ac57b51efa2422cba6fccb351bf21c1459694350dfe2cbc306935319fa48342ff901309c622448f7957aaa9b1f946ff51ef8fbe3cd26fcc7050dfe2cbc59a9353165a18346fc86ed204a4fac48f95c51c22117c0cd91ef241a2114809957aa3df2cb437f8b2f0c021a648f78ac121aa44845874df9966a2cac6fc8cfd1c32553459b4df9965a1bfc597860d164e2cd49a98af71bf223a486a87ab2026251c59b923b11121c2c6418f1d23122cc286ad4fd09c537e65958b290dfe2cbc59a935316661cdc3de8c271bf2483486a5353ab2a564c90fd353243d565659c8ebf0dfe3a8aac9d595167627f4ac9559593fa4692ac9d43509d31bfc41a88831b8e1bcc70986f109d221f2887c8d101ba443a6e2c6071b8955de5569565849e3e6aaacc49307ce130a010c32b0bfe1f9465588cb198207742f48a75098e0c240105543aa8633caaa2ccc3108a31947b09543924a089c7094eed9dda088c0bd55338e622f62a97ccfd241a404c37f8b2f18f233ec5958b312a5e4894a8c552f93fa2cd2a8cc6071e3954463068f1c934f13f44d3550f8fae14141cf53538dfe4d4aa7dc33d01aa0daa318c8cf11a6235c31854ef91d21f6c4448e690f5648c438284e3256a320c6ff874b0f4e17fc92354e99f2a1d7c3ae820d09e953963a5874d27a55366346919ea99700c48524f8f867e25444f1897325ba3e3aa2bc1c324e550a634c86530c3a03a29fcca89024d4fce37591b90e420c6a4c1c90b13054bb601292eca7cb19e49f94d3b8cfa3a5a63ac72f1a75031e37f80c68007000c63a476991aa1da2997c65b27f14a8e01295949f1b00747c64cbd866e32f2950cf8b28ad37863df8de089b71cdc26d4fa7a5462eb2631c35518c520a60b994e88f631ec44144e598c464f926efc34f285131ee4408e588c43188463d4a958c322a52510c6ed2ac921ae3d8886a91470d4c51047ed8696377a30ec61b1f4d0d5e95080ee82f7186c1ab40ef86aa05ea047c0ef011d05b60b6808e82cf059c047417382e6023a093c127011d0396072808e81d303a404740e781ce023a0bbc177011d0316062808e86af187404740c18182023a0bdc357011d032e065808e8037006c0bd4019803205ea095c019025504b600c812c82630064098471986964cbc47987190e2e320c1d888a30fda31baa43d5af16854abe1a58ddf155a128c957532f91ca23cca4383b10c461c5c99754b5928e2d1aa43c1210cdd4a3e1c68b9ea083251c5b6501196da251c59f49af8d0e40420ccc6ef20560664947483d907a20ec4198178907b20ec419925517122df4306883d15aa52fc74e8b22907b20ec5be925517122e6c419883f1ed220f499f94b5290e26bc34e9040a97f52b49a5504196fa2e6c74b8b5e935f040425781db174a2acc5398a2b0eaa4104a59900316de2bc4a5f815307720fa41f78b231616044c1208337022a0e3c4d7817d921a05f2a5fc10120062bc42a981db0c1a29cc51580cf033e03c458591130d8a18e47e684a907d23f2c59181111e2141060ed94bf247e068482054bf96be14b45598a7314562bc402a815707d242e459154b596fa19d49ad867d29662d7aa43c83b16fa521c34c869d16de3b345af54ad9e7e138aa43cf69107649545c49487295a52ce07986ef0a2a) (ReplayFast.packedGroup 6 0x1cdc55388e90fa622243d18ced09b2538c2a549cf95262a6c33e87791ec21ebc98d482f902e240419c88d90eaa28cc041808100fe016c4f5805700b210b44a2893912862a3c55b8aaf11f230c410281e91ec236f479e838d105e273c4ba89d917c123e61eb83c107b229fc5438a7b0656124c8f74757920210b419c9653123624e44a195b90c0e23643ab8aa32c9e2a8c30388d9155e28cc041808100fe016c4f5805700b21f7c3e98a931b7a1a0c79e838d0e762fcc417895113a11d5e3ab88f90eb1593e48083392ca624e4adc860711b21cb4216891b102e1de43bb820509da37b447c964eaca71b1cb28c9392b71593e31a89390c0e56e26c8c5150d2e195432c88e10d8636443be4f7d89a63df2b26c5b50b66246a89bc32303be4e4c264913d1af53ee61a58aad226e3ee2b25c5070b721952b24cebd011d591e27580cc9f7f1efc3e88b611f7e2e72b22c68715ad506ea0d8012ac871efc5795641a4aa03fab1fc3d715e558f659283cb15e5529608094a4ac771f4c03856398fb601c2095cc4b038604aab1bc34b263958d639a9130ac67264c10c533d85360bd28fed33d23fa4b3a99ed33d123d13464b3895109a21aa20b5c6270346067c0b5859d019940164789415200a0ec20c3c18703160502b18c0e90ca958be16d819f00f92d2e5698b4b16420f145bd562d970a1b1c5b5562b8e860dec0758f690ef158a62fc85130af9589e4d480991cbd46fe1a591bf1f15589607a8524a1772c945bf962511a642eab12cb7f216e2c92b11c1d720d5126620d849b0932004a728c3371ca12f262918d3c8217042c0838bc8a6d702649b5562181ce0332a1ec08f070115265bf943d1649095e47086230f461e942a48256ac3f1d2c3a6808eac3b324466a9082ac37148c738462d8c5a1d82235c10b08d558660808cbea32f465c5ce47678ece1952b0bcb9b174a21845d056159eaa505400956139102203ab08c4f70ec1583e07580ccac1b1d5477887b32c1727a45ce4c03980627cc36085e10025300e0ba8c02ac13444c5bf560191ca193aa3ac7dd1a09423e09087071aaa32163818012865f124c1f481df23de131416b832f2232495a2afd0f909c5149626a822b190a19541c0850f1f1513561c19601070d0016070800528e904d629284d5211e04d42af56078a5a2cf2adec7452b79580647195bd1f15116e70a845b2c0150d63a39434ac031bdc70a8c7f045658041c2960591c63e2cb01c50f0ef9580670a822b0dee31fc326877d26ae50d2affc8eb126e127c38b55f7928a2c2aafacabd15f22bd4afa8aff078a2bdcafb95fd91d2576cafdc89f09c557e64a38b08abeb1c14afa55f792822c32afacb0d12822be2af9c77b0efe1d1c3a288551092110c0b688a4abe3089c14655ef8b7203e472c557798c655da6ccc42706d219ac6cc84b0abdb006c1ad55e98dda4132aefcb4d16462e6c1e18af0abb724dc24f84e2ab6b1c24918925700252f0e5aa8bc316254c169828b7aa53b2c1494e8b68a93741c42715315867e30a2963c1d7098a1324228832e9fa31b1c7e851ab89fa4b1a8a7cacb01b62d92860c81b1c0d40be1208e04a0431d2c0934f718c1a06d2725c5391c953cc62f388aa9037206c98a42f18f1a0bc43c34ef787ca430238bc71720413b461958cb98bfe453a40ed05d2371206e40d890f12723b4440e8c618646138a40ec90f18c2207449c8ed11036205c2718911a78222442ff87eb1185207648789391da21bfcada881b102e207424a93c10bfe1c143938cb91ee24b444ed867d0c1a3bdc6ae95da903b205c40d890f12723b441958c8d103a526c37f95b5122231846fa804303ae125c26483e71dee0cdc798481d921e24e4768881b102e20748d5832b205e125424b8c8d008540be195805f2786075c2fe93c1205e010a40ec90f12723b4440d95df121e318449c8ed10dfe56d44888df5103a3cc646c860d0e0a3dc240ec90f04ca24e47688913066a0cfc40e843f091a106c3828a991ee257a47989113019e0e12af4c90f12723b4419f881d091a099419a843f08362a6463886ff070a421404a84e2a2873804271510b8f8e158a630cc61262922de0eb88b70bfa41aa630cc61121e1c2c8854c61902e206c4b6890f18c224e42718ed09c83181c27e914298c3243c630849522153186487910b10360c8c3ec8cb9121e1f6c13387af2bd23bdc40b86ff1d0a4f0469995b50e0a1c9c2fe8f71098e19f430684252466526c80988d91c821d6484f81e918c20da4a968ffd0cbe19845c78b31016257ae29481131f1d207659a881d166157a6487910b2bd2124c98a55e99cd2206aaf3c2fb002557963ed82530f4d575644595d4abc73c9c64187a6a62b251498a456984a6479c1ab87d91c4a48dc0e080131e4e0beca5395010ad22312a9cd5152a7157864618e2f1155577e9068ef6a71f0ca48dc496d9e4e25b49c755dd91e231b29c7cf2700863dd619188c29b470d046d14caf8436229a5dec3eb195d046e4778bbd25de047c08d8f74977b23bc4708bbd0c4549d679388c4995f04845e692370a8e03ba603c825103a52a2133ccaf04ce46ac1e58ef7180e0ee499c927503be46c4271527584ce442e49c8ed0a07b1a7485a4f7196f220745ba4f3196d620745b34cb996b620745ab426795e2099c1eb8b0a84cf2bc413383cb1ded))) (q (q (ReplayFast.packedGroup 6 0x1f6c5ca8949973a252479e897117b931d67a4832b040a31d47288b7e9e933b4489e8e6098eb1a2c63a8ed1227a42d263ac32b1d16014c146902b0d861bbc89e891b22e6217c7648c75172a30947b0874324a131d63aa8c752c16206a79fc32b2c721b647308e5125bd398634b90b49ca32b5c086820500a63944146462f8d1618bc5bf4aab81a21a9c49c8ba7120210b419c90dd06562aac1b48bb703022b5c7308408955703443538939174e4374195835f07b24df456b87fb08ce3d545548e8b02ba58e45c5476f8f824c5a07fc83301fd0db60688901085a0ce46f6836d019e2aac3b74e99804a1b3c7ff4c31829e054c34e8054955743741af83d707b224e4100937d15ae0cac7a487fb1eaa3a2cb1c87e10fb649845ca8f09173929961af83d704020f0458895a527d91fee19591ee8edf034494046a781a2243c456934a81ff1d0c07f40d1921e1dbc068933e80873cec02141e991d2224c98d40d181a2138a021d31b0e16226402140d18ede03444879441092a0264216833912021dbc06886a706d230c437f85bd1e7e226c8aa8f3b0e0a23743fd80cf121e250ca1f8a6f170e2dec30688d903d21cbc5c88a6516da1b1c33c8bf30c6a246cb2682c925d929960ef8699248a1954ac58a648ff71dbc37f87fb12862e1c5908b7b19de363a3fdc94315a51a9e1e08943173e52b459040d18ede250c06883d707820f645778b2115a61a960ef840ba5a2138a068c6ff0ede10b44a18b87144e16f4480890f067230c41b492e512361b2c36680d112ce3d3c10a82bf15de2e4420586a50d4e27c43fd943f10be23a4a8184e281a31dbc37f8b870d8e2db43618a2714de033c10283391b5a24042168aab11b21cfc3988951172203446c88ad303be1a6474c86010b861962972c76f085a250c5138a6f0dfe2e1c19c85bd1202208c3b388d9256b1834488c70516f51d9e480873f104a1d9a3b7c6ff256a1dbc38289452b691dbeb1692b5085a2404488881712361b0c37f890f06720d7c1ff870509c6224424a83232caa232497283b90edd4b9626192e52a7d1dbe3d788d30c06205c1b480cf0cae13b43b7875d16ea3c845c0562da56a24a4a43c7051c714ad638289010672244446c8945085a205c48d964f0dfe243c95a94872c5a4b9c474931aac5b1cdc397962d10662d9c3638b80a56b240419c891111b225141ff842d102e246cb2786c3256a595c90786ff121e0d7c27184952caa0c8c46496590e56131cac586750d321a5c972807d1452195c3b78d091e7e597699793ff2cb71cbc5ba56599172077442a8df4acab138c24a85c7117a1c8c3939654acaf2d1c39b872f2b0e20cc5a25655ab1601f45148653241f483c0bd52b592020ce446c872d128a1c242718e6911d2361c95a84950fa62b7c77a8b44aba71c8cae949119222593e44884e2abd71ef46c155b5a83a18345a0541d928a2d0a4edc945149d24464888929120210b419c835f07fe1c1494e89db26362374474941d16ee55a44f883692b6a38e2a0ed31b11d2237c46e929d0e0a1bfc494842d0672507471c927107820da4adac0cf09c64f0438f87230ca5507648083390e0a4a7480087f10b7a10b44f888d90e5a1cfca908b1d143e299c1e08c3106d208143bc87df283a2d6432f8fb32bd6198298dd653126d276e37f894516862d0430689f111b22d1c39888e91cd22d143d581c519064622488c42d067224444ed9586a53b23b4ada49db91061c14480882f0afe1bfc487894516862d0430688d90e5a203c14a840708ce24dc27188dd0e120bdc3548e5f26da1b0c327948692231bfc2de8901085a0ce41ff931b1222206c5c28a6b14462e3c4ed8ef5123630c457686cb0d9a08544b38aab1a121f6c385896c92231bfc4948901085a0ce41af8883105e15fcb29855f126e1c14271964f11ba1c249e083230772397c38f872312220da432783f31c72453c94e88d90d521cbc3638b66ac9f138c45c91dea63710b41af964f040a37b498d89db93b60f640ef8ad0a74f1d0c9d349db86be0f5c1e083d904022c7c568849313b5593eb279653892a138ab27cf611252240421683390e0a1c24271889127820c8c2ff871f0e461c9c26483b906d2033cb27877d0cb21cb4b28ce3911b1593e37f8901085a0ce472f882f170a2de45cb8d3b16b54c6e3a18883101e29a46bec7e122e51fce3f0832b07ce0a4a3b3cdad0fe61d9a555c6a51e8e07949a4482f9022203414a88db1afa101a3b3cf1908151d5ea7192b48e2723843b345bd885a0ce42de80cf06d20f4c547893912862adc47c8aae8b7b016c02b80810106016403f882f29523bd453f8757152e240421683390b7a205c48d8939128a250c3618ab72b722a3c557902b1536183446c872d0e5e1cc45538aab0e261f6c474870b29a245522dec42d26362a7c02d80570102020c02c807f105e52a477a8a7f0eae2a5c48083392c9e2364301860d15361a2c81586550d86172448d89451286206c49c8a8f155e2adc76885bd0a35593e3978731154e2aac49c894512862adc5478aaf1126571a98dc6a12ca120be417965093b32514547482f905e18344e8ca9b139f24e43828ab6905f1d5c54b8083010201fc02d805700b22404216833911b21cb4417891b127225144a186c3156e2a3c55788f918620da410280cf1b2240ac4e7883317ca) (ReplayFast.packedGroup 6 0x332247ec67511ca3e2c47e8a9b0cfa19e45498a971203141c32a48fd8e9224023ccc0a3013e1ebc13882371f0607fc132952d0a4a016402d807f0102020c02b94a90e921e644728f8b11fa19d43ca8a9b1203151c3d694570ce523f6067809f0142050453d80f5152e23f440b875b0c7618e4361860704f22a7a3ccc0cf0f5e3e0c10280a3013e09c411b81ff04ca54b402c805b00fe02040418057295214943a480a10f32050453d80f5152e23f43ad8d890c7123f68628a930fb22abc4a18947156627f454747998e921e5454d8e9b17ea1c1ca0486228f2b1a0433c87988a4b07fc3d7874911ba237c47488f10f2a23bc55b8a871536149454987d90f3b24fc5574799952e03d453d45258796016402d807f0102020c02b94a904ca027c052867d2a5a3e0c2b1820509da13f454b8525070a195c89e9387101a203c2df82d100f9149605080cf01ea003c53d41ff8f5e1f4c3ea8a9303fe149447888ef150e2a6c1e5867d0f3914960ff87d515261f4c3d7852515060f5c3cc879c8fe7250c559479995260994051809f0cea19f43178a9b0ce61c1c93992b3046e09c2292c1ff0faa2a4c3e987af0f321e7433a80c90d0619f43178a97153603d45f1852515661c141f78ab7127a2a3a3ccc3df0f3229ea3cec0a3013e02941388f830ac608dc10284ed140a08e49a5479983fe0ee41ed83cb151e2a1c1a588fd1c161e6c3cc825904b616640098383070208ac21f9233056e1644408479b8e921eb493983b28b331d243cc825904b6039c0098599101907fe13287d500aa2a4c3d7879b0f2e1e7429187490ece19d434186890cfa18bc54b8a7b1536239c2a38e9b0fe607fc0fb96408fe703a404e96311bae194a3b3c09f014a1582317c6830cfa332454b45b197524da465d45af8cae13b4ace45338e8608ac3bc452b869645d211dd009047632dc2eb8532897b1d24873442d83ae1ca4204c887118d0db61f7939285db2cec0018b0c85430ab421041658e9e167413c93af1c9905861f68cce826b0c9403e41098d2e237465340ff80fa46e465240d18bfe1f7c28a88cb06524672002c85510925032001c901085a0ce406886a706da081449c8ba702122bccb1f8ef506d22e540678161000605fc5db8f6f10aa2b5c5b881df0d32364402a8f6101fd000e0b0842d0672034449c81092c7e0da40678af31dea2e541b682071e9e1a9c5d38a77004e08142de8901000605944b58967133625dc7a388d905da246c36186c716e236445b0902b0fa22dfc33e84090542001409a8f188813033c8158b7f14ee009c19c8dad1f663ea2176c76721310596350963f06d2033cb2686cb1236205c2d885ab02ca44043544165ac7e2bcc6c88fbf16c201547b0905f15ae077c34c80ff82a24194a524003885a0ce40688939021258fc1b480cf15e63bd45ca86a7174e0db410289011716000cb2680ff12361b3c2d78b711b2241245b086750d321f447b140ff904603fc5d1400381a224e40848af31dea2e543538ba7171658ec21683392c7e0da4067836d040e3d3c53b8027040a16f44808d2d02ca246c40b800316e24124345877916fe1cb4a8b4003804e25ac4e98d2d040e3d3406a88d900063ea20b2c36d004e034449c810915e63d3c2de8959130a25ac4cd8d2d1dea2e543538ba7171658ec0b0842d067258fc1b4820714ee24043698f4d01aa23647d48e990e722e8c1508b9d24aa05940d3896c82c3034486e410981a2437406886a712722e9c1958aab06da16f4480833906be04241ec937d15ae1fec7aa84671d162604554963903ca0afc5c581611291042606886a712722e9c195836d040a2404216833906d2033c2048b6102122e543f082ed15ae014c06d828d0fe62dc459284bd20922e2c29595bf0ca60434306817b23b609345ce452b8fc20cac8dc86ef109230948b981931c5e3d8483b44bd81a224e40848b95085a0ce41b482ed15ae036c5b886a7174e0db410289010812014c3f98b250fc20cac14682370c5d0bb606886a712722e9c0848b950fc210b4480836d040a0ce41b4840916c2033c1958aab04ca009c2de81df07e65694745828b08ce320c4c081c103ca0afc0a982190cea1a64349899316e238e4056896a8213034449c842d12020db410286a7174e0ce41b482ed01660cac55585bd042a08344a4810915ae0fccad28e8b0516119c7aa8237071e2c92084c339120216f4068836d12721a9c5d38aab041a10b41b482ed016608544a4820508122d8419580270266036c0298b7105260a341f38237164a200c1c78e51021211d45bf8cc90d161c1c2954409819e0cac76887e51956205c774891b15ae1b0c06d8b711b221a5c5ca8659235e13b479391e317390bb6216833906d2033c55580d10d4e24e45d3836d040a16f448084092692119c14a81e505da0afcad28ad7211a036c5b88bdd03ae252425e8ed11956364434b88171e4e2e5448d8b9d0d86478c63ac4ed0cb112f60ee81d708ce56941958027040a2d840298293051a0f9c25e8b2508ee39445bf8cc90d1614ac5ca880710aa0b82295c23714ee1f1c40181010a562e74126825124ca4bba295c52b196d25261328a77004e1ebcb1c87e10fca1f6c5c58b9512922d825eec3692b4a2b5c06d8b71211a033c195826514ee009c26484c707ce2c9479f8b8b1e922d8463a87af0fc2)) (q (ReplayFast.packedGroup 6 0x3460688cfd150507fe1a584552639034603f808100b2020c02b805b01c636f43df82650146027c1af82711f0654b40ff8205150e0d7c1a8807f01020164041805700b6038c6de8a39225a2a7c54580d10b762a6c2de8a7b13b2033c06d8d47152d16f64228351125201fc04080590106015c02d80e31b7a1efc34981210b7a41bc88d8f788b77183473887831419034642283510cea16ec53d86771536250433c867d151e2a5c0688a928cef16ec53d8675108a0d4449480e3024216f4549911b0c5e1df48408bba8b7b21142ff87df0e063cd47c994668b771a24340868715262a6c80a8a9686a30d445578ab700fe020402c808300ae016c0718dbd0f7e028c04f920d150e0f2cab643bd91da0d2c61e43518fe616ec02c805b00fe02040418057156e0d4437f95b901c636f464b845513fa384c37886ed12422f9416e82d3263e2a5c484801f150e181c93f8a8a86a301fc04080590106015c02d80e31b7a1efc1328a8307ae3644a96423181b61a1467141ff80fe020402c808300ae016c0718dbd0146027c1de956c82572a6c33b940a81c7038c541812b00b2020c02d808100ae01fc0ff8be504ca0d4455785bd295241a45598ca503ee08c22dec351155e038c09588e304ca1f4c4f587d1152616f40fb8f370eea142407793e3194d16f60718a8302562f8c6768ab30a120d6c2de8a8a93d70d4455787d301c62a0c5ec812b11be2394471826513d6211455980031f062a2c10293b306b63e3467649eb86a22abc5ec8cd91ec10d460718a8317b21f3c6c8903681c71e5c071812b11be07fc13289eb156611541a8892093d7250c49c89eb155d0d461f78455192e474c2e68aaf1b22215c16c939281c7038c55787f301c629ec0958f8b11ca09941a88689155636221a8c12b06962a1c7c58bd911be23944718350955729ec33a80c91c8e02fc3f78a338a0e193a1a8c09f014204fc080810d1536151c3398f0b0e3a4dd2071ca7b03fe04ac1a6921f17b20cd402c808300b6020402b807f17ca09940718ab32422317490c8a9717de2a7c3038f1d06a21f4c55149eb95562ada071ce5102563e2c26681ff069a487c1af8bd9066a0164041805b0102015c03f8be504ca28cc051809f13d63e0c13881e306a21f4c3ec94a915261cc434488d913b202dc6038d291e36038a1a8c34b150e237c471809f014246fc1a88a9315361a243cc4e51825609943d787d11b1346fc5494bd98256158e1eb83cb15060d2c543412b80b2020c02d808100ae01fc0ff8be5025608142b194a90e623624557881917b1362602c805b00fe020404180570ac652a43e48d892515391e34386ed152d36266c48ab30ac604ac102805900b601fc040808300ae52a43e48f8307b60f7c547917d14f5362602c805b00fe020404180570ac652a43e4812b040a07fc6c58be48ac736442b18aae99b308147c14c959b222abc4a08939151e2acc3768845250d158e3e9856315261f440958741040a3e0c1eb83cb07b60f7c5418a87151e29ec115822311e231bcae08fd90c4e188c0bd8ab3108e2a7c54d8a970eee1b1cac145638e82375c6c4856304ca04ac6eb87410faa1ea476f8f27111a07cc4448ab718a2250466c8a8f1566075c2488c95045b513411645638ac6375e5578d919286251c5eecbdd156536264748ca7956e24e48d08ab28ac71f543a08563258633645594563952e150454d852320a104ae02c808300b6020402b807f03fe2f940958a83194e2acc8348aa3194e2acc4a18aaf0e821f4c7b08ced0ac61f445498cd98bfe24e455b88e911121c2ca708cd88ac713b43a0812b15060f5c6538ab312862abc051809f04e208dc2b18a930cd22aa22b1c09f014a417c2b18a7b0d0618bc0028a96994f04ac5418be397c62abc652c3d700b2020c02d808100ae01fc7ef94a904261f247c14be387ae1f3c81b894717bb33ec547412b82562f7455949d9813e02841ef814082572f8c067812b013e02845fa8795151e11541bf83ef13b12fd61dc83db06fe11545474be38f2a2a3c5ee8e4715652f763ca8a8f1272250c55b8aaf0e1623a4793931a8f2f2a3c3cac94517c62aca095c7970f2a2a6c09589cf939e2aca095c795153623bc33a8be3151e11541bf83ef07c229ec05f86890dda2a4c7fc85410256141c72c47978f2e2f74559838508aa2a3c5f1c94719fa2aba5eec9391286251455b8aaf151e2aae444931a8f2f23a4477838315361a0453d83ef2b3107fe0ff879693b3050453d48fd8a2219623ccc10d027d1e5e5598aab13b116663a488332c2507fe0ff8aaf0b3216ee4a38a8e8b3307fc557893f11f914961ef83cb07ae29ec5438a83264e11547ac41ff83fe09943a48881106a203c40688c311823a8417b85bb065a319474941ff97ba1e641dc852503fe1d2413283db07be0f2c1eb8a8f14f62a1c541845525ae3ac41a5837f17a2382c54c85990f361e5c8e24bdd95661e641ed8a8f155707a4554c939156d274e1688e128963028c05084690961266e55b898192722aca47ec1e9156d1e660ff85250f5e0994051809f2a5a09c47c18237040a1e6447e8981155e1fbc4cd89490709266e7c5853b140a24fc55b49818f5e1d2404f80a511021f643d68fcf152525264a38a8f127b11543f948fd91fa0e0c5fa862f15261f645578947151e0fbc53d80bf0d02) (ReplayFast.packedGroup 6 0x103a61ec5f70025301e3759066802b238400a4bef81a229fc291852d1bd62a9a554c26b2b3d028e0688a7f01462a9c3ee8aa5156e4a7c2078aa9155d103e4a38a8f21f2103a051c3a70146020c040807f00b6015c0528059154a2adc5f18aaf128e36443dc8a8f29524c6c42f8bf51e762fba5facab72636217c38580a30106020403f805b00ae029402c801311322fbe5f28819115d2f8e5528ab717b3034453f8aab8fca2aa62ff8dff09c5266e7de8faa929350d432b479d8656266a282c7e304520dfc4718cd11f150e9e28283a700fe020402c808300ae016c6de8a8b01c62a1c3ce8a9315522a3c4a48a9b11d62adc4838939127e2acc55789fd19f633ac63c8cfd1bea2a7c54b8cd71505252603f808100b2020c02b805b129236f2554c941156e23ac54d89498cfa25223cec0e3150e2a2c19f88df0ede034453f80a3154a2adc4758a9b0f3a19d4340867914f62a5c027856315062aa454784691b312aa602783f303be1e2c8014aa581a229fc4a08939127e2a3c5598aaf00433b440108a39909631923ceca8b01c62a1c3b7865b11ea1e743caca8f0f2a2a0c4e7c42709611e7649495b90c1a1bfc03f808100b2020c02b805b1b7a273c3ce8aae939f038c5438a8b067e250c6c88ab313fa34223cec9292b7218340718a8701a229fc19587e519be0554ad28d5d14f50e9e0718a870a0a2a2c19f8083010201fc02d805700b223a44778ab71536241c4a08939151e2acc67d83a713fa52a43cccf1d17c914162828799151e12343ce8ab693370fcc77145058a0a1e64547814d13032acc0688a7f128624e45578ab72b4a23ac53d86858d0a2a6a3ccc945128e1e62282c9810a0a266a4c0c67511be038c54380d114fe020c040807f00b6015c02c8ab72b7223ac4748a9b1b7a1a0433c867d0c1a29ec54b8a930ac6042454183370fe652a43978981156623fc46c4981a40a40923f9c7e323951e7649c893f0f332acc8968aae8f2f05b403e47678d8e3542342c0e3150e1dbc04f80a10f3114160a68980889b237434c924501e6201a107c3f320b5053646f8445089a355c49140e381c62a3c4a08947156e483455740e38f2e038c0a68a830ede034453f809f0142141453d820f0282033c06d8a971f7a145434b8654841f1e5c3428a9b01c6034453f83e71526014c4a48aa704a6083c9668523155e1fcc3b345058f2e1a1454d80e301a229fc3ce8a9312922a9c10787d70a4614143b387fb0fe62aba4a4c7bd0a5a1d9a3cec1df07ce1a743f19003009e3a34978811d2c5201f40cf95ab1dfe004a3cbc6851536038c0688a7f0cea1a0433c867d14f62a5c54994b31f7a1f8c97888068d0b273c67d80e3829a2a0c041808100fe016c02b805929521a141a98a8b01c6000c55989fd17ca1cc49ca83a715361c1455b89490a0f1c0c7aa43a78c1a181454f8589152d038e0a688e501de141c0688a7f01c60e9c8018a930cfa423c54d40e3829a2394077850706aa034453f80e30f2e2a6a283c67514f61a1c3448a971526141c754964a8f2f04849548d551f35038e33a80d114fe0f9c0a68a830d0219e433e8a7b152e2a4c0ef87fb06a22abc8dc86eb01c64f2a342c0d114fe0f9c3cb879d14722abc5528a9b0d0229ec0ef8684954b034453f88f3075e2a24ab24a398cea034453f83e70ff629ec34386890d022a5c5498a9b0fca17fc4798e4b27f20ec23cec05900b601fc040808300ae52a40a68a83090e124c7aa8a8b156e1e746de872f141a1c0c37e8a9b0c1a2a7a3cec493156e05340688a7f0f3a0f9c08c874b25111e5e3cb8ab71292053454184871516000c55980d114fe0f9c49f8aaf065628e44258cc118ca3a5251ccf5501a229fc195856a929326040a68a830ede1e740688a7f013e02843fd8a7b0282036c63c8a968f2f0344ad48a7e8cef17947aa414d81a229fc1f186770299149604f80a509fa442a0a6ca7b0a4a0d2c0688a7f07c61dbc04f80a10282033c1c08949155e05343cb49eb87c61f8ca3e452581a229fc2928a7b0d022a6c38388f30e06004c7c384a31eaa2adc4cdc941151d14961a580d114fe149454d8679152e158e2dd85628a4b034453f83e30a4924f622a8ca918d11dbe1dc80d114fe1dbc54383c1079a0f1c5418a7b151e077c49e832b06da115455991e1155124f60688a7f155e250c6c88ab308aa3ed49c8904b18311dbe1dc876f14f60f641ee8a83151e0534557834b01a229fc3ce8ab7092624f417c9558829b034453f920d029a266a4ecc88b094d23e63f08cc2829b0cac0ff8455044a053470981dd198232c23f9c0d114fe1f343e187b915262a8c553878386ae543a3b7c3b90cee2a0c1e98a8f03be034453f8685155e0cacad2939311f23d5455b8939156631944259115209d19de3ca8a8f03be19dc5578685927e466c55b46778f2a2a3c0688a7f18d2483422a899a8b772a9410d817a8ac703d4552822524891496479957686a303bc283960081c731949048ab30d4e2a2a068c563153603441ef8a7b07b62a3c1dc835100fe020402c808300ae016c0718dbd03be14945f2876f15261a7449f8939155e2acc88a90b48a4b03441ed8a8f06a224e42928ab28ac703441ef8a7b07962a1c1eb8a830ac60ee41a880e304ca2ab47dc81f317ea2602068c3510b7603444c045bd86a647e22ddc79d06a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x290ca078205078209bc51f4a838f7a0c8401a803b0ac2157434184ed14ae33243274a7f9282293a53dc8f307d6318a0dec32114b61c0c0de89d18e0e004a0dec1bd0642296c381893f128229bc5278f55064647ba131c5ff0fbe42b20dec32114b600e401d8a3b13a228fc1ef81bd0d121a1c5298a5704c640544f5c93914e506f63df8039006a00ec13881bd0f2232dc3c7830d14de29ac531885f1066230c46387df14a617ac2b049d194760c8401c803b13a2290c70789db14c619d4344868714a6295c3f187bb081d276e1ec8039006a00dc01d8e0f14c606f43c8813d14de29ac06d87e10e8620cc52b92e314a63f843de8dc893a327443c08039007606f453789db07ba293c4bc826293b700e401a80370076383c09e929914c5274601c803b0d121a1c5298a5713d6098a4bcc22907da0cac3f0915f05260a2c4c092db280a1414a2f8053029225e24c0c3ed0fc208a4195829322be48cc2298847184a1dfc3a292b90a26039c0294867837a29ba3ccc0390076383a3caca770edf11cc05546e3807200dc8e692948d0b0f4c50c46678a1e03ba230cbeb056a1182317ca1914850c861908a5f0c1a199a258c65b096114967d782271c2912c633c9104881f1e4453543a78d02408a190c03700760e9c5298321230a295a1d3c039006e00ec3de878d11a6476a190c0390076403c131ce0f14c506f601c803b0f72219a0bec8e10e8e1d14b18414382864a0419190dc8287015c4a188ff121e0b8c47488ed11d6050c5bd943f144e2db4590833f27c9050e02b8945121e0c84191925d13b62c445038adf168256340be412b91ba1a5c8dc81090ca61cac03e80f32321038e3ec8ce905f639a2068cb150cf22c5a051d3531d4624345c4409fa71a2d4c3418b6281072dd45668d3d1635020615a82ad02e605a42ca807c80ff025404b84990379016e3bd84d918450166086839311ae357202bc05900b601fc040808300ae04aca54809f0f862abc3e38be3152502864749142813f028c1318aaf127e250c4a38ab715662a3c04f848d029a4bca04fc525081e2a4c1318aaf128e2a3c4a18ab3127e2adc05180d114fe2a2c317809f14f60fcc0ef80a1098a050c2f98c82813f038c5438a8b067e098c557893f2b7212c454b8607156e250c55986ff128e2a3c09580d114fe027c54193a31f6a3422050d1770de6306204fc4b1152e1dbc04f80a1074d18be1318aaf127e56e448680e3150e0cfc29284b1152e181c4a18ab300b2016c03f80810106015c09594a900f21bc44928bd10f3114962588a97081e2a4c1318aaf128e2a3c4a18ab301c62a1c2128c6508aa17e43788a8322ee147453d44b1881e2a4c1318aaf127e2adc4a18ab3128e2a3c02c805b00fe02040418057025652a4051902518ca042498d830717e9103e1318aaf128e2a3c4a18ab3127e56e455b805900b601fc040808300ae04aca5480e30a4a274454b426380b2016c03f80810106015c09594a901c62a1c3b78263151e25044a28ab715662f645498525152e4094896842509622a2a131c263156e028c207830509c5103e0688a7f04c62adc5558a9300b2016c03f80810106015c73495a50e0a36f49ea940a84c7098c54580a3046e038c543876f186d098e02c805b00fe02040418057025652a41318ab712722a945598a9318f2149454b4263891a034453f8aab0e0a450cad2912d27aa2602095cdd704c6034453f87e10c5e2adc095964f22e504ae0688a7f0c5e2adc5558a9302562a5c9078005081e29ec38286848c5f04ac54b80d114fe1f841958cc31929103e0958a970d1218bc0028a7a8257034453f87e10c56098c1958cc3025624e45528ab3108a3194aa1412b81a229fc131832b0fc2028c55b812b154e0944444870b187a2322095c0d114fe2adc5558a930f7a1c14095426381a229fc3f080a301c62a3c4a08945156e2acc422912d032636d4a77822104c50e9e06d86870281029634685151f7a3aa2051c0a5152e1b8c55b80a3152614945518d91155e103c1d380e3150e1dbc8a18a8b0f2a034453f832b19f6315c5598a831b9e29ec0ef83f32b4a477c74592068dc7028c54980a5152e1494551894112722f72052c40f01a229fc3718d91155e029455b8941192a2a3c1958cc2814b1b8c6c88aaf01462a4c1d380d114fe02943de8aa711124ac2052c6e301462a4c1d3809f014a329c33e8bef0ac11b8e0718083010201fc02d805700b252a43718aaf127e250c4a38ab72b722acc54789d1a04a1bb467c8c97088a2f9490f90130e6232a2371c05900b601fc040808300ae52a41d380e3150e1b8c5598939156e56e48a188ff15160cfc54d8f2113a12a6e0688a7f0e5a1cbc6898aa68dc7016402d807f0102020c02b94a901c62a1c371912d153e364c5458be5243e0cfc3988f2115361c1465249cf8bfa48f2207c05900b601fc040808300ae034453f8c5d0fc252a42078dbd0e5e01c454f83a701c62a1c4e78ab3127223fc55b914315160cfc654cf21194f1c1454d49cf81462a4c02c805b00fe0204041805701a229fc62e87e12952149454b89cf194b2adc4a08c79151d14963418524939f01fc04080590106015c02d840f1b7a31741d380e3150e1dbc91d8cfd0e12450c0aa8a831516273c5474c5d881e028c5578d910fcd103e0688a7f0fb62abc49f8ab70e12) (q (ReplayFast.packedGroup 6 0x51218ac03914b61a0451d8675006a0e9c0558a4f072a03d403a8a3f0796291c1a593071dee0b6c91991b911f900e601a83a70156293c1ca84731486272c51d83df079a28fc1cb8a46806b0e9c1ca81bd14ce00e401a803700761a5c2c48a3f074a1d0428a87d5062a4ab43bd8603040a198c47b826e874b162451f8039006a298c3e48271061a0e9c13b8a73037a299c49c894314ee0e94537458984ee29cc2c4894314dd16261d383950156293c0de8a67065615766558f2703ae3d2453a447387ae28fc0558a4f07820f64523908f14750e9e529827714e600dc01d893914ee1bfc3828a5f14b6183433e866286633e2c9eb4315872a332452d81bd14ce1d043ea94d884ef09dc0558cfb149d09de1ca80ab149e298c2c48cf90dda297c5358cc714960c54521833908e609dc5378819066109de0558a4f072a1bb423983a7124a319413b8a3f037a273c533447384ee28fc0558a4f14c61f0c3e38a6f0042294a1d3c8170156293c1ca86ed198e292c18a8a430672162452f8cf914d6298c198c73112120e5446c8ec50c0618342768fe514b50c5613b8a3f072a1bb40558a4f037a299c0188cb084ef02ac52783950dda09dc51d8315192e290a18ac3df062909de13b8a4307ae0c5213bc3950dda1a640558a4f03be1cac67c8cb101ea45f41f791c704ed0c5653187c9207502ae18a8a6f0662291c1e381bd14ce00e401b80ab0cd611cc52580a114ed0c561d38331148e0f1c01c80350629103e2259024874f0cc45238039006e0e9c52f86ff0f290e9e1988a47078e28fc2078a3b074e18bc2ae83950662291c1e381bd14ce00e401b80ab072619ac2398335149629dc5fb87fd154202845358a630e961d34537808f24ed15761ca86a10662291c1e381bd14ce00e401b86eb2372089405583930cd6119c2398335149629dc8b084131542327c3a5874d02e64212207c331148e0f1c1ca8039006e103c5218563066a0e4a207c68506630e5420788e506620f6c1e983dd147e290c2dd8a3a866306f45338395081e05ec12c8cc911c2250453b84af007200d42ae867d0d02294c51d866914de0cc451f83158f9e0c52198c7dd009e0fac198455d872a103c664860320450e9e3018395074e3322207c3950ede28ec20783db07a628fc521834b0ac5103e3b78a3b081e296c4a08a770dfe297c30681bd14ce23c41ca803700761a64331867d14a64ab42ae8a3f04a60fac3ee8a3d06ae0eba006c69927d61bb48128c130c9e41f4006845e8edf250453b86ff14be103c52d860d074d103e4a0840e8abb0e5401c803514c61f2481d826f1486081498344b18e9a3bca1cbc1bd14ce1f741298395189615044588c46872b06f45338035006e295c2588395147e1fb451d8687072e293c1ee954f027a1e4447780cf14861dbc523825327060f8c1a5925f24ce298c094855d14a61504924879b0e063c9ca67476f896229dc1cb8a4f007200dc3b74397872e1ea4531439794ae1fb451d8687072a28fc2588a77037a299c01c8035006e553c2ae8a5313b6291c1e6839714320e4c09e8a4b14860cd4067843f07da0e024edc5410fba0f9c9808bcd1163258c81047a9872a28fc52b81bd14ce1ea4aa783e71459219e19587db2a891fb61ca8a3f096229dc52b81bd14ce00e401b954f0236294c2ae8a630fae1fb45de8a4f0ede291a3f6ca57037a299c1ca8a3f2a9e046c529855d14c60fcc51687a88abb1a0c01a803b0ab91ea601b84b114ee00e4523839714960e5451f87a91be618ba3d4c395147e12c453b8039006e0e5c1e08a4b1be6290a1cac4b114ee0e5453f47998a821a442bd4395872a1ebc3e88a530f92298c3e78a6f0f32099452b87ed147606f453387411c561a1c01a80372a9e04f43c888ef0a823f4c0678a430f5222348df923327120e041f08c508fdb06f45338265072a1ebc3e88a530f92298c3e78a6f0dc6290c3cc874114321eec1aa94a301dd1eee4788e0b1e4e4932371c741237e1b8a3ccc1bd14ce1d041e583df07ae0f6c5238a3b1486293c1a586e39c5652447ec439594ae553c0de8a67072a0f2c1ef83d707b6291c51d8a43149e1fb4556809904b23e6a1cac4b114ee295c01c803504de08141ca8a470dc6290c81d8791147629fc0de8a6711de12c453b88b11496000c49f8a731fbe29ba3c8c035006e1a1c82b46e3872a291c01a803904de08142588a770dc6293c0ff89ea8dc712c44a08a76872b00d401c826f04e20c342588a77037a299c01b839710060e4c1ca8a4b14860cd42338473149e10fc37180bf07de44d2371c2051496293c21f8035006e0e1484980cf027a28ea258c4b10e0a296a347c3d920ad046e3ee85410d2a046a258c4b114ad15763e38f988643483419741bd8642296c0de840f8e0a29da0dec867037a291c2ae8a3b079a103c51f87bf0dc5103e1e6879914c600e401d86e30f7a294c207832114b61a443f088330e861eec4fb8a5714861a1c4ed455d837a291c3c08039006e157434787bd0f7e1ecc5298a3f14c6013c3c8839508ce11ccad28a4e8f23291c1dc83c11d76290a347c039006a00ec3c88cb70f1e29ac531885f1066231c460830d0fc228fc1e582708abb0c8452d8693037a291c01c8035007617ac2ff8a530f7a2a0c2b0855d0f2232dc3c6868309da29ac531872d14ae20cc34791b90efa) (ReplayFast.packedGroup 6 0x42a537c057006a432a535c03500ae3e3a533c057006a4802531c03500ae4bb252fc03500ae4d9a52ec03500ae516227ac057006a13d252dc057006a456252bc057006a3ea2529c03500ae3f4208ac03500ae0452527c03500ae4a8a019c057006a00ca525c03500ae43223c4c0570f11056e01a805702b5260e02b80351305291e02b93e4842f015c10b4a43806a015caaa4a3f80ae00d4a45447180ae11c251ec0571e49253601a894c947700d4788429d80ae0a72516c0351a3d286602b80351a291b5602b86d493f3015c01a92ca933b00d44ce45ad80ae00d42d6448580ae00d424249ef80ae00d46a949eb80ae00d496e49e3806a015c78c49db806a435a43ac03500ae21d24e8c0351e8d273e02b8035219d026e01a80570135272e01a805713f126ce02b803513dd1da601a876892e700d402b8e6e92df015c6f2496b806a3d324b3c0571f4921ce02b803510e5259601a8f9492b700d402b8fc68da7015c36944f3806a015c2794957806a255a005c0350015254e01a895292b300d44f14951806a2542480c03517c123f601a8057178d22c601a805712e520be02b803512dd1fbe01a805712b5021e01a8057010d1fb602b89588fd3015c4b5406980ae01a23e0c05712cd1eb602b89648f53015c6964535806a14d23d0c03500ae343a3cdc05717951e564438ed88d2b1f045e94349806a0d2220cd5051e822ba20a1cd8b17262dbca9295b10ec1020e0a190e30e0a020a0a1c08319fa1c1435d412b8ebe2e52041c083025633f4871412b828604ac37f8db703f23b020a1c12b0dfe24a471c808319fa088c10d88e911da1064051814311065714aef89452b0e2d14185d58f1621050e0418cfd0dfe106447688e9025607cc0fa821b09c624cc185925d2b8a050ca2744a58d3a546a20cc1f50dfe0d3c385870912664d0c21184490031050e0a1941c810704ac0fc821f0446086c102834f003a4cfc35d8e13235224a437f891f1c7236dc40b88570b8e172c20c88e72a4223a45d587e9094a020c76a857281071a7404144a58ebe2c6c5ba8a1b171a2ba43c18b56810719d45d5869f2a3a148c3af8082825707e410f81f30446086c1a791b902561a5435d9025144a112c7d68377224a172c32c84a511ba195a252c6970fde1a6433a88e70c061294794932f199112961d984a5075d1a5667e812a8cd30eccabd83ae8257087c8dc81f903e6088c0fa801d21c64cfc37f86950cd21a5c2ff872b1daa138c3858709112204ac2e089371af6216c85e85111d7242740a486588d2b4cfc87181f903e6007434a88e911123f0c3d64695a1c64cfc10d820504461a544a28b5f16fa19f437f8945171218349ee4695940e2d1c56f8b4d16822cf43c18b110d2a1e46476888313651e0e02b80350cfa14b485c476fa37240aa252c4a502591a565a38b4515be518c5a4462f8fca15ca1cad0f90e2d05e68b393d28263024c098403b83be1a5401d90b481270e541f78093007605e22eec7bf173116fe19f8607121a3c221ced23900f90e5e34a839d0a822974977874d01390c560fc80e70e8a08ba17bc45509520c546264131872a04c2166c6ff07de10fc1a68c71091a15a474381d3003600640738380837b0bdc166413182621bfc1cb81bd150201d41f781df23ca15a40519443067e23642ee8425246611442fc91770e12138c89e85bf2846132488c882f28821cdc87c943e8bbb12a48e78315098a4edc2714569887e493a258d44b16f506f634d80f5037a48cc28886eb0cb111ce34d81bc82630e54098934a84ef58245b8413187de12c41ca85dd0bf215a413b847322ee16fc2e6869d03be4b4c03d8131118215cc2f4827f0e36054c3178881212a3b5400e91b28c5f0dcc1be82bb24a214ec3cf87a10406039a098c3ef072a17742fc91770dd6077c34e86c300ea1f7c31780cf02a6070cad18131254115a61f78473072a17742fc81df0d3a45dc2e686eb0d8601d421f84c50916004c2f488c10fbe15a4067862f8c5e444c342cb6f12722dc2317cb7f12722df22eec69d246606f425881df00ea0fbc9a585ff216a09dc37c8ea501e215a22c4cb7d22262dba2b4c34d070e054c54c92e9084112c61f786fd0e02004c23984b119ca3ed49e644b187de1bf4380801308e6243c9e644738d3a077c2ff913721690e5e1f78395072d06f60de9312874f23ec9d54397872e2c8a1cac45500ea0fbc0ef8394874b250c591439783be24e44a18b2523c22c82055c1df1f16237c1f783972636054c2f4837301550e5667e8394872f1c1438595a2872b248418ac4cb05b212a213bc69d03be42d489b84c50076138c54881c50e3506f67c588e501ea2402055c70b0996579c262409383be0fbc38391770e0617e40099233291100ee2ff913700731c0c4e8403783be40f201ac0ab149e0e9c01a8315006e291c1e583cd147e01d451d4037872a0c5401a83b9074e09dc53980ab149e06f4533803714760f7c51f8031094e15a4aab9280806f0c541a5839500720e9c0558a4f006e00ec4e593071dee296c16d8a950126297a18ac03507720e9c0558a4f037a299c52183d707820f6451f8a4714761f7402783570f06094c1cf84b10bb900e601a83b9074e02ac52781bd14ce19d401c8a5b0d0228ec0ef831514860f5c1e08a3f148e1f748018e8d11e20d5c12994e51de6))) (q (q (ReplayFast.packedGroup 6 0x2c740508b0f02ba2c8c6608a2482bb057448486cd0d551b2e37f92710dfe2c642c089091b322c8c36586a89b331bfc58c8909144a1bb48368817299a2c6a4ffc6ff24e22c5c5898b19121257ac58e88e911120284587829913fe2c8c8128f79247610946cc49ff8532242441287f90e622c6c62295708f4327fc3f689c91f1a1bfc3459271162e2c4c58c8f3f163e242431595eb163a23a40508b0f1f2648ec48790251ef2119c36b84250f413e4e7c68f3f163e2c4c3458b172bd62c7444488e91646251498d8b109f1f242446c83471c753e365908f8d074921967d0886511f93e3637f868b162e2c6479f8b1f12121bb44a38b1119f6325c6638b1b202654427c1d3bf09c53de69088f67a25a404a7b1cf8b1d4d3d66376911e9e9b1cbc7904f49928a2c427a3c72f196e0bc46724f4191d2462279fcf3f16423d0467c894716213d0679f83a516413cfe34586970cea1bfc9388b170c96197c47481e922aa028429181c50f56542a79dc4f10eb931d663a836e9e6b033c32c4f29869643fa0bec69b02f93b4e42a905c9c0323ac70087169b87181c1c645039b865602003cae70dfe2bca000c0070002140a679c90f236e3b4c44188fe92c325843e0472986562b2c1ec914f16ca17fc5aa85f70bfa319479292870d861ca42638f5516320cdc5aa8b6506e235b45c082050fc233ca792c817106a21145c291111701188634886209e370f7c7b3496383be0f9421f84870989188647985410fb2258c3108623024e19ca044c2292b8642948ca91d10ef6172c7c593650a12143c8b384d900a644e4a37829301123acc1958f1990b2224c9a54f1195464ae277fc89b0e2d3bceb298c61098e28e4b298c61098e44f4271889117363c4477f80431c1a52dc7794f119736131c42a84431de7114c7798b329dff594c37f8b8d217a3bfc56781df2b1601f42fe906722ee19d434c869316b22da497391aa9dff1bfc5c1920d0e0a2c748908b769def237c98d4ef59da2569434f4ef380062c12774c32920d5089e3ef85150d2e17fc4cd857d044e014262bcc7f01e6315a4cdc7df0a2a1a5c2ff91b9133634da771c0f115463092760c5810d8a1aa2748c3f31d213aee1f085fd0bee3d54aec4ea18bfe42d474dd4391c253a6646993230c6a18dc7be84f91b221cfc39d8b969d2b0cac9ce4e938fc20caca5c91729cdf089c7d74de59bca2042728cb0701b62b424dfc951137d392ea60957487231d343a580e72ac102c6058839092ff0684395466983aa04740ab40df82ba037c4a9897e8a0719a428140af815e18d21a4c9e30691391e57d80db1589058e059818102c514162828dc10a2648ca721c5b91e2d19fe33f8ae09c7723643fb87f9068a161c2c0829909a1383e0b9841c9bd713fc3628d509bcb166c0094543929a150a6ebc069138d0bfe9c1916a83f70bfc0fd4dd183e6097a6e4d05309890d3e00e854511d24ada188c34f062136f6423946a837706540dd4d9988ce101a6c8c0d501ba13426c4cc8712dd357624b957898433cf451e492787de544a2a1c4fb0f5106e62a18e3a81131154044892682930f9c1ab82532505015e376819f05be01f4acd85c70372172c327861b02f6015c0a49263192e03e20a4c1b9033e01f48bb80f50292117c75c95db18423b5263ac0cf18e9140646a833b067a1d84005850082fb14540be92e29aa723843294d3d8e5e44aa16ac53f0bea15ea147c28f05aa0a42696c7431765347e4a18b8891ff46dc69995db11fe3456a5b84e288c31d442304d13918e17dc2fe96230025343e5348dd091ff243c8db8ea311fe1234a0e435d869a0d72684c6ff063a106c0df95ec99d7068422e838099d346a49108f5899cb22c44cb824699c7235caa44bcd83aa42cc0a849df91d2026444f920a936f1d04a0087788793277c28b8040830b0f245ff406b827a04fc417818500d519a603489b68af3071481a435586aa19a2292c5150af215f42ec9095207e467a052c7e3179a029463f852499bf05ec32b4cd98c2e3fd2668c34f0e9a239a654d1b90cad329e1a58ef693630fc44d84ca5811e194a631c74918c5325607a9625233205ea631c8951029317604c809529e1315e32c86551c2a4d5c0bd45bb91ca16ea626c8f102f6185c12c8014988f03d41f8822909a92fde46e8bf702f52a8628b8aa0987b0b64af84bf7849a3ca21d1c0ef074603325fac0772ae60b54612497792ee1f025f7c8f10f490f8e1f1947c97d7507c98f494f8946253a5f1c77d1fee1dfa5f0c0f727112f7607b9435286e01f25ecc8e123ea05ea5e6c5151ff12f2e47980ef11cd2f1e892877c977b3154793907100251e863d08406956f1f7c7d74ab3923e248437a8c64955f03cc0d24aad8d361962553c75110252a963458b7c95471d143a380e69543211c3bf4a9f8436058254dcacf0d022dda54bd16113e52a568068b8c95272c1c1e08b1e82d705d404a829f083a52340b58464951f189c0bb86c09047209441187a89517088c8494a87891a05323b4c8d5079604543b48e7b11612a0e953866285570aac03e4a7f92a222c253bcb831a4a2d524c2c95313090b067218b6884e3596c5bb426f84de09c4160899c89a324043d4421789fa30bc3ae82c9042d015e46e91b90c8201f201ac03500ae1342539c03500ae5732033c03500ae019a085c03500ae) (ReplayFast.packedGroup 6 0x2e0c2c88b84882b00f400f8b01082a1ebc3e887bd15ce2e0c19588671e4e232c5c488b71a6d105620a8bde8da70cac47c46a79e56449c082879a882b10545c2803d0b222e0c4448d8c8b2300f442f801f1602000c5978d8316e624e46724415807a406c4418728829b17fc3ef88c0807b00f40a68b870da616445c4801f1602000c59789391716138c9e087271ad100f62c88b890d4e05345c386d3007a21540ee8797098d00f6369814d170e16445c486a7003e2c045c088bd16aa000c59788bf170a206c39890691a522b9c49c8b6506562e2c90784c71dee138c5fd84150e4e1c94390803d278122fe00f8b01029a2e1c2c88b890da6000c45f8b2e917b22f4369814d170e16445c4801f160232ac5738003217e2cbc5c288bf9b1a4d7427148bd829a2e1c3e387c916aa32ac57346d38b222e240a68b87003e2c0436985fd241234da369c4250b222e240a68b87003e2c0445e88170da62e0442a84431a6d1b4e0a68b870b222e246028d990d4e007c5808a17117e2b9cad2832b19562b2c4648b550f5e1f6c5c189390e5e2e2c85089711dee56a4694891b042a2c6436983371cf122fe2c88b891b32007c58087c914f922f60a68b870b222e2446387978646138c6c645918b2233ec5c045918d4e05345c38797117e164439388bd098d22fe3cb814d170e1a9c00f8b011d36249440b883519822e140ee8731098e0cac87b8ae68f2f05345c3801f160210942228c65165e17f442588c7065641ec57345918bfa430c94388bf0d6105363538943171216440a6931b131916462c88b8512862e243538b2f127e2e2c94e8cfb0e0a157c49b8b831bea2dcc58c89a11a6a2d545409025021231922c8c94313fa2e22040c2b3055a0204009859122d21e5a09acc65146a130c0ee81348d4f007c58086a719e60f041eb83d917122c645738acb09263d545c58daf1d5930663798e130de2115c60c4daf865617dc4638a3994723a52394ce7517151a9eb298b8b1cea594c5c586a708ce1ca47928b87118e232441a884510962e149558b8118ca36bc57387db270a2e0a792d653131b24fc5c54729aca62e2c233898d1eaa2c643948c650bfa3ab2394c93f170e31e45b2801f16020cdc2ff8b551e4a430c49286c31ef22e0c5ff8ae71d2a1ca27bcc6830fa61f6c5c08ae704263e020ecc48903b126362fb8eac8d4f007c58082fb096a26347c9848d092e2cbc00985f7170e3de43538b889f272e2c4c682fb003e2c0475685f7117e22f400990c3091634dc5c4498d896a26345c38d1f1ef3248c8f689209d5b24fc5c3498d896a0bec00f8b0106562b9c2718b8b1d5a121c5978daf1702263474d8845124936be00f8b0104261f2449c8b891d36249440b88351b5e2e12756c2fb09c6071401c871b17162a448968e7592722e2200fc01f12722e2c73a8f789bfb37f45734e759f262e1c00f89391716483458c8d9909c61c145b98ead159639d470f824116aa2aac5734ead87de077c8ef4e7596e62c645658ead1cea3a727d0c5f70bfa004c919849506464f7a7ccc4912bb13e5e19583ed09850b0e1618d969f2b20ac3d64f939286007a7c6d46521053de62af8b829e7f3bdc87c870b1a632274009450587da141200fcb891f6a11545c28cfb17023cfc0ff8f79115a3e345c58c97204a30cc8258e1316ca0b4c00f8b2f243e34c458c813101860fb4573958f15024c841ca8b829f1b24fc7bccb8919fa2e1a79fcb8919f63c667da8c33192e0b7467a4d8d92722e2a544c0f50ac6239492284511361092e1a580410dd611cc83381d71b1a12dc6408a89049623cc09683ac990305ec64087a09d47086c1be817b0ca536361a580410656130c1bf8f55043615ac0bd864088e7077c34c8c071b1a48cc634847300a936661dc8943127250745c38b8b241a2c641e691e5159533ce58083d316860f5c57383c116320f646798aca9a6f000c5974cf383be24e496884e3171533b61959392946f1f8c1148f11232a28da672ce01171533160458341071d32963f187432b25315e47694ad2bb657ec063498d80062e224a9c953131930166798ea2979b2f3437f8b4317bf33ec5c44bcd969e33ec5d4464397021bfc5ca43b586b22f7a07cc0f925790516793918881f303e428a94ab0d2e46e432c40f991ba3ef428a94ab0faa33b45e6948522f20ed44728741198a18fc62b8c0501f203cc0a28f69129e533a07cc7d50e8233147de88dd0a2a52ac6768bcd290a45e431f8c570c8605ec07c819f12463c6262bc51510aa22cc0798d36980b18fc46e8fbd0a2a1f546768bcd14d223941028741198a339462b8fd71e0a32942118cfb20263014afa4ce59f7a1f545e686170c364d2c3ea851519da52aca4289df09c532963ea87410ead2f3628a817b044633b2044c3ed011127fe3a38f9693bb08743eb9090833301e4345819890ff05ec32786530a2203b403e47a182f63292365c0e9179907b63a094cb188e48a20dbc32b098631a48b981b71e4d057634b86ff16323cfc58f8909125219d458986990d162afc58b92711f1a22b40ae8f710d961e84043cfa1010e277443f87bd0a5a07b43c647a185c6138a365cb170dfe49c442f872d0e621cdc58d8b1d0fa623a462287a283db23640f6815b19c905767c686ff0d1649c458b8b131e7e2c7c58c867513fe1b2c3d0817f2bd6)) (q (ReplayFast.packedGroup 6 0x4d1c64e446f8dfe3afc1ad862708de033235ccb0b084a234471e45718dfe3afc1ad8571101612cc21146af8dfe500a2b8c6ff1d7e0d6c2b892790b9b3934547457189660a7a17dca6d0bd21d3c15693af05be107c87a8309002d0bae37f8ebf02e21ae417d81770e9e17241758ed917f90bae37f8ebf05f605dc2e48b930e9e1ae40ba88872a0e0bac00b889727de2e6c40b85cd10ba0d66466875d09da55aa175c6ff1d7e0bec0bb85c902ea221ca838b930e9e1ae40b888cd0bce0baa17dc6b90dfe3afc0ba817117520d6415a8751183e2a9c44385cd227a49545d2807d26122e4c16e8571046e320ca6b8e271735059637f934b0dfe3afc0b2835b0f2a3b9470681770d5e004c15991571a2e01c417d88c28f2b3afc0d1819713e61abc00941658dfe3afc3a7859d02ca05c40ba87950dfe3afc0b285c90c4a16743a786c3119e2334a838e4d0db22dbc31a84ed2b6255aca918b9a82cb1bfc75f816514da39320b2ce4d17e2059415682df0612107a2e4c17502e218942ce874f24aa52bc9f7807d1ba6004a175c2eb09da17243ae807d102e4eba4a6c62726aa1b040ec85970b3a0d6c9ec494996de509c5be46afa36e025c04c9340810f2414357402d91da1bfc00f8929071222b456a9143014624d43c88b9b1742021c2ff870b12925534447802c912322440094949a53a2c8a043cb7d0c1a1a0439b8b5f20721ef4af582f11ee2021a49ac88925390d2634386350c6e036452540bb8176161c2c083488a4b1a6c292445b88b6248a47fcdc909910e4637f801e86eb0dd4b2442cf91c60e4212ac255007107d60fa82ce84fb09f48e748f996122e7c5bd8b910c1a4b8245fc1d91ed519062e68640917b20345df85951d5201f2232c1a308c90ed63a883b4915f0d4c87f489f9c6a01f2268c5870b02134217ece1505f9226e1e990f090ff0d2c1d989ed22d51fee3a88a8c816302d4058479b8c063b1c5404793a86a1db43c947978d1a3fb2394c8e108b6145c4a442ff8e8e1d0446d8aa3139a0f9417f47178e9a55ba37bc7452c0519ae86f86628cbb0cf44a84631888a123466389211c2a1bd437b82d31a1117b621f834d070a0e041f6822e8b5323ac9b18716875f0f841a583ae835f06bc2ab4555944a40947ac844b243d127e8b085170efa088c1be8cde882b1a641f28c94862f1a2467042fd82f628cc43f42698fc639ba01ec17b14661e8200fc01f16860c5c00f85a9082a2dcc01e8b550cfa127c58c82fd04d2007c7348b8314ee387c1e28aca807b127c58c855516020cdc00f8b43078e0bf4271841516e609a401e85ff2a9a038c5738b8304821efc7028803165e450ca5b8b85225a1cdc5c488ff0cba23622aac01f0c620bf224fc4e3007a495a17ec01f05fa2d0a20ac01f16861c1418b41bb86a612640dd842284d3007c5a1826905f90f16301800d150109a620a84670aaa128c24f8b19165e0cfc1348b550bfe55340718ae7274a2e0a134c03d082a15543828b730bda2e0424f8b2f09462c6419f801f16860f1c17d82e308ce285c2a987c70cfa38141e2866b1ffa044c08882690e522b9c3ed8b8314ee40742968a3d048625342e98fc88e53007c5a18b2f079e2c04318ccfd0b5109a67fe88c31192205c2f58cc5120225444ae88b10a52197c2b088d3009209a43af45ed803e2d0c2518b19093e2cbc18282fb1e822e0c1e18ae70fc2230c42285a9a83a2e222c8c5ff0fbe23222aac01f062e2d0a20ac01f1686138c18bc941171500f600f8b43007a2e2c271889105fb251c5c3403d803e25045a1401f882a2e1c4c68415170e00f442f801f160224a449a870509c62dcc17182fd113e226c5c18b850f7215545658681201614c418b84c70e42248c68f4317895e250c5c48bcd088a2e0491287c5062d155601e84e3113e2e0c44d8b850e6e0bf449a885f03be47bc2648b1907e637f218bc8190f721ec46a28ecf21b616a44e089bd1322270c18b88af0aaa17b222bc3e906a6401220ac03d082a12dc22b8b88896f22d44258cc118ca077426384b3861207142f4801288af00f449c964f1715105622b8b89082a2d542ff95cf1b19115e00f8b01082a2d547688ae70bfe115c4929177084a11145658c79165e41fc5b24457882a2d547688ae70bfe1b0c3768e1316ca115c19488cb0f5e1f7c3ec8b8117061cbc00f8b0104260f5c01e885f0c6234846b28acb2b922c6220ac01f160210545c087c70b222e243cb8b830e5e12cc5738213096e1bb46178b64896f007c5808415170212cc57382130b222e243cd8925084a11146f68b2e896710542c88b890f362e043cb8b830e5e1f1c01e885f003e2c043948925084a111459784b3067256941b48bd3019e453c6a38b72896710542c88b8917021ca44928445007a0c243fd84b7096647840e284ac8e53007c58086c30dda30645b29461159512de01e8309082a16445c4879b1702007c58081d7096e221c0098925170a223c95587288ff700f42f48f548f37007c58083c107ae0f6458c8ae715961fec60c904f1ea91e5e01e801f16023c9c3cb83c107ae0f6458c8ae7159612443fd4797807a22045c28889255610542c88b891702007c5808729124a4a1c21284450bfa2cbc91e8f5d15cd1ca63e38a170d861bb47098b65057a1a0c27e8df91a9e27ba2c8cb810f8e363401e88891106) (ReplayFast.packedGroup 6 0x12623cbc3e11b4d095e46e82568f2b11549c8419da27a06723c8c69b29651c8e47890708d73222c78944db9212136a35ac3ed2b4d137e3ea84de8d5f1a5c75c46298d32323a30dc61b23790c6e03d831a8c4b1d2488445cd8e9253aa2e4c6211d1d0eb61f583ac8b83185c3cb457187e228da299c8891e8113a637a908689cf20fc29944e58aa654e2270c7471bbd13663a69296896723bc90144ab80e227a2237c7412b11119626c8c5888c31424845443794f6188c5dd43c5884649bc57c83d915862eb499f86bb295a1bfc47687051692031c1e2956288473c1c5d683b90846104435d929d29fa34c2211cbad1e0e2be41ec8ac304a60714891428f809e1a74334828e88233c9c208428f84a6013c14743ad82420eb21abc8170c510a3e1ab87dd246e0a3ca538dee875b23cc1299237075a238c07784b325210a3e129835728ea0a3c7f78e248777048453d8623177600e4127947707760c0418488e301de138440a44118fb6094c47895e5256232d427288e302310fde58583d316990eee479812107d60eca093c7450e8e049a04ec09d17d10bee27691e2851b0a341f98052856305ec04787a129d2195214fc01717362c8ca248b9284c313dc2178a4e80e30a7c44186ff003e1e4438280cd09d2005c13080711cd2497417d8b27168a0ac458842fb91060a7c3c880cd09d209840388e6924ba138c4a28b39164611a41e382fb205e17fcaa68af084c3098406683bb014249721ddc261110603343c892f5071649721d3c7330e6a290a1c5c6ff0e9207142718c8306022814a7584e10b8109860668709206613a413095a11671098606684e90e0a485c14f8791019a13a437f801f0c1a005c130833f1a3a0cfc00b89451e122e4a17dc7050dfe007c130951507162cb4593860d05f50e2ea8a92170c1a0e9c5a282fb878e0e2c17d43a78c1a0cfc00b8f088717005c3c088d504e21cbc50d8b570cfa0d666208c2085f7005c17d82eb17862ca217dc0171be22362175c67d0a5a2a0a158cb41067e3d32153c72f11b256dc6f8833f0716476c59442619e922c8a066d653019904be5988acd16363f5457440cd853e27f4441931b11ba236c77b855f0e0a1e4403884e311721c24385832323be131c1308815101a3b641588817227a3bcc2298a29032a404c06684ed23c62e4c59880031605033600b89290cae38e409783f9006e153c27580cd0202027c46c866104e104be1f98aab025e153cb2342619106138c45c91df0646131c3848071053e27f400b931b11ba157c38287910dfe24a472f82eb1c1a20dc404913d08a628a42cf8a712026195c00e82611c720fcc55582a685d70c8c385801712524f04461936d0bfe3e8438f87eb2026193c1f98e39054f4f54b2e88d8853f220c37f874310660a7c40682a71afa138c2f0870b2782397c7d08c9a854f1d0c4418833101a0a7c37f92c90bee397c153933b002612849cf42a7910620cc14f92c90bee1d0c40686ff0bfa139c2cf8705029a0bac3c8857f00e2138c2748723054e0bec45e87e1125238e400b86ff003e027c2b386a9050e4fec69292e685f720cc3a187792c4e3f82175c8e92ae21f4c725429f90664e9a13cc951133d06ee2718147812a026424e83530dfe051c8ea8303037505ae2fc8576802f005c69986ff2605059606781a481470d6c7074017802e46dc051870b2535020640780811019028e00b91b709c6005c0b2816b014646dca5b893682d7005c05191b7091a4cfa0b2c017014646dc8a1893300e1051e476912880e334548a140178dfe3afc0388175002e0d6c0bb82b50ea2051c40a8c390ff62f9c2cd81d91fb612aa0a3c6ff1d7e01c40ba88872695005e37f80170d423afc03885c9028e58342ce874f02e21ad413c8bf1056653ac40a8b9d10be205c312859d0e9e23341ac807d0f0e172c7f340178d421bfc75f80710b92051c312859d0e9e05d40b888cd11f60bac13c88171c1a46d4a83875d09da13ac76d8523002e293415994eb1735051e5c988fb0c8501c637f8ebf00e2051c2ce82fa828f01c4312859d1c9a1b02038c6ff1d7e0d6c03884211a1a0ab43138e4d180501c62b886ff1d7e11bc23086ff1d7e15c40b288fb08de109458680710d720e9c9e4879480e31bfc75f857102ca11bc731841106b611949aa80711146004c0e281c302d501c69aa86270dfe23ec5868b4f06b60e9c038807d033e033408081c300260acc1dd842280e30e9c9aa86270dfe23ec5868b4f06b61a8446882ad053e0b5c16d82df101e119c0e28c830e9201c45ce93a5000e10dc145828d019e0fdc0a380cc88cb189c37f816511f62c3475f857108de1044212835b11a2119489e86af055a0a7c067881108ce03342cd810125d6004c4518ddd074d104637f816511f615c475f841126fa501c35c84411c9a2532208c6ff0ae23afc21f846082cb15c437f8ebf06b6202c5a6841107ba0f4c1e38ad516162c8c35c81650c4e5882208c6ff101615c475f841108c3111c8b084490b2e11842e6480b8ae21bfc75f846f888248242cb8c1f0b9910462b886ff1d7e0d6c23788a30d72189c0b280cd033e3d14a498411093637920b2c6ff1d7e15c435c88a3139a00fc0938ad500262df49aa868102c91ae660f82490b363f6a237cb4d1616109437f944716461ae423791a30f2b1bfc75f82490ea2)))) (q (q (q (ReplayFast.packedGroup 6 0xc8c18188c694ef006c0604a7187f2131228cc73d0a3129b63e992a494d735a40094a658bfe36ca4dbc7e10656075c661906a91a3119cad245198e7e24ca202ccb31b6a0b6c03d84050e8223a44688be3136e1462374c7e10dd1297e30690b694af38aca4892c4949b4dc46bc49b789ba37da094c8ef1b02530c0948796851b0cac14688a68bb31f8446595e111860c24181841f083605c44718d030f3505ce07c8db10fa624dc0b992091ec2176424584891e4e31449529247118117663e9893706b63d84739893706b61d04687841d02da09ea0b9d2091ec21f4c3a0848711e231744db81f5083e05cc0b68f2729e201f4ab885d917e9266e3a38e02926f1d14287877691a31d043eb9494912718649d946e9845227dc3c9877e8dcf1ba437343fd87020dfca328710819707cc10e83fd019516f6243841b0b7a29242618e5d29cd1b9e373807c911f006c00c80e68e2343a44f981f4872f1f641cb470d8e221c3400947919242247c3738c648e9b4cac00f40e98e9a1d2c07443b393a21f02167c52f1fd10aee46c9063068a278a101d52b15de1f445ae41b18576080a065c35501960eca0a2c74d0e960d2c1f289cd246e0b3a05dc1b111d20e4405d8b0900e222248a1921f0e0a1c2491d920d24622bfc80981451f3a3c82202c7d50e822aa21c5c8930e120e2c8aa429b91ae235446887ff080a1ab20d8c29b00e206c205dc0bb128e2be214dc29b01761e441c88b07121250ac57c8947161248348098a6c8f232c1405d8af903620a6c44795f6844f1cdc4378c5282fb089c3c8885502f9089e113899b10922ada447caf701762be4906884518b641b46da8af5144a384437982d705b60f0c56c87e119721e6c3bf87450a310a6e0d8912d017657dc57c41b1817657e457c40b38e7e1cf46a18d51107e418c05988bc817702ec90681b081c7038c27141efa2da569478241b181762bd41c881b103de0cd480980a1091a16a45828aff220617fc27193c11aae448401b8abc83df0e440388b070e0a2bfc306838d14bd02ee58480bb14c906c60d885a915fd06c657a83910c1a06c4ad28a4c83630e440388b0712120cac246914d2026223c2fb8f2111921f847ce41479e0a125418f8436817733ec05d8a6b15ee123454389370bd2295c52a8147037e004a05dca57017652b458340bb892623b449b85e910be0e2446b88d5066a234458188ad2a3e27ec1c888190ff236e43af829503de0afc2c2858701763abc3558af7068e3e3c201829b12a2062445881b1034e04044f44a6b8722243452b849314d63e74536c8d90c1a1c1457f4a6b872233e48aa8afd2856309a52bc8ad14ca1c1467d855f15fe547ca158a57160a4e644fe8fc494cb22b497b4a5f8abe2c123b4c1130ed1295e57a84e30722183418f8a5707e6293252bc4e3092a0e4430684c903be293674e8abc886f0ee487e916c828b320c0a242cf8e820b3a211c8f10e9a09649d443c587225662090caf908462eb478383d9168e2b0c1e28b410776048401c8b490e0a1bec7d38909169e119c9c243c59e0e108c57c83d915860f1432d8437167a1f940278c930d3a17fc85485371da910de5d683c5241a2be41ec8ac3078a2eb42118b471e0e10dc33e8e71175a2be41ec8423168e0f147838ac3086e438c3de86dd21c62d3c3368dc71691290634c86190c9110de29184371926581c5a047b794823c3a1d3c60514bd019e46983a680c30184033423b8f6e08ea0a1c7f102850be61f082f8836f1f6c0db405780ae2892525c8d519c5031e47680c6931b4834a77446b8c0e56ca0f6c7d703d907260e4846a872f3e241cb46e38faa1b8a061c077018502063fd8080907f24244c6434f913a0d3a17fc74505fd1c6e477883e8d431a8438d46f98d421be200cc6a10031006e350801a8d831a846db45a38d42168a2cfc6a10b3d169635085a4803f1b0400f417782ee007a0b7c16f003d1ace359801e8dc31b8400f46e58dca007a374c6e9003d05c60b8801e82eb05d400f45938b26007a373c6e7003d1c46388801e8e031c0400f46fd8dfa007a37dc6fb003d1b7e36f801e8dbb1b7400f46db8db6007a36cc6d9003d166e2cd801e8e1b1c3400f459d8b3a007a2cbc597003d189e313801e8c33186400f4035804a00d2033c5b300cd260e19c89829217242c535423b801208ea0a1c75502850be61a582f894871d048794a3f947e0da20dbc3ed036d015e02b9024936f00744db4a3b9fc257ca51bc095258d0f8e478949a83db0f8c0f6424b87da092a1cbc11b072d02ae1a580aa8dc715c437147bb8fb21eea51ac5db2ba528ce3aa90c09453241c52d4a179e0a319a08cc0ef02311bc6378959a81870b7c061464b975e192a502ca9b27fd27b676e926c93d3253c8ea49bd9de2356207fc69701fd264647790d08f371f84aa546ff8dfe1e6a4c6c6071d8125363e88f1a862f0f7c18b434f81320d3a499c0251b2115ce4788bbc894b1f4482f428387a6299203fc28300fd042e252857280bb017408548fb8e9247c227ac02909e91f760138a5687571f741d548cf8052292a466c07b29fd22f60148a3a9147123c84d42ff9f160bfa22bcf5508ad225e8968c5688e70fbc23941b98e9e06e2441c61717ed0b563ec82d490bb1d0498641498fba052241fc74b2521005646e80149017185ca6c449986a6) (ReplayFast.packedGroup 6 0x1c24271801920663042427c11112151bd62ff909d0e56066c49145558c2e1a2c324445d9c42390a22dc3371e41103e30c819f032a04b65c086568107116c20780832b2e04b4812445b8dda40949ba884f08b9103e22d86ed2446565c1c89211081e1bd44b4855526ea412c50885c7213a1a2c0ae833f0e522d145a0951116911ca64a3832688b71bb4394845a875325041d446f5968625a21d4c3a9172904b61a58fad0dea25a494e85cb0e0a1c24385894f13d23b249ed9193025a4f4c32b4b5590422d52201c347080620042c3858514fd14a62948e70864f487c5c88b37173e2c841938b7a970f4fdc59b4b6591de33422fccb610f8e2e5222ecfad0dea117434b85f921390dce1b98b64970b53546314b838f662e525c0cf57003d01fe15494d300fe00625b9c4a10035151e2a385e10b452d96b0f88e696ab08443af45c38b864a325a5c01d214e006c04a8e8100fd2d0e07a869918262c6658c8658955b2d2c59b484f81ea2ab2394cfad08963bb442785170e522f1c32b4b2f990201f258cc4dd1e2d2c0675e952f07092ab62888aac81071bb49838ca70d32020c6408fac95cf164c0474acb83be1a646034ab7806e4e3c8f74a938e622a4a554ccc90c321aec871912d02463c82549d39516750d5612c8354939348345d1488d8c0e26ba259c75d0f0e2e3204ec5410d2223bc44687d90bfe12cca808d7104ae15ec04e80508cef31dc33b8d788fdb1fb44e44a918bc2307a4ffc01d1dca307c03c859e93bb007404c8dd3057126fe07b846f0fae370428b850f00fa023c1268c3c92ff01f47ec83810d3e25fa4d0c6db150648cc1948839085a132a145c28905161f9402948b39f16486c047474f91c61d443a7943c912b239490d817a9123165c40943c9845258141e4485b92762152429c081179d0b7621f82dd22ae07640098175193d202e0b887f31dca05da3f9c59d0e9e20323f3c82d042a1d7a3f1c7db22e61c1c79341f983f256923c5c5e91a2517ce02781df0d3a1c143c545cd994a0292210c8e30e9e05dc21041ef83de4a4c8bb85f918c90f0616e85972366007c0df85cc874b166c0ec421d843a09341da4301a2ae1d243fd880d0b3616742cb81d90026482405142dd8e9222542f9429383be1a741d241178756025c08b41efa73a24941928e1283832034a6d859700f9051e0a383c101762c340e08f0522da2eb41dc832b2726051c1e080bb161a2eb40f781f9231503ce89e81df0d32301c395807d10b648240e288b301e603342568659060253da046c04f0fca023416e82928b9b004c8f985cc88c31904632443783be10dc4294459937e436a21bc27d10ae171c77043a5809e3a3471689dd27a614ec230427d864a0b7c9ce41c1927e559a0a3cbad1e0a0ee48b6814703822c8419587e104fa2c946ae831f108a211ca9f84951d16004a18fc32b22e638bc44842838e82315213ecaa912523c140e08b21175a0cac57a916d07720a0c0fc93928383051c5d68cfb074906b62208443100d051e0e095670fe62eb413e8b230382559c0a393b522da0ee40ef855f098a12340d6427d8382559c48783a48383051c8b68f05175a0ee4676414795ea2eb40e08b210506051c9be8aa903f3319422c8445198217f45488d7b218d07060fc81c1115a1f9c4058bac83f34ed40fc827d2ace0e945d68445035b404c5878437163a1cbc0d6831f2ad106b646c865b163a07040d68bad284233e44d08a92886f243448390d8863f1c143f9427da2da2eb4782827d0fc617f4632427d9e0a2eb41958af516460a0c74581d904f907e60e08f05175a0ee44ff831f04a20a2c8ec81f9003a10dc04a8099061253443d388ef0a9527fe7828bad13fe07bc1958e8b218d2aa649c8b2293ff2eb4ab3880b927e157c59247f3927e4df23c5c78b02ad17ce2cd880c838307048b6427d80062c3a08bc7e5065602642fa9275022d0706782804f175a0ee40ef869d0fe609f40ac81c10bf204d421b84c5064a067c904846284fb45b43f981c11e0a2eb41dc814704fa4df20a3cbad028e138a13ec69d03be13241928ee127c1070634e83b91e0a013c5d681df02b233740e09183101617cc2ba87030072320c18f92d304f917ce7828bad077217e42f98013063e320c13ec291051258bc13e480b9e0a013c34e83b9175a077c66e81c10ce2460a3f9d16d1e0a2eb40f78c930af21e723f1c32b21da212c6608c651d211d1636c86191bb50f5e1af83d704011a3647688e6814b02947de95ca814b03e405245258fc603e4027852484d32c8c0dd8b38814b005c05287e313fe3ef49a5933f287e51041c886971bb61cdc8cf8fed0d8646e44718745286a0c9413480c125ee205c16982df2ab21084a2190131ac217067908b7c814b029455485c10e0a465c5d345c1814a1f8c405872d0b821a344ff87f30e8a39642918aa9156e1c145d34ab7a0861c145ce4aa992524d2a270c08f03c213841518806954f1b2431a494b8d86252c36e467391e65054553425591e619cc1db82550c452a9ea4c83b0954727dc2ff87df2922528216bc5ff118e230416b87e506592a6e48f90e2951f23749214a8da26228b2543c07b00ee1be22a3c01d0e96151c31184ea8ae71d043e9857295071b6c36f807c9503068c3e98f611b7a51a253ec1d71e4d0c1e1918307118d29ee3e9896c8607)) (q (ReplayFast.packedGroup 6 0x1aec1198af30a822cec1e78cfd1619205640b8cc10eba05fc46747b78cf21a0c5bf862116c1150e10989090c0e1cc478e833b067a358c3b086f5119d09ae4a086bb0a8644b44228813001a2cfc303826b168e2d2439b87b690271b7448f4801882e1b0c82289248f6f33f4a9e447b90da100e48288d92c6a24b423d847d080507ae43687b30c0e241446c8df91ac61bd43db833d039613444ba81eb10011ede37a81950ee3358c3d446f58c0e1b2488646f1902e33043af875d02fe272a32ec09f16d22d8c74b8b508ca31bf445545e381b2375a2a1c6bb0bc644b4006959712822cfc2a18b488bc71bec8968cfd243e00344a08b3f16922d1457c8b272a822d02236c7a707331d2c1cc40cb801a250459f40678d76003403380cb19fa178c37d84290ca22dc45928b9d161a2e5430383370e5e44b45e08b3a885333f441a912d0e86312448f846d1c2210a470943339026167c16d83328ca31aec03385e30df6241467e800d12822cfc5a28b11168e194457c45e38d76032c2c3c83511021d24407846d9b8e274c43e40cb80ce00342a080cb0df611b45b88b2517462cec2c38b9c88db11b403380cb0df615040068941167e2d245938b470b0f181c19f838c88db250458840cb8a82487c03386bb001a1bec2368b4f16e22c945d18b3b0c0e563c5ca8fdf19fa032a236c26b0df6487c0068cfd202611b458d8b152a322c7a236d21f234e25042368b3e8a872d145938af90c0e54d2236cb4518be2be2219c5c916262c6c58a8b1f15ea13f439887c70c0e1a0c31c876106ca309a033c6bb0a8620d467e8067225a1d0c624891f1c22384c36e82d108530b6c2f188130666167a033c6bb0a8633f40a387f1115a0034487854108da404c0338a2f169e2dc45ca8e3916fe2c9459d8b0d084e583433c8cbd147e10cc44d83cf15e612ac5ce872f13f24c3c14e40678d76150c67e8541202611b40a3800d128246940ea8a07167e2d145a0958d16222be4033942d0b0d019e35d883511021d2440782950cba181446c8deb1ede101c21480668cbb1b746e346518c0e34f2324c3cf15e5150e35d800d225a487c2a186491c722c945d18b3b24fe2e72324c5430d7644b490f800d1282469c8d28b3f26a22d02272cb7116fe2c945d18b9d0e6e13922a1c6bb0a8609ae42287d30e8209ac6d245c78d8a24ca2c3c00d1282469459f8b411a7e2c422a1c00d0a82487c2a18b951c722c94ac88ba28a87487c0068941234e469459f8b45168254dc5884541a25a1aea272d21f1a7e2cea234cb6b0e622d9a22fc5b50b6e3542227c5412a0200e2207c73312650bf636a89b280ff112c1a68e130dba475c03f8b4b01ce015a16bc8d9278a30ba153c701002507564839352832b181c27f901681973ce4586408389de161c7ee4057a8325194853400d8106015c8fe92cf1c22032c1c886ed27d6117c0cf800d0d2e0bf46a987090e1600748f9859f25362052006c057259e47f404180cb00e24fac22f819f02fe1bb448f8817295a0e2c38280bb084a3b9c00695092026051c09c836729ea2ab4a94872f128e379c3d8820d167a2c9c5a085430f6d032e02b8d930d75015e065819501061bb481293eb0d2e1c1402b86590a2a5434af4845f0bfe066c39541958d761bd437681d50ca23362065c2a7089e020c0ca86ed204a4fac382906d1c22117c0cd86010d32103c2348195204a0a9c227808327d6117c0cd86ed20da1c14510891f253a032c16b4469a5f6251c556440f8dda1c14510891f204a3e0c384874111d21c2c271875719061dc4ade89de854f020c0ca83910e0a103c6fa85c7241a44b4809921f11b2180c3068b41032a1c142e38651001a44b490f8a1101064834809840f0dda247c40b80bb02420e44324865702ba13b423484e516ae2d645a9860d054d13966fa84e51e422dd47628b788b8f103c0ca9025084a1c14376891f27d6020c05d8121209a1bc442b8e21112e54342e3909d02ba0cdc1b492fb019e251c32b86032609103e0ca9025084a1c143768083017604841c88f8308ce103c508921f209a0ce49068651131a00341b38a1729be50cc10987311631103e4749033113a576a0cac1950dda1aec4228a9a87532c3479c8fde832b28940ca83a90d7637d42078cc0832b0ea46fa80830d7644b490f8941161a501c59d81231552109c5128cc1032a3c845bf8e3d1a8d0ea651286bb19820ea45a28b490e62103e0418af9225a2c9c19c921f0dda4094328840f1a8e29121d4c6bb1982020c896921f12822c345ca8ba316761cc455483cf15e608cc0ca855507510656376819520490b5e4288e1505ad160e19d865c89af160c26b4a41a43e2362486cb3716f62e645908b87121a0d62470c5df0b3d202e39887b68ef72cdca9a8b9e8ed72424970468d8a463d1a31ec4e51e7511762cb801f02eb202c0ba8886836311745e8819f259d032e0bd801d11ca238470888ed0c021a6431e80cb0ef63bac8ff81b085af195c287876b01de1a320eaca410d321bb42ff872b03b6075466086a1225e02642f482d6968718349944b0595f62bfc69d8b048deb1bb434b86f496332b949208f208ca31bb43284195833e06541e9c657200e007a090c3d302410036376891f0d322c6400649e9921a4d4a378c00d02f6239434c86ed123e4fac1c8808310ae413471086f103aa) (ReplayFast.packedGroup 6 0x1a2c3278d47019e1c1c8e08c4b03623f8a185c93f2665068e0d1827199f600320d1c027001a1bb46638cf9047209c40d19013061624fc5bf8b95161a1834a9a430b96622cd47048b2c84e3404c5c88b9f166e2dec30695468473326400641a3927e2e8a033cb0f165a4dcc6d04027801a1bb46638cf90c321e4467d902505be51c4632874d1c4500361388067004e316c83681a3108a08e4185800d225a37ec532819b8e0a027a013c02700ce52b40cd921f0616019c05d8027047224a400690d50896284471c833906b219e45bc932916ed0d665b48c4316d5066e03380270b0e031a013c35904e20c2c03383911966384401383590336019c18586490471066e185827100ce32cc70882390cea003447487411f06101463f913d033618043ea875686b3269413843339212181c5f984d10d51058e0b18bf3130908e6033830b01760e440068359047201c41e7833316222cfc5a38b49066e370a199c23906660f3e90680668667019c11c807107220ccc30383cf084e1ca41c68b1e8e5308e4213833300ce0e44303827120da1b0c62d8425108a0c2c05d8bd7040a26944f48f7a884f0c2c7b343cf80ce0e4430382710472316c83686c3108a01c41ac830b01762e5c58e8909066e384c16d8f7a8667019c11c807106b20c2c05d800d16d22dac58a8337072224a4a43838c85a34a3c5cc423986b20c2c03380bb024209c41c8800d05a22cfc5a38607134a32cc4f48b27084a0ce446c838d213e2d24102823885a3019c1688359061602ec1388391134a52b450883cf0c0e251c5cc9329173d0b461ac830b00ce09c41c889a51966404c70883cf128e109c5cf802790761d0c013891f1b6a22641688332884f370c5cc4239907608e46dd891e879f0034808435984e21d04659835920da2114540435980ce3e0c2338271134a0c2c659842521aa0e444f4838b1422404c05d8121125200343828e39202223641b38369080e0afc1e7894706b22d221e7cb9f06b320fc28c40298dea30ec484802884e3019c18580bb04e252b444b8a11067243546fa920d243e0e4400688d90c0e4042138c067061602ec1c88929001a0f3c1ac842717da27a43828e390e5219e459682711e1d1ca61608f0f1655109e0338705079e0d64185806701760e44494800d084d192605d83911252003438284279c72034421383370cf22de41c68b7686b30f3c1858067017604841c88929001a19240388bed202627a43828bab027238e448688d904e21ca458d8b8d11520d62394c72f29691aee1608bc1165519260338705079e37d4185806701760e44494800d1c7219248969013148119266fa84270dea181446c8909173e251c5a446059756531c19b833d292e27e458e442796d62c5467b8b68879f019c38286050616019cafe9013079e19e41c886070716487c21343cf879e019a302c0670e0a019c1c886050c0e0e2cafe921f14220c2c8098f8325ea23a432488892462320c46c8f73188a2852324c3910c0e02ec3248b4910162d12324c7290721181603395fd0616404c1e7c929001a521c0068067071657f490f83ce8b0f435403342d399fa412c16943fd869a0fec1fe45419a4e4f4c4668c1a894323b438484e3129e3e1a185c44b06160034ac68cfd208219e44a38b7a88971c1403344279ee623621e7cb6b1e3a2d9a185ce1906150eee48486ad0fea10321d4c73707510c2e0338391001a33f44b4881707a2412c169921f142240441dd830b253a435442f8df5079e251c5a48a070c0e3e3c46c963500c61b24a998347069218dc102915b15850f3e0338cfd07a20eec18590d5175637d494e885f001a404482582d31422487c4b4881707222e7c51386071f1e2364b1a80630d921d7c1a38349079e18da1ddcb45128e2e42185c0670722003467e83d12022181c82582d31422487c1dd894706150eee0338391001a33f41e890110c0e412c1698a11243e0eea1e8cce90de646a21e7c0cf15a6081493e430b86162d221ddcb9f2b1e2c82169c9690722112c1a689231c260b4c8eb916f21d2128400c8a7686cb22041b241638c0e058a1b2c8ef231100a60148d630e6237e44b588d9067a233c31c836525fd0ea646c8a4b2266368c6c4426b8e622d520b1c63702c6418a014cd4f0ee1009e41d891f1892068c3a1880f101a0b44607807c804b00a4012802722f627ea087c10f105d032e225892080cf019c35d800d04d633f41d480cb172a2d3c5b88b0d079e19e4343854116fe2b5c59d83bb0c910f3e13580cb0d760ea45ca960d19fa2c34a03800d16e22d3c51788350fe2019c456890f0a822cec09184271ede0f3c1e8889b15e608cc1dd8b9d16fe161c22f829c8b0f1cbc3af875d13f2297450c833d0d863f8a214d6110065032e35d826b01960ea467e8429225a25045a28b47164e2be43978a0d0c0e181437d8b4088531aec2c3826a875320d4214881284d700341358b710d76214442288130c0e44b45d1959702460ea41c68b9c875309ac35d8851225a2cec5a79597075121f627c84ef151a1ea2428c00d04d62dc435d8ba3172a21445ce8541243e33f443e489d94c21ecc6a786070e6222743b086390c6a0634398809b09a23c0244ec4f7119e278c364906290fb2cec3d98731145e501c0918b0d11b237e442bcd4f1ac63dbc4b587a890a309ac5ca8b4f00ce))) (q (q (ReplayFast.packedGroup 6 0x35548f7947a8897009c05d839108962e4459083370a222e6439783cf173e24242c380270722112c0a380bb16420cdc2888b9117321cbc1e78b9f121200342b2c5651565161e6138b6c8897009c2b68511079e0c2c382844a8617009c1e78df5001a02ec1c889290e0a38e418586f50c0a23644848b8f163e2de45cb8195188251743d8886b17c90c2e18590130d7515b60a38027001a02ec5598cf90a2218c46fa9013243e159681286ed084a31942e588d906d2180c7fd4511804e157c00641f7924e4c4c0fb8fea89674ca45d1448f8a1e05ba230cf550ce510de7aa9004881b185cb0f8e8885cf3aac56841ef962a2c6c57a8abf1626036c86241a396ee183450240e992ca1d72033c35b2161009e0068cfb001a27f401380670cea03a45b8868715ae1a0c5b081a315e619e45bf800d01262c345ca8ba70f8a2e8a0d1c00d03de27f421b4027801a33ec013419996da1a0c5ae4027801a27f4206800d004e06642c381a303be0fa43818f5523de415495441a380ce009c49f8ccc8333019c225813591e600341f38039091e228c6aa93f1026a238c47286711e15009e20680670cea0034376802708c206640ef83e90cee1cac2ed8f550d42025447f4199a0b208e400686ed0cea15b430b8d4711e6068c32781991bea218c276851109664a1a100c2e704011186033867508c2019c33a85650adb24fc67745658dda003421b891e881b0f3c2b68565127e10322b6c0670ada24fc33a800d16da3334341843703de2d722b6c0670cea15b4230c61708c112ce40b8e212bde148c259456d879e15b22b2c3cf0ac9161e2c380668acb1594033856d0b86175449f86f286170c2c5b346f397222c845cf8b6d1612240c324c7310c030cdc61386fa8bab003405f82f787de077c17b45c38aca15b403386750dda185c32784ed047224fc82c8b91173e2bbc9dd8b088adb019c2b68587927e12c22b6c027120a24fc033800d164233bc5bd867d16ba04c447c4565879e1592225c675001a027c22593fc8acb019c49f856488c31bb4006902508c2247a2b2c56509622db4666868302362d722b2c6ed0cea0034812891f18ca10dc320861719dd019e0068cfb00cd13a66d0913b125910365908b9f1732378457743278352259c813429387e60a4a12dc339141a400437a8f4f107e1cfc4b987ad13c616143fa895b0819019e00689fd00cd041e5908b091a7a2e6203fcabd15b2452c57d4067864e2e545d18731020e2dc403f806704b62c342138564864f0c9c2ea425b84b60032193c93f064d10167288f8516b50c9e03f8067020e2e7c398890316da0c9c2138404864f003419383e10c0e336c46c42fd831e1b5203fc2fd172a2e9c5d18819164a041c5b8800d00fe051c58693332a6628648c0894b124501fe5b8832700fe4c5459d42fd927e0bf2185cb6b15fa120c97e42fd80ce041c5b68b9116422e7c48182fd16120cdc18584278c0e1bea185c30b17210bf6398810716da0c9c303807f178a2cda03fc00d00fe331a033c00d13fa019c5d58107121e37d42138b7116fe38e45ca8b9d174613a458682fd0acb2e9c00693950f8a2cec57983e720f10bf65868b95174e2e8c40c8a2f164a051c19b838d11b24ccc6a795330f620bf2274c10716e22e9c40c800d064e13a403781fe89d324245178b2528ba0ea2225c43703dd0c9e00686dd192d019e083800d00ce0c9c2258e3913fa2e9c5ca8b0d001a2e8c39893950f8a2cec0178af288970f3c213c5d5084e041c1a8832700ce24fc202c00d16da2c245cf84050d860c2c66d83e91a422b4a213c5d5064e019c083893f0dba4c945848405079e2e7a202c00d0e620c2c66d833907ce2cdc82c8aef088a084c96a8924864f00344fe8326879f27f40064359902e1d6c78f892486a3181c73e4327864e019c0a38107121e24fc5178b7117462c945bf8e39172a2c3439888190f860cdc46c93332a66353c6b1890905fb443c17e432780ce041c0068ba717222c849928b09066e0c2c4fe8b9e8617240c78e41b182223682065c8d5066e1d747a98afc80cf003412d80cb001a3ed4083813103621b7403f921f00ce0c2c5d18b251c72563c5ca430b927e0c9a065c00d0196096e78c81fe819700347da810703621b0c36e807f064e24fc5b88e3928aa18d203fc6f3001a3ed403f80ca8363325c0064107801a33ec07440fb808e0c5c09e81cf020e254a074c0e9001a33e43768cc701f6185c6a3868b11e61c1c32784ed0346096c0cc83510e063d540098fbb11460c2c0d841998d16185c32781990b861cac38181df194257ba12dc68b1a8e185c376800d196207fc07b86411b7d068e38388f31a8e1bb40068cf90e063d54009825b075e4aa40d184e918964a1c7109060836341645c88b9f166e2c24569873106720f647a18aee834700343818f550d16185c383801304b64aa447983af0dda193c6a381b1123d03ee11c8027001a33e43768cc7243e12bc07d8f1502462dfca888b9481f724fc11c8027001a33e43768cc7243e2e445cf8b3716f62c243988f2281d3003467d86ed0346185c345864f09da003467c8239061600343768cc72026185c345864f09da351c0678b9101d22e648f18d4b270103a637686170d16193c6a3800d06b2077c074872b25a64a342b2856d01f50d66584800d0dda331c80981470c2e) (ReplayFast.packedGroup 6 0x46c488a80370072027a0b4d5190d0619e480983391652504c081c3e9007502f600681df15ea2bf41f48683222a00dc57d40838e621f2400681df0106084c2a187610ebe2c5459583e9067244541ac40838e621f2400681df00422bd457e8af707d2181c6a791151e3a00dc1a3805515f640a427e8f4b15fe18d404186c9013500964828021001a00945748aed15b62b6457187310c0e2364920848714aa008455d805102d219fa012c021040244b40128b8f16d62c1c59a8ad104260ce46b64025a25a24140128ac7157a2b344f38ac0804b44b40108201001a12bc0128a1b16062d9c59880018672036c34386071a421b243628dad0c723d3c1b589670fba262405e80010206073c11840258042080402888ad0f92032c012867527fa1a1c2e486bd16d21cc43b084ed21d6378a012c5530e621f24482826b004a0b4c57e8af70c0e3c74b1a8347102a0d24361891e85fb1cc47b8887508050b4e3e4826b0e62084c2a187610ebe2cac40f8339176e36b44da87c081971f2401082011f3e09ac01280cb15fa2bec3038d4f09fa011c2e885e30c71032e3e4826b0e62003425782130a860b4c3b08b51176e13ec06541698bfe1a1c06d800d088a34843619141198218e40ee816909da35a42638013117617942bb42d38f9209ac398800d095e243c2a182130ec22d443af8dcd1b2e13ec27882e506321e242c1899e83f311dc23a89eb133a4d7c4ac41a18c0e368c6d686390c6a3d3c2e341239bea2a52066c7bf071a18543099009044e256452d40cb8fd2011c4d1901e8043003467d8027019600340fc812319fa00845bf8b1715fe44b40668c790abe0cdc90f8e3928e500860918027001a07e417e860d00420efc896855f243e4fd2010c00d004231e406681a105a50bf6013800d03f2032c1c88643079e44b45868c791c720c22091c02703f248341e781d519fa032c5bf860d004e0e545ce8ba305fa048c1c643bf8c1a2e545928ba30ed62c32184ca93174507e6013912d03f2009c00680211252068467e814701960f3c90f90130612284c5ba8b1716f22cb47b98aff16a62b243e388d9176e3cac89383bf18f20d421dfc0b9001a31e472b8d4f1bf218244c14309861218341e7921f004e003401080cb125207e40d093d52026236477e873129010c260ea80268343068400641f9801a009c06583e703f20bf41e7921f072a37d4010953b03aa0d4432e83bf171a2ccc5ac830907a200321dfc1f9079e009c1ca80cb001a00840ea865d06a254ec6fa82fd243e0f9c1df8b7516f22cb45a9939515fe0f4622a8c4e877f07e41e78027072a032c006802103aa19741a88df505fa26b45ad8b2916ae282c23d43098cba2c1419c8308872b00341f3832b0fb600341ca8c651096171448f4395a4f600320eac1d500190bf600683e7088a121c66941f9801a31e401341a183f23a52065c027026a0684065800d0fc226644228d7d10ce0bf20d0c93d0019032e0068027034231e406541a1801a077c51c83f30d26445483392868197009c0068021034204d41e780cb1bea2c345ca8b7128aa2b5ca9d82d3135e0f6406d86dd0c161bc48c08924826b16a400640cb826a032a1b8c00d088a16f2184c607120a51ca0f7c205046e0a2a065c1a1004e003401083cf2a7637d47cf86fb120a04e41b886070612236440b94c7019607ba1b8c905028e24a42418b6b24a62c545b48ac71656404c6d6838f195a1a9a184c00d0c0e2364a63901322821b0c4a5863509fa391a17ec00d065612dcaf090ed061217f463286b1250d0b4e5868b7128aa223456b427d9916004a0ffc1d7092213220eac791109a33043738ce68343009c2aa8027077e003419587db004209f40a381a1072a07fc5b88a0f15fa120c5b38b6b158e494c5a88b15066e075459587c71ac62edc8938c37046e0a341028873125907fe013800d00420efc19587db04fa051c1ca82d3172a2c6c5668b03225a2cc423c8027001a00843ed81ff19450b4e013800d00420efc7cf832b0fb609f40d08395121e0b4c5178b0d16c251545d18b2515ae1f1c06d8d4f1ac618e41b8851d0c0e0bf2169c027077e003419587db004209f40d0826505a61bea1dfc00d14721f8a169cf9f05a50c2e0ec84c683ff0efc11b81fe85ef181c69086c90d8a0efc28e82c712c10b4e482860705a60bdc10b8afb22562c4a10bc6070f8e13f42198da31a9e30ec31a8cd70d92085a17bcb1f19ae2c1a169c731080909f61f383ad00a6341211cc7db194608dc3b181ff840a0a320d0c00d110220d4ae340c382e20c72013c00d004e24a41c880c7192e30cc36188170186157c67d8f1907a20b4c3768e1313d237d40ff8a11057a161c71c82f720b22364420833f068e0d1458d8b1506922afa0cecb79285e1afa061c00d018e1e5461983ed0472067403e827d018506760068027018e325c61983ed033a125424b8013091a115467581a111c64b6ca128da91c41031e0068cfb004e02ec494830b0a2215b46fa80c7243e1c1450883392ca2009c05d856d001a144418580c714220ce4225921f1bea0f5c2b2456d804e52b4185c02707220f3c1858b21173e242438288f886170034013855f079e37d405d83911252161c2b6830b1c72034419b8e6b2afd170e34b857c8b0f1c14013444b801a009c225849309c645fc382870b0d6e)) (q (ReplayFast.packedGroup 6 0x2d8211ac001042f19e49ad893916fd046e054823900da08d41859335001a01b40548239046a0c2c18c8265075a046c37d893917462d843988216861700040068ba12a4a0c2c1d683598c022c8a185c001172645c457885430df508e61858120846b08d499a8001046a206c054806d06b20dc43ed838921c624e419595a5174651545928e8b08ce0764398823916750e2649c823286e3206c20c94c929ba2a721acc00100da0c64649853f0756438a18cc939018d08d600080a900da2df45d095252742000411a83f70617051c07e83d6846b00040068b93051e08d4ad88b5f0f8e0b5a11ac00d0002557459183eb04690a3e000800d172628ac8b88af10ade150c87b8f1d103e208419d8a6f0ec21b54319818f1abd095e38387d9072e3c9c12b4235804e0a3a036c00100da028405d823504db2dbc0018b2a846b00341c88607014201c405d807f126a051c8098235159a2b4462f8abe846b00343038dcf2af9075678e8b3480ff000400695251e1e2ce2036c00100da1a12039cb2b09062cfa036c001015201b403f84bd1f3e01cc5c98acd02cb036c75a86fa80e701b403f80a900e607540b289390631075600088ef16462b547558af102d31f6c312803880ff000499b80a900e601fc036416592722b5a03fc00d00fe2e8c3248b2480ff24e40068001164654943004073800201b43108f9f00fe1a1431081651f82075400080731662000c5c9407382d2000c56e8ac100e62ca20eac8810e923f0445794db0c4608d412c83b482d30004a4e8ad482cb18840b4893900022b5406d846b0df501fe03686211f3e2c0c57e8afb0f8e05947e08749110201fc2918a091142348c7cd416580022c0c585881b1f3a34a2058c443061501b600080b127fa07543a48881015209b45b38b71158e2dbc5b18b15021a01b419b8b3f00062cac6f48da10906536c180846707f22b8c54188371c1a3a1c6ea920903ba0592136c001266e02a405881d504da2b5c18cc4ab15e63aac592426d815202c40ea8881127209b2184c8810fb238cc173c32304e31bf4153426d80024ff45be8b2315aa4e84086826d288e3772136c00115aa036c19b80011baa3e145788cab16bd07560ea80a8840324e45b741d5801a075449c8b95174638e49708b2483ab00040068b232a4a4e8489540b18162043a0d0c6d1119d05a611980c6821f000487140fd86560f9c0ff8410816300040588fc1021e3f04100805111021d2447887d90bfe1ae476f8f0313ea1c8c46488c11eaa14ec11b825911f60c3470680ef0a3e059c01f81d70afa0ec438e84bb034a033c07e88af015205a46ce959482d300045c98af10f92084c136413592722c32058c0010162014c065810fa93e24e4a6240cb86561f6c68340b18002009c05480c701622d9c5718b6b08d24c445b740c780022ea45ca8af320d22e8a058c001004e02c45d08b8f15da394440d90f711aa3752058c001004e02c406389391725031e000873121ee24e457840b1800217fc9fe8817103657549e88b9322e22bc400985430e0102a600b8b0c804f1f64195825302920f9c65581ff0f3e4a9200bc0012315003600b800184e2000467e8026800300340008c79018d0006013800d13fa0002041c3391bda0dac21580b101c225ec4ed8a0c804b17dc7aa400180020752010c7311bf2215c5064001804200340008083004a2bcc5768ae3225a157c4848607248251ca041c001001a2e3c5b38b951212181c896920d0abe4fd2012c001004a0034041833701522dac5d18607225a157c4f4947281530cdc00689092a322dc409a912d0abe38e435d4083804200941eb80a90106272458f40a996e2483458a408392121f2401285430d0e02a4896808281532afc9068ad6804b02ec586400180422414012800115d22bb456c8c5f15c500060128389028e02a45818b8f298e2d9c000912d166102f60ec801303ae1312000ca1b1bc22e3400080bd16ae1a0c4828c270e7e1cf423c81a10dea3d3c27c8cad186e3cac3e087a9047a043c4a840bd8d3a05a2000ca1b001a12bc0008acc815344b401280cb0712051c482901301522dac5838b350c0e02f433a933102d251ca05ec2130c0e1f244828df9141a06547a7840f06d502a61c49013001a032c0ef8147120a008405e9519165637840548b6885a72364109873104d61d846f6836b09f610ac4bb858c82d300340ef80370bfe1f647508e13096e3ec2054c213120a3c7430183510d260e5c1b58f2b00aa02a2065c169225a032a0b4cb6b05ce2c1a065c389202600840288905115a1cc4a8c8ac71bc23c840658b6916c617fc3ec8798817b2bf498a8af6804b2414010800d004a077c05e8ae915da2b6c56c8ae30e620fa488a803700aa10648148c2716320cf43789140817b003401281df120a008405e8a1b16062e3c58d8b6707d2181c88a803700aa2d5c814868316ea096c48e8b3111e20d4c1b840bda25a1f24006802503be241401080bd16d62c1c58f8b3507ae084c1f48339222a00dc02a8b5b205213f46138f731002205c54e40bd8f92003401281df120a008404183b9028e0f5c8d8911515fa2bdc05e80370c0e015457d902909fa2c144788aa7185213f40068037066a0d141a38e0b002617dc2f08731001a09ac6a78761102a026c94384cd1f21020e00681df010602f40b48b1507d2) (ReplayFast.packedGroup 6 0x122415980c28597000451584af066e160c591899f26c22b540238d97058a407a0c3ca1d031631ca06bc001046a035c56a8d5f008e061a051c0a3002504963ed86970bfe3c3426c8125089d0b060ef828f9ad200e213ed35d0071095e00685b50b6e16ac3b088d30d51063e0008a2b031e095a0c1c00d01ae0dbc1b5818311ae1aaa06bc001019e035c56a869920c909b63ec82170bfe3ec48dc4045800200345d2862b053a1fa43e0873113461d8480f84ed008a09b45af913f008e160c169878884db1f642ff85c2831f06340c7836e84af1fb436b412598960494793424f9cc229f4655423983ba02c208cc119022d08d61f481df0d3246c437e86690025085e3ec8697006e46bc0288f2705aa38cc100c323002500a62ff87d911810086014802116da000473240298002008499f8001004200a45c9817f92862e42014c2010722181c05d82170052051c1eb83d9295a06ec6fa86a502fd00a60068021042e08041c88607017600a44a18107000202eca5f81bb0ef500a60008b9b0e5e000400680290e0a52b45be955d1645085e2af820080530004a8380291741080600080212695045e1f3820080e70464039811682330f9c08c42018196014c12984110922448a0a4cd5d063d04660a4874b023107ae440830083ab077c8d8803882eb0cac1f3828b049e00e2081c0731da1023600688d880e70cac1f9808c809710ec7b640218096008457e82c100ca2dc4038800116de206c5b390f7128a2b8c001807280d301a43d489c7120217bc27885270ab501960008200804300340328021072201c402580dd0c0e51ca06ec0bb298e0ce40dd8b3080cb012c0108065001a0e4403880bb01ba181ca9d86c71a42040c4a2881b1bea05d47038b3d03be51cc1b8833706560fcc68d8b1282eb34445ac4103958a28cc56740dd800254ec6fa83910c0e2d7cad8868301b90196025802100ca2aac8f54065804201c4032881b0096040c382817482ff2b449ca8ac082eb000403885ff07224ff44a2958d22ee573c5438cf4820702ec1c886c702061bd452e410380e202ec1c88b971556150c5754065801a0004010839100e202ec5d080651c02279c59c4065800200840328071174217fc0258df50722181c05d935b16fa0a3caa684e2805300041c880290e0a4d6a032c0bb15560f5a010c00100424cda024c1711c1a05d2010c0a900960084a9d804902d21cbc49c8b6128aa1a0c06e922b1a5230bc304882d12260834499863a80930004a9d88ad14562d7cad88b9b0e5e1a0c6a48213041a085406e88d714e625ac032895d138627bc2e8818f222e012206ec00d05ad0086000800d009602a401080dd02fe24e45ce872f21c6040c37d8cd7164905fe000800d17361cbc871810306b10376054802103d6012c06e817f03a907ae09083d719261e742bc95a483ab00340008939145e2e745bf8e390e5e19e40018df911b22cec19b90e3164a00dc24386c32b4a29bc6ca8af281bb000401080a901ba0ee41fb83d719da00dc89e8ed081bb0034000804b17361cbc3d98b7d27424d6c5d48021015237e446c833726de2c8c06e81d5034e221c871855703be00dc1f48cab020230c4361894883ab0cdc0ea82650d1a324a0eac0010e5e28ac578856f0851037600085b11742148c649828e8043154c054804b004203720bfc7b302d324e45ce41659cf21f02010c00100422ea456b868702c9008649c800115aa0f6434390e30042046c36184271a41046e34885ff0e5622e401c4021800200345cd872f0f6628ac5d0802103d61bea06ec001001a4ff406e8ba9173a2b5c71c87b30e5e0f6406d8d2111b21b4419e8917205a272c1b740dd9272000400693fd14562b549d08b9b16fa0f6406d87b30e5e2364889833b067a4fa49b781b509ee00cc2c189591316257c4a0804d208e050203fc32b07ce07fc1458887049e09f2027c00d1a71012e000804b01760284136804b0176028403883910c0e01fc05d80a1009e01b60018b30809f02ec1c88607014201c449a9013001a000c0ea404b80021a14000806d00961a0c1c48001042e012e0548239023601b4025825700c210640279335015208e4036804b04ae046c0308419009e24e4a2a8b6115e6084c7ad8c2f1f02246484f404f800200345c98b5f2b6237e4027406191de05a2027c00115e215bc3e58f5b185e3e0489f909f0b6e0b2c499404b80964cd4027804b015208e408d8939095658345bf945515e6105c1098913122e4282027c04b0152046c036804f00c24cd2027c5ff00da1a743ec88810e92013a030c001001a17fc3ec85531102438c49c88c1006e0c245178b7f15e6205c70686c3222643dc0bf80d50e66000c29a404b800200340548239023601b40998b7d17264e8411a8b23066e012c5af95b10f8e105c84b88d90c721ccc06e80d500c224cc10a909f05961d92025c001023602a411c8235164622043a4806d0266154c3ec869d0bfe012c027c04f192615f429d898f1c62147a025c001001a0cdc5c98a2b22e22bc42b788d929f6276c4ae804b04e60c34464423580022e4c51587f1115a3f048b88af10ade08d45af87cb185e3ddc06e875908be0b2c14e423591e222043a482352c363b7a11ac8f111021d243ec8edf1e0614ec12c80ef0c4e43fa08dc00100da046c34182350713095c5af830b9272))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc59140098002008405b807316be00d45cd87b30e5e21dc3f8893f1616035c3d98265014e08dc045800881af000401080b700e62d7c01a8b9b0f661cbc43b868b0fe224fc58582651256046c65b800901e62c8c19b91271bba2b540808e951c7e48fa004c00d1162035c4cb80091e7a0cdc123411b80021e1407992f9164503ce01c88b925a1035e000800d0e5e1ecc51587ef116227542c188d923d227441068831185902de000803517361cbc3d98a2b16fa02dc06b8cbb26de32dc738892b046e199432f810111ae183c51e8b230022038637e8f5481af0004340867d15aa040c5af402b80022e8401a8ba926d2438c9a58b9b0f662c2c02285b1016e1bec01582e3007100ae3d9802a818f17fc768862f102e0bea015c0010cb6029c11b808b0056136c11388171da22d7a045c00d000224b4233847d09022ce4591835311e633fa015c001001a358c3978a2b0fde22c447e89bb018e2d7c293858311b22744015808b086a207c0c587ac818f154c76891dd1add02de0008523006a2e6c39787b3004240e434b85ff1da20d5c317407382364874768406d8d2e32ac8d78886808b00d4010804500da02dc000800d12722bcc1098b9d21c64d2c60b8d951f6e205c4898915105601cc1b38d5f11ae0cec19e8a6280e701cc38080c38fd602e644388c1118617dc10040b7826a0112039c6d90e02398437e88b9002501b6022831902690116000803523d60084585856f17524d2c871806d00e60112041c11b23721bac41c8329016e10b4835888680e700045788b9b182e205c3838887016e00e43f58f74808b00045be8b9b127e01cc59c894115e228ac60b8fb70b6a1e2446b83371646121c041804527b901ce00087f100e62bc205bc5ff103a046a041c0010cfa1a045af8ad5006e2adc8dc8f5510720ca42b54073800228ac60b8fb71e9e37b42da842b053901b60008ba9127e2504871856f006a2c2c010800100da01cc59c8ba115e22e6c51591eb0c56305c40f878900022e845cd8c17103e3edc51585b1099e0b2c280407380022e845d4936915e22e6c8f58b7d000228ac3158c17103e1e2439786950b421402036c00117422ea45cd8af114560ce43978a0d182e3edc5308ded06d6134c40f842b016e1f040f88950808b000419b8b2309da28ac31585530d2e2adc2808051099a3b546f14035800200d45c98b03127225144a18b95168a2e44742806c806b0004039802107164d2c8718881006a3f043ed832b2b8e32ac25588c91c1a20e449c80610bee077405893cf26fe3a5407995a4806b0004039838b2696220487187490042060c20c804512722c345798b6100062ceca6d91b9006a2dfc000868b042624e451790e3095e4d2c456913f01061cd484f842508720b040638ad68107084c87b8761122a31d201ac00107164d2c440874912722ceca6d91b9042628bc87184af115a44fc01a88d50e6a427c1b58439122a033c0638f5b15ae13b4ad640358002003449c8b3b04264d2c44090e30e9243dc3b08971102e244c48a882d05a620341b3836f0c1a15fc19d833d0d5a060401a4045800201cc1c58021161615bc000917115e21d249a590e3175222b4440818316be015405c868b008a2ce4a6d91b9018644fc041875f1eb623542768f3506d5020e0008b39095e28ac16582570f11011600083ff0d1612bc4568a2b0c5644fc7a7804511a61cd40638ad503be35ac59193cf0105031e0238ab104f2407a05cc00116be12bc44087490fe218ac5be913f01722ce4a6d91b9018e235484f836b084a033c06b81eb1c1a05c4a5840d78002062c33e88d321f61cd45158da11f66276c4bd89ab01c210f46cb830f00b9031e33e90f70ec2011440b82c503d609cc2ac8e70817300045af8b7d095e22b4515878106723d3c1b580cf01721b6402288d3018e2b5434c81df1596419432c81510e02568c28d40c78cfa43ec6e68d97036a0b944ce4045a1ee1d842da80448173003433e860d1e423ecc87d896512b6275c4968f7f10f501ce03980210172031c06b811991d2028438b87db126a05ec2af8e690f561c14271870b1bfe28d4af140c7817201cc05d80c701af157c8e140c78142000c1b8906915b902e60398389017501ce00080212696438c0398939161a031c19580b90f8e15745b040b9818e08cc59283371746035c0068b6104662c9419b87db17461cc451788d91ac63b2c6c589711efa0814106828d046e0e3c4018467017256944a8816515ad035e0068731024a093c5bf8f210db101ce00090e326960084a928ba101ae0464591818f0f8e23dc5af8125049e01cc5be86d91b1e2b520c7c0012696438c08c8ba90042063c40b8001001a2c2c59183370fb623643af8205042e0a3411b825100720b5210bc001024a093c5be860d0db1063e000832b0fb645cc465885f1e4e22dc9e78187801a24b206bc0011616438c9a580210ade45c406b875e83071f642ff821704da46e416f82d9119229d479340d780022bc440b881f104209b45af8055008b000451584af115a18ac0c78045030e2c8c0c180d7046a1a2456a438980020e44a92830186b218341804359801a00041ac8ba086e301c40508b3486b323649ca8269866e09a218fc00106031c145be42d7897e2cf216ac00116463914468838e85a7205c0f5881a818707ac38688371c1a) (q (ReplayFast.packedGroup 6 0x16cc45e431b83be00dc37e870115060c6c00940a38e8620cc37e81d901461c0444344cd899a0bb6176818e899b08d437d84cd127207ac269c20d0316133e5288180899b1bec11a810f001224e410a81eb075a035c24a9329048912563ef8494846b08d408744bf83d6062c0c082d92bd6091225bc7bf0f7a2b82152c00528521f844cd423580120a9437d817d097e093c0c781eb0316060406b84110f7a19f43368245096e037402a8f2d046608d44e78212897f002415284bd92720bb21a9c00316750a9636c807f016205f402a86fb0db2186438086fd00260c8c0ec82a511ea2ee4a1483f90992130c39281ac854b1bf436c86190e02004c1918239046a121c1a98855054a17f428b83031c52195a152d20900fa0a9424c40b186561b4c90485d910aa077437e80b0896f1f8424ac7010171092637e8f55099102e641980b8838316645348f5e81470124124880f101a07043f982b30b36110c05144838dca1b8403e4481a9b6227a23ed1b903be2b2c904807d0c524ba45574479890e077c56583e92979118e34b85ff1cc246bc01b81dd00a21a842f28e0d1d6e118a23ac099110a344a235c4871afd11a636c807e88c71a5c2ff8e61235e00dc76a81dd110e0144357939a88bf3bfcaff445d866e0232006c00d28e5033600680cc88b700342744455801a32b212dc00d04b5058e0068162889f00347bd43a9801a0ea2225c00d10f91116006889c8577003415d40b3801a02ca000c0010df110f60009318853f000414f443b801a3d32175c00d05d500b6000802c886b003474c4433801a368a215c00d1c7510a60008aa4884f0034b1a4411800240e2207c0010b11050e000814284cf0004133440780024722202c00d1e41100e000961687ef0004a5f43eb801a3cf21e8c0012199074600081d0879f000497b43bf800256ba1d9c00108d50ec600095b0875b00049d043ab801a40021d2c00119110e5e0068a46872b0004a9f438f800254921c4c00d1e390dc6000925c86df00043da4361800251421abc0012a0d0c76000885886330034516430f80024d6a180c00128850bee000943e85cb003467842df80024cfa16cc00126d10b56000934a85a700049ee42cb80024e5a162c00126710ab60008ff0853b00049e7428d80024dfa13cc00127d109ce000917084db00346134269801a44ca12bc00d20c5094600090bc849f00045154247801a1ffa122c001174108ce0008b22842f00045a6421580022c2a109c00115a908360008b6e83e300045d241eb80022e6a0c7c0011751062e0008b5e830300045be417f8002118a0b8c00d080d05960068c1c826b00045c94125801a1fe2083c00d0fed040e006891a81bb000457840d780022ce201ac82d1f2900260008009172605fc000800917264ec400480d700e200d46fa80dd020600341c88f2116e9040e2d480d78002002499b407f8c32012403f83a5003d01fe039804924120c7420e82ad06b601f42ce86e5003d01ce370883708b90116024802b93e61c32004c0090e0a00ac0048045006a0e444a18b7b0c1a000405d800300e606eca214073801a250c083402b801200d405d802b00da1c1400680010e5e17041c8406d80020ce41344045806a002405d802b00da011403f8e0100e501fe05d839100e606ec006872f00fe2364306921480ff0cdc7a4407380065682036c009004200d405d80450b5200340368aab00e2206c456802b0e5e1ecc1c88003027230b48f1807311b218345bc8b53165a040c0798ac880e70034106821500e2206c1c88337067a0d8448d964d0d9a1ea4480863d165206ec589406d80e2206c015800d0e5e0e440018c1715ba16a40dd8ae508b62b6a022c009006a02ec015872f000201c4180839080570004a1f800124ba000400680711bea2e6c1c88003166616a40dd8b7708b62c72004c001269600048718009008a0084195802b024a059458680730c321b640368b610df62dfc0018b3b203a1c04024885f026901ce0b28b0d024a00ac0228009004228bc39787b300062cec0798ad702e22dfc664868b00e6046c5b089710d1201fc3f380d680ff2b5c73c9147066e081403f8b2481af003439788ad0f82035c84b88d9067a160c03484f10a4e135a06bc8d701ad05c6006872f0f660cac132860d0d02236484b8c3f1ee20cdc5928f4707ce14b40ff8b61110e32aa0b2c939001105464638d130bfa0acc9048cca826b007c85186fd0b2e506a092c009006a05a208dce0d088609f206bc9d1041a35d2015c02b0df600840158035001224e45ce8ba3161a206c6fa80450f6628bc4568003185a358c59d8205041a03cc56b810316c232ac0ba885f164a305419b858101ad040e00687b3185a083426d8d6312e21a2406b833d06c201a4366891a81af27c473c83b2811717fc6558d4d0c5d00ae01a800912722e745d18b0d103637d4022802116fe00ac01086d916fe2e743d98ba3161a206c6fa800323c630b459d84ed041a022c5b095eb0a5a19f431e822710e2035c079ce951596482206bcb7f15ae02de02e86648117000401086970bfe32ac76881030c5e19642f390bd0b721542015c00d0f66099430684db11b22a4c19b833b164a121cad28ad70d023dc47a385230a5a2d8434b80c6801300040228ba92696438c0158001006a02dc37d8b9b0f66002443c80a7048a) (ReplayFast.packedGroup 6 0xe52019c17d01e6052c02a8150802f005c0874025928a2d1a00bc025014600244568017173a28bc586803316fe183403381a7136e2bcc3df815316c20154296867d0f062c9462091db0202033456b847904bd054e0c785ff0fbe05f45b886c70cf2105c2768ff30215019e5bf860d173a019c68c8b60819b056c023823f05d21e3a033c18f02fa2dc4363945b031e05f45b886c70fbe17fc5bf80ed0d421794ac1810a80671c1c00b80090146009401d8b61161a063c0198b710d8e181c3418d2115ae4d840ef80ed190a1bd40568bf30c6a2c945798d6909de0cdc21287dd06cd00ce30b868b00cd005e00b80a30066033449c835282a3075c23c8acb1dd211f20a5c47901e6077c5658055241211f46b4884906521e2c00940cd8e0e00cc2578025014600243aa8939049e07ac0c587bd019a083430386830dea052c029821301b626bc277815101ba08c40238fcd0d1e06a40e781f30b06262a0a8c7e1065602e4122838d03960cdc11b823307ce0a420a5d36101da3214165809902a1033632d8cc90852019e03381ad019a46e419482c10e42052a0a8c88700260764191823910aa05420a5c4cb098e121c1fc40cd8cb6332434581ad0e061874adf801303b20d6c2a683230296130c11c906104aa0fe2033c65b19921a2c0d687e101e60dac381861d2b7e07640334033804a0ffc05180090bfe1f7c0be8939049e07ac106803b03020c3c019883301723b440a681a701ba217c3df900b20121684291816302161b0c276803704f100ce004803b030205f4187820d0c0e07ac12782d9048a033406e87bf071a39c4298852f006606bc0c340cd8da63b44076832b241221540ee84cb098e0f9c233828c80771c1c3ef816f019a054c028803b0582482425d85c482a705bc348817d0fbe17fc2bd96290a7a00040098323047103360b7817d0da60cac65580010bd208e2012c10f05da005c01280a300120afc00181eb02a603320f9c0db135e35b41b484f9058e1eb43f489891326073c118821882a707cc00181d70e0e0c3c0c0820d03d6093c15286c30636350c6b38833019e084c768814d0d3a037442f81c3022a054c1f48232854b075c2ff870703021f7c1068037216a0cec10981c50e8620cc8558ef509da01442bb877f2a4e0f520f9c17d000607ac066c18b1a761c1c0c04025814600240f986c3054a12f410a81eb01ae062c19c810f1a760604012820d0c0e1a0c13687390e761cdc12286350c6e20cc44384f91afa24cc7a780dc804b002405181f3054a12f40c78215021e46e4377885501ae0ce40c581eb049e0dac3f080dd081e10947968233004a0b640668244804b0ca4443842d20ba0094263440f8fc20374345861701ae0ce40c78ded06d23cb410280cf04661bdc3898bca87473cb4119436ba3720ca437788550e3e232a18dc0d706720c6a152c00902fa028c1528b9d161a2cec5b88607021e1f7c05c84b2854b00240518939042a035c087817d041a181c19c81eb0fbe02e411ac38d048907ce05181f3046a2c14152835383d60c9e0c08d3b03150a960018b33165a34ec5944235821e02a411a84af03e6028c0048939049e07ac06b818b06720a9410686070d0609b439b82450dea02e43f0805501ba3cb411990290426036c4d78047062e13e4193868e854b07ac0c587bd0672093c30b868b2056193c30e8703019e145c2cf801306a60c8c16c8245054a014c06680dd06d6072c3f08994854b1a2c30e861703d6293415282331bc203721a9c0130e8620cc9f741f3821e07cc004817d0fbe02e401b80a906770cec0c7833d9676438456b433b857e0ce4001831b83d6060410682450e6e013a15fc93901ad08d61a9818e83e70024087816f8d2242d40ee803910aa0c8c53240d591e24932051c0090146035408781178e021f4c793811703ba05ba08bc7d31e4e045c0b7c8551182230c2fe95d6822f110c07dc6fd14d503b636992091d29035617680170146043c00484af01621bec49c824f0302035c12280ed041a0eb4187816f0316035410980fb01ba045c0f940fb81b60ce469083ab1cee3f340da80fa81ab24e400486fb030202c406b80ed041a05bc0c5830f075a0ce4122824f02e203741d58a0d1ede3d3c39f90fb046a1b5427c82bf0c7208cc06a8f2b186e2564089823d11f90afe0ef86fd07d246c41534235a226354427c851882e3035c00480b1048a0604127875504ca045c74a8233053a109465e8339075610cc6f6817112ae0afcb19416f8fa61d042ff816f042607cc47886b929c20a9a0f9c233053a37a20b7c5ff006e1c0436f8a831e4e3b4a076c00903e6084c07c818b0c3206043e98741277a08cc47880fd1486037411b82591b9a253479b8205061a143c61281dd01da05bc1d1824883e71b6430c80f90fa6001430d94290dfa1c047b0854b03e64a92058c7d30b3220cca3c89a91ec1028e2668235001202c4586810f031e2dc45ce875501462e8c37d8b7f1c7219e44f8833b067a0c6c5288b6086372dfc0c78b710aa60c6c56b945b21561b3c7e588bc8163005c08780b1127207aa058c009099a028c37d80b1127212fa12fc48703be0fa46b991b1029e131412f819f150902c611a84cd0012028c05880650df61d542a9831b27fa24e41098181075a037416c824501b61efc39b840f011a09e47e6833d0b42))) (q (q (ReplayFast.packedGroup 6 0xe4400180ed0302183410a806d03d6093c1328015028e08cc00487551a76062c0a980210426083417b873b0119005600180ed000a0b5410a83f70095000e00282d512860f3c17d801515a6036c5778003060206ec3828b2120322dea06dc005079e250c56983d900120b541c88003060206ec3828b2116f6043430691db16ba008406d8b6c802b00144a18a2705aa0e4417d83cf01da2dec306801515de0cbc590833700060b441808043091a048442f81148243345416a4015800a0b541c8894301da2dec30681df05f604840a38009002a054c6928b5c82a70fcc2f94121800a102c16a40ed800a1c1416a40bb8b3a34ba054ca031425008634b85cc802b00545bd84b10cfa14945ae40158cea2b4c66686890b9a2d72002c015000a48340a34015815200141ec83d70242005456b800507b20f5c09080151272084a00ac32b000a051cad28e9503be3d5474585f70fc2008434c85e90e5644f44634005800a005400480b18e82028e3e988e90eae3e0a027c8890fa61d041f14005809e005405d8071000a012a033c7bd05d5001600a839100e202ec002804f00ce028c1a8894506e2561c67b8b1080cf013c0028015017601c41c8800902fa02c403380ed128a2d1c5a08b110e6e183422e40b1801205f40278015000a028c058914311b6113403d80770f3605464a28a0701fb2d1c5a08b11167a1e0c56f40b18146013c00a800500e20e44809894506e231f4ac340a3809e005400280bb00e2019e1c881bb128a0dc4ac38b4116862c9a027c7050029012e0278390802f2154741807c800b019c00a80bb000a060400b855f03d5005e1c8860d00da028a002c0150abe019c00b8015017601c41c8800506a2012c0588b69231a2b3a058c351016233dc07e40db81b61b1c88940fd962a463455f40b196d64634568404b87220d4403880b1143e594c5cb8b7716d22c7433c86c7066e012c0a88b5904da10d441280fc82a3077c2ff80372b9e44f463084c681630e441a880b102920e3419b8b1702972c545288b128293077c2ff80372b9e44f438484e302aa2792058c07116d6288c5bc8b1f066e138c17183968067594cad2400580ce005c00a80bb00e20e44004817d016203cc00281a327aa00cc306932e823b14b40664033a7aa12dc0118b53162e2b245728227066e321c120838d030a011c6d68dcd0c2a06ac1038a7e800b00240338017002a02ec019901302921a6490780052b9e318464681df02aa131c212871f1f4503ce5cb8a2316f22c7c5ad878315d902c6004817d00ce005c00a80bb00e20e4405880ed023a03cc0a4c00316650476369848d228648244978e9281e7404c1c6860d01e503b65cb8b79163e2d6c52f8ad081630cac3f0920f000a0522051c0710469025e567838d15a1019e2d48014809f07ac0c082450c1a1cdc1ac4017a41a005608780a300ce0054027818f161a2dc4363945b009e063c58680a300ce00541a88097164a0cdc5b88b7f0cf2012c3638a2f0162002400b80ed03822e8c136873f01fa2094199404f812e0054033804f12720604106821321a608ca027c0b1012e028c0338015002e002407681c1009d03f63638433066610e4081404f86a200243aa8939049e08540c0830f041a08cc06e8245066e013c0c5826d0e7a1cfc37a883f28ba06c487d83a70a32256447e8e7b047a11fc733829705e9013e19b8553006e1b0c059804e8163025c00a806701fa02c408740fd82a2404c077c93902c502c600480170162028c033801501de0bb41a88939049e085406b8181061e052a077c0170146019c00a82ed06a20024149893902e2085204bc097021d035679380d4812f025c00a80670012005c072849103ae03f447887d30e82290c12c822d1e6e3d84611805b09ba3acc47388b5073607fa04bc009002e019c04b80e5092203f402887d30bfe137c077811d038220a452c842319aa420c83a9144823b17fc004801701fa025c02884df01de019c00a88f1014604740a8c18f067a2c3208ec0090fa61d0408e414b841a091412d80dc823b239c3608f3709da24e49fe827881cb23c43e987411e4e1c8cab885e50025025e07e81df07d246c40728097092204740ff84c518620ca40cf845702fd039647887d30e823c9c0098bef2ae217dc12c85451182273442a80e5186103ce0018b2c802b043c00b80091b62019c07981d7002a052c0a889b70916482453841518012005c03380f302960054809806702dd005607c8db10fa61d0434c814b002a220c74a907d0f35005634c809501f21f4c02a815118a200545218005089a24dc11086ca82a31f4c3a08c25038618a20a5c7d301fa054a079c009002e03e46d880670fa61d0405180b901e64f540a88193241205cc42a81dd1ad2004c2f294e314da237c47881fb0836119c0a58b7f164a363c56b414b829624e410a83370465064e0a88009002e019c05180f30fa6054c809816f897a058e0c7829d0295054e07c874111e2313460688e70cce3cda0a8c009002e019c0518f270fa60cac46485f70d41052e49c81810426300411940f39e4e1f4c07988dd089a0014a9840f39e4e1f4c3a087a30bca1a82033c10f002e002438380670fa60a0c47787410026530c68094e11b0e119479b40678fa60a0c47787411b62185c3838f27002615cca6887a50646361c0c9800507f2) (ReplayFast.packedGroup 6 0xb540018939167628bc5ce800b12f22bcc0758b25067e02ec37d8b7f1c721e0c4f88b61092a2e8a0abc00303be0fbc34981568177022c3a288f5017503ae49c800b173a06d437d80eb00f32dfc71c8b611b96349203bc00300f201dc0ee845312fd05360018ebb07c225e43ef81af00a2053403c8453066257642848f550a6e15da0a6c00312f206bc02887df1d7621545f5814d14ca144c19185771fc23cc20b5c00306960f8475d8efb10aa2fac28b86eb17b2452432b85cf286a023c2c7877d1eaa0df426284c303ae0802075c16b01d502ee00180bb039e2154026914904461d1c28b8eef24660ca417082a3038217dc15341c18ca24172026c0030c321b640e781c110aa013432b943503a9013600185170a1e1dcc02641d580061b6430c877d0cae2f7404785fd0b2642220e7c0030db218640ee845301ee069432b8311091d0706001885504f624dc4718747286a1e8432b876d185502ee00186190e863b0c37e8f630a9e02ea0b5c00307c201e407095d881d7000c4bc81af00a203ac3ef8ebb10aa2fac532814d0db6144c191816b0b9e177c45541b580063aec1f0834b0c323bec36c885517d6145c8a485cf15ce195a075c00307c21f7c8af86270e86139c7f08e2b18de01f4284923301d6302a0d7c00307c21f7c1a582ff14ad06b62ee8aee82eb12dc5ac87d115d5057e799800281731f7c38380b8824f000c4bc834b11e60f840ea8c3510fe188c09388e6816f000c1f0834b00ee114c49d946d0951022e00186170d160784403807b17d61144115885506521bdc1708f8b25824e242708038810f000c1f6822909aa03dc7b483c880d3000c59987bf0f722b744bc8b36809b3e2c04793888017043c0018069009a07ac06b818f026a0604397800b046624fc0f893bd042611cc09883ad010b019c0c5400b8006013409a81eb0f661cbc0348181031e035c12783e1010a08341d6830f011a109c1a3936f05aa0b3c005895112b227044ad808b032a061c43c886d1162162c0af80868117000c0f581810e5e4dbc127895912b6254418783ad016e268404582d2816f0b64514408b8e5e4dbc01b8213036a22c443c8186810b000c026813503d61ecc39780690302063c06b82d508e6084c340936f010a0d4c3068e711b421a5c213852f00ba092c9a280dc810b000c1a583e11df607ac3d986190db2022c25f869701fe00f4329807b26590136001806905aa24e45ce8a2f16fe2cec5ca872f009a2c940318ad708e604c471c806716c1018e19f8681021a02343088c01220e0bbc23b824312de3872026c00312722e545ce87b30e5e2cec0348b7f05aa0f8405b8e3916e219e4816808d084e48ac27b9455009a1b0c8898063010a20b40a0c42f0205021651782ba80c7000c3618a8313420af440d8a4f020501363d986790e5e109c51784f70632261c4ae808d068e30fc27e922b095e00dc56b8175010a064c0318d95105a10bc0e7804d020618cc0a041938f521b441a4417589ee051e02e8556816f000c16a8939172a2e743d9872f167601a45bf8a2f08e62b5c34080b70c1a051c620808d084e206c5d18ecb068e30b41029637084a040c33086cd085621c47e5805c816f000c49c8b95173a1ecc0348b7f05aa11cc56b86810e5e186436c808b10362e8c7658c2d09da193c34b8b610a5a18f41138cb705e2078c05b403d80061a5c01e41698d2e092a0a3c00307c20d2c77d8b7f1d7611cc7068ad70d023dc4620814703fe10220a3c00308e62b5c4568b7f06560ca457991b908c604745b0408b80061bf47aa83e106963bec70695d90006186437085970e9a16bc1c14069832601a40a381eb01ae04d4106808b0465051e034819312722e745b88b3b172a2c94045c72f067e09b437d40698006064c04581eb01ae063c09a820d0f66043c16a893f07c2075475d82130d0e01a48f18c2d09da0ec410286910e0e05d49a7921280d3000c1f081d5042604d40f5872f031e093c37d8607032a109c0468347028e062c1d9836f10ee03641648068828f000c303881707c2075475d872f0d221c1c768934f00a215d4276862c8117043c99a81690006064c0a383e105aa24e40ea8b71145e2cec56b808b15e636540d586fa81171cbc19581a723c613b4a2a86910115051e00188f30696051c8f541ab8d0e181c3638eb5084e06a60698348834f000c75d83e103fe205c204881a832705c40c981eb01ae063c06e83a3021e05fc16a4193800605c48f5865b021e0b544a2893912861bec2398b3b15ae05fc0c9419f89da3b2a0c9cb25067e2e745ca872f15e628bc1f5808d1b2a18544de8d6517fe0bcc2eb847703f223f4458804712b206164dc823a82ff141c0018ebb07c223cc30b868b075e57643208307007105c6001868b0c2e07840b7810f05aa0fb4239832b00be0a2c182803882df000c112821b23722cba02fc003065611cc1f6868b0c2e4f0c7cb805f0bfa1bac3208ea303ae1c0c4638ec9051505565c18b9c82a7000c479834b028f228c01c41218dc2421a076c35f0005001633c8b2a8007001400182de81b7124c1cf406d88823952025c2a9083d000e025855f0005012e00282d4802b4fcc01c40098e82224a001c0050006093c10a81eb03e20b54036839101da0604306800907ae037400a82330482045404688690ed20e4a004c00505aa)) (q (ReplayFast.packedGroup 6 0x1c41c8800501e602a49ea802301a204bca7a80b9166a1cdc0ae40d1800a03cc054800b00e201a4456839106e225149ea8b4915be2d0459e8ac325b214b46208f7102b503362968c41019902a6005807100d20014079805f072205f49fe80a901a204bca7a8149017325145a487370171034600583912b4200949fe80a906a225f43638637128a2d2456f8b41158627c496c8c411ee20364069834503550016034805f001601c41c8800501a203cc085837100160e4408e93fb1d2e0a1a08ec94505ad042e00182290fc2311c1f88f1123a20d4419a808d06e21cdcac340f38e0a002a068c00300160014034805f082a1c141b8897d128a2d045288b3c812f4afc0014005800601a402f800b00e215c40be806f0e0a0094005839106a200140a490af03ca0e32002c3512afe03441c68df1067e0012037c0030d3a17fc3ef834b05fe0f945518e2b2922216c8ae839d080e1caa034c00300be002c038839112f201bc3d7806902ea03ac906817d0bfe16a41a893fd012e03ccb298b1d067e000c1c8817d0b520d44046872d1c565244919807d18c2393a059c33f01660232079c3510f5e1efc56d8ae315ca1b1c07940eb800606bc098406f80be002c038839100de287c5998b9701d62b3c9068b1d02162d6408e8b690116068a08ec6c70c0e10cc52988250281042e001920d163a03ac567897907221f7c0be85ff16d216a41a886c7269a2ddc079c10d082e13b46a0810a81d7000c1f791e480df000c02f8979095e002c03888ad072201bc906814b039e4f54079873702ba008c075822703ae04740318c8720622b9423b8241008e09ba08ecadb023a2c5a066cf710199075e55d8abf05ca2b220a5c00300164834037805f12f201c41c8817d0b520d449fe80a90292025c0a5838d1be20cfc1a28347187e3dc458a8adb0d8e444c96c80d9035720bc27988230281025e55f833f012d052e58f8aed29f22de20a4c0a906a2075c596406f8006017c4bc800b00e2483423981490b5203cc39b814a80bf017c03793b10f660dc2037c05f06e201bc005807100be37d440d83910e0a0d4404695a1068a25145a28b3f077e56348f1922b1d6a0984081406f80161c1402f81f300de04e400580711bea06acad0406f827207cc037800b00e2017c6fa881b115a0e44100870527aa561c4a28ac315be2d0459e84db023b3dc408e420180062a3c03883910bfe1a5c38281e101fe427415e86c30206561c4a28b2715862b7c5a0843125b218343408f7114ce0a6c04641f9928a03f20f9c00b00e2017c0f1806f1bea0e4438293fb0c1a0234ad081e5867e3d220f1c00301ea2a3c9838ca705b64912037c00b00e237d402f806f072204e45558705025e05740d5c945017302e4588415d961e2cb4594860d00cd04be250800281732d040318ac280df000c1c88563066a1c144a284051681017e005805f00de47aa02fc05f001601c46fa839101722ccc5b48607241a04bc58e40b9801601c402f815d241a37d41c880b90272052c0e7835127fa02346f881d7067e2afc58a8adb1b2a06aa0ebcb0f166a2cac0ead45d0751073e2d4800a8297002c9068391029216a41a8808d1be2073c19f814a839f2c3c0338b2882bb002c555920d00e237d41c8870506a227b4325812f867e023205ccb31163645945b3405f801601c402f8b97171a2ccc1c8920d163a0cfc3828e0916ed017e001805f23d6002c0388df510360e449078473241a02e40ae812f23c61c14818860d084e023419f8347157e2c7c56d81270d024b6426d8d950d863dc447e84f5038310c4081415d8006483423991eb027212bc0388df50722070438294bb02ba03cc0758c2d067e136c006863d080a27ac30a8ae5041225620e0c00308e6014490684af00e20e442ff86970e0a057419f808d0c1a2b945ba82411ab6478a0aec39112522afc58f8adb162e4b6426d86811ee2121205cc003241a11cc5878ac107221c148908b2c80bf002c02f806f955654ea02fc0030016483419583ed00e237d440d83910172017c90784731556014c0a691b9024e0cfc651808d046e1834145870500de2dd20a6c00307da1144a0b93e721ca4ee202fc003001601c440d8df5017204e4906839108ce3e5c21281030d86483c02f8127067e11dc04683eb080a18543518b7516f2091c61684db03ca242a093c15d20e64f1a075cb1316a6018c56240b980060cac1f68b3108e62aac61680531652081414482370f1a14b43828b2c8017043c16a80030172063c06b81eb001625e406e83a3017203ac00581c1024e05341a941c1800602e400580eb03d6022c0be847302d606040c5821314be08ca075c2d5000602e40c780d703d6002c4bc80dd0746002c05c80d701d607ac0a686fb09a503ae00181eb12f203740c781b5074502e605c82d48177000c363852b019e3ad4889868716fe057c56b40b9800602ec49c8b3b145e2e74005897915e603ac5b886c70c0e0704592833f01722dfc08a838d0f06217c5d1826316c102e65798b2504820cfc5b8860701722d8402a8683071a02345d186350e5a441c41984ed0efa040410281571b9a2b5a05ccb25067e2dc430380b9071a2e8a0e0c0bb127203ac5ce800b024e05345bf8b611b963a5a075c0031272002c4bc8af3145e2e740758b2501162dfc0be878316c103ae0b5800a8177) (ReplayFast.packedGroup 6 0xb609b802900e200b40d0800300c220dc9198e0d005a0014038813702b203dc0fb852b12720572030c02d00e204dc01480610343027c0ccc93903072dc4a2a876716fd0186001802d00e204dc030893908e605765bf8b2522422b5a030c00502b200b400183e106963bec44084731d76038c9e8905d235a0adc03e808f0b2a2042016c06100e204dc014893916e22d84a2a802c829712d4636406180060184706883901ee1dba030c00511020184001861711de1d245b28f29101e3d8c0fd871a826f0e4416a8003078a0e4401480050df604dc0ae81831c1a066434f893903ba1b7c3958b6115e651540a58ad683333ac4001418380061bec0148005026e027c0ae888107221d24406880f0fe6165c54c8f8b24660e14067893928aa17ea0aec005127212aa0adc8812b8d04de00188810c32056409b88371c1a20e491980f70dca1bf432b91bb03ba53dc00e82b70502279209bc0030e9204dc40787f315323e2c9c480f70556023a0acc003110200c4ae3414b8bd61292014c029238600142af802905a905261a38388828b000c1a588f1250a2ad20a0c0030c4e086c74f41378c321d2403d86e10781038e4788354805300142ff80e30052043a068c0030e825242014c0050abe000c00280d501a204c405f803912722cec5bf8e3915ae2dc45928029172a141402880f30d8e043431a84ed1a82082a014c33f00520e245d1402981aa2dc4440830900521b1c8898817082e036406984270282233a079c7010dfa3c9c00983230b2103963ec8f2712da38cc1288323065201f400985cb0be102760018cab14fa31a201cc707013a00e206ac003030600c476840d1800a009c01f86210016060c9fe80b3127228bc59d8ba315e638e456b8b71172a3bc4add8731071208441048347205a06841a440b380060f843a080e51c563e62031c0030fb20d2c1f08423001623c453c837f0f2e3facaea403f80061f641a583e1084623c43a48f510d72035429d8021807e1e5a005c003069605143dd40058042018c07981810016001406b80b305bd02a600188ed069620f405440b384261a041c8860d03d602cc119810d01a102ce00181eb077a52b405940638042001400581eb05be0e440348705064d010e69d8180804300148e18021000a002c02180631286000c1c88b9916da2d74303870516f64c14b0c8ecc80c7250c03140d1867e02de33190df0119018e00580050042034402180b707222e6459b8a2716da3334569860716421c145bd810d0cd6018a05bc00306960f8424983bd197e02dc17c8719231e2fac68d81ff0452374428991930132154438740439286000c0058005021601a40ef83ef01a200841c88b99166e2db45908b5d0332181c19f82d10e0a010c75a8b7b11be033c7668645020230c2068c00501a2470a08ec39112862e445b68b5d03323902085c00303be0fbc24982f91a3503460028021001603444a180050042002c1c88b9117322cdc5b685bf16410346001839107c2124ca5682f9058a130c212894316da021e363810280d3000c09880750641008600291c300060014005810b128600840558b5d15a61a24043834b07c2124c65f82f90202346c0e3813f2b52011c5774021800a250c085800b004201a408e800300d232fc05b8beb00f60342043c0ab07222cdc590811d067e021c95a82d0823b2e6459b8b2115a62bbc19f943b1221042e00580050216250c08e40ab80061a6407a83ef03be02ac0ac856300a904761c88b9117322cdc590833f08762442085c00317560d2c1f08493077a32fca568efb05f2132411b8101058a37d48f784c3038e114417d894317222b4c0688b5d0d12478c3c68559027d034633780fe816708dc20183a481532f6409b40698006145407a869b1fda19640bd8bd9227a0c4202fc3bd197e000c07a8d0b235900b63638dc4800b002c00281eb01ae01a401680a90166017c382839103021834109818b0d120b4a02fc21301ba1efc10b8071048a1cdc1278391125217fc38287df02fa06049fe8e3900be018c19a8345068e08cc47681c925b225bc3c687870cc608dc42f8101076e128c93440b3800a02a401680690016035c10981eb01ba1efc10b8071048a093c1c8870503021834340800d068a0d1c0e492d912de39c2054c005005a0374005806903d602a405982ad0006062c20a8705099e0832059c21701ae01bc1e18232815300140f5802d01ba01a400580d706c204d40388245049e0e440f18705041a0c3c0c0805f068a0d1c222402d800a07ac00580d701521c141098071048a1cdc1278181005a018c11940a9800600140f5800b00e2091439b839107e202a411487e1188e04bc7888ee3070e3094106823307a209b2054c00503d6002c06b8391026a04bc119833f08760c7a034c00503d6002c06b920d04660cfc034821300e2091439b824f00c60c7a034c00300e209141c8847300bf370c1064005800a017c03480b880bf0014034805f004b02a43df80248153251456f405f80160e4403480a90e0a017c0be835127fa154c3aa8071025e03445998b97163a2da45bb86c7016503461c89587128a1cdc5938b1116820cfc20240a9800a01a405480b986e22514ac240a98006002c02f8069000a02a4038857102fa1c141b887bf15c62b745768adb2aa22b92054c06f025e05d2002c0690016)))) (q (q (q (ReplayFast.packedGroup 6 0x32c079c5a7205a023409284f7068e0d1414c8901032503be001800507720386195824b0e4a092206dc72f185a07bc3c640cb800603849e140b18656077c124406b800a01ac05880c5927258f2058c06b000a057c051c93901132bcc1ef8ad680d700141dc8153007e00b2026cb15079a2b1a01fc0030d26077cad28ced038a12b491985fd226e419a016c93917a9009e56083cd161d00863ef8e48800f17d444288c4800b001400380d700420e440138181005a0b7c25781e91e7e01340c5867d007e036c119833f00c603740448213008e043417785291ee201aa044cf3f03d201340c5867d007e018c06e80db04660cfc0f882450722183412781a1041a101439f873d0a5251742ab811112b20522031c00307da0242026c00303d20e440348213007e14140e49121046500fe1c8860d071e023419f80db046500b60108007004e060400280d7016201c41c8838f080a0cfc49a82328053000c3eb8088804f1c14010c003000e035c127800505aa043c0c780290302009c0c5867d007e00b4122802104660a7419f804d01de11cc10684050e7e1cf422a81870362517473d8a7e809b0cfc0c581810cfa093c02683ad277a084c1d5843302ba3cac87d84250226213a010c003000a009c16a800701ae043c0c78029007e1f4c3a088f106963aec1f0816b084601dc42a8c6f1b4a008426e80c50a5500fe00180ed0302062c33e824f026a00fc119833f277a3cac109811108e608341d683b1011a354431c89db031a51fa01fc0030302062c33e81350f8e23c41a583e1007e037402a815908b618342948da1084e3ff408080610426011c174805c80c3000c23981df041a053c06783b2807f000c1a587db04a64a2419589d908d9009e00180070052060408782d5000a035418780270dc602cc10980f31b1e08ca013c003000e00a416a810f000a063c06b8027046604c419f8162804f04d406a83ad061e08340c0824f004e002c01f80dd04e6084c1228389068e0d141358d4f0692018417e86c90f510186001800b0426009c47880d5061e08343ec824f0daa1c0406c81891e4e04ec71981010296018a014c003000e063c08782d501ae001401c802904660a7403087d3005a0a0c37d80a317b604a2030c0390316032c19f88ad031e093c09a87c7186e3cac11b81010df6018406e8055047a055c1099127020a011c0b3820d0762181c0ca808d22a225944e241678cb6332434592ef0a46061c2b085d30b590186001818b026a1f1c47787db07da229c7818205048a01840a140cb80061a0c344820d08e6084a014c0030072062c1a5815f07c2014c06580dd0fa200a43e9828308c100a601c815f02fe3e7c109820d026a1bec1d9819501b200a20a4c86511fa27ac189823d267903a600187d30a66059c0a493e317b6088c0fe8855108e2f8206dc0030696036c0e440a3800636c43e98617050648b44c885a31a5e3e2a014c3b1031604d4456824f0426014c06980cb01ba45444e189c513b603a43d682c91e95001e00280070e8200a408780a32385070e2128102805300a40e180048393073c00141c38abe0b520d0c00307de1a6464a411987220b52056caf30fa22d82014c003000a001c014802d0fa61d0408c8bdb029224e45178b3b16c22e8c5b8868303421b1c3038635015a02bc27781c10206109421780bb0f5a112c59288d50e7e278c91a83bb0b0a27aa0d0c0030fa62f6c0a481590df62dfc71c81a110aa114c0ae8714815f205c48980ae8293000c0b387d30e8223a42998363029104a600181670fa61d043118991025106960e187968043000c47887d30e821ddc9198d030a1a230444580211e4d06863808a7a82cf000c3e9874108de022411489810c3e215208cc003000a001c3e980d10e8200a442e8db1246601f407b852b062224e408c88e90a66052612e80951f42538208cc003009a36c491987d301a201f407b831102f614ac42e8b3b16c22bcc592847323721dbc0ee833f15ae195c5bf81a50a92143c3068e1b02ce08dc2918a6c809b000c6d892330fa6034403e80f706220132016c7d301a222042cc8f5f1fc234ac4d4836526d61e9a003c1c92386001c01681c9072200a408c84191036561c4a28b27140e2cf45a28adf0e6256ec10882091d8a25c427881c10f82026c4e881488233072401481a1023207240038391005a00140eb89352b0e07964a28b45167e4c5458841a1928a068208cc0050232001a0ebc007072200b440d80291dba2ca45958b310d8e269a0e7c3e109260ef451b925a8393001c2af800483831b340e04007800e0b520d5c00311e231ba003c007021d068e001861927aa1b64a0841a1967a1f1c5a24007805a00a40038939172a2d84a2a87c71d95057600182e706d90566001834b07c21c0437e9614826f51547654007800600b40148005000e04dc20c893916762e545d18af308e656ec1028ecb09da05645bf860d2aa62c9447883e12c6e4c7c9bd80e30dd6320431f837282b3000c30b8b650d16193c15886eb0a8d018600180310fc5001e001802d0052001430c86fb00c204dc20c893916c22dfc0038ecb08e61b642768ad70cae011c067813d0202043437e8b251eaa577209bc003000a1f6c1958031119651140db4061800611cc9ea402d805a0184002402d805a01c4087402d800a00b4030c38b05a9) (ReplayFast.packedGroup 6 0xcc2b38415005100ce00582df000600a46238005077208a4788800b00020e4401b87e113ee01e461288170c3e1094043800b26b20012014c02900660014005802d0016470a019c005001600a40168001072201c41338033007e56844a29587140e2d1439886c70c0e0704081808d085e0d1c1a2840109a248d2019c0050052000400581e30acd00a600582df000a00a4005807900020e44038943100660794ad04033800600a4002800b00f2206c07a85bb0d32491432989b10d86070a014c00309420002013c371128a2d1459f8e071679002e000800b000a009c77c8093241a250c07640278016000400280330016001408580290006077c002800b009a042c0798131020a1a0c00083910c0e009c1dc85a901d247ec1e58b17163a3ad40678c31020236aa026c1a1004f002c0008005004e00ce1908076804f002c00080050642009c014c94301dd009e002800b004e000419080f300d2041420c807104ce47ec1e58b1b29da2c7a013c0030016000401381310155009e02f80028017000c002811100160184013802912f2028a013c0050222002c03080a300020014005811126ee0184013804d00e2157c555881b0162381c0628ac48017000c0138111000200141dc8033019608a4788805b001607c438280d7000608a403a81eb08223614122883d0efa4e2c9f784e280170004065800b01af3cfc031400b8006009c0008391006601d408880cb0e0a0d440cd830112862db459086c7067e000c11482d10016113a02dc003045201d43d78e372b862ed43bc805b184607442e5834f246601f4a618325092e3762065c003006601d4013811100020e44a8480cb01ae04d4106823307620cfc3828181087607ac0f482c5071e1d72065c00300ea00cc013811d000100ce0198000804f000c0888005004e07b462389790225009e000855f0222001401380cb0227028c0304027822200040028071019602c4030802726ee1ecc0898aab241e014c0a691b9024e00041c88005079a0cfc21d8ac8822716a40004111800600041a595a88217042c000c00105a900fe01f8b3e820f1ee492c410595c20f2c58940f393c22b8a077cb2107962bba076cad307be2bba06fc6170d16201a014c7410051009e013800481972a2400140a392862012005c1d11ed1000608780010016028c00240018016000400283b901962f5449c80608197000c19587db2b4a33b49198e6d038a3c9a062c3cd162502ceb078002814758f449c807781ba0f2c119406184660f34109405d80060934657400b821e000c1a5800111e200141dc8ebb0146037c00587d3016601dc42a88c111160694793400b81be000400283b901460314030818f01122dc4005805d0f6e060a030c001000a0ee405180c50196037c00089390006083400583b1000a0ee4051805d06a20d2c21b888b0132031402a809f00c218e4067827f1a4646b2070d2bb00c1037e0018001000a0ee405180c508e60224065c9390125028e38180a2818b000c1a587db04a64a2419584a713b257948f383988147000c1a58460812703741ef8212800300040874079842e0f1c119406b95d60f6c5a34043a3ee19e4ac6803f87b62b8a01bc00306960bfc04b402d842e0f6c06e4001800600141dc800103d600b410983df079a03741198979026a1ecc01b818b0d12000c4bc81eb031e062c01f820d065607fc75d8135008609140e58237051608141b74043910e231c40b8e06807f05fc0c08e9701c2000a01bc003000207ac002802d04260f7c06e8979026a1cbc3d983cd04660cac0c780d7049e0ee40ff8ed11956205c42f8887048a00dc106868702a606041d6847b0e5e197c298852f011a1d740838347068a116201bc169000500b6001800101ae00141dc802d04660f2c06e897908e600fc1d6829e805b00040f580050772035c016818b02be010c02e402d800604cc0f5824f026206bc09a872f08e6024c01b805d041a060418783ad0d860b3c076808d2226095c1a3834501bd0006002802d0002028a00ec0031d761a5c00e91b90dd61144aec931f0a563d5410f864d2906023a00ec003007a007476a86af24664cb42954001800601ac2398001127201e45ce400180060314035847306a200b400283b901d600dc3618939173a28bc59d8b7f172a2dc43978679059e032c00085a7020610bc15d40018006077c00080f1257630c2065c0370d8620b441582ba818b00b400280c5005a00141dc80a300bb077c8d88270805b000c016805d12f201ac49c8b9d16762c945bf8b95067e10ea058cacf079a2c72016c0b1000a017401640b1800601740358005077211ccad28ced08a648cc2fe8701095a35ec706893909c901760018979065601ac00283b9034e07fc05880cb12722e745178b3b16fe2e5456b872f0c1a1ecc340805d16e2381c5b08cab1da2217c4438ba304a2367c07986b480bb000c5ce8979172a3aec1a583b904963bec34b8b61203a000c5ce8ad712f22e54306832b10be231c7068ba310de21c429686810e5e023431e834500ba198a065c00312f20cac0d3807508e624e45ce8b9516c2381c5b840b1800625e419581a712722e745ca872f0f6603bc5b880b11a222d82058c00300d624e41958005077207fc65588871746217c4bc81a7173a2dfc5ca80ef16e238e40588ad70d021ecc3978b3b145e)) (q (ReplayFast.packedGroup 6 0x46c38380830185031e037846b1532057a020c041018e032c16f8041018e032c005800102a206ec03c9143050a236c47586ff027225140b3c3712b0e2cfc58881d51681054602080c70196036e03882de81970004005807900de013c0a79465010d031e087804100160004037804f018e4ff40a88df512720b5406581af1c722e7456b8b7f0656071c2438b2517aa04340338b6100b21f9409f82371761031e020804f0016054440d893905aa2e545ce832b01b6148c09b8691018d0546027800100de041c16a811f81960cac05e81dd1c1a11d2083c4890566061a020c00b0002047c02081070722251416f83711682281c561807103761a0430692272b0e2c4408680b708660d0c5258c8702573dc44b74107821e0106000807900de013c0cc816101da041c0e8815100820e440a7848d0036061c04a81f4808305446fa800102c20814020893902550546000807900de013c0cc810703a203b408f8ebd002223d41c8814f003606cc0b340118002013c0b0806f0016121c8418cd5002209d4261411f800205c408f8e0105bd047e03c8ab9072201bc027819901da053c0eb8753037e006a020c81b1286047c020807102a20b7a020c11f1272043c0208826823f24e440d811f021e00cc413415187222dec306800b000201e4037804f025e03b40dd81f301fe4c1208fc45f0001041e09781a48083206c000811d065606640b081a50386069c47a40338c2e000408e807900de013c0cc8041034a074428581b903b206ba013c0330001002e005802705bd03c628b80f68157041c0d640858dc21b94088805f00f9013608f84830c320f4a01fc0790c32239a01bc7510841009e0058001006e01c40dd8027007e091411991430142013470088db03d60eb40c080ab0e6e021201fc00100f2009c01f803700e206ec00591430142380446d815101571a742ff81e91c56215407b80ab03b605a4395819701e1000e2a0800283fb103400141f787fa000a02bc057000507ce44a800283df1c4400141eda292000a0f4caa300050796374800283c70b7400141e19602000a0efc8530005075e3a7800283a72d9400141d19166000a0e7c9bf0005072e6cd800283930f1400141c59d4e000a0e1c375000507064aa8002836f1e4c00141b1893e000a0d7cf97000506962f68002834306dc00140918122000a0cdcfa10005066654f8002832b3d940014193ac3e000a0c6ccd10005061e1ae8002830714ac00141698622000a0b3c5690005058e198800282c30584001415fac6e000a0aec4e700050566a1a800282af57640014153ac56000a0a7cc710005023e0478002829b0784001414b9086000a0a4c27b000504ee5ed8002817f02fc0014133a1d2000a018c031000504c623780028193032400140418082000a097d3ad000504a635a8002824f447400141259766000a08fc8cd000504769bc80028227191c00141118826000a085cd77000504161bf8002820330d400140f7a2c2000a07acf2f000503ce8b1800281e3429c00140efa14a000a076cefb000503ae6f9800281d3327c00140e79b82000a070cccf0005035e6358002819731a400140c587c2000a058c0f7000502ae078800281472f3c001409f870a000a04bc3870005021e1c0800280f30d340014077888e000a03ac449000501be21f800280d70ddc001406986f6000a02fc22b0005016e111800280ab08a4001404f87da000a013c001006e01c40dd8929014238040268e39004e0834187824f026a091411981eb03021ecc0ea4027806e24a40008e01009a38e405080710376002c01391eb128a561c1b88a0716822c44ac681d5167d009e01b80711036000402680a100162aac013404d8006450c46e834d01ea504492291d70c8e514c8198931191501163d98d888087000c1a690ee805b000c01686271a5900fe00183f104523c4404b401f9506007a01bc00b021d007e001834d009200b400f403380060d349bc8049005a2a0c00fc627003e09c42cb8a96805b000c02482b51a1a1d448b088371121002e0018001059a0b5400180330002002c1f78ea5069a10fc1c08a8b01ce143442380eb1b4a00b40ef84c51ad2122c642835280670b54001800b07de0004752834d087e0e0454580e70a1a033c1bc884703be17f46b484c5017a122c2c78c850b9e24e43618276805b000c0058001087e0d34aaf80eb07de3a941c08a8b01ce14344238da500f60dfc18a862711ce00b437d88f4805b000c545862707de0d3421f83812abe3a9403d837f062a039c286859309d64d8423589dd0a9d00a600288f480170004005802905aa000c1f7843f072231c4246835d153206f41c384c101e2074c44740298006000421f8029091a083a014c2d50017000c00083ef087e002c019802900aa00b40ef836d1ad213142458c850302038417340338006000400582cd06f20fbc21f802900aa00b40ef836d1ad213142458c8503320b9a016c00300020de421f809f03be055c6b4811f190900a6001800112c604c2005c00300020fbc21f8cec800b000c21f834d008900060008005001600a4914812f0a0500a600582df0006016c0008005001600cc01b83b90052159c026804323ee0e44016803f11da0d2c4a28b3d009e01ac75a80cf2332556c8b5405b80660014014800b00de159a026d2af000500de00180050016) (ReplayFast.packedGroup 6 0xc1068135001e181c00e80dd0712353c135802b002208ca015c0150006083430388ad0016084c3438135049e0d041a19121069206043648039119e1eb48a9818a803b0054001820d071e00040378135013a06840c588171a21003e00a838f048a002c001820d026a007405a823300c203741348d4f04d61bec0058213041a1a1c1278181075a10cc1a486d503120364007400d801a0b5200ec00100de00bc046400d803e1d24000810700de0054005821300062204006801d0022025c119825d224206040a58a00803f000c16a8011002a07ac16a801f048a063c16c8003026a002c05382cb046e013c195828b040a050c61688171da1007e000801500de000c0058213001a0044119912104fa060200ec10700de013c08f4011800201bc0468487035d003603c80490542007a001c00305be00342af8010801b0034000806f002a04d4005807903d61cbc008848d03761c1411980610302183400e8067048a062c03683f5004f46e401e4011802a000c21e818e801b0464001c001001a02840878003001a0054005821300620374008823301aa062c015800100de1c1c38180131ad2071c18b80cf27e640aa008c0c70001000e0e4800b002a084c006801100060604340800100de00c402680dd012608cc08680d50e02062c023813f038e03ea006c015002209140058213000207ac013800d042e0f7408781bb04660074019ce010301007600a81350016084c127860d0d02043405b834114960d0c7b88044801b009c00a81eb002209140058213049e0004037801d037612342d48233035e060406e860d0d02043400681150cc60d041a1887102550076013801503d600440c780330596002c0f5803300a205fc062801d06a500ce000806f00f2013c097816101da07cc07f816f031634ec21440278722043c00a80110722063c16c800103d6093c37d8181004e037406381150465009e03781af0dfa0762008c00b002a084c0008079004e00440358041005608ca008c071021e005401380010016084c00880c70466020c015d121030100460388001023a00cc008819902c2069447a81c2804f01c4000802b00ca009c03f80370dca1acc63d40158002012c00a8073238612347c14073809600540508000809700540058939021e0b545ca8a2f15ae012c5d18073017a02fc5b886c70c0e02d457995bb042208240d48eb4817b2e8c000806f00162b5c03c80d500622d8457980890d12011cadd820502be027c59280cf027a0c5c08681c7051e2dfa039c04b12720b540878015001601cc05a8051026e1c0407240b5800201bc00580790fb60684027832b04a2015c52480bd0252222c73640739272012c5d18001021e01bc0058ad7172a0b5400a807901aa1b64001803103462d840398b7f15e602240238b25021a56ec102926b013d012e000810f00de0b5449c8015001601e43a488810956536c00f8097045e012c05f8b711d6a033c04f404ba9b6012c0d280b11c19025e54889fe811b002c000908308d60314a328a99012d0136000806f001623c4062961c80071864000800b11de01340e9803f028a312c090874b01ee000a035c00100f201043a4800b11e2071415a825901c62e141da806b093101ce30c88f1035606340c9874b02ee04b2032c001004e01ca026c61711de01e401f81fd03a61d2c0bb804c8063000403780310341012ea6d81df0ff607640d280b1090101063a488ef0c2e06340e2401580820054025808d00ca470a046c04b001601040008015006a06ec4a283911c020d449fe813902ce0196000800b00f201bc0a7848d28ca061c54c809e8097002c0208001002a00d40dd894500960b7c1fd958715be2d145038e01228603f408495bb040a03ca025c041002a000403c806f091a061c54c809f016200042468187029e0e44271870b055e29da01ac00100e2470c08384e2802b0b540258015011a00d4020800b00ca1b1c303893915e62e545178ad717460034add81e704220d2405a8eb48097030c00ac10f00960234456803500160104028800100de24e45798b95173a02245d195bb040a057c76589bd09da148c00a80cb0d2e378a00ac0010c2e1a2c00a864e8097043c33a808d006a002c0208051000224e456b86810d1233245bf8b61033e053407f870700de378c32a85390a7a023c0ec8019009502360208035103602340618df50016019449c8af3172a2e7456b8ba32b7608243ae92d909ee1bec71c8b7f187e051a032c06516e1030e49c809b80160332046c10f0c32000401a8df51036010400580c702461d74276893915e62e7456b86fb0db242ec3278697061500d601a82d4806f186403c806f018e23d401f81e1153200da01ac0c3011a041449c800b27fa01045b88af3172a28bc5ce8ad701122dfc363841722261cbc27f84f701b2034c04d875f039a19ec620803511f904160878001020e09c2046c08d021d0336b228b70811b196c061804100160004002893916e22bcc5ca8a2f173a2b5c303872f0d0e40b40468d9524563ad427e80d9016a233c0c287c08187030c08740cb80162bcc56b8b7f019a2d82039c0790c3201cc02480f70266107454c810b020a0e840f0402b8c2e01e4039804901ee00aa061c0010082002c063893915e628bc5ce8ad7164a11a40418b7f217604545b0885f0bfe118c98591b88107))) (q (q (ReplayFast.packedGroup 6 0x6449c85f8800b013c00b800b009e0504000800900a64b3402e802f00de01e43a480050092056c05181331c1a14844048ed70af213ac059401980020024037809c802f0004037800b00f20384043946503dd004e01880098006002c00080790012004c00c81eb0f721efc3de81f101ba062c0088055002e027ca3289f309c500660018019004a004c00180ab00e205d400080090f5e002c03c806f029e12340c3817d28ca027c0b4811303ea385c1918e328033002400080eb05be002400080eb00260e4400180190d8e02e400983910c0e0024000800b00220a1402a8079002e302404f40198002002400880eb12f9004e00480030002004c0f587bf01ba0056075810e80270054087400780061ebc00580010e8605744198e2b0042394c3bc832d01ee01f402d800702da058c00980e909360fea00bc0030f5e000403b8075002d00560048003000203ac49c96431739003e00187af000201e406780690c7613b451d400d8162056442a81488013000ca9d91eb17562aac004893902aa000a004c003026a1ecc0f54003801a0b7c00080090142000a006c0030abe0022001c01505be006400a81f1001600340f5824f00020024001806f029e03ac007946501ba08cc0b49321048a1d0c41e80810056217c08a8180802b00640048071003600540c0401b80160064109800d041a1a1c0008009037608cc12283910c0e07ac12781d4802b00047008008801b006400080090006002c03c800d037600540c08ab9003a05640e540158032006c00a8403000200240dd82330016084c0f5824f0722000c306810d022a476c06e80a503150076001800100ee007200ac0190002006c00680030022005403b802700460602013c0030002003400d8011002a03dc28b801903d600240dd823301ba002c028821307221834340810d29e6198c0c585230fbe523a011c01d0005006e00580190426003410b83dd03d6093c0008009000601e43a1883d00e22ae40f88181003608cc238818b0a2a07b40ca802680371d0c05480f10059003600c81eb00020024001848d01d600340c380dd037a00a412281bb08061cdc6b282328033006416f80190016000400481bb00360e440018079050a008c0e580cf1d6a25f2011c00b0012006400d8285000206ec9148023000603dc42391431c02236c06b8e2b03f100ae47586230249006e015801905be000400480030022005407b88470dd6450c46d81b0802b000400180090376002c1fd8015072201e40e5810b0162016c00d81ef16e6030200dc39100f2106c20e82b90182025400d402d80f2127447683f5038900ae00c80db0011006600080090722000c005807900de053c24680eb030e014400681bd0032003ca32809f022600ac0fa8099012a1c1411c835127fa131c00d807d0e4e1c9439085a5211242a4997819c805700d40044019800600040758009091a061c00681bd029e01bc1c895d1098e064400c801b02f6023c08991b9146201f2014c48d029e01bc3a1802903be4a6c0d9922e80531d0c03c806f07ea07147b48d57024d00360008009091a061c0a7806f0006002c03c8071001a519404f81f501320c8c6b48727047221549e0400d801201c4000848d030e053c1c88003001a06440d988550032006c0cd83030572023c089400d80de01e42638d690652396c0fa809f01623bba004c2d5007e002400680030052043c3e9800b0466084c0008079008644840c08039006d00a616a810f001600fc109800d046607ac0c78003000201bc07580dd0596090441e8107005244840c0803b031625341868d1308ea22fc4434029805200b2006c009001e043a004c10f0012000c00682d500560002004c10f001a000c03580010012031424380331b62055a006c10f007e07ac00582130006000416a816b02fa022c119818b0302297c006403f8006002c00080791272043c16a8a2f15ae01bc075805115e600fc5b8809b00822e743a0803d0fa6007c5928ba300861b1c3038eb50c6a02bc21980cf09da040c04f8205008a2d841618a52808b00e41058bc916fd010e08b8000808324e400580030002043c075808905aa00fc04d8b7115e601bc56b807900863ad405d80cf164a027c12082051b9a2d8401d8040808724e400580030002043c075808905aa00fc04d8af315ae003c59282410df6010602c8b7e807f00040758af300162b5c0b5803f0057007c015403f82fa2d840b58b9d011642ea01ec00100de002c47880c501ea060c0808179192100de09d90ee806701e4031806f11e2031424380f50306057c00a8c91282a016c92593d30572130420f81b3003500ae000807900c601bc3e98db101a201f40588169013e05ec01581730eea32a2015c06f0fa603446d8807d016205a4021401f80f2018c3a085990fa620cc44081fb1fc2078c40687a71cfe2efc470401d8c2e1a2c0a680de802b01ec02f80f2802301543f081e5154221540588110801f0004037800b1f1a060a006c619036a23d401f81b702b2021432b4003802a000c006800f03e20b7c2af81eb026a000403c806f091a106c14a801110c20592008c00b0002053ca32848d00de01e412283f500da0692007c00d002a0004019800b002a084c001820d0d0e00040068071037608cc12283910c0e093c33d83a9014207aa006c10f05aa00540068245003e) (ReplayFast.packedGroup 4 0x407580dd0fa2062c715807d00de002c028800501f23a1401e85ff09be058c0ee8d69007201e45fc86a123ce3a2c25c9186801b001c000800900de000c13981350f8e02740c540058012010c000800900de001c0018273002602740024007800e0b7c004855f05aa001e00480010142043c00380110012000c0008e850035001e0048001000e3a140074007800e006400487411c56000407b801d001a004400581f6801f000c3d78019001203443a08e2b00fa000407b800d001603240088051003e17fc0ee84df1ad2058c49c8b710d8e008400781688043000c3d78019001203443a08e2b00fa000407b801d002201e40b6825d083a479c0ec401f8032010c0044007803a006400880090002007c003401d803200240068001007a06ec087400d800201e400480190006004407c82031b6203dc3d7800d02d205ec3fe801b927202b200cc0110012000c00090590142004400189391de1004600c801105be157c004401980220b5200bc0f70a12005c18e8056802f000402a80090262039c2e5811100f2024400187af043a054a00ac00100aa002409880e70b96044400580f900a6073a008c00900061ebc005800100f2005c3a080d100aa04c400881c1184a211c03a811128ca005438b88a4802b000400a801780120004050810f0006)) (q (ReplayFast.packedGroup 1 0x2c00187af0012001c00281f106ae1f3c3e6874101ba062c077805501ce00542e580170221001600480010142043c00680030f5e00240688741000e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438095 : (runProg 6 (evenMask 217) (s2438095,get4 s2438095 0) p2438095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h58 h59 h60 h64 h111 h112 h122 h125 h188
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u47 := (R u111 Z2382 111)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438095 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2726 u181 181),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z837 65),Z3910,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1434,Z2060⟩,⟨⟨(R u7 Z286 7),Z2833,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z989,Z3982,Z989,Z989⟩,Z1553,(R u60 Z2233 60)⟩,⟨⟨Z474,(R u57 Z3112 57),Z474,Z474⟩,⟨(R u71 Z1150 71),Z4054,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1715,(R u112 (R u111 Z2412 111) 112)⟩,⟨⟨(R u6 Z638 6),Z3427,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1318 u122 122),Z4133,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1860,Z2594⟩⟩,⟨⟨⟨Z35,Z2760,Z35,Z35⟩,⟨Z878,Z3928,Z878,Z878⟩,(R Z1479 u125 125),(R u121 Z2104 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2853,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1027 u5 5),Z3998,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1576,Z2276⟩,⟨⟨Z510,(R (R (R Z3206 u122 122) u125 125) u128 128),Z510,Z510⟩,⟨Z1196,Z4073,Z1196,Z1196⟩,Z1745,(R u112 (R u111 Z2465 111) 112)⟩,⟨⟨(R u70 Z677 70),Z3548,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1355,Z4160,Z1355,Z1355⟩,(R Z1901 u69 69),Z2639⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2787,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z907,Z3946,Z907,Z907⟩,Z1509,Z2148⟩,⟨⟨(R u65 Z399 65),(R Z2906 u128 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z4018,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1634,(R Z2327 u125 125)⟩,⟨⟨(R Z553 u140 140),(R u64 (R u60 Z3271 60) 64),(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u57 Z1231 57),Z4092,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1780,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z729 71),Z3670,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u60 Z1379 60),(R u70 Z1941 70),Z2657⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2807,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z948,Z3962,Z948,Z948⟩,Z1531,(R (R (R Z2193 u47 47) u59 59) u171 171)⟩,⟨⟨Z443,(R u121 Z2942 121),Z443,Z443⟩,⟨Z1105,Z4036,Z1105,Z1105⟩,(R u65 Z1679 65),Z2360⟩,⟨⟨Z599,Z3353,Z599,Z599⟩,⟨Z1274,Z4112,Z1274,Z1274⟩,(R Z1824 u164 164),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z786,Z3866,Z786,Z786⟩,Z1402,(R u111 (R u71 Z1999 71) 111),Z2686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2736,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z849,Z3914,Z849,Z849⟩,(R Z1451 u157 157),(R u57 Z2072 57)⟩,⟨⟨(R u71 Z301 71),Z2837,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,Z3986,Z998,Z998⟩,Z1562,(R u60 Z2243 60)⟩,⟨⟨Z480,(R u57 Z3122 57),Z480,Z480⟩,⟨(R u71 Z1156 71),Z4059,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1722,(R u112 (R u111 Z2416 111) 112)⟩,⟨⟨(R u6 Z648 6),Z3470,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1322,Z4138,Z1322,Z1322⟩,(R Z1874 u5 5),(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2766,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z886,Z3932,Z886,Z886⟩,Z1486,Z2112⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2857,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1035,Z4004,Z1035,Z1035⟩,Z1584,(R (R Z2297 u47 47) u173 173)⟩,⟨⟨Z519,Z3211,Z519,Z519⟩,⟨Z1204,Z4078,Z1204,Z1204⟩,Z1751,(R u112 Z2476 112)⟩,⟨⟨(R u7 Z691 7),Z3559,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1365,Z4167,Z1365,Z1365⟩,(R u6 Z1912 6),Z2644⟩⟩,⟨⟨⟨Z162,Z2792,Z162,Z162⟩,⟨Z925,Z3950,Z925,Z925⟩,Z1513,Z2156⟩,⟨⟨(R u65 Z408 65),(R Z2910 u128 128),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1076 6),Z4022,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1638 u128 128),Z2336⟩,⟨⟨Z564,Z3317,Z564,Z564⟩,⟨Z1237,Z4097,Z1237,Z1237⟩,Z1789,(R u121 Z2525 121)⟩,⟨⟨Z745,Z3746,Z745,Z745⟩,Z1383,(R u70 Z1949 70),(R u60 Z2662 60)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2812,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z954,Z3968,Z954,Z954⟩,Z1535,(R u111 Z2197 111)⟩,⟨⟨Z451,(R u121 Z3036 121),Z451,Z451⟩,⟨(R u7 Z1120 7),Z4041,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1685 65),Z2365⟩,⟨⟨Z609,Z3376,Z609,Z609⟩,⟨(R (R Z1292 u58 58) u154 154),Z4117,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1832,Z2571⟩,⟨⟨(R u1 Z802 1),Z3898,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1407,(R u111 (R u71 Z2004 71) 111),(R Z2695 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2750 u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3918,Z858,Z858⟩,Z1456,(R u57 Z2080 57)⟩,⟨⟨(R u71 Z309 71),Z2841,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1002,Z3990,Z1002,Z1002⟩,Z1566,(R u112 Z2254 112)⟩,⟨⟨Z490,(R u64 Z3160 64),Z490,Z490⟩,⟨Z1168,Z4064,Z1168,Z1168⟩,Z1730,(R u111 Z2421 111)⟩,⟨⟨(R u70 Z661 70),Z3491,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4149,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,Z1881,(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2777,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z895,Z3938,Z895,Z895⟩,Z1491,Z2126⟩,⟨⟨(R u1 Z370 1),Z2886,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1043,Z4008,Z1043,Z1043⟩,(R Z1608 u160 160),(R u111 Z2303 111)⟩,⟨⟨Z526,Z3255,Z526,Z526⟩,⟨Z1213,Z4083,Z1213,Z1213⟩,Z1763,(R u57 Z2493 57)⟩,⟨⟨(R (R Z709 u47 47) u143 143),Z3611,(R (R Z709 u47 47) u143 143),(R (R Z709 u47 47) u143 143)⟩,Z1371,(R u6 Z1921 6),Z2648⟩⟩,⟨⟨⟨Z188,Z2797,Z188,Z188⟩,⟨Z931,Z3954,Z931,Z931⟩,Z1518,Z2165⟩,⟨⟨Z424,(R u57 Z2925 57),Z424,Z424⟩,⟨(R u70 Z1091 70),Z4027,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1647 1),Z2348⟩,⟨⟨Z575,Z3321,Z575,Z575⟩,⟨(R u121 Z1252 121),Z4102,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1798,(R u121 Z2532 121)⟩,⟨⟨Z768,Z3813,Z768,Z768⟩,Z1387,(R u7 Z1965 7),(R u60 Z2667 60)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2819,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z976 u148 148),Z3972,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1540,(R u111 Z2214 111)⟩,⟨⟨Z459,(R u121 Z3040 121),Z459,Z459⟩,⟨(R u7 Z1129 7),Z4046,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1696,(R u112 Z2369 112)⟩,⟨⟨Z616,Z3384,Z616,Z616⟩,⟨Z1296,Z4122,Z1296,Z1296⟩,Z1841,Z2580⟩,⟨⟨(R Z814 u145 145),Z3902,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1415,Z2038,Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2754,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3922,Z868,Z868⟩,Z1468,(R u121 Z2096 121)⟩,⟨⟨(R u71 Z313 71),Z2846,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1013,Z3994,Z1013,Z1013⟩,Z1571,(R u112 Z2262 112)⟩,⟨⟨Z503,Z3178,Z503,Z503⟩,⟨Z1187,Z4068,Z1187,Z1187⟩,Z1741,(R u111 Z2427 111)⟩,⟨⟨(R u70 Z670 70),Z3517,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1349,Z4154,Z1349,Z1349⟩,Z1890,Z2627⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2783,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z900,Z3942,Z900,Z900⟩,Z1499,(R (R Z2141 u58 58) u170 170)⟩,⟨⟨(R u1 Z383 1),Z2897,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1053 u69 69),Z4014,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1618,Z2311⟩,⟨⟨Z537,(R u64 (R u60 Z3265 60) 64),Z537,Z537⟩,⟨(R u57 Z1223 57),Z4088,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1774,(R u57 Z2502 57)⟩,⟨⟨(R u111 (R u71 Z721 71) 111),Z3645,(R u111 (R u71 Z721 71) 111),(R u111 (R u71 Z721 71) 111)⟩,Z1375,(R Z1926 u166 166),(R u60 Z2652 60)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2803,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z939,Z3958,Z939,Z939⟩,Z1523,(R Z2169 u122 122)⟩,⟨⟨Z434,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z434,Z434⟩,⟨(R u70 Z1099 70),Z4032,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1670 65),(R u112 Z2356 112)⟩,⟨⟨Z579,Z3327,Z579,Z579⟩,⟨(R u121 Z1260 121),Z4107,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1803,Z2548⟩,⟨⟨Z777,Z3821,Z777,Z777⟩,(R u60 Z1391 60),(R u71 Z1991 71),Z2679⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2824,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z981,Z3978,Z981,Z981⟩,Z1547,(R u60 Z2226 60)⟩,⟨⟨Z468,(R u64 (R u60 Z3071 60) 64),Z468,Z468⟩,⟨(R u71 Z1142 71),Z4050,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1704,Z2380⟩,⟨⟨(R Z627 u69 69),Z3390,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1307,Z4127,Z1307,Z1307⟩,Z1849,(R Z2589 u122 122)⟩,⟨⟨(R u65 Z828 65),Z3906,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1425 u124 124),(R u112 Z2048 112),(R Z2722 u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2727,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z840,Z3911,Z840,Z840⟩,Z1439,Z2064⟩,⟨⟨(R u7 Z287 7),Z2834,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z990,Z3983,Z990,Z990⟩,Z1558,(R u60 Z2237 60)⟩,⟨⟨Z475,(R u57 Z3116 57),Z475,Z475⟩,⟨(R u71 Z1152 71),Z4056,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1716,(R u112 (R u111 Z2413 111) 112)⟩,⟨⟨(R u6 Z641 6),Z3445,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1319 u122 122),Z4134,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1863,Z2610⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2761,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z880,Z3929,Z880,Z880⟩,(R Z1480 u125 125),(R u121 Z2106 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2854,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1031,Z4001,Z1031,Z1031⟩,Z1578,Z2281⟩,⟨⟨Z512,(R (R (R Z3207 u122 122) u125 125) u128 128),Z512,Z512⟩,⟨Z1198,Z4075,Z1198,Z1198⟩,Z1746,(R u112 (R u111 Z2466 111) 112)⟩,⟨⟨(R u70 Z679 70),Z3550,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1356,Z4161,Z1356,Z1356⟩,(R Z1902 u69 69),Z2641⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2788,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z913,Z3947,Z913,Z913⟩,Z1510,Z2150⟩,⟨⟨(R u65 Z402 65),(R Z2907 u128 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1071 6),Z4019,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1635 u128 128),Z2329⟩,⟨⟨Z554,(R u64 (R u60 Z3275 60) 64),Z554,Z554⟩,⟨(R u57 Z1232 57),Z4093,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1783,(R u121 Z2519 121)⟩,⟨⟨(R u111 (R u71 Z730 71) 111),Z3689,(R u111 (R u71 Z730 71) 111),(R u111 (R u71 Z730 71) 111)⟩,Z1380,(R u70 Z1944 70),(R u60 Z2658 60)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2808,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z950,Z3965,Z950,Z950⟩,Z1532,(R (R Z2194 u59 59) u171 171)⟩,⟨⟨Z446,(R u121 Z2943 121),Z446,Z446⟩,⟨Z1110,Z4037,Z1110,Z1110⟩,(R u65 Z1681 65),Z2361⟩,⟨⟨(R Z601 u5 5),Z3372,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1275,Z4113,Z1275,Z1275⟩,(R Z1825 u164 164),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u1 Z795 1),Z3868,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1403,(R u71 Z2000 71),Z2689⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2742,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z850,Z3915,Z850,Z850⟩,(R Z1453 u157 157),(R u57 Z2074 57)⟩,⟨⟨(R u71 Z302 71),Z2838,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z999,Z3987,Z999,Z999⟩,Z1563,(R u112 Z2250 112)⟩,⟨⟨Z481,(R u57 Z3123 57),Z481,Z481⟩,⟨Z1158,Z4061,Z1158,Z1158⟩,Z1724,(R u112 (R u111 Z2418 111) 112)⟩,⟨⟨(R u6 Z650 6),Z3471,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1336,Z4139,Z1336,Z1336⟩,(R Z1875 u5 5),(R Z2617 u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2770,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,Z3935,Z889,Z889⟩,Z1487,Z2117⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2858,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1037,Z4005,Z1037,Z1037⟩,Z1585,(R (R Z2299 u47 47) u173 173)⟩,⟨⟨Z521,(R u64 Z3220 64),Z521,Z521⟩,⟨Z1207,Z4079,Z1207,Z1207⟩,Z1752,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u7 Z694 7),Z3598,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1367,(R u6 Z1915 6),Z2645⟩⟩,⟨⟨⟨Z163,Z2793,Z163,Z163⟩,⟨Z926,Z3951,Z926,Z926⟩,Z1514,Z2158⟩,⟨⟨(R u65 Z409 65),(R Z2911 u128 128),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1077 6),Z4023,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1639 u128 128),Z2337⟩,⟨⟨Z565,Z3318,Z565,Z565⟩,⟨(R u121 Z1246 121),Z4098,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1794,(R u121 Z2528 121)⟩,⟨⟨Z751,Z3749,Z751,Z751⟩,(R u60 Z1384 60),(R u70 Z1950 70),Z2663⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2813,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z972 u148 148),Z3969,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1537,(R u111 Z2202 111)⟩,⟨⟨Z453,(R u121 Z3037 121),Z453,Z453⟩,⟨(R u7 Z1122 7),Z4042,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1687,(R u112 Z2366 112)⟩,⟨⟨Z610,Z3378,Z610,Z610⟩,⟨(R (R Z1293 u58 58) u154 154),Z4118,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1836,Z2573⟩,⟨⟨(R u1 Z804 1),Z3899,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1409,Z2011,(R Z2697 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2751 u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3919,Z860,Z860⟩,Z1457,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z310 71),Z2843,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1003,Z3991,Z1003,Z1003⟩,Z1567,(R u112 Z2256 112)⟩,⟨⟨Z493,(R u64 Z3172 64),Z493,Z493⟩,⟨Z1170,Z4065,Z1170,Z1170⟩,Z1731,(R u111 Z2422 111)⟩,⟨⟨(R u70 Z664 70),Z3495,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4151,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,Z1883,Z2624⟩⟩,⟨⟨⟨Z88,Z2780,Z88,Z88⟩,⟨Z896,Z3939,Z896,Z896⟩,Z1492,Z2135⟩,⟨⟨(R u1 Z373 1),Z2888,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1045,Z4011,Z1045,Z1045⟩,Z1614,(R u111 Z2304 111)⟩,⟨⟨Z527,(R u111 Z3256 111),Z527,Z527⟩,⟨Z1215,Z4084,Z1215,Z1215⟩,Z1768,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z714 71),Z3613,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1372,(R u6 Z1923 6),(R u60 Z2649 60)⟩⟩,⟨⟨⟨Z189,Z2800,Z189,Z189⟩,⟨Z933,Z3955,Z933,Z933⟩,Z1519,(R Z2166 u122 122)⟩,⟨⟨Z425,(R u57 Z2926 57),Z425,Z425⟩,⟨(R u70 Z1093 70),Z4028,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1649 1),(R Z2351 u48 48)⟩,⟨⟨Z576,Z3323,Z576,Z576⟩,⟨(R u121 Z1255 121),Z4103,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1799,Z2537⟩,⟨⟨Z771,Z3816,Z771,Z771⟩,(R u60 Z1388 60),(R u7 Z1968 7),Z2674⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2820,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z977 u148 148),Z3975,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1541,Z2220⟩,⟨⟨Z460,(R u121 Z3041 121),Z460,Z460⟩,⟨(R u7 Z1130 7),Z4047,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1698,(R u112 Z2371 112)⟩,⟨⟨Z618,Z3385,Z618,Z618⟩,⟨Z1301,Z4123,Z1301,Z1301⟩,Z1846,Z2583⟩,⟨⟨(R u65 Z821 65),Z3903,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1418,(R u112 Z2042 112),Z2707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2755,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z3925,Z873,Z873⟩,(R Z1476 u125 125),(R u121 Z2098 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2847,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1019,Z3995,Z1019,Z1019⟩,Z1572,Z2264⟩,⟨⟨Z504,(R (R Z3183 u58 58) u190 190),Z504,Z504⟩,⟨Z1191,Z4070,Z1191,Z1191⟩,Z1742,(R u111 Z2434 111)⟩,⟨⟨(R u70 Z673 70),Z3524,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1350,Z4156,Z1350,Z1350⟩,Z1892,Z2628⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2784,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z902,Z3943,Z902,Z902⟩,Z1500,(R (R Z2143 u58 58) u170 170)⟩,⟨⟨(R u1 Z385 1),Z2898,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1054 u69 69),Z4015,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1624,(R u111 Z2313 111)⟩,⟨⟨(R Z550 u140 140),(R u64 Z3266 64),(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u57 Z1225 57),Z4089,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1775,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z723 71),Z3651,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1376,(R u70 Z1935 70),Z2653⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2804,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z942,Z3959,Z942,Z942⟩,Z1525,Z2170⟩,⟨⟨Z437,(R u121 Z2936 121),Z437,Z437⟩,⟨(R u70 Z1100 70),Z4033,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1673 65),(R u112 Z2357 112)⟩,⟨⟨Z580,Z3328,Z580,Z580⟩,⟨(R u121 Z1261 121),Z4108,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1820 u164 164),Z2560⟩,⟨⟨(R u112 Z778 112),Z3823,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u60 Z1393 60),(R u111 (R u71 Z1993 71) 111),Z2680⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2829,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z985,Z3979,Z985,Z985⟩,Z1549,Z2227⟩,⟨⟨Z469,(R u57 Z3106 57),Z469,Z469⟩,⟨(R u71 Z1144 71),Z4051,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1705,(R u112 (R u111 Z2409 111) 112)⟩,⟨⟨(R Z628 u69 69),Z3412,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1309,Z4128,Z1309,Z1309⟩,Z1850,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z830 65),Z3907,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1426 u124 124),Z2049,(R Z2723 u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2729,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,Z3912,Z845,Z845⟩,Z1445,(R u57 Z2067 57)⟩,⟨⟨(R u7 Z295 7),Z2835,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z991,Z3984,Z991,Z991⟩,Z1559,Z2238⟩,⟨⟨Z477,(R u57 Z3117 57),Z477,Z477⟩,⟨(R u71 Z1153 71),Z4057,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1720,(R u112 (R u111 Z2414 111) 112)⟩,⟨⟨(R u6 Z644 6),Z3446,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1320 u122 122),Z4135,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1866,Z2613⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2762,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z3930,Z882,Z882⟩,Z1481,(R u121 Z2107 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2855,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1032,Z4002,Z1032,Z1032⟩,Z1579,Z2283⟩,⟨⟨Z513,(R (R Z3208 u125 125) u128 128),Z513,Z513⟩,⟨Z1200,Z4076,Z1200,Z1200⟩,Z1748,(R u112 (R u111 Z2468 111) 112)⟩,⟨⟨Z682,Z3551,Z682,Z682⟩,⟨Z1359,Z4163,Z1359,Z1359⟩,(R Z1904 u69 69),Z2642⟩⟩,⟨⟨⟨Z141,Z2790,Z141,Z141⟩,⟨Z916,Z3948,Z916,Z916⟩,Z1511,Z2152⟩,⟨⟨(R u65 Z403 65),Z2908,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1073 6),Z4020,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1636 u128 128),Z2334⟩,⟨⟨Z556,(R u64 (R u60 Z3277 60) 64),Z556,Z556⟩,⟨(R u57 Z1234 57),Z4095,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1784,(R u121 Z2522 121)⟩,⟨⟨(R u111 (R u71 Z732 71) 111),Z3690,(R u111 (R u71 Z732 71) 111),(R u111 (R u71 Z732 71) 111)⟩,Z1381,(R u70 Z1946 70),Z2660⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2810,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z3966,Z951,Z951⟩,Z1533,(R (R (R Z2195 u47 47) u59 59) u171 171)⟩,⟨⟨Z448,(R u121 Z2944 121),Z448,Z448⟩,⟨(R u7 Z1116 7),Z4038,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1682 65),Z2362⟩,⟨⟨(R Z602 u5 5),Z3373,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1277,Z4114,Z1277,Z1277⟩,Z1826,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u1 Z798 1),Z3896,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1404,(R u111 (R u71 Z2002 71) 111),Z2692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2747 u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z3916,Z854,Z854⟩,(R Z1454 u157 157),(R u57 Z2076 57)⟩,⟨⟨(R u71 Z303 71),Z2839,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1000,Z3988,Z1000,Z1000⟩,Z1564,Z2251⟩,⟨⟨Z484,(R u57 Z3124 57),Z484,Z484⟩,⟨Z1163,Z4062,Z1163,Z1163⟩,Z1725,(R u111 Z2419 111)⟩,⟨⟨(R u6 Z651 6),Z3472,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1339,Z4147,Z1339,Z1339⟩,(R Z1876 u5 5),(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2771,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z892,Z3936,Z892,Z892⟩,Z1488,Z2122⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2859,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1039,Z4006,Z1039,Z1039⟩,Z1586,(R Z2301 u173 173)⟩,⟨⟨Z522,(R (R (R Z3237 u47 47) u59 59) u191 191),Z522,Z522⟩,⟨Z1210,Z4080,Z1210,Z1210⟩,Z1754,Z2488⟩,⟨⟨(R u7 Z697 7),Z3602,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1369,(R u6 Z1918 6),Z2646⟩⟩,⟨⟨⟨Z164,Z2794,Z164,Z164⟩,⟨Z928,Z3952,Z928,Z928⟩,Z1516,Z2161⟩,⟨⟨Z417,(R u57 Z2923 57),Z417,Z417⟩,⟨(R u70 Z1086 70),Z4025,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1640,Z2339⟩,⟨⟨Z569,Z3319,Z569,Z569⟩,⟨(R u121 Z1249 121),Z4100,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1795,(R u121 Z2529 121)⟩,⟨⟨(R Z761 u48 48),Z3756,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u60 Z1385 60),(R u70 Z1951 70),(R u60 Z2664 60)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2817,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z973 u148 148),Z3970,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1538,(R u111 Z2203 111)⟩,⟨⟨Z454,(R u121 Z3038 121),Z454,Z454⟩,⟨(R u7 Z1124 7),Z4043,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1693,(R u112 Z2367 112)⟩,⟨⟨Z612,Z3380,Z612,Z612⟩,⟨(R (R Z1294 u58 58) u154 154),Z4119,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1837,Z2577⟩,⟨⟨(R u1 Z806 1),Z3900,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1412,(R Z2033 u48 48),(R Z2698 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2752 u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3920,Z863,Z863⟩,Z1462,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z311 71),Z2844,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z3992,Z1004,Z1004⟩,Z1569,Z2258⟩,⟨⟨Z495,(R u64 Z3173 64),Z495,Z495⟩,⟨Z1181,Z4066,Z1181,Z1181⟩,Z1733,(R u111 Z2424 111)⟩,⟨⟨(R u70 Z667 70),Z3500,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4152,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,Z1884,Z2625⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2781,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z3940,Z897,Z897⟩,Z1493,(R (R Z2138 u58 58) u170 170)⟩,⟨⟨(R u1 Z376 1),Z2889,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1048,Z4012,Z1048,Z1048⟩,Z1615,(R u111 Z2306 111)⟩,⟨⟨Z529,(R u111 Z3257 111),Z529,Z529⟩,⟨Z1216,Z4085,Z1216,Z1216⟩,Z1769,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z717 71),Z3635,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1373,(R u6 Z1924 6),Z2650⟩⟩,⟨⟨⟨Z190,Z2801,Z190,Z190⟩,⟨Z935,Z3956,Z935,Z935⟩,Z1520,(R Z2167 u122 122)⟩,⟨⟨Z431,(R u57 Z2927 57),Z431,Z431⟩,⟨(R u70 Z1095 70),Z4030,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1650 1),(R Z2353 u48 48)⟩,⟨⟨Z577,Z3324,Z577,Z577⟩,⟨(R u121 Z1257 121),Z4104,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1800,Z2541⟩,⟨⟨(R u112 Z772 112),Z3817,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1389,(R u7 Z1971 7),Z2676⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2821,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z978,Z3976,Z978,Z978⟩,Z1545,Z2223⟩,⟨⟨Z463,(R Z3050 u124 124),Z463,Z463⟩,⟨(R Z1132 u151 151),Z4048,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1699,Z2372⟩,⟨⟨Z622,Z3386,Z622,Z622⟩,⟨Z1303,Z4125,Z1303,Z1303⟩,Z1847,Z2586⟩,⟨⟨(R u65 Z824 65),Z3904,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1423 u124 124),Z2043,Z2719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2758,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z3926,Z875,Z875⟩,(R Z1477 u125 125),(R u121 Z2100 121)⟩,⟨⟨Z315,Z2849,Z315,Z315⟩,⟨Z1022,Z3996,Z1022,Z1022⟩,Z1573,(R u112 Z2267 112)⟩,⟨⟨Z506,Z3204,Z506,Z506⟩,⟨Z1193,Z4071,Z1193,Z1193⟩,Z1743,(R u112 (R u111 Z2462 111) 112)⟩,⟨⟨(R u70 Z674 70),Z3545,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1353,Z4157,Z1353,Z1353⟩,Z1895,Z2630⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2785,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z903,Z3944,Z903,Z903⟩,Z1505,Z2145⟩,⟨⟨(R Z391 u137 137),Z2901,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1057,Z4016,Z1057,Z1057⟩,Z1625,(R u111 Z2315 111)⟩,⟨⟨(R Z551 u140 140),(R u64 Z3268 64),(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u57 Z1226 57),Z4090,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1777,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z726 71),Z3661,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1377,(R u70 Z1938 70),(R u60 Z2655 60)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2805,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z945,Z3960,Z945,Z945⟩,Z1526,Z2185⟩,⟨⟨Z440,(R u121 Z2937 121),Z440,Z440⟩,⟨(R u70 Z1102 70),Z4034,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1675 65),(R u112 Z2358 112)⟩,⟨⟨Z590,Z3351,Z590,Z590⟩,⟨Z1263,Z4109,Z1263,Z1263⟩,(R Z1822 u164 164),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u112 Z781 112),Z3824,(R u112 Z781 112),(R u112 Z781 112)⟩,(R u60 Z1394 60),(R u71 Z1994 71),Z2683⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2830,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z986,Z3980,Z986,Z986⟩,Z1550,(R u60 Z2231 60)⟩,⟨⟨Z471,(R u57 Z3110 57),Z471,Z471⟩,⟨(R u71 Z1146 71),Z4052,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1707,(R u112 (R u111 Z2410 111) 112)⟩,⟨⟨(R Z632 u69 69),Z3415,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1312,Z4130,Z1312,Z1312⟩,Z1851,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z832 65),Z3908,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1427 u124 124),(R u112 Z2051 112),(R Z2724 u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2730,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,Z3913,Z847,Z847⟩,(R Z1450 u157 157),(R u57 Z2070 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2836,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z992,Z3985,Z992,Z992⟩,Z1561,(R u60 Z2239 60)⟩,⟨⟨Z478,(R u57 Z3118 57),Z478,Z478⟩,⟨(R u71 Z1155 71),Z4058,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1721,(R u112 (R u111 Z2415 111) 112)⟩,⟨⟨(R u6 Z647 6),Z3469,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1321 u122 122),Z4136,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1869,(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2764,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,Z3931,Z884,Z884⟩,Z1482,(R u121 Z2109 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2856,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1034,Z4003,Z1034,Z1034⟩,Z1581,Z2285⟩,⟨⟨Z516,(R (R Z3209 u122 122) u125 125),Z516,Z516⟩,⟨Z1202,Z4077,Z1202,Z1202⟩,Z1749,(R u112 (R u111 Z2470 111) 112)⟩,⟨⟨Z686,Z3553,Z686,Z686⟩,⟨Z1360,Z4164,Z1360,Z1360⟩,Z1905,Z2643⟩⟩,⟨⟨⟨Z161,Z2791,Z161,Z161⟩,⟨Z919,Z3949,Z919,Z919⟩,Z1512,Z2154⟩,⟨⟨(R u65 Z405 65),(R Z2909 u128 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),Z4021,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1637 u128 128),Z2335⟩,⟨⟨Z561,(R u64 (R u60 Z3282 60) 64),Z561,Z561⟩,⟨(R u57 Z1235 57),Z4096,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1786,(R u121 Z2523 121)⟩,⟨⟨Z739,Z3696,Z739,Z739⟩,(R u60 Z1382 60),(R u70 Z1947 70),(R u60 Z2661 60)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2811,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z953,Z3967,Z953,Z953⟩,Z1534,(R (R (R Z2196 u47 47) u59 59) u171 171)⟩,⟨⟨Z450,(R (R (R u121 Z2945 121) u122 122) u125 125),Z450,Z450⟩,⟨(R u7 Z1118 7),Z4039,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1684 65),Z2363⟩,⟨⟨Z607,Z3375,Z607,Z607⟩,⟨(R (R Z1291 u58 58) u154 154),Z4116,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1828,Z2570⟩,⟨⟨(R u1 Z800 1),Z3897,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1406,(R u71 Z2003 71),(R Z2694 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2748 u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3917,Z856,Z856⟩,Z1455,(R u57 Z2078 57)⟩,⟨⟨(R u71 Z308 71),Z2840,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1001,Z3989,Z1001,Z1001⟩,Z1565,Z2253⟩,⟨⟨Z486,Z3158,Z486,Z486⟩,⟨Z1164,Z4063,Z1164,Z1164⟩,Z1727,(R u111 Z2420 111)⟩,⟨⟨(R u6 Z653 6),Z3488,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1344 u59 59) u155 155),Z4148,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,Z1879,(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2776,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z894,Z3937,Z894,Z894⟩,Z1490,Z2124⟩,⟨⟨Z368,(R Z2882 u184 184),Z368,Z368⟩,⟨Z1041,Z4007,Z1041,Z1041⟩,Z1587,(R (R Z2302 u47 47) u173 173)⟩,⟨⟨Z525,(R u111 Z3254 111),Z525,Z525⟩,⟨Z1212,Z4081,Z1212,Z1212⟩,Z1760,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z703 7),Z3610,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1370,(R u6 Z1920 6),Z2647⟩⟩,⟨⟨⟨Z187,Z2796,Z187,Z187⟩,⟨Z929,Z3953,Z929,Z929⟩,Z1517,(R Z2164 u122 122)⟩,⟨⟨Z421,(R u57 Z2924 57),Z421,Z421⟩,⟨(R u70 Z1089 70),Z4026,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1644 1),Z2346⟩,⟨⟨Z574,Z3320,Z574,Z574⟩,⟨(R u121 Z1251 121),Z4101,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1797,(R u121 Z2531 121)⟩,⟨⟨(R Z763 u48 48),Z3810,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1386,Z1952,(R u60 Z2665 60)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2818,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z975 u148 148),Z3971,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1539,(R u111 Z2209 111)⟩,⟨⟨Z457,(R u121 Z3039 121),Z457,Z457⟩,⟨(R u7 Z1127 7),Z4044,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1695,(R u112 Z2368 112)⟩,⟨⟨Z613,Z3382,Z613,Z613⟩,⟨(R (R Z1295 u58 58) u154 154),Z4121,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1839,Z2579⟩,⟨⟨(R u1 Z809 1),Z3901,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1413,(R Z2035 u48 48),(R Z2699 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2753,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z3921,Z866,Z866⟩,Z1465,(R u121 Z2093 121)⟩,⟨⟨(R u71 Z312 71),Z2845,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1008,Z3993,Z1008,Z1008⟩,Z1570,(R u112 Z2260 112)⟩,⟨⟨Z501,(R u64 Z3174 64),Z501,Z501⟩,⟨Z1184,Z4067,Z1184,Z1184⟩,Z1736,(R u111 Z2425 111)⟩,⟨⟨(R u70 Z668 70),Z3501,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1348 u59 59) u155 155),Z4153,(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,Z1886,Z2626⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2782,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3941,Z898,Z898⟩,Z1494,(R (R Z2140 u58 58) u170 170)⟩,⟨⟨(R u1 Z377 1),Z2895,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1051 u69 69),Z4013,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1616,Z2307⟩,⟨⟨Z533,(R (R Z3259 u125 125) u128 128),Z533,Z533⟩,⟨(R u57 Z1220 57),Z4086,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1773,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z720 71),Z3641,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1374,(R u6 Z1925 6),Z2651⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2802,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z937,Z3957,Z937,Z937⟩,Z1522,(R Z2168 u122 122)⟩,⟨⟨Z433,(R u57 Z2928 57),Z433,Z433⟩,⟨(R u70 Z1097 70),Z4031,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1661 u161 161),(R Z2355 u48 48)⟩,⟨⟨Z578,Z3325,Z578,Z578⟩,⟨(R u121 Z1258 121),Z4106,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1802,Z2547⟩,⟨⟨(R u112 Z775 112),Z3820,(R u112 Z775 112),(R u112 Z775 112)⟩,(R u60 Z1390 60),(R u7 Z1977 7),Z2677⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2823,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z980,Z3977,Z980,Z980⟩,Z1546,Z2225⟩,⟨⟨Z466,(R u64 (R u60 Z3069 60) 64),Z466,Z466⟩,⟨(R u71 Z1139 71),Z4049,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1701,Z2374⟩,⟨⟨Z625,Z3388,Z625,Z625⟩,⟨Z1306,Z4126,Z1306,Z1306⟩,Z1848,(R Z2588 u122 122)⟩,⟨⟨(R u65 Z826 65),Z3905,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1424 u124 124),(R u112 Z2045 112),(R Z2721 u181 181)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2759,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z3927,Z876,Z876⟩,(R Z1478 u125 125),(R u121 Z2102 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2850,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1025 u5 5),Z3997,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1575,(R Z2273 u124 124)⟩,⟨⟨Z507,(R (R (R Z3205 u122 122) u125 125) u128 128),Z507,Z507⟩,⟨Z1194,Z4072,Z1194,Z1194⟩,Z1744,(R u112 (R u111 Z2463 111) 112)⟩,⟨⟨(R u70 Z676 70),Z3547,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1354,Z4158,Z1354,Z1354⟩,(R Z1900 u69 69),Z2632⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2786,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z905,Z3945,Z905,Z905⟩,Z1508,Z2147⟩,⟨⟨(R u65 Z396 65),Z2904,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),Z4017,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1630,(R u111 Z2317 111)⟩,⟨⟨(R Z552 u140 140),(R u64 (R u60 Z3269 60) 64),(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u57 Z1229 57),Z4091,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1778,(R u57 Z2506 57)⟩,⟨⟨(R u111 (R u71 Z727 71) 111),Z3665,(R u111 (R u71 Z727 71) 111),(R u111 (R u71 Z727 71) 111)⟩,Z1378,(R u70 Z1940 70),(R u60 Z2656 60)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2806,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z947,Z3961,Z947,Z947⟩,Z1528,(R (R (R Z2191 u47 47) u59 59) u171 171)⟩,⟨⟨Z442,(R u121 Z2938 121),Z442,Z442⟩,⟨(R u70 Z1103 70),Z4035,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1676 65),(R u112 Z2359 112)⟩,⟨⟨Z596,Z3352,Z596,Z596⟩,⟨Z1269,Z4111,Z1269,Z1269⟩,(R Z1823 u164 164),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u112 Z784 112),Z3854,(R u112 Z784 112),(R u112 Z784 112)⟩,(R u60 Z1395 60),(R u71 Z1997 71),Z2685⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2831,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z988,Z3981,Z988,Z988⟩,Z1552,Z2232⟩,⟨⟨Z472,(R u57 Z3111 57),Z472,Z472⟩,⟨(R u71 Z1148 71),Z4053,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1710,(R u112 (R u111 Z2411 111) 112)⟩,⟨⟨Z633,Z3417,Z633,Z633⟩,⟨(R Z1317 u122 122),Z4131,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1852,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z835 65),Z3909,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1428,(R u112 Z2054 112),(R Z2725 u181 181)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438095 ok2438095)
