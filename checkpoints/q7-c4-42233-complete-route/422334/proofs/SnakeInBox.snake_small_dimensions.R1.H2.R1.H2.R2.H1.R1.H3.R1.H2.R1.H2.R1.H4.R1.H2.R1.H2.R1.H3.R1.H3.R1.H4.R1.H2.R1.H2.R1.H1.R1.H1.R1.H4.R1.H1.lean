import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s1835598 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3375425) (lf 286739) (lf 286739)) (lf 102815948431523) (lf 47834058006599) (lf 1892455)) (node (node (lf 47832447000599) (lf 3309935) (lf 47832447000599) (lf 47832447000599)) (lf 3691421747) (lf 14832738507) (lf 7584211047)) (node (node (lf 12684894365) (lf 105565196386356) (lf 12684894365) (lf 12684894365)) (lf 101716973658265) (lf 121510330671253) (lf 17248886969)) (node (node (lf 99517413499043) (lf 126458199326806) (lf 99517413499043) (lf 99517413499043)) (lf 96111964126363120197550110) (lf 123709890977949) (lf 3211535))) (node (node (node (lf 147339658756124) (lf 3424585) (lf 147339658756124) (lf 147339658756124)) (lf 11879686309) (lf 127008023109831) (lf 130857387475110)) (node (node (lf 963870386419851410) (lf 3449251) (lf 963870386419851410) (lf 963870386419851410)) (lf 103916265447573) (lf 7449862223) (lf 131407411994799)) (node (node (lf 10805829783) (lf 119858981978166) (lf 10805829783) (lf 10805829783)) (lf 11584834533905444192282) (lf 14899929238) (lf 68727329366077)) (node (node (lf 10847144907794660253730) (lf 1917034) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 35737953509409) (lf 53332690001951) (lf 3522841))) (node (node (node (lf 3422724115) (lf 3424599) (lf 3422724115) (lf 3422724115)) (lf 91277957943850287122169894) (lf 128106595131529) (lf 1080992019110232232)) (node (node (lf 6789122479188201341064) (lf 3539327) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015777091735) (lf 53331750395977) (lf 141303419363537)) (node (node (lf 53330676293661) (lf 131953878499386) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311901) (lf 52233044189259) (lf 210014103650366)) (node (lf 26940786663433) (lf 9445602264933595545776) (lf 1008928926708973726) (lf 3408169))) (node (node (node (lf 10182836931263069331474) (lf 3539297) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 35737416605737) (lf 129207314784459) (lf 68726792478765)) (node (node (lf 981871590655615122) (lf 98967321215016) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953542169) (lf 5839167571) (lf 974931)) (node (node (lf 2886000675) (lf 1638472) (lf 2886000675) (lf 2886000675)) (lf 9298023808194401697948) (lf 68725987057755) (lf 3326211)) (node (lf 128104984289445) (lf 1613893) (lf 123710025212065) (lf 3506485)))) (node (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (lf 1053944579064422562) (lf 56630687883331) (lf 108203214782563847118798918)) (node (node (lf 10256777031044749778962) (lf 3441009) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3959873587) (lf 15906480325) (lf 7449960551)) (node (node (lf 14832607389) (lf 119858847760436) (lf 14832607389) (lf 14832607389)) (lf 12953526425) (lf 120960574849172) (lf 1900728)) (node (node (lf 98967590576290) (lf 123159932829786) (lf 98967590576290) (lf 98967590576290)) (lf 106115691372703) (lf 123709890928845) (lf 3326223))) (node (node (node (lf 13691617436) (lf 3162443) (lf 13691617436) (lf 13691617436)) (lf 15906218149) (lf 1646665) (lf 57731273269289)) (node (node (lf 18143619751945) (lf 3391869) (lf 18143619751945) (lf 18143619751945)) (lf 101167217803412) (lf 16040730831) (lf 1080995317645164718)) (node (node (lf 12819095707) (lf 128655075131446) (lf 12819095707) (lf 12819095707)) (lf 35738222026797) (lf 53332287348821) (lf 1711436585662906428)) (node (node (lf 100617059377319) (lf 131956831289446) (lf 100617059377319) (lf 100617059377319)) (lf 11806208974138999439392) (lf 6376087631) (lf 3277083))) (node (node (node (lf 10134659219) (lf 3277145) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 1044949476249747592) (lf 59930564976683)) (node (node (lf 828750302635262088) (lf 102264782405656) (lf 828750302635262088) (lf 828750302635262088)) (lf 104465954168982) (lf 12396644407632502292552) (lf 132506789224625)) (node (node (lf 106113677910169) (lf 117660629778496) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187765) (lf 12765570287955625000986) (lf 17249050849)) (node (lf 89464347826477860678582308) (lf 9445602263833815416992) (lf 1843297) (lf 3162411))) (node (node (node (lf 117108525670547) (lf 3424615) (lf 117108525670547) (lf 117108525670547)) (lf 11216124835161333678124) (lf 1053955576194228418) (lf 13429788191944845393964)) (node (node (lf 4093878299) (lf 109962437656616) (lf 4093878299) (lf 4093878299)) (lf 101717107974313) (lf 6107619411) (lf 679987)) (node (node (lf 11208532131) (lf 138551887888456) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 68725718605901) (lf 3482023)) (node (lf 8560118005452542083208) (lf 1459212463857246274) (lf 141302345474209) (lf 3424567)))) (node (node (node (node (lf 145140366901257) (lf 3195205) (lf 145140366901257) (lf 145140366901257)) (lf 3288703013) (lf 118210990497987) (lf 108203214782563297027211302)) (node (node (lf 118208171548823) (lf 3359091) (lf 118208171548823) (lf 118208171548823)) (lf 1482805) (lf 5436465227) (lf 7449927759)) (node (node (lf 6375612447) (lf 128654940913716) (lf 6375612447) (lf 6375612447)) (lf 34638710399027) (lf 103367511432038939215151174) (lf 2072795)) (node (node (lf 30239321546787) (lf 131956025983066) (lf 30239321546787) (lf 30239321546787)) (lf 864796144299327646) (lf 139103053717661) (lf 3211543))) (node (node (node (lf 148439304618014) (lf 3342673) (lf 148439304618014) (lf 148439304618014)) (lf 3288719403) (lf 99135754527527676485877768) (lf 132506789404873)) (node (node (lf 84628054252196339615170568) (lf 3506557) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 34638307680279) (lf 14966972615) (lf 62129856946225)) (node (node (lf 14966841503) (lf 109963645616186) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 53332287348761) (lf 17249050813)) (node (node (lf 127005338427555) (lf 138554572243056) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744825) (lf 123710025195735) (lf 3178789))) (node (node (node (lf 1220629) (lf 3277149) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 58829040083011) (lf 13355938164705535475754)) (node (node (lf 50031738740763) (lf 117657945423896) (lf 50031738740763) (lf 50031738740763)) (lf 1515577) (lf 132505178595529) (lf 9445818464107209818288)) (node (node (lf 864779649745649816) (lf 126456722931776) (lf 864779649745649816) (lf 864779649745649816)) (lf 103916399665309) (lf 14967087323) (lf 17248821441)) (node (lf 89464347826477860678565896) (lf 5033746499) (lf 53332690018385) (lf 3309867))) (node (node (node (lf 117110136348821) (lf 3309929) (lf 117110136348821) (lf 117110136348821)) (lf 132503030849705) (lf 7315497035) (lf 139104396091565)) (node (node (lf 6241394717) (lf 123156577386536) (lf 6241394717) (lf 6241394717)) (lf 106115288719513) (lf 6107586579) (lf 7852433461)) (node (node (lf 1351717) (lf 1736788) (lf 1351717) (lf 1351717)) (lf 4362592311) (lf 53332555767837) (lf 3227913)) (node (lf 32438747504683) (lf 954875284611965122) (lf 1153045214564843680) (lf 3359035)))) (node (node (node (node (lf 13423149193) (lf 3211591) (lf 13423149193) (lf 13423149193)) (lf 7315365933) (lf 127008023060679) (lf 130857454854342)) (node (node (lf 118209782145171) (lf 3506547) (lf 118209782145171) (lf 118209782145171)) (lf 93091568025198314593337364) (lf 5302214727) (lf 132507192090799)) (node (node (lf 4228112407) (lf 105565330604086) (lf 4228112407) (lf 4228112407)) (lf 34638576115739) (lf 103367511432038939215052822) (lf 1794235)) (node (node (lf 56628540153895) (lf 128657893703776) (lf 56628540153895) (lf 56628540153895)) (lf 1581121) (lf 53332690034775) (lf 3408153))) (node (node (node (lf 13825851550) (lf 3490133) (lf 13825851550) (lf 13825851550)) (lf 7449468971) (lf 110514274869385) (lf 128108608430249)) (node (node (lf 84122774184073) (lf 3408255) (lf 84122774184073) (lf 84122774184073)) (lf 93696104703966975552176150) (lf 1712209) (lf 13577312605488510992432)) (node (node (lf 53328528793625) (lf 123157785346106) (lf 53328528793625) (lf 53328528793625)) (lf 35738221977645) (lf 48933972287513) (lf 7449862207)) (node (lf 1035923583082487970) (lf 141300197728441) (lf 123710025162911) (lf 3211559))) (node (node (node (lf 29139004497941) (lf 3440993) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 12175256455500821782594) (lf 68727060930667)) (node (node (lf 120407194837147) (lf 126454038577176) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558569) (lf 1008921229322191048) (lf 958563)) (node (node (lf 1335331) (lf 116561655005256) (lf 1335331) (lf 1335331)) (lf 139100905971885) (lf 999920078253801626) (lf 3187075)) (node (lf 101716705222823) (lf 13356277955) (lf 12986944728738600452128) (lf 3375413))) (node (node (node (lf 954862087519273109) (lf 3195245) (lf 954862087519273109) (lf 954862087519273109)) (lf 132504104607913) (lf 7315497029) (lf 1135037413930401964)) (node (node (lf 10805813403) (lf 131952670539816) (lf 10805813403) (lf 10805813403)) (lf 12416639129) (lf 102762974726248130400632900) (lf 974903)) (node (node (lf 1315075283132653602) (lf 138552693194836) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 4228341807) (lf 68725718556701) (lf 3260685)) (node (lf 58827831861283) (lf 116561924391109) (lf 6913024035) (lf 3522875))))) (node (node (node (node (node (lf 548883) (lf 3408193) (lf 548883) (lf 548883)) (lf 129204227498147) (lf 56630151028807) (lf 61029942616163)) (node (node (lf 47832446984211) (lf 3342703) (lf 47832446984211) (lf 47832446984211)) (lf 3959857203) (lf 14027432133) (lf 62129856897071)) (node (node (lf 14832378013) (lf 109963242962996) (lf 14832378013) (lf 14832378013)) (lf 12416622761) (lf 14765695172) (lf 2097384)) (node (node (lf 99517413531813) (lf 128657222615126) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405495) (lf 121510733455565) (lf 3244303))) (node (node (node (lf 1417373) (lf 3457353) (lf 1417373) (lf 1417373)) (lf 12685025453) (lf 963883583378350274) (lf 1908841)) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (lf 101716973625493) (lf 14027448523) (lf 1080995317913796814)) (node (node (lf 12819112095) (lf 123157516910646) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 14430027926) (lf 68726792364093)) (node (node (lf 10847144912193109418018) (lf 1966192) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 11806208975238779568176) (lf 6510338127) (lf 3162395))) (node (node (node (lf 5570207763) (lf 3473751) (lf 5570207763) (lf 5570207763)) (lf 11879702699) (lf 1044949476249747652) (lf 1925227)) (node (node (lf 720660063086346376) (lf 92369177608216) (lf 720660063086346376) (lf 720660063086346376)) (lf 101717107859607) (lf 62127843418185) (lf 141303419363505)) (node (node (lf 53330676293657) (lf 138550948364346) (lf 53330676293657) (lf 53330676293657)) (lf 68723570810925) (lf 52233044189211) (lf 1720439936224313406)) (node (lf 31339370061861) (lf 9445602264933595545760) (lf 1008928926708908190) (lf 3424553))) (node (node (node (lf 10182981046451145187346) (lf 3195235) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 62125695672361) (lf 120410416439491) (lf 68727060930637)) (node (node (lf 1286173) (lf 100066832859176) (lf 1286173) (lf 1286173)) (lf 31339638497305) (lf 6107603027) (lf 974899)) (node (node (lf 3422871587) (lf 126457259802696) (lf 3422871587) (lf 3422871587)) (lf 9298023808194401632412) (lf 53332555816989) (lf 3350935)) (node (lf 128104447385737) (lf 46734143692867) (lf 141302345490641) (lf 3522869)))) (node (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 56630687948871) (lf 108203214782563847118798886)) (node (node (lf 10256777044239291965458) (lf 3457393) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3691405347) (lf 15906611405) (lf 61030076833839)) (node (node (lf 1302559) (lf 123157382692916) (lf 1302559) (lf 1302559)) (lf 12416524441) (lf 120960574849172) (lf 17181769912)) (node (node (lf 98967590600869) (lf 1785946) (lf 98967590600869) (lf 98967590600869)) (lf 105015911309487) (lf 139103322218709) (lf 3195157))) (node (node (node (lf 385055) (lf 3195211) (lf 385055) (lf 385055)) (lf 15906349229) (lf 44535120453701) (lf 62129453998121)) (node (node (lf 48930482233365) (lf 3416479) (lf 48930482233365) (lf 48930482233365)) (lf 103366241058964) (lf 13893198023) (lf 1974385)) (node (node (lf 14966579355) (lf 131953610063926) (lf 14966579355) (lf 14966579355)) (lf 35738222026781) (lf 48934106603593) (lf 1711436585126035516)) (node (node (lf 127005338443943) (lf 138553901154406) (lf 127005338443943) (lf 127005338443943)) (lf 106115691421881) (lf 6376087583) (lf 3178785))) (node (node (node (lf 10403094675) (lf 3359067) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 1044949476249731208) (lf 61030076801099)) (node (node (lf 1269787) (lf 105563317338136) (lf 1269787) (lf 1269787)) (lf 101167352037526) (lf 12396716465226540220488) (lf 9445818464107210014928)) (node (node (lf 123708011454623) (lf 119859653066816) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187757) (lf 12765570287955624935450) (lf 17249050817)) (node (lf 89464347790445215167578120) (lf 4765294659) (lf 53332690051161) (lf 3195179))) (node (node (node (lf 117110136283283) (lf 3457383) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783085) (lf 1679437) (lf 132507057873101)) (node (node (lf 6241361947) (lf 116559507521576) (lf 6241361947) (lf 6241361947)) (lf 101717107974297) (lf 5839151171) (lf 13651122103079349665842)) (node (node (lf 11476967587) (lf 117661971955796) (lf 11476967587) (lf 11476967587)) (lf 35738356244535) (lf 68725718605853) (lf 3514795)) (node (lf 8560118009301034123400) (lf 117111478853827) (lf 1153045214564942032) (lf 3473719)))) (node (node (node (node (lf 110512261243017) (lf 3227973) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 127007083520195) (lf 131407277777095)) (node (node (lf 118209782161559) (lf 3391859) (lf 118209782161559) (lf 118209782161559)) (lf 33538661834773) (lf 5436465223) (lf 7449927727)) (node (node (lf 2080595991) (lf 131953475846196) (lf 2080595991) (lf 2080595991)) (lf 34638710399019) (lf 103366625961301253300994070) (lf 2072763)) (node (node (lf 56627600613411) (lf 138553095848026) (lf 56627600613411) (lf 56627600613411)) (lf 864796144299262110) (lf 9298167940976811278492) (lf 3227927))) (node (node (node (lf 1433759) (lf 3375445) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 99135754527527676485861384) (lf 132506789404841)) (node (node (lf 84628054252200188107210760) (lf 3539325) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 65425170161703) (lf 16040714439) (lf 62129856913489)) (node (node (lf 8191210140627843104918) (lf 116560715481146) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 48934106505241) (lf 141304224522429)) (node (lf 127005875298467) (lf 141300197744817) (lf 123710025195727) (lf 3195173))) (node (node (node (lf 29138736029715) (lf 3318163) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 58829979623499) (lf 13355938164155175485482)) (node (node (lf 50031738707987) (lf 119856968712216) (lf 50031738707987) (lf 50031738707987)) (lf 35737953558581) (lf 132506252353743) (lf 9445818464106941382832)) (node (node (lf 1008894837821505688) (lf 128655746220096) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115557138605) (lf 14832853195) (lf 141303419248833)) (node (lf 97318121824421) (lf 6644359235) (lf 53332555800609) (lf 3522861))) (node (node (node (lf 810733705035423890) (lf 3391851) (lf 810733705035423890) (lf 810733705035423890)) (lf 132504104607919) (lf 5436448837) (lf 1135039063399416012)) (node (node (lf 4093878293) (lf 1376296) (lf 4093878293) (lf 4093878293)) (lf 12953526455) (lf 1744981) (lf 1675407238955171892)) (node (node (lf 29139809902627) (lf 126458065109076) (lf 29139809902627) (lf 29139809902627)) (lf 4362592303) (lf 68725987057741) (lf 3178765)) (node (lf 32438613270563) (lf 112163609419970) (lf 1153045214430625952) (lf 3391803)))) (node (node (node (node (lf 368669) (lf 3342663) (lf 368669) (lf 368669)) (lf 90673421238059478307651620) (lf 118211393151171) (lf 130857454854310)) (node (node (lf 118209782210711) (lf 3539315) (lf 118209782210711) (lf 118209782210711)) (lf 93091568007182266614972436) (lf 7449731147) (lf 132507192058063)) (node (node (lf 6375596055) (lf 109963377180726) (lf 6375596055) (lf 6375596055)) (lf 11584834534455804051498) (lf 103367511432038389123694614) (lf 138554170359994)) (node (node (lf 56628003266595) (lf 131956428636256) (lf 56628003266595) (lf 56628003266595)) (lf 35738356260897) (lf 6510338139) (lf 3424537))) (node (node (node (lf 1204243) (lf 3539285) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 114912455614601) (lf 16175145161)) (node (node (lf 101715094462613) (lf 3441023) (lf 101715094462613) (lf 101715094462613)) (lf 93696104730989123407757334) (lf 53331750412361) (lf 13577312605488510795824)) (node (node (lf 53330676293663) (lf 1523770) (lf 53330676293663) (lf 53330676293663)) (lf 35738221977629) (lf 53332287234073) (lf 210014640652382)) (node (lf 1035927981531652258) (lf 141300197728417) (lf 122610245099727) (lf 3227943))) (node (node (node (lf 46731190542357) (lf 3473761) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622121) (lf 12175328513094859710530) (lf 62129722712141)) (node (node (lf 102815008776339) (lf 128653061865496) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558553) (lf 1080978823360118984) (lf 958547)) (node (node (lf 2617548835) (lf 117661166649416) (lf 2617548835) (lf 2617548835)) (lf 139100905971869) (lf 1810525) (lf 3195139)) (node (lf 101716168335497) (lf 13624713411) (lf 12986944728738332016672) (lf 3391797))) (node (node (node (lf 1237015) (lf 3309933) (lf 1237015) (lf 1237015)) (lf 1080961229026328744) (lf 7315628109) (lf 1957999)) (node (node (lf 10537361557) (lf 138549740404776) (lf 10537361557) (lf 10537361557)) (lf 106115288703145) (lf 102762974726248130400632852) (lf 7986798679)) (node (node (lf 1315079681447600162) (lf 119861129461846) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 4228341791) (lf 105180088500219139439820828) (lf 3293453)) (node (lf 10994736874783114616866) (lf 1630279) (lf 7181459523) (lf 3277117))))) (node (node (node (node (node (lf 141841429446674) (lf 3440961) (lf 141841429446674) (lf 141841429446674)) (lf 1053937981860438178) (lf 56630687899719) (lf 61029808365607)) (node (node (lf 47832447049751) (lf 3375473) (lf 47832447049751) (lf 47832447049751)) (lf 3557187619) (lf 14832771277) (lf 7584211023)) (node (node (lf 12684861589) (lf 116560312827956) (lf 12684861589) (lf 12684861589)) (lf 12416622745) (lf 14765695124) (lf 17181769912)) (node (node (lf 94569275629730) (lf 131955757547606) (lf 94569275629730) (lf 94569275629730)) (lf 106115691405487) (lf 139103053766869) (lf 3260687))) (node (node (node (lf 1679517) (lf 3490121) (lf 1679517) (lf 1679517)) (lf 15906250925) (lf 1035941177416278210) (lf 62129454243913)) (node (node (lf 18143619768341) (lf 3219847) (lf 18143619768341) (lf 18143619768341)) (lf 103366442524836) (lf 14027448519) (lf 1080995317913796782)) (node (node (lf 14966595743) (lf 1490998) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 122060220711062) (lf 1711436585663037532)) (node (node (lf 100616656707747) (lf 2064508) (lf 100616656707747) (lf 100616656707747)) (lf 11806208975238779568160) (lf 6510338079) (lf 3195163))) (node (node (node (lf 1812127763) (lf 3490135) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 936859236700815496) (lf 59930565173323)) (node (node (lf 828746454143238280) (lf 98966247473176) (lf 828746454143238280) (lf 828746454143238280)) (lf 105015642742935) (lf 62128917192781) (lf 132507057856721)) (node (node (lf 10625612834976808796184) (lf 109964048269376) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 68723570810909) (lf 51133398212635) (lf 1720439936224313406)) (node (lf 31338833158153) (lf 9445602264933595480224) (lf 1008928926440472734) (lf 3457321))) (node (node (node (lf 99516071190675) (lf 3359079) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446957) (lf 129206509461699) (lf 68727060930605)) (node (node (lf 2214830107) (lf 102265856147496) (lf 2214830107) (lf 2214830107)) (lf 35737953443865) (lf 5704933443) (lf 811091)) (node (node (lf 6644097059) (lf 128656283091016) (lf 6644097059) (lf 6644097059)) (lf 9298010295745849426076) (lf 68725718605909) (lf 3416479)) (node (lf 6789194545579406164104) (lf 46734412161093) (lf 123710025113761) (lf 3359031)))) (node (node (node (node (lf 13020446866) (lf 3391811) (lf 13020446866) (lf 13020446866)) (lf 3020251173) (lf 12027736546106405347394) (lf 108203214755541699262988326)) (node (node (lf 100615582834835) (lf 3482023) (lf 100615582834835) (lf 100615582834835)) (lf 3691405331) (lf 8707854109071898132676) (lf 7449960527)) (node (node (lf 2214846491) (lf 1474612) (lf 2214846491) (lf 2214846491)) (lf 7084382990303170461848) (lf 1761367) (lf 17181769912)) (node (node (lf 1368103) (lf 126458467762266) (lf 1368103) (lf 1368103)) (lf 105015911309471) (lf 123709890928797) (lf 3227925))) (node (node (node (lf 647199) (lf 3178833) (lf 647199) (lf 647199)) (lf 8707709976289488486564) (lf 99135754527527676485877828) (lf 1621357445551800392)) (node (node (lf 84626873552489231146975240) (lf 3441021) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 846777897163456660) (lf 14966972619) (lf 62129856946281)) (node (node (lf 12819095703) (lf 138550679928886) (lf 12819095703) (lf 12819095703)) (lf 68723839311931) (lf 48934106603545) (lf 14020088509751603462204)) (node (node (lf 127005875314855) (lf 131957099724906) (lf 127005875314855) (lf 127005875314855)) (lf 141300197744829) (lf 6376054863) (lf 3211553))) (node (node (node (lf 10403111059) (lf 3391835) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 1663051) (lf 61030076801067)) (node (node (lf 50029725442067) (lf 109961363914776) (lf 50029725442067) (lf 50029725442067)) (lf 855785096552431766) (lf 12396716473473078771788) (lf 9445818464107210014896)) (node (node (lf 123708011454621) (lf 123158187999296) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187741) (lf 12765561280206010400794) (lf 17248952545)) (node (lf 89464347826474012186542088) (lf 5033730115) (lf 53332690051153) (lf 3244331))) (node (node (node (lf 117108525703317) (lf 3506535) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849709) (lf 5436448843) (lf 132507057873069)) (node (node (lf 2214830101) (lf 117659019165736) (lf 2214830101) (lf 2214830101)) (lf 12416639157) (lf 5839151123) (lf 8389566549)) (node (node (lf 11476983971) (lf 119860995244116) (lf 11476983971) (lf 11476983971)) (lf 35738356244527) (lf 53332555767885) (lf 3547567)) (node (lf 8560118009301034107016) (lf 117111747289283) (lf 1013431976714698912) (lf 3506487)))) (node (node (node (node (lf 11275534473) (lf 3342661) (lf 11275534473) (lf 11275534473)) (lf 4094009381) (lf 118211393167559) (lf 128108608413863)) (node (node (lf 100615985488019) (lf 3424627) (lf 100615985488019) (lf 100615985488019)) (lf 93089501971846011145191444) (lf 6376005711) (lf 110620845065368920025317422)) (node (node (lf 4228112411) (lf 138550545711156) (lf 4228112411) (lf 4228112411)) (lf 34638710399003) (lf 103367511432038939215151126) (lf 1925339)) (node (node (lf 30239724216359) (lf 1835104) (lf 30239724216359) (lf 30239724216359)) (lf 864796144030826654) (lf 9298154428528259072156) (lf 3277079))) (node (node (node (lf 1695903) (lf 3391829) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 114912455614661) (lf 15638257865)) (node (node (lf 84628054252200188107194376) (lf 3359103) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93696104730989123407855654) (lf 16040845519) (lf 62129722695729)) (node (node (lf 1318945) (lf 117660227125306) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 53332287332425) (lf 1153060608667254972)) (node (lf 127005875364007) (lf 141300197744801) (lf 123710025195679) (lf 3227941))) (node (node (node (lf 46730922074131) (lf 3375457) (lf 46730922074131) (lf 46730922074131)) (lf 16040583343) (lf 58829979639883) (lf 1071986469458493610)) (node (node (lf 10404224882845128286226) (lf 123155503644696) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772813353) (lf 132506252353741) (lf 9445818463007429755056)) (node (node (lf 1008911880453079196) (lf 131954281152576) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115557138589) (lf 14967070923) (lf 1157563658807279808)) (node (lf 101716168335525) (lf 6644392003) (lf 12986944728738600517712) (lf 3522863))) (node (node (node (lf 954848893111279762) (lf 3441003) (lf 954848893111279762) (lf 954848893111279762)) (lf 106114751766697) (lf 6241787981) (lf 1135039063399415980)) (node (node (lf 6241361941) (lf 126455112319016) (lf 6241361941) (lf 6241361941)) (lf 101717107875993) (lf 48933972369429) (lf 974951)) (node (node (lf 29140078338083) (lf 128657088397396) (lf 29140078338083) (lf 29140078338083)) (lf 4362592287) (lf 68725987057693) (lf 3195149)) (node (lf 58827831877675) (lf 116561655931074) (lf 7181492323) (lf 3440955)))) (node (node (node (node (lf 630813) (lf 3375433) (lf 630813) (lf 630813)) (lf 11879686315) (lf 127007486173379) (lf 127558852591782)) (node (node (lf 819742003801809042) (lf 3342709) (lf 819742003801809042) (lf 819742003801809042)) (lf 93091568025196665124454420) (lf 6375989319) (lf 132507192058031)) (node (node (lf 6375858207) (lf 116560447045686) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051482) (lf 122609976533143) (lf 2072701)) (node (node (lf 56628540137507) (lf 138553498501216) (lf 56628540137507) (lf 56628540137507)) (lf 35738356162593) (lf 53332690001999) (lf 3473689))) (node (node (node (lf 1543675923) (lf 3359063) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 128106595147913) (lf 16175145129)) (node (node (lf 101715631349909) (lf 3473791) (lf 101715631349909) (lf 101715631349909)) (lf 93696104730988573316399126) (lf 62127843434569) (lf 13577312605488242360368)) (node (node (lf 35736342732825) (lf 126456320278586) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311925) (lf 12691760790363645214744) (lf 210014640652350)) (node (lf 1384489) (lf 106115288670369) (lf 122610245099679) (lf 3309863))) (node (node (node (lf 46732801155093) (lf 3490145) (lf 46732801155093) (lf 46732801155093)) (lf 62125695688745) (lf 113813212455107) (lf 62129722712109)) (node (node (lf 120407194820755) (lf 131951596797976) (lf 120407194820755) (lf 120407194820755)) (lf 31339772715033) (lf 1080987069898670284) (lf 958515)) (node (node (lf 2885984291) (lf 119860189937736) (lf 2885984291) (lf 2885984291)) (lf 7084401006900703232156) (lf 53332555817045) (lf 3219847)) (node (lf 128105521160359) (lf 13624729795) (lf 12986944727638820388896) (lf 3424565))) (node (node (node (lf 30238247673875) (lf 3342701) (lf 30238247673875) (lf 30238247673875)) (lf 1080969475564880044) (lf 14027432139) (lf 62129856929895)) (node (node (lf 12684861595) (lf 100067638165556) (lf 12684861595) (lf 12684861595)) (lf 106115288703129) (lf 102762974708232082422267924) (lf 7986798647)) (node (node (lf 95119098552483) (lf 123159664394326) (lf 95119098552483) (lf 95119098552483)) (lf 4228309039) (lf 123709890978005) (lf 3326221)) (node (lf 102816082665643) (lf 43435608825923) (lf 7181459491) (lf 3277119))))) (node (node (node (node (node (lf 1335443) (lf 3506497) (lf 1335443) (lf 1335443)) (lf 1053944579064430763) (lf 47834057990211) (lf 56631493189671)) (node (node (lf 10256632915856673923090) (lf 3408241) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3557187603) (lf 14832738501) (lf 7584210991)) (node (node (lf 14832345237) (lf 117659824472116) (lf 14832345237) (lf 14832345237)) (lf 12953526441) (lf 14295793812) (lf 2097336)) (node (node (lf 98967322140834) (lf 138552827412566) (lf 98967322140834) (lf 98967322140834)) (lf 106115691372719) (lf 121510733455517) (lf 3293455))) (node (node (node (lf 1679533) (lf 3539273) (lf 1679533) (lf 1679533)) (lf 12684992677) (lf 1035945575865442498) (lf 62129454243881)) (node (node (lf 31338296188951) (lf 3375485) (lf 31338296188951) (lf 31338296188951)) (lf 103366442524820) (lf 14966989007) (lf 1080995317913600174)) (node (node (lf 10671579287) (lf 126456051843126) (lf 10671579287) (lf 10671579287)) (lf 35738222026805) (lf 122060220711062) (lf 1711436585663037500)) (node (node (lf 127004935774371) (lf 128658296356966) (lf 127004935774371) (lf 127004935774371)) (lf 11806208975238511067168) (lf 6376087639) (lf 3244315))) (node (node (node (lf 5570256915) (lf 3539287) (lf 5570256915) (lf 5570256915)) (lf 12819243183) (lf 1044945627757707400) (lf 59930565173291)) (node (node (lf 828750302635278472) (lf 100065759117336) (lf 828750302635278472) (lf 828750302635278472)) (lf 104465954168998) (lf 62128917192777) (lf 141303419314385)) (node (node (lf 10625756950164884652056) (lf 116561118134336) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 95507501207548606221221916) (lf 12765570287955625001034) (lf 17249050865)) (node (lf 57728185999397) (lf 9445602264933327044768) (lf 1004422578034032798) (lf 3522857))) (node (node (node (lf 117108257235091) (lf 3408231) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446953) (lf 981897982156300482) (lf 13429734148749316948012)) (node (node (lf 1946378261) (lf 105564391079976) (lf 1946378261) (lf 1946378261)) (lf 106115288719541) (lf 5704933395) (lf 811059)) (node (node (lf 6644129827) (lf 131954818023496) (lf 6644129827) (lf 6644129827)) (lf 9298023808193998979228) (lf 51133398294557) (lf 3449251)) (node (lf 8560081976655523119240) (lf 1459208065542299714) (lf 141302345490593) (lf 3408183)))) (node (node (node (node (lf 40134926082057) (lf 3178821) (lf 40134926082057) (lf 40134926082057)) (lf 7315234859) (lf 12027736550504854511682) (lf 108203214782563847118569510)) (node (node (lf 100615985504407) (lf 3506545) (lf 100615985504407) (lf 100615985504407)) (lf 3959840787) (lf 1695823) (lf 7449960495)) (node (node (lf 4228128799) (lf 126455917625396) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 52232641470487) (lf 2072811)) (node (node (lf 25841275035683) (lf 128657491050586) (lf 25841275035683) (lf 25841275035683)) (lf 864796144299327662) (lf 139103053717709) (lf 3277077))) (node (node (node (lf 647215) (lf 3211601) (lf 647215) (lf 647215)) (lf 1433647) (lf 99135754527523827993837576) (lf 16175145191)) (node (node (lf 84628054252200188107210772) (lf 3473789) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1499191) (lf 16040714443) (lf 62129856946257)) (node (node (lf 14966579351) (lf 105565599039546) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 53332287348809) (lf 17249050845)) (node (node (lf 100617059360931) (lf 138554169589866) (lf 100617059360931) (lf 100617059360931)) (lf 106115691389089) (lf 6376054815) (lf 3277089))) (node (node (node (lf 84672462880915) (lf 3490139) (lf 84672462880915) (lf 84672462880915)) (lf 16040452267) (lf 50032947060803) (lf 13355938164705535475786)) (node (node (lf 50031738724379) (lf 116558433779736) (lf 50031738724379) (lf 50031738724379)) (lf 104465886920854) (lf 123709085573321) (lf 8892402629997261095088)) (node (node (lf 123708011454617) (lf 1572928) (lf 123708011454617) (lf 123708011454617)) (lf 103916399665325) (lf 12765570287405265141786) (lf 17248952513)) (node (lf 89464347826477860678582280) (lf 6644342851) (lf 53332690051105) (lf 3260715))) (node (node (node (lf 117110136316053) (lf 3539303) (lf 117110136316053) (lf 117110136316053)) (lf 106114751783081) (lf 5167996997) (lf 139104396091597)) (node (node (lf 4093911069) (lf 119858042454056) (lf 4093911069) (lf 4093911069)) (lf 106115288719529) (lf 6107586627) (lf 8389566517)) (node (node (lf 93469629776035) (lf 123159530176596) (lf 93469629776035) (lf 93469629776035)) (lf 4362592315) (lf 68725987057749) (lf 3383707)) (node (lf 1400875) (lf 117111747322053) (lf 1153045214564941984) (lf 3522871)))) (node (node (node (node (lf 13423018121) (lf 3162439) (lf 13423018121) (lf 13423018121)) (lf 7315234853) (lf 127007486189767) (lf 131407143297191)) (node (node (lf 118208171532435) (lf 3473779) (lf 118208171532435) (lf 118208171532435)) (lf 93091568025198314593337380) (lf 7449747535) (lf 132507192090855)) (node (node (lf 6375596059) (lf 102266795671606) (lf 6375596059) (lf 6375596059)) (lf 33539064487963) (lf 103367511405016791359471638) (lf 1925307)) (node (node (lf 56628003282983) (lf 126458870415456) (lf 56628003282983) (lf 56628003282983)) (lf 860289795624386718) (lf 1826911) (lf 3375385))) (node (node (node (lf 1695919) (lf 3424597) (lf 1695919) (lf 1695919)) (lf 3154468903) (lf 128106595147973) (lf 15638257833)) (node (node (lf 88520954929301) (lf 3383707) (lf 88520954929301) (lf 88520954929301)) (lf 93696104730989123407855638) (lf 8781650092566125297862) (lf 13577312605488510992464)) (node (node (lf 35736342749209) (lf 119859250413626) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860061) (lf 53332287332377) (lf 7986733119)) (node (lf 819750800968704162) (lf 106115557171361) (lf 123710025162959) (lf 3309861))) (node (node (node (lf 46732801122323) (lf 3408225) (lf 46732801122323) (lf 46732801122323)) (lf 8781505959783715651750) (lf 58829979607107) (lf 1941613)) (node (node (lf 10404368998033204142098) (lf 1245208) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772813337) (lf 132506252353737) (lf 974965)) (node (node (lf 1008911880453062808) (lf 138551351017536) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 139101174472885) (lf 14967070875) (lf 3162371)) (node (lf 128104447402149) (lf 97322144410151951708749891) (lf 12986944728738600517664) (lf 3309873))) (node (node (node (lf 954862087519248530) (lf 3457387) (lf 954862087519248530) (lf 954862087519248530)) (lf 132504104607917) (lf 7315529805) (lf 1080994218401956012)) (node (node (lf 6241624093) (lf 128654135607336) (lf 6241624093) (lf 6241624093)) (lf 12416639145) (lf 51132995624981) (lf 974935)) (node (node (lf 29140078370853) (lf 131955623329876) (lf 29140078370853) (lf 29140078370853)) (lf 4228341815) (lf 68725718556749) (lf 3244301)) (node (lf 58827831894059) (lf 116561924366530) (lf 6913024067) (lf 3506491)))) (node (node (node (node (lf 630829) (lf 3408201) (lf 630829) (lf 630829)) (lf 11611234469) (lf 127008023044291) (lf 1071984270166769830)) (node (node (lf 963857191877664914) (lf 3252619) (lf 963857191877664914) (lf 963857191877664914)) (lf 93091568025198314593222676) (lf 7449731143) (lf 131407411994831)) (node (node (lf 10805829787) (lf 117659958689846) (lf 10805829787) (lf 10805829787)) (lf 11584825526706189451290) (lf 14899929286) (lf 68727329366109)) (node (node (lf 56628540203047) (lf 1884262) (lf 56628540203047) (lf 56628540203047)) (lf 35738222010401) (lf 6510338135) (lf 3490073))) (node (node (node (lf 1812111379) (lf 3408215) (lf 1812111379) (lf 1812111379)) (lf 7449600047) (lf 128107132035269) (lf 15638012073)) (node (node (lf 101715094446217) (lf 3506559) (lf 101715094446217) (lf 101715094446217)) (lf 105015777091751) (lf 62128917192783) (lf 13577312604388730732592)) (node (node (lf 53328528777241) (lf 128655343566906) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311917) (lf 1794139) (lf 210014640521278)) (node (lf 26940786663461) (lf 7121298999747529801888) (lf 1008928926708973774) (lf 3375401))) (node (node (node (lf 46732801187861) (lf 3514795) (lf 46732801187861) (lf 46732801187861)) (lf 62126769446959) (lf 120410282221763) (lf 68726792478797)) (node (node (lf 837756402579759250) (lf 138548666662936) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953542185) (lf 1080987069898653896) (lf 974947)) (node (node (lf 6644080675) (lf 123158724870216) (lf 6644080675) (lf 6644080675)) (lf 9298023808194401697964) (lf 53332555817037) (lf 3227907)) (node (lf 128104447402121) (lf 111063963566275) (lf 141302345490653) (lf 3473717))) (node (node (node (lf 30238650343447) (lf 3285391) (lf 30238650343447) (lf 30238650343447)) (lf 1080969475564880040) (lf 13758980293) (lf 7584211051)) (node (node (lf 10805813397) (lf 102266661453876) (lf 10805813397) (lf 10805813397)) (lf 12953526453) (lf 102762974726246480931749908) (lf 7986667575)) (node (node (lf 99517145063587) (lf 1753174) (lf 99517145063587) (lf 99517145063587)) (lf 4228309023) (lf 123709890977997) (lf 3162383)) (node (lf 129204361732267) (lf 47833655337027) (lf 13060772241828601151522) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p1835598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe3a5afc8ad10b215d439480ef0bad2d762d7873e96b72c044e14b59810214cc28b4b578dce2d56594873c96a702c4057814311e2003c4af4b518846129425986ce8b2316442c7802887730ee41d682c686bb0094013835c969f04c41c94b4d898e19f431286590d6d2d2e2948aca96930aa4152810500e92d1e49f832d12a52d1616c828906d60ad25a1c63d158d224e44986ea9683282c2174b378dfa066459b860895a70a0c140891695532aa4569883c8eff228c3bf4b3f87b611a259ec6eb15a6144259dc90d0de225c2043c031010e1e1443f879496730a0c14b4b278df62c9a59bc9dd05692cd614089d69667099c35f4b318e4a293c27c4837914220da573c53115cd2cbe45d879b91421e6a594cb2911792cb63a78a3e96571d3c51c4821914220823f7c80b0fdd2ca643586088a4f002420f809d0a4d2c9e2888609164b21ac4214adf8a5e2b7a591cad70e752c8619e86ef0e512c7e446888a963b0dbc39e4b1b8d021014533ca670e752c6604082db107a0dc458bcad5056d276e15b89db05691e0e3c18030962b290c2eb4b1395b20ada42ec85f10b92c4632c8724961f200c1d24b0d828620f458385d696170c943944b0986661ca2583ca6510a92c16340873a960722cc3f1829696031adc45ac8b5116e221257fc06f01912bf6538872895f729c439d4af98bae1ca457bc8a910ad2bd617c80c695e719f4578c5f50c1127de03d89f695df0a0414b4aed8cf61cea575c4190c6a1122574c53715cf050c2eb4ae580ba0a6a571c1990c152b8629a8adf898e17523b2c1990dd6182c3b2889295bb0dc45368adb856a2b6645d87e991421fa256bc8bb10d322844344ad5908a217c3f64ad3907e22ac449483d8dfe20f2568c267039d2b3e3788a9c907b020428a476f90661bfc040876f107a1452566c2670d712b2e27084f8959319fc39d4ac786061c12562c4e109f52b0e0d98620958306cc30e4a5b8286296a55fc8c110130e943b6c76d10112af634486089577167c39d4ab9898e1afa55bc289056d2ad617682a49567131c35b4ab18d12182a557c36b056d2ab62ad83e10a112aae31787470e091f963f288b70f2d2aa614486ea8eb722943ad49cf939e00c2553c3fb0a2d2a9614082b688b3194c328847108b12a8e02c829895430c9c1d24a9f831a182a3b9c77300412a7627089cb80ba13ea3acc75913952a6e20285109533017414c488180621a543c3885311012a5e0fa81f90a92151c06780d308ae114c4e44a9586de1d02414c8a310510d861ed847f07ed0d7e1b0802306bd2a4e0b482c305512a4639488a70ede22d44e14a8f835a07aa34ec69d0362186a546c2ef058d29f62108a7c951703642ac43f1890e0fc2544c00b083e186430e869d036d2a1e24383f6950b268c4b08a838c5623ca540c2e314ff003c05a49e38d3a278a36ac6d504921b2a411c88d104529f634d861894f7179c0634a7986ee292253bc3050e0d29d60c682ca94e71c94538ca05114d29be2cf8a6d8df229ae1b8873e94d3167c5248a6793ea1442420c8a11081299645b883c94c7274439d4a61844e0aa23fec26703a10e0601883810f0a21fc3fe4a5f880a182224bc495092d1e261a482a48ec700c43b1878894bb0ccc18e4a5b898e176a432c865116e207241ac8351156215a52cc3d90849295e37a86910e75295617687088f8f1db43e347c391421f0a529c13104a20e4a528c9b70e5128d63378a34936f26dc3ee4a4f936e20da526c3830591292e0d6861a9493167c37b873e948f106430c4a458e76290e50288549483094401c49d193a222d251fc62f0e0528f6176870694771f6c4014497892e1cea51cc2ff0e0d1f6e45587da946f16c42904a358ce200a23dfc9c70f7d1e7e42f879e946718ec38146118d121842518c7e5116e20023d1c8a30f4528be31f8a06945b04c41ca44a18e7e128439e4a2b8062035c3c087a5914a1e92514c511093e1cea513c35705ce0f0a512c2ed05911f1619687288ed31da43e24a238dd61f6445b8890944318dc50fc3070e0928760b582048f231e944528790915322ac4544a1b8ea21c0a4efc9df1169286617f8704942f271c3ec47658eca219a50ac2e70591284e2de8526907319ec30d47e38eda1f8a3b5c76b107128463a58706941f0a6c506c83910be1f82505c81f141322ac41a4a0786061c22502c8b71169280e2b087289403100c30447bb913e1eea4ffc74b053f0bcc3824295852a1b7414f49fd86361fc63b787f093f70bcc38349f98832148a4fbc3fb0a4520963b5882493eb210445088ba93e70bfc4f8c74f0e0927be20c861c93db0bb416549eb8f521f3e43f87ce93d30a0c199829693cf01ac282435386a600a23b3c281116a22ec3b787670fb220043f48299074a029415b49e1896627824f2c1a70c6e18724f1c69b0071278612a803893831bbc4e049df916e1efa4edc0850106276a4eec7eb10d7223443549db833a067c4ddc9bb0009276602884fa93af020415b49d583320ad24e9c83d13a31dbc41949cf8f021d76010875d0ee9273633e860a93971d5c00249c9800a00843ab88a30ee5271e45b87e4938b1dfc451882c93871be41bb873c93830cf439349bf8832147a4dec6fb0c11118e23183de937700c43ad88a50f0126e63c08030936f1d9c45649b58126148a4d9c06f0a0d) (ReplayFast.packedGroup 6 0x2fe65fc8c3c987f008443e4c3d934a30ee38789a097f323cc4d28bf9185b166c4c54c21898e19fc35b4bf997f23006311870297f3262c5fc87030e0e22ec45c88bd117e23043ee87e910d21fcc58f885d0eda30044b0863b0c6a268c4cf8c0b124a224c1798c21129d300638382d1050630044cf8a3f1346131c33f86bd04ce253c1798beb124a235c1bb8bd10a760adc0df85db014a0a6a600c28318163004449853b185930e60078143016530de0498520986b17ec619c4ef109530c60a285dc985f0c9c14c4c2d89de13c42fa8689050618a45588609032e064c201875f183a1d643c1837b063a0cc419787731857157c614c4c10ba9309e13383a2984b024c1644c2383a2073c0ad81a298430c9c133885e983f06645584c1d89e213bc06889ba98372514179891a983326b4263896490531e1c2a38549180217dc2368491019e116c4148772885714a427088bb117e20dc420842b0f0d305e42e85d4982b1a045228ae0960f2c1c56f4c13982625bc295895e982714a42978958982327d439d4c0f8aba13ea606c76d1181302e5d9837705aa066456c8bd0964f10145934c0984ce0b7c1d1470d86121c32603c299063a2e9c1d280e5007e0434602c0d700c61e343d34c0386ee0ada600c5f50d12212c5ffc8b90e752ff6259842297f7097435e4bf98e7e2ecc39d836f124a253c179870f0e0a2684564868913462fde317899e97eb0dec1bc89ce97e718bc3824bf18e0e0bcc17c88ca97df0be4383485381a6272240bc6350e0510ae42e851108561752249c26710a500161f38005102910ae1e9849309f613e402b842b08e6205a5f6c28310952fae184870697d32f6406a4be78dee25aa5f2c6f712fd205e1f3880f102e1d642fc840c8f271e4c3c14be397662f8642588b897bf05143b087ae97bb1264206800510352f6e3d5814497b31e944dc4bd79056116a5eacbd31312169c4be4bd38b36167c4bd4bd185120ad25dacb6717692f3e28383d90a452f3625384b108912f2e1b5832d074512fe26284bf139d2f260388355054d2f1e0408518978b093c129816e978706c431044ad896212b41ef4bc18a6620f25dfc1430bb12ac62fa86f515612ef65da8b6717661bd44934bbb86de0ddc48c4b678e7e2ecc5b34bb9976624ac5648928976f19f43274bb5925e29b448b48a5914a268a5d9c6f906ee1cfa2e0c0330b8916fe2e080350b7d2ec6097809e975f0fbc2224bad87d611125d4c5070a0a121c2c981030192110400c48b79156238c16d88c291570b9416c88c6914b19644d048a3912e22864ca85611315227e4698081124122664bd856112f9213e44c884e913b141c0838502913702641644899912e1c9c199890b0ac22422448c0071121225e584890c912b009406f4893924a0be446b489180d621fe15482a7044e0612427c84f0e4921e631a870890c70dac16c83a290a71bf4429485f82860b941d4485385120dac16c8199056a28c41d1484f9272158449b46118dea18423ffc243175100863ff8020800b1ffc002403190a600c23bcc87f0ef11d8643f87608ebf227c3af47b5913e1ed23c9c89f0f251e3644f878c8ee3227c3b845ff914a17fa426c8a510f120ae452882a8f9722943e547b3914a1eca3c5c8a50f151f2645187c88f0f22843c3484b9156224a1ebc8ab07ad2116455884c8fe722ac3f94785916e1e12405c8b71095090640582408437202c10d47f990161fe23d0c80b0f41203642f884e8fab217c42246f3913a1bca375c89b0dd51f4e44c86ea8f0f2254375478591221baa3bec8970dd517fe43185fe87af20341eb42418faa090210dc7d3043500c63c380308ef31e1401840218efa00823bbc77700411d863bc8020800b1d84002475f8ebe00124edc6fd13b51d9e16b876696031bdc5804b198dfe2c6256ec6f915b92d5e3718b5697331bbc5cc4b9d8df22e725d0c6ef17412d6637f8b5897571bdc55d46118bea18425c0c30b17012c263778b0893d31bbc4f44b3f88fe2cfa553c2bb056e06343748aa70c3d1d5e00281790eae228c3d84ba9843a09f25d3c14305c20e921b3c02706cd2e9645a873c973f12d425386d2911b0f6430e48779486176a439c88d10ed1f7645087dc8f0322ac439477597421a340188781114a1dd45cf86610cbe00825d1c053015d19b6335866d00511dfe3bf803095e3101457843e9886210cc1e583e8974315d41a28728973f1c9c3928345068615cc010423d847e08f415a4b9d86fe2e6e2d2873e973301641a28298972f03d414c477b8042214c3bd4b958b4e13a428840db81b600325c9c6590e4d2e462b0896c9603131c5808aba9117222c446885a971f04941e34b8d85021bfc04082d705722b5428c4b8b915220fa5c4cac9170f29c4588475b8eb60012409c89f10252e16374883c902322944084b7782e22dda5c1c8b50d712e0600980c696ff15843924b7d8102233a0cec6fd033a17e43054b7b8c7e1c2a5bcc6890e7527164e2803096ef06340f24b7587f612e42224b73878e0f04080815296e313a44b64b6f8d721c9c33ac8a9110d19ce33980270ce9205e451881696db06b41634b6b85120ddc18e4b6993861cf45b3c36f12312d9637c86f7123d2d8e37b898096c306cc1674677804a008c33b4b178dba1b6c36b8081162e2d621c8c12d026214821c7c3910066)) (q (ReplayFast.packedGroup 6 0x22a43f98b3916120c6c106815d0ae6317662e877698f700ac0fd4a2b97e20a0c19985a50b4631ec45688a70fba1fc45028299063a0c6c39e803f145531ee2cf88ed0b2e0a0c1998b090ab6172c2e685050e06140c28f80510c460f841fd8437053223a43ef882308591e9e3d38c5b85a21c1a3d3c9710a7e0a0c1998bf1185222b445387dd0fe2281414c831d0e7e00fc2d280d70f4e1e343f0806298530a0c1998b090ab61f5c39f88bb18371f7431682988faf1f5c5f8c28306662e8445688a70fba1fc462d4ba38a7e0a0c1998ba30e7e22ec45c87dd0fd222a43f982b716120c74089857319412e8e29f82830b3e1f5c4b589fd91523222438cba1136e2e623f0c5a30b4a0a0c19987d7115a229c3ee87f1140a0a6418e831b0e7a014c51547d78b461694141833316121c9c2b987c90eba1dec4dc887b0fae1cf445d88b90fba1fcc650831c8faf1a3c34386668f930a0c4fe4047808e23ca3d6c8b110ba175a326c5731851011e64a8bf9008e0ddc171864d17762fac463464d86de2fc2323c03d09da1452301c75d0c0626e2021c77900861e3c000806284d305dc14e408b8976176a023c08b06de0de41bb837b0a7e0a0c19980470fba2ce4635829902e601443238b990a7602ac02989710a0a156c58488af114e22c443987f1140a217422885d90e76125c25f89b901521a2462c40478a7e1fd445688bb0c9a2c243ef87d90b961da4134853b008d18b60288504808f1cec1b783770a7e011c52b8685015302a438382f3183628cc4aa426986ee0dbc39d853f008e295c3428bf1015324ac51f8926811714fc045864706660a0c3ee829900a62e6459c817318d61f0c1bc837b0f5a22bc45388b110e61fc4502885d08a21cec0548ca10ee60c7c3e4862d0efd02a639d836f06f20ddc1bd8283066615cc63e85d70baa00c44dc80a9097e13043de87d710e209a462c445186f20dec14183330b461ce43c189b90ebe1d7462c84510cbe17ec32747ad86660a0c3ee829900a22c242ad87958a0a25c2323c36f17e2235c5f58bba8c07168c63e84970ae62f7c2ed45ff8c8e07ea045c53f0fea22b445d864d0fc21e7c2ff8b090ae60ccc3938ba10a7e022c39d837906ee0dec3ba86030e2a24a2301c36f0e0e0bcc4a745cf8ef621ec333404786f20dec3bc89b90f52011a045c37906ee0dec14185a30b3e173c3bc89b90f521e543ae820f063e035c0458ba28bff14fc32687df0ed21f644568b090ae60ccc3938ba111761fd41b7837906f632a463d87ad0e76011e584857306661c9c5d0837906f60a0c3ae877502ee083c109831f01ae011c00080030f0a17fc3018605039131ee1b7837906f6168c4dc875d0cc21c5463d8952995b24744678c3712d519364568cac8c5b1a340fd40438ef226e43c78c5900c6010c01f87870c9a0c7a134c68904d218b40d181ce995b22ec3fa8b090ae62e841bc837b05060ccc59c8c6b194205cc3ae877b063e26e43e885a303f61dd439d4cab82e62722650c28318d60a643b0803f0f52035a3d6c8bb10b21eb465089b8995322ec42c87a90f461de43d585a31943125c0a285da992b2fe464a8ca11329329e14188ad114e1f743c387f1063a0c6c0b3864d03f6006c0bb80d700ae0a7264ec2830666328c25088bb11721f7445487f318be31ac584831d0aee32743d1877299470a0c19987790efe1ea46518b090e4e15dc2bc877313fb31ac10789fd0fb1328e14188ad114e1f743f88c9d0639328629f8283066615bc58488ad114e1f743f88a05063a0c6c39e873f149208e42cb85a50b46328429a8537194623b447487790f52147c64e841905a223d438586810c7623e2651c8ad0a7e0ccc65182d505be235c5f58919194b30dc4a44ca384721f741418b3918d60a6464e817309ea1ea43c387cf0c9a07ea650c56f1612229c502873f0b46169439e833305061fc418d8239063a22b43ee88370a7e32643bc89b90f52035c02f829d09f605746454c9f80be0a7264ec28318be0a6402b80d699370a7427d817319153266273805709f532565fc8c951329325e435877c945316b45144c9591e60dbc4a78c9505c631ba64ac56f161222b43ee836f05060ccc14c805d188d31f62d18c7c9927244c340890e9923244433f8912991f167c6314c8d933619fc4cc4c8b89ca139c3ad408b808a022a644c7e711720adc620873e990f16ec642c387007131961938c649907024c4fc4c818b7600e263fc42100711e4e11e8045063908f615b823d0f26022263ec4970ba931ee5f588da98f31a044a849eb81ae27ac0fd4c77934619fc4d04c7592a619fc4aa4c7386120bcc4634c7186de253a637cbeb11ad31b65f8892498d70cbc0bb8b3898d31ae435b825d097d319e27285fb0f0d319602e8ba714760a62631c4e10a29318604088c298bf0a0c198805f053131763da817898b70a64073831c8ca71944238865298b31e943e581fb063e00fc06b4433801e10ca62bc1450bb12fe65fc8c558e222692603c8c10eda22e43f988bb0fba0a0c1b78327180d28ae11c8a2a980b00fc6024c538d2e1862628c7f91181313e2b8856d0eb931361e783e6941f01745078c42989715b46144c47988e1c1a624cae111b9311e4a7830911ad3116263853b0ba9310e29b89ca97f32fe44ca4c418b2e01ec2904bf997f2243261ec4f10ebd) (ReplayFast.packedGroup 6 0x15cc2b78bf50d0a25da3e4cb090ade25c23c8c33305060b8c3c888ad0fba0a6402e89708f230a0c171887106f20ccc58487270ae615bc2b089770cb219945fa877b0d0a1f4439d88bb11721f743f9820b93d21f246754089998a0ccc14184f30112082c2cb859b0b4a167c63886030f222fc461488ad114e1f743f88299180a0c723c8c2df05aa32d2301c28305c621c42cd87e0841713cc6388c9519921cfa0a2c69108062ca452b411389d61442044ccc506661c7414180470e9e05142cb859b01122f544c8811319c2234c3848c3717522484028837705aa0a643ed8c888227166c2d185a505060b8c43887e106ee1ce44278c03124222b445782f30fba2c7c44c8cd718d6198c63440898b3e16942cd874f06660a0c1058b9713fa180c16a87d717e222b445387dd0fd21fc414c82b7063a00fc04487910225180e2d185a50b360e64199828318e6180c58488ad114e1f743f88a05063a0c6c39e86870cfe00c43bc87d10f5232a406b801b01ce07ec0b9829c9953000401f826903f5180e44c85a30b4a0ccc141855b0ae615d42e585cd0a0a0144301873d117622f43ee8b1f05320a740e186bc8c070ccc34389b919521c9c45688a711621f74502885d04d2180a654c6650eb927f62cf859b0b2e0a0c4c287cf05aa27f43eb4b9786ee167c2cb88d712fe30dc49248a384c6199435c48998c461c223e7cb9711b9082e2d2859b0e9e0ccc14182e310e2082c44c87d7115a229c3ee87f1053227a4635831d0636014c0b980d70f521f3c502873d0d0e19fc0fd489985c60a0c438833311322c2445688af114e1f7443987f1053227a4635805302e6166c22848998e720a0c17188710b4615cc2e6884998062fd466b82630cca1f7c58f86ba8fef014c0b984508a7b14842828049199d082e14182e310e2028c2cf85a30b36165c4c287e10a3e14841bb8c0307f624ac17980990e12333c311855b0b06161c5848073005222b4283820b10420f8421b875d12ce130429d842c828b331467388a319521cec34086850e7e0de41bd8ac91766331467380470fee33841cc84f306660a0c42788ad114e22c43ee87f1101621740a2889901cb1de460188490f9620ac29e80e510a114f62ec85d7098e131429e84e90f0e151c1ea845a9133213c458885d06d2234c4908ce5184a257456f897a828b213c458885d06f20dec1b4856111a624846728779184a25743d788990a5e0512427c30f16122e8442785730cca2fd2670cc7306120ddc64a88d29953011c3a789a28fef1d3c199828305c632a467687f7117622e43ee88a905322c2466fc0510ab614123fbc73f0e762b243428cdf19c60de41bd828305c621c467087dd18d612fc3fb856115ef2c2457b85d499db0bcc67488a3917222a44514ce997662492654c28305c621c419989910ac23254584837b06ee0de445688a7116224ac3ee880b140a2174179829913d231ac39d8cdf00a605cc4b3853b1951339e023874f198a33a445c88a913460ccc393865919cd039600d828301da039414e8ceb863e05cc0fd4ce98e9e268c5648ce78e2a2682672c879133d338e29d89608fef0b8c4f4817318d60ccc141829906f20dec4388c03097e335c62c8573182e1fda670c37906f60a0c1718871066622b458487270efe15cc332877299bf21e466ec9a319b71a044cf4c6585c23192662c8f3008e33144d24cd989c21442662c2830e961d1c4d1894f06de0c9c16f82670746201440188010fba1fcc5028299167231ac18e873f0e7a12840738173022e166c3438c578cfe31644dc4af581262bd2627c9b90ef2313c3d78c56828b131c2ed8cc50289335e1718aa318d61d7266ac36f18130c9c6044cd386de1cfa615c5db185604e44e74cc99992253a134c283065e09a2668c3d9086e0fca667c5050a0632e403983d90ab2009438a84ab08d133062b18cc0999b0dbc665c327174d332616f8c06998f14bc662c4c715be03c42ed4cc38986196c35b4cc1819e152265fc063000600f4206851a98af12fc62b4cbd836a188265dc07b016106be0d782c6997303ec0258072996f1fcc401433185060cc265ac919194a232a5cbc92b186e2612198c331172d32ce23d875c996326e4657c7cb03f52a8e1418331154531961418c64986312fc6184c6d866a1c9c107831a97f71a1c5fd4c0386f60de44dc449f897610042184047808e243224bc497093e10c25fcc28918052e461b787f4905311f426c47f5865a1f8e0a183a4889f02942eb415f889e151a023cc5b008d02a62b78b90808f011c5fc80a911e223bc64a837706de238c4fd88e68157138c02b87870a8e057c3fa40a9932a011c5fc80a9192a262a054c37706de02a43f188b31612158465740a986de0de41bb837b05060ccc59c8c6b053205cc65885610b362c2445688a71162202c502885d18da21c40298ca90a7602ac2ec8497097e26e4054875b09de20a25edcc7d0bae1dfc0768bda99630dbc1bb8caf924227ec4a54ca98b3631f42ea89b90eba1d6c23684ef0a8d32562b0859b161228ae538873e90a305143d5c77f0f551fd624d83d51375044e089804501ad1f2608a8ca0808f011c4ca47a785060ccc584872708f61f242bd80eb01ea0c7414c87dd0fe915ee2bd876110a1011e64a853f17f2011c3d388eb18b60a0c1998bf114561cfc45d88b90fba))) (q (q (ReplayFast.packedGroup 6 0xa6405580510aca1e52356c75113f50cc61bc837b05060cc407587df0fb21da43f88a05063e1cec34286b10d5a32c40b98161039115ae2d585a906660a0c58484f50a8615a42b5831d0eba1fe44dc88c10f9d237619982830fe2281418e87cf0942045c6514871914e202c2a348518ff222ca408c0d3019e018a023c04711e508f63b587d284370b8454c40478506004410d8811047a26c44ab836f064e0b7c023423d93461d243888c5b047a1f6c401894f0ee30dbc3b8423d90a21d24141898b0b5216ac4388971129e0dbc19387710532006c402880100ae235c3f48a0517de1cf411e892490e30a0c4a78327053201443d74851850616bc2d685a712960dbc19382df0ee2201440188010fba1fcc5028b39053231ac18e87cf0e7a05cc0738c56902320444d2484f8a0a141c2c48cd090930f641f948138afa1412408c9a30ea227ec49282d505061d444fd892506ee204440988bb0fd20adc03d85970a4225fa409c75113f6204c4924811850616bc2d685a710220ddc40988bb0fd20adc5e8850f010606540c88787187617ec4dd4813938619fc61d48118e22248210dc21b13461e444a747f78bde17cc25384da8f230b7c3c8421b8022268c4d287f7150a1c3c40888bb117222f446087dd0fd22c7c38787f70ea20a0c4fd8813134219fc10d896112fe31bc4928cc305c62a8c1bb82b717a21dcc03d807d03221d6451b8c351315204e4fd8399050624941bb82d5056e02046234811959226823fbc751102e27ec4cf8c0b12491f8e39d8ac90d02269a3f0c5b90b6e00e2023c0470ee11f5e189873c8f9f0de4343873c8f9303fc2f947af8b1614123d5c5f510950cbe26480211061086e197817704c607d432e821a8f230dbc3b88c0d0e7d011e402880310021f743f98a0518d62ce418e804706351dc61938c268e7325444df89488d6714bc20286090dca1442323c62f0e11180e1728b908bff15d419b87288ba300e40d7800c8b9b204c3bb44f5866a125e332872688a3210441b8c63014a2b12227c8bb117e20dc420885d158a113c6314011802224321ffc2e502860e9a1e7c19917a1064e2fc81930c1509a6281820b87b611fc1f941f386de1f8a0e5c7ad1611071e42e85d8838b0ffc08941c38b0a14120a3c7ab028d068e0b385fe81cb1f7414c40ab8ef61f4419982830415022633186b6802300444ca404789421cf40b981170472010e4dc867f195d00464798cc506660a0c023808900223254021874f015615bc58488a70fe2281418e873f09421cf408b81a2815702ac64a894712da0b7c6038bf10e7e29245d18597195902ae199828301560b8c64a89470c06301c39f4043992a0ccc07285a50b46010c2b78b09114e281439e81a38506229c3f8831b04720c7445687dd00621de44dc87d10f52329c2738c8b01ae05cc64f4043808603942cf8597192a25b465682d517e22e8a072c73f117222a43e44043992a010c301873e815715bc00d805f936e2c22021c2e3050621c419988bb11721f7445487f3003627a46358b090e4e0c7418d897702e615cc32c877b19421f4463d401186661c74141837b06f20dbc0088755128e2eec2b78b09115a229c45888370fba281442e801b1196010c63e8c0319362f6c2cb859f1949010e17c8535128a007e31d870880370b8c54c401186ee1d3c00885970b3e006c00f8cad06ee165c2cd859f0f9e0a0c1998b09115a1f7445387f1115e21cc58f88370e72168c1bc837b18061e0c3d280430156015c02f80d7063e0394332826303e61aec645875f0ba21e1c1e784f881cb0a0c58488a70fe20ccc1bd805f0b46300c3d2859b00ae035c18f83790ef21ebc45688b110ba22bc439836f08a230c40b384f50f0d02ae14e81c7038605cc64584fb0ba21af44d1404385060ccc2cd89e9053231ac62f817300ae114200fc56f195900764db829880370a0c17188710b360ccc00d8b09115a22bc45387dd10e61fc44f4829918d61fda00dc28305c621c439c85a30ae615bc2e6884912ed00461bb83330f2231cc3e48043002215844538a050e760a0c45688b110ba202c3f8836f06f20dec00d84e319821e1c2a387d7109e0f54325801f17ae300a00dc73b0fba0dbc1bc837b050625dc564868501c900463e488b110ba229c502873b0fe222b442087dd0f860dbc1bc837706f60ccc141801d0036007c0bb826901562f6c0e280570a5214d424b8c030ec61e0c42887a510621dc43dd85d901ae0044265831f0d02098c35981f30346072a24bc6850d2224ac46e8967130a320c4d441c586de0de41bb837b06d224744bb88cf0d0a1a04601876310a21e2c40d85d9184a018c263896b09da32fa055c37906ee0dec1b4856f123a25dc46786850d02300c3b1878b10363094031896b09da32fc2978646803b1f24458885d114e281439d8283066622b43ee8821106e02ac4b887e1003a017c14e81c7038a05cc24b8811109e300a408c8371022322c3c38c4d09fd125e29a849709f6322c60147e18e760dbc1bc837b0faf213c62789a2815715d43eb40438f92229c502873b05060ccc45687dd10161fc41bc837b13d20a64635817300861584055897080870ccc14187dd05321f8439d828306660de41bd804300ae213c6018c5918ce1d6a427c6851345010e1bc837b00851f8602f8970808725dc34280428faf) (ReplayFast.packedGroup 6 0x168c0454cf385c233ca647c529191d354e0b481849aa3096c3bf4d4f8ac229cc6a6c59b14d9352e45d8a6e9a931bbc19e82810531351e27485a7153535160078ad082331cfc08c85149a871bb41a08d418af21ca269fc6ed0aee0f9427c43cb85f21c2212fc25f079534f633282650d71313e16d86ed00ba0cf41408c4f13ad28a65328a05145134ee31587fd801e0b943fe4d39865a1c9a69bc33f0745275e1b889d69a6b281439f4d33855201245a441dd859e07741644b318cb21bb45984d3190d622f45d54b2789c22c9a588c1431629221e3768b4d0ade221c4548b109a5f0a2464b4be189d22f846774a1d831a1872050c0c9018e0124050444b80de1412213c449084e112a121c38305ce008c69780fb01fe0c8c1df8717048628741524d2f85ce0a9a696c2790d9934ae31e82f70e0934a648b8c1f127d349e1658ce105910fc637a873c820f041c1f88cb7801201d2431c36b0512218c65b831a9a430aa415281051a4134961528d23869e0d440144d21845600a268fc637140d3476181830500292b3e2968ace9a37203445f4c3d84aa0e5c01a86a697d314cc59344ef89de30f207cc5590e32047c07c80de8a9f153c2a3811501d62fa232dc6d90cb6114c3274d198356186a326c74f04ee0f02077c64d0baa175c25d80ef139d345e4df89f9025e027268ac73d0942043c11a89b89a2701ac03880e09a230a0416982b48adb13142b685168ae305042b885d69a1f04140394d0d879e1bfc15a82b70332020446c43cf930224d437e83ce879709944e741138796044a685c48907e534262d3873a81fb03f406f4d0786ae0ebc07f82a69a0b03fc1e2411d892a0472681c2a705560c0c0c24d01898e2d6a58cc4e11631145e2cf85d4893b145c24e851499ff0bbc1c18b6c815f02040574cfd8c7a1c2a02fc05f13d133ee2d38ac88c6718cc5254cf989d216642884cf781360b3a2d6c5ad14ad33d62748cf494eb01ec53a4cf58b4e1452679c56f18d21ba46214cf186ea273a677c5a70e7d33b627485990a292b2e2b78aca99d71d2c3824c8f8dee323a0f4c63703d1043e08781110e7d339e123827c85e30bc40498a4c99cb024c51b4ce38dea0042670c2510371333e3778267067a2dba11dc8a9100508ce11d823282c7058c0ad8296846708cc1d1403d807a2722664c3e313912a9e37f87e910822a9a662c52d107932fe37685650e5132d63a38a3e9963138c2b284fa995f1d3451f4cab84ce32a626386bc994f0ce414b821184220e8a652c56f1611328e2ad85ee99430cf41b8828105a622ec46087dd0fd21db414b82b5037f06fc64e4c9f8aca169c5158b20993b0cf41d14c9b82ee32aa641c5ad08021442550c2d306d62a8263dc67f0e7931ce09080a098d718dc3844c69867a1bbc02e856f05321f744568b20953b18f4186476f89c61bc42968a9d0b4e1dba633c0b10fca0ae25c6c4051719316e3a7863b0e153166377801d0e4d125e0db862086870d0c24b407f8df20dfc03f82b698af15dc3924c4f942e0a62626c2a907560aaa623c7ef057130c62718c308ff7021428a43478ec21fec1a34c3180ba1f7a3b2c67d0bea1d921bdc37b173530a61d380ef074511d62398475159503b661483a501e203b45624c2981ee03cc562402f8b5a00ba613c59915bd30761b882b498171d4451c4c0781220552602c30b0e0d072613381c898071a045b74bf184ce218a4dec4050bea26f25edc6ff13ad2f5e06480c50242055241ac8350bad2ea631f870897471e1445349d38a52138441e89d318852e5e092815495371bec54d49bd8cfa26f2594c305153301bc1534679804a008c33c4a678df6145c506cb250c19219637d84050c52003c3068865086127f60cc80810df61014314800f16b2210c42387690f421fbc0e780b3073a0aea205c63b08950d6e204840b13750d661ac835b00511bae3f786ea939b135c224442787b2109a4c8c67b0d9923761968492827b0d0409e83a8902304940a847f985da0b1a3efc6f1066615943e7c299141a13ea08ec11d13711f2e15b823b057107a60d682f703d11e9e5e483528f2b17d44e647718b52295a358c6970c3515ee29184b114b115ae36285f28663169c4bf431f89c615220fdc04900e5045e13b86d0815700b4479404782ba08340fd402f8d0a1004533402d808e004405589a3066200b416f82e3005d010e075857a805b045c1998283005a010c08b856b10021f643b8831e8ad72c242b288dc863f045c1998283003600be18f894e805b00b401785a91939045e19982830b921ac42b58043915a229c3ee87f1140a27a4635831b063a1f3c39e8173022e010a2b5c56b0f4d1ac62d484a114e21e9a198c37718e21d444fd8924863f235c0afc75117d502ae199828313461e44055873f117622e445e88a90fe62c7c584872709ea0c6c18e86630cb20c7c3ee828306660a644f4817301d61f0c2e487610ef61d743c787d1105e07ec015802f0d0e097411b8ca10aca20440af86230d7a073c00784c882bf057c38140ab934602ac18fc79118b6057e3a8894e81570de41bd8333050602ac45688a70fba1fc44058a0513d20a64635873b159205cc34289b90f9607ec18f80e7007e1d7462c875b0ad230740af40ab86661c9c32c86631612156c27a837905060cc45fa86850e7622ec45c87dd0fe6)) (q (ReplayFast.packedGroup 6 0x17d44b94e7186a639be17382a49cdb24d427089329cd710dc28f4e698e3200dc01a800b000e0da41fb836107ea009406f8397072618ec31a8e678e2a1c444fd85590ea2165c2dd89a516c6229471d873f117222a4732c7251c6f38dc4b84e6391761cfa730c73f1cbf22ec72ec8691cb726844bf899f12c2396620286a49caf0bf454c4e5593421a244cf4e5383322ac26f7c3031bdd391e4b48e47136139464d18b630fc622ec43489a112fe267c4de89609c9f261c2cf899c9c9b38f44bf4e4b932e167c4c04e49930a167c4cd4e47930e26bc4ce89ab1b9226f2722c9a9156226b2721c9a9080a259a5b1c6f516c539064d085f5133d38fe33f8b009c7b167c4ca4e3b8dda25c271cce391c76233c298896e9c7714a429688d49c7325f44b5853711a138de2b78994966325f44b58985130615bc5984e359c6a1bfc37e89809c6b247c37d89269c6736ec2f64db18df236c21b2c025004e0d92718c1390bae046c0594e2f8906121c2f94af38bea2bca716c48706a538ae4d9806f0a0a121c2c8835903060ab2429c0cf10a5381620c8e049c5319646674dbf807206d46df4e27866635b4428c851063938962ae8c429c47141c44e80729c43177c2814e1f811e0b3270ec41f0019386e19e83a49c330e2c1c680389c2f0e241c38c7e9c2b21742ed4e1381321482708c21104c20742103c275040d32161c48c849c1f0ba45b64e0d84ce2dba705c2e91bf1117622e84b709060f7a704c32d0fea200c4548a029c0f0ba46c84b49969201d4011818484f7088413d4e058c72187a701cdcb0a09380600c80c69bff10542924dfd948a17626fdc4e10dee2cf26fcc1ad05950d562b2854c86a70d541a94d15831a06646bd8924996701b4014403d86e21be430285f7007903c619e8805115a22ec64e83a513822c841098d1501e232ca651c33d100a22b41d28b21026a328a6fbc74f146537d617c82f7002937ce31f8ca785ee1c22408c5f3102217aa0b1c1a5001900f619e86ef05a60a0439e88bb117223043ee87e911521db415a82b716422704653829902c603d423d803c99d706d41634b238c6a33aa558c68916462ac26f8c26707fd37be0bf82a497fb186c5fe861c8d8f1d44383434d8d8e17ba1a5c34d069600a210ac453139d084610a82109bdb0b641458191183937ae377890c868f08641a34de98c621a6c20b861e9bcf161c2c180289bcb13a42cc8a9a9bc7040454c4dd380de374a6f0c2270311377e25884b5158537761b889549bb71b6436b86810c4a2d526ecc6ef0155375e2f785f1090a136a6eac74d1465374e54c82a90f4e3746113810906c508ae11582290559373e5c8823b1a7135663768d589b1b0b2c30e8d8d0c3519d633a86b69b9b148425dc0490139100e20184bb0861372e2c4858d00512d7e2978a9a88eb22ec42c859f175615bc3768b9d0b5a1a4c2ea8b5f0e521c944dc847504321d726e4c86b117a1a045d54dc7833218a43064cfd860e1d3c67e4dc5880a14cc37d89bd164b2c9428c4dc389560f742334dc18c6e186a4f7c63913dd36fe04c82ce9b7b002404f4d97824e365a6ddc0ff02a136e62b287249b6f105428f4db58d1224426d9c33f04ca0e8a414c4a3105136c61bb8289057936be26d85ea8cdb1c9437c8afa829b17940a6866d0da136b60d48a8c9683003c5a04dab963a29c469c4da9836a186a6d3c84b11721d126d2c4b11481368e69c8da194e2334a440ca0510161cfc39d8547047e126c4404d9f836a0bcc1634d9d91fe0a2447e4aaf85a62aba6cdcba30e49366616982df11c5365e02680de9b2b240447e88c511fe364e16d836b0fe926264b9890f132e254459a88d8815302a44b78565131111f6251847d09b92bce64b8af2906b14dc0a18835188536460d482c69b1f111c224848307ed363609689e09b17094c01c4cf3813614823b2c6270ec900b60de802c93fb14cc4fe47df89c61f7a4ebc2db13ad328637c8ca0966b1bc46794abd85ae2cd2352c6f515791a8e35180370d491d9637e87649a6b1bfc69a46b38df61aca4fec2d913f91f7e14187de88a314b422840ab852202aa507c6f1141d28a637b8a2893af1bdc4eb4c31850630c264fc6f7193d2196299886493a71bc44e94c658de231926bfc6f71afd2b963788ae4983b1be460e4b358dfe2cd2634c2e118d1320e37b8c8286871bbc1a14c438de2310a625c5351895127e297849e80371bc400d4bdd87a22f725e3c6ff178d2af62fa8abc937b18944de43f18d120fc267ac6f719dd32c63768cb099331bdc67a4c5f8de23262107c6f118bd068e10781a29b1325e464789869b0f0ddc5e84d85864a01441534d838f361f0c0598a7503992bbe1698aee87430e842ed47318e621d52650c6ef194136062cd85610ba935fe2cf8ac89afb27d45244d7b81260bac1654d79800e01ca699cb491a66001c6934c218c5630826bbc33318b135d602e82d7053135ce1968bf09ae30dc43b38a6c94af168c52b4d6f80de0c041544d6d8dde0ccc3934d6b8a0a01242904839831a20e26b4cc4710dd359e3a7870c82d705ac0c24d65834a0b1a55bc36b156d358e00381691691358614082b88f7f0ae43df81cc9abf2fac51c80729abb00240394d5b95fa1cf26acc56f0e49355e04f8d269aab1bdc2cf84e10ade14445c587248753084c10c83a88117) (q (ReplayFast.packedGroup 6 0x2492762c44b0a0a12ec0358e1d0a45321e3568ec51586321c2cb82f30a0a3b7472883eb1d993b7674983690c6a18dc5f2873f1db722f4768cb1f1da13b660088ed79bd62692768c961134223cc4ca8c2113453b165618ec505e63ac428283db04163b36006863f0092349a762cac30c6a082c758475396a62b0c1b486231d9a1d4c7628397006e095412882471d661b442cb85b1087e2d947688e609b6b36d44874ed5935e24b448a89871356237c3448ed3957a2b643a24ed19d761882767c2e710fd3b365a98ac31d8a0e5c01b8255048e13643a786d09d9710dc1f58ec98a463b1e024800c9d8b2d4c740c74f13f5106e290851f0072026420d800c96a704a4561818b06d20e4c1c7803704aa0944759859716a63a042d88ebb0c422d8c74a8ec38a0a27b4225806b013d3b06035800c9d7710dc7534e81806e1d542e28e811d763afe3208ebd85ee1c1a75dc43707d6148c75cc09900193a063aa85970a0a1c1c51e8bef0c6e014416889a51d6a2294371893b1aee24325a9c12915860e4c7598597006e0e3c1b48623165e16c431d8e80965f165c2e285050c7618f4317805114b2148c03d80931d6e26bc4ab89ab11f6267446f896907e20b9429d8b2f16a53ade7528eb59276253c479899511ae3a6674c8cd2958700d45614eb3825200dc0198b3f1d63156402585049d5b397c7424ea787b2108a74ec9af0d1226aa74bc9a31a2b258449289a1133e25fc68a88d689b310fc24184d89ccf061c11644978c6e125a3cac5b300711b1e29a897c8aaf06643ca41298e321c443638ea31d3a0d8473381290aae225401c84b70c7618d43514e678d8e0d841b4855902620e5c1c98e970c7618d473380389d2f1b1c1b0855902620e4c1cb818b0b2e3a741f083f90072009c2dd8e970ab216ec2d989a5096a0bcc1b48e6713f618dc31083b5075a00640c282c5018e0a9471c8e3b05de2cc637086f716613a5e1b486231d0318bc74043af880a37ea07dc3b1075d012e02580fa9d130a2427087648d8f094412a80331d3a0da438886211d4e3a241c386c6875f0ebc2f946c79d1a188c74b85971d1e0c1c3638ea99c761cfc45c88a9134a22947324e9786c2188c2ac88950c7e3a3a744c38f1d3a094412a86210e2238ec75183611d5218fc75685971d2e16c45b18e889d5f22943934e97806600dc74b85230b893ab62ac851f16c63aac2f585ed0e0203e402682ca9d571d544d28a3d19653aa63118711071e3a7412882550c4200cc1b083690c82225417b85590596165c74b85b11d013a9e3888e3b1d3a094412a8621048e00cc01b8ea306c2062c1b4863b0c7a1b441fc88950e9e1d34380802706c615641c782cb030a165c2e282a501263a9439f8011117624cc4978943127223fc464883716693a9637a899e912b0fd41fc800911293a8e21f848307f13a8607c85ec86c7009401383629d3b10dc1ec83f483171c640c54e95934a22946f5873f117222a43938dc5929e0cf44864207830208b20c5c2071586062c01c4d1581023712561c1310252156438a8b3e83171c540198d15040e001c3118b3f1d2a062c21b8ac30c7e18ec388859706d23a745b1873f117a2c7c4d28e55134623cc74788a50d720e1c74fc267129d3a761b485b10a463a3c74bc387058239a63aa870695872b0c2ac418b9d2a081c59f80331a2a002c00383f3084a0094013848301be15647348597048e095401983690c463a042cb8711000e16c42828523031618f40bf807301262434746873f117222a449d89a31342269432c8d6c831705c438886230c82062c368806f05461d3c04e8e971276267c74dc94f1342265447988d707e23a6660686029d2f25a44d789ab11f6255c4ce88df07e214ec1728143001e360c45d4e9584aa3a5421b8bc29d2b081c59f825104aa00cc00580070c460fcc01280271cd2037c2ac87111786108c2d8851d0c5e18dc0c589ed1d223a4e45289a49d2324ec4d18925134226544b0867f1a01345638c8d149d1f23cc4cf89a1124a0fc4743cad7183d3a1639f873d1c921a047254d15840e3a1c21b800b07ee0d8474280251cd2009c00380df0ab21c5468a4e8986d20e1c39f88b9115224ec4d089a5129e268c1968b929a2b165c01c8255000e188c5e18e89071e18fc0c582ff14721d441d685c5054e01d468a8e8d8dea1be44934e8b8ea61b4268ac9a111e6267c68a8ab09d1309545e183871d121c4471d85970c7628f43aa85b116c624ec4d089a5129e268c32c8da29d1318fc0c54e3b9c762692743c00b07e939a67348e85826204a42ac4e6980722904126816e840f1c647348e85088210dc1f78715006a00dc1cb820707252b0e07d8504840f00dc01a80070e22141407d8ac31bbe3a1c2dd85b316c6081c73e4e878a0a377c388851f16c6081c3568e7d934a32ce6f582ef802224ea103c007034a0bbc165820702fa32cc04f4ddf9ce201c40c0802895872b0c6ef84af0ab103ee07d80de9b93243c483890b1226372473e453d8a7a147a103c16f040e0792742c0350e3200dc1cb800b000e0fcc012847f01be156438a85970b76377c1b486231d013a0e4d78ab113553a065b18e6094bb0a0c52e4e7f80160fca73ec90f120e24444de89029cf7031406380ff00ed39e62fa860a9cef265c49e8951121e332c46c4e7592ee13844c24e7392ea) (ReplayFast.packedGroup 6 0x6346a9847f1eae0a942cb8b63064a1c544d28e451d5e229c50287e29def38ec3aa8a3d0e2a3c047478ef717763d1a7bec3f50c6a18fc061862307ee3de438a8f7b9e0e3a3a7bcc02705da1fe46058d5306c60a927bbcad3128626ac4d888fb122a24b478481990d02270c16a8ada9eeb3764489890f11c2231447e81990d020b741bb8adb13853dc665c8f710ab138a62d8811e894715642f584a3167d124e7468e291bb20eac489890f11c2240424988fc9c53239449e894111fe24bc49f86811c5138ce59f8555006a128c7194f739d963dc62de85bb097610942914f6f89b600d42538eb09edb2ac47a24f6b8e020be44084ecb9d96148246ec9a311e6253c46e8924982725c44ca856f134910b63638931128624e449e8933128210b449a46c79826256c363896a9e473c8c4b94f699e52261a791cf2313550aae15582a5060a01d26d0cda10f893d9e3e28a7116393d963408b1c968b06645a24f638e520eac47f8b21125d3d861d58f3311fd3d7e04780389ebb303458e4c7999a631e439d4f5b963a2402780cee115ae3c027acc93f135e26644a988f70c06236a7abcc251a653d5616380bb059d2b2e4d7898313322b2c4ba4f538e7e3bf43448f449ea312c42124c4d8cb21ae25dccbb9189a24fa7a7c5b11cd517be6dd85ee9e9b250405589129e9724fc05589109e93165c2ac404d809a0032789c93f127224f478989349e8f250c49c856f12653d1649e836f12a13d060978f409e870dc44974f41824e156279fcf1f0e753136564894095772aec58e8c4d127131e663c89549e7b265c52f895e9e77260441e88d89e73260c41e88da9e6f1af410986b6885b131c2028acb141610b279ac9351e522c22799c33d125d3cc649a891f12920dac1e74f2f92362a6c4934f2d81022352795c97312d625bc5af89589a0b04146824f2992fa15bc4b54f259e4a2472793c6b91d3f3a7c479435b81060d6a792c36b128d3c8e2b789969e4324ec4e189249e3f3c74340892b1766250278ec93d1766249a78dc17d02dd3c660c182a49e2f16c428f416383ba2a3402481629e2b35b448544d983ba0ba416381d7034a003402484d89d4312bc59f4bc3801a2f0c75087958b6a1e526cec92f06e2245a103c07100d60d4c014820700192aee4a48abb12992b4e5698d9c9e27167c5584f119306266477e8a489e1f0ddc48e4f0d8b7616f4785c89b0ba13c264a1837712593c1e4928f0586ee24ea639c0c9112231cc0624f03887e17aa780c943135626bc49686891385047e2ac85ed023e3ac2638cc7112753bfe4a1836f12ad3bf649f836f12a53bee2be8a869df30dac4a74eed928626744ab89151996237a775cd9512153b5676a86810cfe269a76ac9a90d1226b2756cae11289030e38c80c29d570bfc1534e678b6612da640cc810a3d391e31d83f29aaf261c48a892d157a237a670c12d00712e3649c891711ca23fc498893d126a23240cc859f0a5e2e32626cbab126916062c080288da324cc05589048b0f0aac15282eb00e90e5e01a839689b30ba415443b5926a020446443b385d60aa2061c71501850ec60088cb312850eae199832d12010946027800c81f724ec3e2894e818703ec2a880fb1dda379c2c285010afa121c668851f01860fac31d863f0c6a2d8c73e825105fe0d4c4488277855a06040064251871e045e3aa8a3c8187030c07d848719a23bb428f85851bce14042be83690c460fcc005811704a209dc5b18eac84ef082431b8277187a125a13bc9fb1d9e0ecc1d68e6684a30e4c1c78755006a1c1c35382bf05ee18843204117841218f43178ce116c6045c13b874f0e0e28e41d58e66822f0e4c1c7812d13da39f2061c0fb090e334477685870a3e16146f385010afa156c1b4803700660954128824709b20ec4004800b07d618845b180c3022e3a4c3208e471dd637ac0c18c4c822f1d3c08b40c3871e055406186410eaa3af2061c63d0da2006438080c31aad0ec607d8eed0afa121c668851f1bce16141b483f3088218ec31f86351d560e3c1d88beb14723b521d8c38f048e09340198369075a0ed41d8822d01423b540c0889100193b565b18cb3133a261c2cf8ed49d572d8c1c38eaa872f00dc1cb4ef79dce200c77ac93b124a253c4d18ef39ae623ca773ce931dcd3bb63888eec9de31d2c4fd4eef8e962faa776c0fb090e0fe42ad863b0c6a3a944d28e931c760da4775c725114e2814774ce550e793b9e4548725134903ee38a80fa9dcb2b5c1f84ee38a0a01242914e7585ce1e9c1524c879cea13846434ee1935e24b44d58c1f11f53a26394856f12ea2e4c4bb4e6d9cda25e437889149cdb1bbc37689048ecb1d9474489068ecb2b4c055893f1cda245c49e88e50eca2502744c91311fe23f4488890511c23a244874e278506389a694c93d1a52239226fc4df096d3b7e4a180ab12293b7649e868112813b2e6cb855888ff39c4173847f0552012c2ac43cf923e0f3c4764eb39336265c4cc89230aae23c2748c9351bb2241a643c65913052d4e63288de95872b5c3524753929225144a889bd12a9062e14183270639030e06182c1019104a637a89aa81f71c6438881291586062c5a98753190e0e5c61e803704a23acc74885b11d761d443108707060e03ec21f86409d232b0c6438397006e17142828ecb1d26188c7484ecd8df2))))) (q (q (q (ReplayFast.packedGroup 6 0x2cbc1b28f4b1e9b18dc72f8c809e971d547a48641092e2fbc5d88be5144a39f21b2cb2f1dc22cbc7a486230c82125c17982c906ca112c748ced71c7e250c4c386f7002138fe76b8e9317ca00447488f4b1e9a24c471f89389e9312d435347538ea6254a793c2f71b213c4e491856f12393b8631b83bc9ccb0f6400584970c46320445d88b910d222a47708e931c76399275bcc81086e2d9477b4c8196c637ba5d3c8b9115226944d189a1121a34544a745e58e221792326c35305fe19340c282a4965f16f464045e59d161c642f2863b0c7a18bc0058009174e2cbc71d83f9004a009c1b181850556398675282ee965f030c745800b07b61c542f28719174e18bc31e863b0b2e0f64311811f1cc21fe451281b91e8200dc6388b2e9cc33b5c73085231e22024c75b4f11928604a40084e6196c63c4a5d3c62f0c7a1d3c5d34e538c463dea5d3c5970c462e9a26cced709b12e9e38389fb05fe3a3438a8ed7002224fc49e88e51ca6245a364ce370e5117963888e8b0e2a030c38c862f0b622d8c3a685b50c76165c00486230d9217946af83f9004a1c1c5d38f6b1e0e39825d3c14f181627ec5d34d5f8012141438380ff1abe02f40a846c98b621d342cb86c91d4617ca5d3cad3174d1b263178b630e9a14142f986c91e2218bc31d86231e27397c77d4f119a0a357a786cf0312b614e44684f038a5614b44664f0197d2235a5d3cba71dfb25844b8853911ad2e9e71d8e41075f25844b8897f075e267a5a3c9af12a6266446d8911168e3bf45d3434d869a17b277ccef912753bee7a9873a9def1cfc7478ac91a953ad64a78a6d12493a562708a9a9d1f254c53689289d171c640344e67898e265272ec92515c623ca728ced71c673b547148ea50e7538a645c88a91d5e26926f7ced50e753776494837112a52e0e564867f170536fe25884b50c41365e100816e9aa73b5457d4d4b9bba24aa694c95106e2249a68ac33d17252e36492894f06e23a3a2e0c3491cad0d8648e86ed125901a63888068823f31c4747406981860d84034811f0c6a18bc31b820b07e6009424385c10a0a2a1c5c685559dae3b342aa4b8d85e60b2416381b31d8d2a1e2828ed70eaa0bbc37c892517de01cc65c8be50ab216f42dd8dbe8b8318d410583f3004a121c31786370c46141403587151d26170476585bd0b7600342cb803903621fe446ecedb1d9a2ee22e8cc211341170638a8e93132a268c4b0897f1c7e26821b2cf41013d081e4d28e4d1d69047e03483610186188c08f863b0c7a391c1058025090e081c76b850506ca1d3c4fd8beb1d1a3dc426cc01117190d9628287151dae0d9476585bb0b2e10942918ee300e6024c7468bbd002222ec4348d2886cb1c5476b836516c63b5c0088e5d127224bc48b8d4b12690d965b1871506ca3d540c680111e250d960398cb9000e01242ac82cf037209de01b85c0840f18ec723863d1656121c013802504160d8c594850500d6081c76585bd0b761094291809d05da3c32103c7150c46081c51e816396c6058a103cb630e2a188c38082a51aa61fe40b1cef715763c445de86891c95047e03483610186047c10583f3004a121c103836504ee190418385050e2a058c1de8f711d9616f42dd8039084a09bc29180b7816e0efa1dece4d1ca109de3aa86410a0a1c1c17b830b1ee232e47a4843e840f082c1f98025090e1904282844b0e2a13647b989a312fe38f468a411f80d2030c31f811f040e3b5c1d88b631d1a39ac1798f0c840f047c1b083ef0c7e0bfc1a98891040e140413b8de6840f047c1b083ef06a60bfc282807100520a9410f8221040d047e31f8069023e3b5c543411f80d218fc3aa8a3d134a174408f83bd0ba33a343aa8a771d690ef672588dd1275047e2cb8e6a80d30d8406186231df601a431a862f0c6e082c1f980250906047c71485b30b6a3aec01c83bd1dae2f0c35685d097873b5c3178637086e17465b28555927602ac48644379ed633aa1dec8130e2a047c2cb8e931c523de40358c0b16ca2f0c33d8bb5117a2c7c79389a280d30d844098efb0c4601a431d8e470e9a082c01284830bd617cc71485970e2a2d8c38380bd10221ab41de8e8b0cf6397445d8f070e8901a61b088131df601a410583f30c82120c08f8e290b2e10dc21f875109270c1c383443f8e2a2d8c6388e94886f01ac605800d06c637ba034cefb087e18fc21b8f01086e18fc21f836110263bec061849300da01a407f85f30bda1c042d985b50b6200e45b1800d035e0fda249c63f086e3b5c21f836110263bec06186230e2a365c4cf85551c661bd478185ed0e0202dc16484931eed10de6058361102601ac0388efb089618fc21f84370186188c40887011e2e2d8c38a86a31daa38cc733811f0b2e16d439d85d11def22ec4348f7f1a510d8671d83f50c7e18d477b8361150f3a941d843619dee0fd431a863f0c763a8c54383611e033d3c3a88b630be6053c35683f795a63ddc7ba893a86c33bdc1fa86350c7e18ec1fb802506c23a8c5438e3b01861c546cbc6231b2e124c7804d978c463dac38a82c7059206346cb85590b2e3c345b18f4b1eda3a5277bc3f50c6a18fc31d83f7150e030c3118f7d004e38ec77b847f0e2a3a4c7808ed51eae39927bfc92506ee3a3a7abc8ad114e21a45028925138634a223fc2ff06c238ec51287f91e82) (ReplayFast.packedGroup 6 0x2cda287c0090139128e251850f133d128e2be815f0a0a302c2818cb90945143e31e863b0c4627ec78380c2857b3c3c49940c38a1a2d8c7208e3b0ca6030c474896512b224c448d84e11a5e307a061ca5f10ce21bc43587ef117a1d1406184e11bf6212a061c933123a030c14482bd0a1e1df2329c50d16c6383471686530d12138420288f71b5a24a2716c68912c9383634489749bf724ec14489248f4f1e9c78c4dad8512325c6e3485185120cb469c836b10a1367e4a3890115ca232a6afc4af08d1352e4d4895512562d1447c49eb89c225fa118c36b17b504361d183a5046204344f54d419246247447e8c43118d2ede2fa8bb69a6f048c09680c69a032d144ee8dc697eb24cc0618bd112392f0e4b0899f12e23a544bf4ba79c6e03ea417c3ab0e4d11fe4b4847f105d2d364be8987126a1fd44a44b31957e0fc2597c4e116492a8e551875c964b2fb45ff4223844e088c0f24af1986e35ec61285bb0b7a2902115c22b1bcd2b2e1a78de6953f26cc2258e2d1cad2a1e4d889571eca250a080c0ff02020a9a34cc8c911961f1446f43c585061e120a6c2730d3205321c2c7ef05750d2e1a58385078929ce49c82831215118626a8460869f0d3c78c4a13927a1f144a8482f92621f144a2466b905e26e4265813b0bb11186335804b08c115fe173841508223214785448d8b4616944dc875d0aea0d0439444618cd611842bf848c84c3098469b493f868a35020b5c21f02d5237604c8411001920c64968d0113391d9664282c88d4733944784653927a1a2449f464d935a266460c86b68bcb3d6c47f45d19282270c495458790e622f2189c8a90f020c4c5c944cd865a3832239c08d001910be2fb8608866b1d8c41883348223046c088433786660a0c18d4111822202ca19ac42f086211cc2664313866a0cdc189865317e9160639f873b1a961a0469444d9963e2d3223fc47f12d1125e5c58b2088ff25642b7895e887f066460f828113ba3072216ca730e790efe2bf8580869b15f4281420791e2266460f892280d303c44d7404b8c46012c243834d00d218d43178637077e33441f985010b0a15f428f800b0e2a1c64103842d1d2110de37b8e7c885b0bfc43f42078e321c541038ed71c7e2e9c4ce89871dfe2922103c75514ee2f9410343af9da222ba034c711069a01a4025848707f239ac31f83af0e321c542ad8e3b16c610b477388b91bde39343568c0b0ec910b676a8ee7117231c439e43bd91da26044c1891f033239e20b1c96f098e2562061c8eb03322472034c04b0afa0d3424380c319a2147c38a871900d20fac1de40c3809615f42c28501069a121c311863b0c7a391c668800b0a3e1c5438c842d018621fc1768162885b2d8c3a789fb17d62cac26c43db917222a407d43bf8c6a0fe207ec6fb01f90ebe31d83f8869b15440254311890e0fe2155ce8d11f226a449581991c89077647989610ba2265207ecaf1080a2c9207ccadf1345037e59d82ee805b23ec4a1891517ca00b206cc3c50e020efa061cb631cf902de49888e912c6246c5a2894480eb093c12586208097030c745800900160f6c1ec87150e2201d42ac8719016e036406f8e3b01f218fc31a8e6b0d462d8c1d88e4d009600cc2c340f9912a00d40198f41134a1a9c50980f90c6e077472682aa81f3188c3208e3f144a125a06fc0f91d4617b206cc0b707b6002c38c800901f20f641f5851f07da0c4477080d88097037c02580fd0046340a06cc5590c823ac401a803301b23d043538497059228941798a8686233dbc2f640b787b6002c38c85590c7618f431780b7112a00cc7a081b9059e188c31e862f1ef50616363894312d226ac4c3899d125a25e4202859f051237ea05bc62f0c7a0f6c00587190ab2002407c83d90c46147c1f6834d016e3ac40198f4103720b3c0b140b78c7a1d3c5f5864d1972141203ac7190bca165c745871507b2002c00480c30c460c4401b8033016e0ebc2e28e3b030a18fc31a85231c663dec049842d147a1d54179847f004601d443f442d87623c4437a893d0666243a0c2c3f9030a18dc79382ab9d1a3c1c7544185804e009471d8641030a10dc1b182ab0aaa2e9c0da86210cf610b221bce931b3e23721d7c0b70622165c00580090b6210dc31f86350b622d8c7208e3b0b2e188c1d78b8d133e3b5464088bb174e21a454f87f8875f1d444fd83ae886f3a8c31183f91e9a009c3208185004a10dc1b182ab178510de6cf83af981615521b2c2ff054902de1888033006e165c1ec800b00120fac1f683650b8a141429183af0c6e10dc3aa80b7064a0d4c72844378e0e301417b809c816f00cc1838dad04de02dc04e43af806619041d781b519d618843fc82f30cf63b5c5d3842d98e21d021d7cec50aa90d96188803707d60fb426d80330b2e00242d8850506ca1c043a883af0c6e10fc2258e071d2d0ebe2d885970c820ebc0388eb7086e23043b68ef513490ebe2d885971dae2f0c5d3806d17620b245b28bb886cb357c2f943118b2e0f8431187951e920d945978e3b0b0e18fc31b86c71c822d8c719842d1d520c441d745878c46269400580091cca161c31a81b916c61fe465945879c760f844d28e9307f21b1c71f8025004e2cc40c285871db60c9439388ad106e2b2c56489a2965f16ec2de803886cb1e542cb83d907b6002c004862307d6)) (q (ReplayFast.packedGroup 6 0x31fa5d1c3991d4516162c28502820f140408346838eba1dcc4dc86830eb11a2e14186f10ade2e8c58446838d06066c305419f8d16067c73c4b7d92be25144818ccd11992d1e1b78b1d18a2062a598cf3b124d237629088dd0a3d17464d48ed50ba127c638889f094e72df44b5487393ba307a2f2c7c504762e4222ccc6503f224cc4b78947119e25d41d583c586de050c598437986f218a431288f886f3259c31388e883f339b463286f503f224e453988d483f31bd42b78f63115a22bc45388b1116620dc4398a0510ba1db463e8efb168e16942fa86890bca07e44978b35119107e6502873d078a0de427289b91056322c0fc84589deb189c4784ee79612293c5674ee19a7e1dca76dc9c312453b464b78905123a0af44678a7915b22af24c8c36f065a201445688bb074634e439e82590cae264275bc36f1d6d3a8e72582db11893a1e185870494e729cc1d5894d1d0e242a64bc8d5119623442b78c9694633c9448e8947119e0b6c4b7896b128e247446787f5146208c24f8c9a513e202e450d8ea3127638ec4cf894f0aa61bd46d58715114939ae14482d31cd51c363a8870c9d8b0bb43824eb7865a0a0c732423185120b6c1184ea987f612e42214ea393e21d3405c87029d2f04840a84e918fd203c2745c74d0e093a1e1b78e649c970b4c16b88ca808731b4021831c9bf7251c7928dfb1239391663488c898cb24f44b9899712a2243c72588d897eb1bec4bf4a13851224643fa88c693d722b43c389eb12e127c671d89f11d160ec45fa8a1318c92fd64d28e3b0762265449d8bf51c8a26f25fac2d11c760bb418183051d1a3a1c5fa43b185fe0c1c1798e8d07612cbe4c38e4f165d3a2e05c870894270b444d58f231e8a284c71988a9186e0c147468ad31912249a743c56f129e1f1445688b30fd21db45c888c7168a230a73ac78701e131965b18c649cd703c43f48aae9ccb0b8402e80e581ca03c2632cf2318c9328e2708cd317db2fb445c49f1933e27c438a8ca293e339944f8830705e63a3473e49f1817227c2732c0b913e53946185870883e7050c5dd880510b222ec0f983a718fa17741bd8b6906520cac11a84c1139d276637489d9054d392e1418c689c8f241c48a8c971201391618588309c7f293c59a4b5392ae3bfc5a94e33927a26ac4cb89511e8a2364509823b0fe92fd64bc8f2511d6233c4a38bf51462180a58cc289163137ee16d87f4992f167c6d04c65927a26ac7258da112a1304e008893c96ef18a447940b98e2202e25aac0991a4d20c64a7893b121a25c44ca88d706de31923ebcc0d199908f611e84f889b31d2451e40b98172267a251c2d505c6231a13acce311fd047e64b8a5e817313643eb8521023e3b5c25180b90c7e39ac5aa8507076201247468c371c4502e626c87d70a3e0fec290811f1dae128c31186410e2a19cc7208e9300960d3428185070ab6379c02880491c4630dc1858c0501722b4c7468755121a09d45bb8943136225a43d3883096ef24ec3928333115a1f74434829d16ee18325aac34d00961c543394b278096140a26cc4d90946188c3eb851f0e2a0fec7208e8d127624942a9837716a91f5e6fd863f023e3b5c25187150fad136626c811f1dae128c38a8e930d5a269449d8b27105d1f5e4d2893b16c63a4c76a89a1134625843eb897e89b3128c08f8ed71bf618fc38a8c1309b137ee251811f137b1bd476b8edf127622466ec890c89b33a4c4d28725115e268c4b0899509b226823d3c6811361154e34089a287ef250c4bc899d11be255c48a8eff18c90c4e74683f6823f047c181831309461c54339804b069a140c38385831bce1e9c3aa411f8626128c44886230e2a19cc02585030a0e01ac08f82ff0b06047c1a98de71c823a342a982a5030200341ef83fb1daa182443588bd1e41224618984a305da1c54339804b069a26f46f989b30a06141c51e88910b061d546ef8d271bf6027c2bf851e9bf700cc1c48b9383721fe24dec7150ce6012c1a686410a0628f42c18de70eaa060c73a45d1935a23e44958e870ba11f5e2fa89bd10ce21ac4548781117a2e4c3eb865098e729c46ac4313934a0c4c71d84a31276268c4b886f50d0231cc31f89610e2a3a4c4d08dab110e253c6d6cc0b132931ce25186230c821c542908e931efe147c6d5809b0afe253a579cec710fd0c4e4d28c731c76128c31187151c823a4c5b1893b134625c44d0897f1caa13846d5894f0ea236b431f89611cb614ac2028867005e2bcc1898b569b5b188c51e8f7e8ceb19d43924c7398e62692697c17100a20aa2639c4a30e2a38ec5c3c9a31342265471b897f170e35fa251c71509452b0e037830518e50e165ac808105ba0e144234a699c6e253c7268da08d8b1bd42028a688947267c251874f0c76188c56189610d8a10144bf4ac38a3e0fec362c9a115861b12251c99f094618f4311893b0dea3dfc51e8ed89947269471d8ba7164f229c50286c5934231c41f8465392e225843638e4112fe39547268b268947128c2be85eb0a061b1402544a3933e128c31d86230ca634bc28f8a3d07f61c1c16889a51342253c4868c710d4a21a46514d2f92c22d8c4b88e3b1c8225fc72a8e5b18e21384202886716ae212a329c63d0c46047a251c99f13f6128c31e862312fe302c28f870715a60fec1688e41124a24ec4798e5506ee) (ReplayFast.packedGroup 6 0x109c3888e3b16c6165c27080c31cf220fc42388410fde22ec492828906ee212c3a285f70bf2181434886931b62021404189ba81871c4417f875113e216cc2da891b00720ddc74582730c4618f4061814d08c20d4c1e4447588ea24ea213c63b084d1716372851b0c0e36c2213c74d09ae1c2c68e842688eb267c486871112fe11d471d89f116c6165c2e289a518f222e4454894f065a194e38a8eae8b8b25c44f88b630b6616d42cb874d0b8a3b1431d87a68b8b38ec5dd84e10e7e061445d8919007224b44208da31cf2195c2e2891a830b0a245f140af82860b6c11887e5015d004e009818508eb1c547204185933e1c440c289a512e21c445b189f10b2e265438a8def1d2631ca0c2c93b0e9e061414f86230c761c54329418592fe1c444f88e3b12e22d8c2cb84e1030a25c437684e116c6265449282890fa61e143c3876b114e11d20c2c99d125a06142948aa915da237a009c93b00261b7c36c89f10b2e1c444b889a5129e26542b78da08027267c009893a84f3210464740138086004c4b8414f86062dea0a4c8d7124a20f456a823081432824454884b1616276203bc1430f59004e4f8871104ee2d3c5b180770026289403d80a1130e267477f8d7d1b1102865b186ed0da5004e2cb8149029e004c0508957125a23ec5b38ad9168902865dd86ed01421bb44f584e10f0e398a0a7cbbb029e261c4ce896909c21b120a7c6ed13d609e4050c2890141052671c8149130e255c4968b1911bd052671c86ed192e27ac2708aa9014324647898da080ef242c48a8e6d0ade391a021c9f10292053c49d85b30b6a165c021899f0e221b9c4b880a100ee15e6372897f134625842958b1a80ef0a4403b89a512fe258446b83331cf220fc3ed801b19fa23ca050c75116c60a440508577112226922bbc30716f5010e38886e70db22d8c2d985b50b92165c29f80430daa00e44a889ab045e3d146d08da30e7e15dc2bc88b911521fcc63683370ef61f440d146d58a7e165c2e48b6300861b543d3cc7112fe258439f89f51cf11b5629f85970b922d8c02186d518f222ec45c87dd11521fcc2fc85f70dce1b6414889a518e2253c44b8333127e31b42bb80568dab1d3431d870b05a21b9c36c89a5129e3a8c4c888930fd200f601e8c1c829f267c49d8711029d1396141821a84f313843e9884b0faa22e473c8278829f27c40a78148814301dc31d80a0829f0a442da85b30b2e13944b887511cda2d8c0a787a70f6a29a44bf8b6309c21b542958b2512cd29a675b80aa8f6b2d8c055863f12fe3c0c36a47a78ea22d8c50f80aa8dab0a0c2708b3d164a390a0a7c29109ca25c4736828316c601dc4bf84e10fa61f5473c814f09cf18ec4b0414f81422d8c2708f030fa61f545e140a189ae33f4046c015084d01de3a8870d029e0c24576863d0032028406480c7011a00e403b8273070e3412272c2911cda0a0c5b185c90a7e010c36a8949130e36841b783270aee15e466988bb11721f743c388a90fe6139c27284f718da0c6c14e877702ba1d7a36ac4e105062d8c1488ca30fa61e1442587d5114e22e473c882f0072195c13c8bed0b8b1d3431d84d70da909e666989448437253c10d88d680870a447368283128e25e41938da106de368c669847b117222a43f98042829327c40a4899f0e2224ec36c86df0f4e09e42cb85c5130a261c3408afb1e69171636f86d9052200444b885970f6a004c2e24279852229a431d8279002129a638885970b8b1b1c4d28e3717860ccc5c5872884f31d3c1838279173e17140988b8e8f6b269471b8ee711ad1e9e49d86df0db21c44369ca69134905260a4899e8d1722e4669414993e21ed44bf893b12e205242cb8b630e22138437886d30d162c944cd46d38f4e2cba0a4cb6312760a440a486d295db0c2462d414986121c44736874f002209e431e8b9f0b8a04c40a446d385221c44736874f0b2e38e45c08bf512fa261c7b48f3515ee004445384b904f218f45028aed0da52fd64ca89a50d1713843454b819cda1d3c4b58ed11a5600423dacbf5127627c43da89710b2e25fc37884e117d9004e009863f179a1714097812517012fb65f68c7896a70b8446347b5927627c44b886f10f6a165c148801116a638ac651c6f112ae328c4c34b538e222d4c4ce4e2b8e8e35d631e8e868f6b1ed449d49eb8e3a3da46d089488f6b0a0c37789eb174d0f1e3788d7480af1bc43b987770eb21ed402b8299053a0b7c0bc414982920f1a592c681164907ce1cc81f28eeb0cf473244758a5211d2347c68f0ee9355637c8e6a96ab1bb46aa4557800e2d521aac6270aad0c061808e2a86a3138c1aa424386a2090a75bc63f1d0d10ae378842a9ccb1bb47324b2f8de22cba644c6f9191139ae1b88e6a9d471bbc75b4e959d1a3dd208fc6fb023d3a167468f769a032d8c7424b1b8dee2c6a4ecc6dd13b10e1637f8384950f1bd454346c58a5e1b121dece3507792f8637b8be0805f1bdc01741458dea0512627c6fd1a0110fe16f843e95631bd4558456d8a5215b22f3c6ff189d086e378821a829b179c0a64ae38dfa2b8a49fc6ef127d155e37e8556990f13cc6434a5f8df6297a6e3c6fd1b8d36e63768db89aef0a0c6bb4aaf85022aba578c2eb15e12de637a8b789cf314ac74a4b458dfa2d126f2c4e31c49322e2978de497f31be45fc4c51836a))) (q (q (ReplayFast.packedGroup 6 0x12ae25784ab0c312dce30d84b30c392d4e02e88d6968b2e8c5a94043808600e259ace2d12c527c63a68d7480870bdc4f540138026010c2d8871913e11c361e388d6811b1d442bb870d01192cbe2fa8650964b189c5664b198e922692585c4e11989225e44b896095cb25845c6889796ee267a369c73f14e21c9a2ddc445124911d604088ca869718f4061c74d0e05010e0098719008611d448680c3127509ae135834a88fb30143208702878f0a041e34385880a06641c2444586e2253a208ced50e790ec614082d3003906be74986d3134504a644b893a8027004c38c89f10b7a16ec2cb80450e2a2b946fb871112e200e44ca8e930ce638ec1d88ba90e12188c02581291632155c1c38015035e0034208844508fa0f7a572c7150e320114592871119fa2b945858e5313e52b960228b2500261d3c5f5871913e216f42dd82f315c92c2e7468e3b05dd2bbe16b86de95cb00e4139838716e504a674681290ade354c3924129935623ec496819902512b6e7068972959f0b5c5724aaf8cda2492094c1291d051dae04982f90ed63092138c271035207aa4c4c19911cd21de49c894d12462d1447840df9286255c47d8b45125901160228e8d0e221c644f885971c7619a45da4045808a037c38880130e3227c42cb81f90e2a38ec578887713121bd477d498992a223d446c8f2305ca38ca43bce3b0cd322e44548ba7134907e631e8a0681bf1c644f88597008a037c3888e8d1cda07e415e8f111826004413a8acf11ca245c6508bbc857b18f472841f99cda3a341fb8669177a22e446088a90eda3d8c2b782bc81bf1c644f88597008a004c59d871501be116478881f9174e2c64632898904e9116631e8ca681bf1c6402288771d4a037a0fcc7191cda3c44009853f00322c2c0fc877515b507e60fc8459128e233c1708904931322b44538837140a26245bc89751332236c59a8952928315bc4a0406580ca00324dec56f13792aa62b788fd137a231a364ce3b0d912a864548c88928325044a749bd9c7e2c824a0cb21121921de3a38d2a89bb1374694873e8eeb1dd44ac853711991dd629a853b119d19a64b7894d133a248c46a890b06e20a043ba44dd96f23a3a022c045137a19a4746871913e2165c08688bb11821fa43b68941154a21da223c449088e120c26e4877932e25447a288f51be22362334c877002601144de8e8d0e3227c42cb810d11761fa433483050e122a844a0cd4b12812a8608688c10eda22ec3f48aa1154b221c49d4aa192a23d1447a8927127a0b641338bf9074e01ec09a8523087a031a443c94f124a2d144794877808a26f438c86410cd21d0e18287088cd33a3406f40458e3201145178607884e20c21d0c2b717f23d0a15ec2bd128e233c4828ccb1265043678f8b671b3a1d0a022c10d0a7e1c644f88597137a01144b88e3b132a3a342c088b9115211fc29a83a0808b1d54746830b14ee1c2c4ca86070c46190c02243a1933e154c4d183a111ad10be4a388cf05b62472086c9950e3204344f889bd0b2e10bc4a38977119e24740b189591266050c5d9853b10ed10be21789511e3a26a44b188d9028622fc29a84c71c2910be4d1868111ae14dc1d0c94f12c23c840a184c710ed043638c89f1137a3a342cb801306161c2408685b3124a3b5445d899f10d22a941fd852300f625c44ca894f13463b5474685b3117622fc42e88bd163e1fa449d8bf912c214d426383a1085d08462d988bb0fd206764928887129d043638e8e8d132a253c4cf89711346190c311868112762d9c45e88bf163e217449289610a6a131c625857116b63cdc61f8668808b253c59d899f13462b4c49d8b67117622e446087dd0fd221a43f9876d121a0dbc3408327168e0c6c4928aa1155e2bbc0ce82d302820114108810c937b1c6400987110eaa2aa45928a3d1cda3c4459789bd18c92cbe04982f91616148c21e870a964b1c445924aa98e221d545548b258e2a181a58cc09305f21c24585843d0a452bde57b89ec961b0bb4320870895b725bc48586f115b52b3e4a389010de22b3a585caf101260be42ab8e7a95ef29045124adb9272338c4cb4acf925e338c4a8437986f226a447a862b12c52aa617b8b7a8c0f181c4b84aa59c82188c304899e94d3267c55889a093d70e2c6c849d99dca1a924c8c2d305b22382443c371121a20261698aa48fa7176c5218b788f6b0a0446245b38b6634a42d98b791bb91e9e31f87028ed7290416546df95b61cf200ec01d0e511b562a98baa891b20dc567434186e22e7453689b9091a1d744598141068220222bcc529129e24944d28e4d0af2235a369c99f129e23cc4d289a10c4e099c33e8b6e8c1f0a343af46079346267c4ca89a512c2221c4d04605917621045e145c5933e268c4798627171916ce76a87428af313842b78b0c88c310146e340a18dda0282217c62519510016142800484bf131c12f86bc88131bec204842e807b0a04169803d06b504fe09f85d6873b22ec44488590bb61d0c1ce86bc884f18fc72840138e32004a13cc27910b10d6e140837105a639d20a6c2811249030e4f885b50b661ab42cb80c30072267c117871105fe25fc49289711c762d8c270814d0af206120a6c4e10ea215dc3858623030a2ecc2fc88bb11e6154c3f4884110d206642e2860f010a0d6a061c99f0d5a25c44bf89f10b66) (ReplayFast.packedGroup 6 0x141c24383f300120f645e7809d025e147a039c5b30b2e147c29080491c4601cc1ec802507e516ce2d987d9140a1c241838eb48b671c24183894f021a1c24168830700a22e5c76b890d002e30bc19e899d11be24b40a1828106e20a6c1d3817104b2079c0c68c1d0fd222ec2d94c2f829a0a625cbc801140a2e5c4808a6d11f92e5e0a68ed700a220143ee8801140a200c45487e907420a642d98957119624644a6807f0df21cfc39d868f0e2e37722d9c33d14da24b21d0cad3074220140ce87dd11fa246461789168743084437c8bb511761f740e18eff1dd9070e5698eeb05320cf4199892e821b3c4c397810c833b200450288050fd21be45da8c41074104360ce8e511e261c2417b8749021a070c00b82d1140e1d2c78385030a0a1c442d9873307b210841f98025004e01cc6b585970b8600cc13e81e7031a1c4c3878ad3111a22ec46087e90eda084437c8c1d056a0ddc497492b8fd21db4166c2cd0df20842446cef71d1e1be44958919122e19fc54a47338a46147c0978f0a8b6707542c2888d07e51616012802700e6001c0c4410d833a3944503870905ee3c4c3a4874b1e0e161429085970e2624ec48688d71d1a0434460876d1e3a253a108c21112450b3656982cc8b2304bc25d458580f606747288a070e120bdc1688f130e921d2c783870f0e263a345698ed50b0a163e5b48d9d0e79161645d88c10fd21db4166cd650742084647e88c71232333448b419d9e261d243a58f070c7e1c0431b858f060206740498c37136a15ec258889d0b0a2e5c2e18af50722077c166419d8c461d2c10885910a0615ec03d870f1d1a39040ce8ed50fd61fa443588bb0b66165c28f83fb0c1234a439e419d9d1a0672108ce8d0e961ccc291851f00f6165c38782109acb242c4a6892306e22022399c02719a21cca2c7cf130b1e1cce39785028b1f18dc78987010c7e15ec787858f1aca16443998f189acb3c4c3a5863f0e0218dc2bd809901363c5428f87490a0a01c46b283591e3f3c640144d6589120fb40258713001a170c6b28037169d3c561ec8a59001a00dc6b287130725163e31f86370af63c3c04c8f150a3e3344012858f00e6141278ac63f0e2218dc2bd8f0f01363c4c38086230e921d2c78385970b8600dc78a872f0a093c7666689949e2b026400b8073004a008c1f9827d001606240f2818d0e1e29a2789c7a70e061c1c602863706060bdc788cced1e1e15ee2bd85209e1f3c2c01a812f14b2147a785c4bb013a1414004858f07e53c1e31e8e058e8e1c0a676c5071c46012400485211ea2148a2b1c0810dfe14c467641c39a2e27e44df8049012e070c2e18bcd096a076c702413f8ac604fa781c971131615744ca4dff8152264c4ce855d12f110f621e801898c716dc6ff45fb8bf6199a2fec2850cce17f442540e5867a0392382c6370e09075e17c8b2917de01bc6b7870903ae078c16383b918c6032277ccb2900de1ccc1ac83ef0a15362e31b8d8a98c734dc6714851959a22d45b4481b923e24d44288948895731dc790440d895611a2043c763103613846318511010e000c20647bd9bc61ef427d4de389c613844bd47bd815215744c9436d84b60db41ff459d85fe2f22203c071060a378c064403183421ee43de875b006213ac2ce84070a213b9e5da8a711ec506fe19e86ef06e22c8407888b30fba1fa43b68297037e3072772c9171ada23f2768c94f099b13344794c578e3224ea107c66318ad015e193820f00ad3ade1d588fe9c8b24e472288fe958f18dc5634e8b83662b0438082c69d0f05b40db449d8eee1dcc3af849d01061f2a10fc21f04090996132865d0d7112763bf875901061272741cef9124939e60a188cc8ff7069c5b945a18b421fea12fccc304bd364631b8d90946324cc5188978967b0a2437f8b3c9ca718e47294e75932e25bc4af8e7912f9217e4d1899511ae23cc74f885f129d304e609890c827304e425f4c13924a3be460947b38f6626e2156c06f055911864d3898312ca118447b4e6d915203ec4d24e6b9e2a24e2732c4630071398e02587110ce5394e0d5861e9c8f05041d243dd87ba1862057c0af129d38fe4868d77127538ce16f88c287630cf41d841af9dae37140d74e2d82aa03fc08185048457112c037830504560c144d9804b0e110d3e181834e9c57368c37489fc815f265446b8925127602bc4bf4e1592a2232c4a4894511ce368c48c401d8dde0072706cda3080a1b945ac4da3880a1bec0cc82dd010235a46e34d918d4234626c5c1ad05ee36345b64d898e921c0a5f6cb73082e133c5f64d7d91fe24cc49789170bce23226a9c4ab07ba2dea6a5c637035a0bdc6e0861d13c22db25a4cb4910fd3416182887899c704040aa4cc59d3e0e8a654c74f053d329e0da861e99471fa44044c978d3a00e257ecafd0e7531ce4ab83711259319625884b50c31312e6e28728987f0924122861a8bc7178c381424f8496093c30d4c1392fe249455e88d697eb108428f4bed8892076c3844b6f9d3e2dba1b3c02506cd2f8e184887894832dec52089e10c35193e12a86a68b0f193c2c3873c88c710742314bc38e9628825ddc95b12be259c6bf89648af325c42bc8994973f38ec5cf414d829a24325cfcb8713492e3e30e861904a61a9a5c5c637035618725c0c3710dbd2dee30e8d8b0c312dde21189e50019)) (q (ReplayFast.packedGroup 6 0x2d3622589b3090e374a5a4c6fb19f108fe39d823f0e7d2c96317863701552c6e26385610ce915e61508578962b1d443854aeb864e086c4b84aa58fd22a920a4c97f129e052449d4a8985fe2842535c4890a05297e17682a6946b37c446b4a1591b226a44cb8a5b12c5284e20c8635137e111e5e684468bbb050c29d85dc8a4b1d0c1a88d7b0126077c21e8524941f166c669467d841e1d7219ac00f066909f633e8b24844b089413e421d843a079a4fec55d09c6283a4f3c7151cc5273637b8c990b4e30424a1c4e90b4e2c6a498ce2b0dca27f2057c59f015d245e0cc82d50502020470688ab95aa3582072c6ef06e20b4c14080e490fb18ec4e64815902a1c1a40cc3030c8d2056384863d0ea91fd628384870a0907062e4898711be14c40e0478f825e279c04f47618832186430e89bf04a61f82322c51d025e2dea207c55d09c629dc40b8775158e1aac54286010a1a258446b88f3098e166c0078c4510b2215c42d8855106e20844228b1f140a10cc218854707ca0f8c24c840f103220ac22d8c211592197436b875d00b613ea2fec2ff0ff228540d980488bf7166c57043618c8e0bb41b040c9860a101c0378341018a03243a58c0686a30c1457a8c250246338a149c935076a1fa445d8a4882a317ac2f8810302a103ce2c587af1a1e1cd2020c7510aed000e4548a0909c632fc39284f9043203cc23c87730ec200843c7881510fa01040018061052617f42fd884a8007000c1f340419412138c27c8479108a0f8c33385fd00c2010401f884b0c8a0d422feca0909f211e462f85fd0eb11ce660b88be8ac71a04312852f0982167c3728b1a898334c452f4341880e08ac4d9844b0183121c2c9408b8c8e0c14176806b0c5e27cc0458aab068203044bf894f11ae2494057c531015d0d0618282d10c02165c2cd859f137e1ce44bd88d10bca1c6449a41f38046164a060c64706060bb438e80c1011634741828caf15d626fc20c89f91a2e13440978ee30aa2170a045ccaf132a18bc4f9806b0c8e0bb40458719060a253c46b8961131624940a1853b03e509862b188d68117191c18182ed060a0b440358caf0c5e27cc74189951156229c45888b30fea281442e876d119224c4497891711ca14ec0a186f907fe09842ee808b0e7a08d42608340915701ac31789f301f51fd674188a7116622a4502876d1492284c3fa88d11912231a3face830e3a1fd45a68c8912311e4e1448c888da70f6c5da46c98b36264a03bc94f11ae01dc07d41c18382237a34ec6db0a2a235c04089248ce3003c2eb88590f36360c69780b48c07290c6a641c192ae0704496406b8c5e295403545bd8c0624ea23fc67b07f61862024c87f00922d22035c62f140e01aa0e0ce4f0ce229b2057c67114dd01ae2ad847f196a32bc31789f30c8e0b441828aab015e237c47d8957125a050c0e08a890a0a140c028806b00e2003468b869d12d2082c53e80390a76003c2de80b513261e5c34cca051a99070637c814306e2393c4c38d350a62020452488010f2e22ec1d380b30fd2070415d40af9556191c182862f13e632bc2b0869916ca02bc5ea892112f6234c4a58c2f0e7e14c4338c8bb0fd2210433840af8ab611fc55586990c8e0c1431789f3195e1414028871911ae25fc29880ae8d33156c23f8aab0ac2191c182862f15121414281806b00e2003468b820b14fa325c4c585bd8e3216f47654671970a275a337c00b17f919a61b886d28af31d1c39a8671146a19bc03885091cfe340a23fccaf01821c447814361996a03063178743195e27cc55580c11bfe0d8431789f3129e18bc3a188d70c5e1d0c45b8caf1bfe38ec492897106e2050c29b83a91a9a262a1d4c8b9117e2304454885d0eda350c39285d70bba0e9c23b83a90b36168c2d287731aa223ba1b0c8df12ae24b44bc8993028614dc0f9c59b02372c546a640c1955618bc4f98caf1c7603043a187190af2046c45688bb0d3203ec47d8957125a25e44a188ab0df229b429b859703e626fc23f411b934a24ec71d87e90a1a253c74188b7065a1f141b085e51522229c37c828917f228143f88da1023612843c945798c5e27cc38c8aab195e1d0c7a389a50ade15e44a38803065a22a436445798ade37ec46740c1995e26544bf862f13e619a438c8caf17aa1c4c2bc894f16ca249453788d7117e217445d8841106e32bc6ff8b71060a341436380190a2a175c03d8135018201444c58d2912e115e633487190e2632bc6ff862f13e62f54555894f014638e45b281430bae2154502857914d6247a2bcc0a30af12aae65789948cd332bc31789f31b3a0c14555897f132a38ec741866914913676657862f13e632d45cb86471c760b442bc89871e5223444a485e512692dc65b88de312d535ae3f488bb0b1d0ed65e883b50575227e44f897a9a5332c44d24ca38e7a1cec1988c2f92420dc44a54b719bc62dc240dc98712d61bb440d472b865a1caa1b0c923123224b41b088c70bca245a5e7c5b90a412e5e381874d132929662bd8a59006a12ea50bcd771e6631621d0cd2307de26ca1a3c7250e5211c40748346859b29b41b88ca31175070e56983a10b2e148403d8b971ec6156c282853d00a2070c0ce89230b3624820e1c2cd142e070a5cbc8ad125622ca1d0c3a100a214142ad8f631dce22cc37c876d042101ce03985b38a0a) (q (ReplayFast.packedGroup 6 0x196e3a38beb0e22381431d862f05223c4432d891f09d2248232dc6e90cb51ae6720884a8d6b24340a689250cb73814317899f0dfa18f447982d50332196c15a83770d071c4c49d465b9c0a188c317899f0c7a23cc3f5886b183e30ea21fce050c5e18f4311890d11e624944a7899f087e30ea328c70f1c8105264bf8149098713a44c544bd9316138c4b843ff86ee2f6a08fc8c911a2236c46688d905121a2408f43fd949225fa198c8f711d239644764095812a0032129c331131507461da821082f7094c12286cc82ef18d420c89bf096a191209ec523150a19044b0813d134a1d2438389a307f62f3c290859702ee1ebc2c58dbb0a0638bc6684177929e258477e8177147a1c4c486893b19aa0a0c40287dd15d505de46b894f05ca003c1338925061a3ad41b882910e2622ec49d87e910420a24218807f097a0ff209ec8d7129e0b9400789a307fe253c172800f04ce18042908bcf0a46165c2588615007208bc09e86650cc61c5c49d8c71065a0e8c40288010f861f745028bb31d6a334c61189ed0dae1ee4551890c827b253c172800f04ce05ec4f6890d199e270434288ad115e22cc3e18b1f0eda074435f813d193a05dc2618cf082f7253c1728267124a3ad41b888bb117a230465087c30fd22c7c3b681d11c2237b435c83a702f61a1409b87b287ff1c744a789a304ce3a4c4d08c77189a333c4448885121a1f0c50281cf031a27b429085971d69040e6eb8025020636ba1ebc2c9144e0484080432f969e0e4c120c5ed006a136a0c7c36f141e30341ff41398bae04e42ea414f89220cba067ce3b0e1e1bc44a780cf12c22cec71d87131276194435586d718ee31c458e88c10eda053c3a48995031e341451a819b945e23ca0a7c6510de2033c4b08b3b1c761aac0cd84d9102e053c2e2419b819e258440b818f92e2265432886ab18ee38ec389893b13421b5c378894f163a22e43c081f5108a22ec43488c118e21b6c4cf8013131609bc781865b1a36330454b85490ee6115c22a8683165e0344429877f0d6a066c12040cf9c763ab44b88e3b0e261bc4638865107ae25fc36d852b005e10a436b853f0b4e250c67a899f117622e445f88c1108221143c0885d038a033c4ca8f03184d033e3b68b3b1c761c4c638894f127619443558749158e23cc5428e9f019e0c945f883a3124a0b946f888d6819f38ec3a487131276194435586db0dae1c3c4d08c770cb607d45c186570e6a156c2a48a9701a2033c42989cf031e0902378cb3b151238ea1ebc429167638ec32886ab12e20f5c605874b132a3a3c2078eac87af25c459d8e3b0e26194435586f1129e31c439c89950e92362451e870714ee188c49282d10606235c4798e9f07ae1c444c585ab0b520ff438784aa87fb003c45d88c10f861fa43b687fd039e37b4708817b032a1eca1ebc971167638ec39c89950e9229dc46b8707060623cc00782d1147a24946c486230ca2253c3898c7112761bc436e86db0db21b5c6698add117622e4460819503221f0c3f4876d0ffa2adc03f8e1102f601ec03e87b1146e1c3c3bf87591316268422a83e307fa0f5a39cc65112e2253c71d871312761b5c26385350e723ab6388898a8e73283c2cd855d0e713a3e2e4801304de3c0c6c24e7f8b3e241a73cc08105ba20f456a8bf895af2b5c5714447888e147a70fc62b1c3d346e36d86d70aba166c77d8d1b0a8d39d673c89448ca319444d14d7f85fe2c8a588c9551622334a328c651132a38ec59d87471cea1d1c51f899f124a1c4c49d871113162d0c51c894f110e1fa445d8d4c8ca338ec59d871312761d1c36c86d7195e267c3878b431caa28cc44b8e751cba21ac60587eb110d07d636c865d03ea1942341c65b0dae1b6430486db0a92151c54b80d101a6126422b86510cba1a0a655c62b195530866bf88b5184139d651e8b3a9cc7348c0a185410bb538ae45a8ac89c3f32ac45a8b1c9c1b18dc7284dfb8dae1b642c34b3f8a062cfc2ac42f585ea387a612c53b0865294e38487070c761d52292c2f9184a35ec52985249be31d245f7467d900a22b46d98d430cf9378e040852d1709356e6ad8ddd8aca262a375c2890dd62f426e9cdab129d29c639e8a71105d042603681090a09367601a803707252c1e5838c8a9b0b267c75289a31b0730544b04d5190b2215c41b88a91a52361465f4d35934622fc42e8d3195c22582697c6811a11274e4a489011232274c46548359886282442b88351d59222e44585d49a47131c2ee4d178b3619b2567c281159d3326420883716e21b1c73a87bd1e5530ce6dc8bc5949e32c25c9c2ed1a4e00cc0968b92820304040a948718dda138c29c8cb109f234fc02d8055199117de2b0887116fd08762fb8c3282fb05f410e8f1a8887104c1f58442836306c45e2861a9a1f107c28f85b70c89080601382011a460c8a322c5230c8a147a681c0390b72148409085ec987b01c42c68504985b31945bd43978b3625ba137cc2d1329074e61e8397078209bc0e98cf98c362dcc353439782460e5c5204c3d87920f0c0e98c3d0c35338e3a58a1885f70bec5e483531e3d1eb62b087ad164132d649a8289123d305e1758c248a9f140c28283ef00e200a2077c59b173a08fc077428d85160a343af84570a9d0d761ae83f29823002471147c98f922042603cad519312e1667a89f51931) (ReplayFast.packedGroup 6 0x14f20f5c0970c6e1c0c63582f7060e1c4468f8e0d03d626943aa82d10c3618640ec81ed006a108c104cea7182107b601c841d16a21c6432b8d0b15a6141c0288a17121907ae409834d0afa32e410587950ab107a60d58dc0812f025c706801283a705dc5234097812e33f40e941d583d22a3c110818883a7117c04b80130e3232bc4184097812e074c3888e930e32033c4d2894f18ee2f946d5893a8197240464888ff120e1bdc6d5409783a6032c00480070e223a4c22f80130c6e1c6420685b1137e28dc5fa8e13002e025c1c780390356093c61f825703ce19ec0c48027004611a4765855b134a3a0c0678ecd0859074e1838c6b0025032e38c801307560bbc3fd81eb1b8206345b2845f15a61c4406589af11be26c44968f09122a19fc57740cb8e320eac00982ef095e1fec31b87111d26117c06581d516ca033c7418a711251032e22f87111d2619cc009863707560f7417784af00161fec0f58dc10e32186420981ab0f2a08240658017019e32440e981ed04b207547418c7513822d1411d8c9c83ab1d4450f41d399222b4c31b81711bc2075463a875103a507564e0833d168a2c0a065cb650e32033c388830703aa07641af8e83045a0efc2ac80cb103635f45388e27192107ae00983ab05de12bc3fd8b650e32117c56987111d2618dc067867b06222e2c0d58c3f0826005c0f581e705a20c1c0b88e830b1e22ec45c87dd0fd222a46cf8d571d5e270475b4311802618dc1ee87190f2a1a9c01a846317da0c4444a85588ff7004c31b8d4b149600d401986a685df002c31b8e1d11922e2c30e81ad05dd12be3888b9e8757004c3888e9308be18dc38c800d0ff6069c4f2861b0d4e09243278033125e239420c809f16c212bc1d583f7860e1c221d5cad3129e28c41fb83ab1c89239600986370ff6069c30d86a70492117c38c88e4925f004c00681a70c6e24bc4f78a37002e027417b81ea925f004c31b800d034e186c33d87fb0e32033c5bb809f00822d847418b650e7a22ec45c87e91152355c41789299afa24d2472c01703d60c1c418445f9a3e004a1eec45f07b912be5b28e93095e39240678e4f0e4e229c50288e50b3e323476d893891cb033c48f8983126a3da433f8a90895f033c7148bb8881b1c6441843dd895e0f7420648c9883e1862257c4af0d4e357c0198d52859b1be416648878dfa1a045c0414786e21be445388b3140a1db453684a10e7a0e9c61485ab0d0e051a43bc751132902a60548873978a2c823fec37719291ece62188d68f63395439d414b806a052c2dc8dd68eb31d343204747950e26aa09ec13d11e51ce6332833f18051bc637888cb1c662312378c6f105c60b8447346f192020b9447046eb819e25cc37a86d08dcb1094252803502a11ae66658c091185196e3818a9d0e0d15e64a3894d1886232a293c775132910fe4cc843f12e9139e5d18e4b120110fe46d898f1bca24421e2c8d9131a265c712890e85df3d2435380350a4d085622a8214816f1bdc4a44099816e1d1c4fd809881e723144838db517d1026605b8747147a3814317899f0e261d1c05b82ef17de10fc702863b0c5e25c43838ced05a215ec04c809b0e1e03cc4d0890d1276235c4a78995064e0f12177c71105de262a261c90f0df6241a177ce050c5e267c702862f05de139c4bf8747016e2fbc31185a70e1e390446b8e5517d1047e2028a0d153502de05b811e840f169c47740b7816e1d1c5f5411f8dca02de05b8bf71c0902de49284c30cb638143178e8d0e1e1c4c31d863d0c46047c05b88e910e6259208fc4c30e26196c7418e050c5e1c3c72082ef0e2218ec31e8623040e047c36e8e1512fe22dc2028b171186313c464411f9c823a342bc81991c82047c16e86b9080a24d41bb86ea8d7339046e3886710da1ae43ea8b59196915e647788ed1186239420285330b4e2cf2103ce050c5e1d1c26187590e1e390474687130e2218ec31e86230de21c1c3998e8305a215e41fd820710ee1ce40cc8dc717a221ac4978937117a35323acc43f12e11ad66d18906898710fc702863b0c5e18f448688f312c2267c4b8892511ae3c4437e891712fd10fe21f84c30d6910fe21f865b8e8e28e2261c4c3087d06e616482c71762001c0dc44e789ce381221fc4f3087e1c4c06782ef1c0a18bc31e865b0e8e28f232dc99f0dea24ec492888705121f9c38786b8887f13cc06782ef1c0a18bc3a3843f17de24344a7899f0dea1c4c49d82830cb61f6432887848cb70a0c57542ef8e220bbc25e4397872e25b22b5c8ef09c623aa177c2ef0cb6130e3a389fa85df1d1c32d8bef1c0a18ec31784c3147a33b42bd809901360bbc079c58b0f5e03cc6dd856a85df196c3a38e050c7a28f438986e10db60bba35fc9811562260a261c7110985196e32d86e50d7d130e261897e8dcb1d1c53b843e8d7f1d1c702863b0c5e188c31e87130cb61c4435f897f1e221c3c741870705a21ccc1fd85790dca249c4ec89288dcb267c74186e90dca1d644748b35166d15e6702863b0b1615e43d747599d061ba437086e5040e275439cc9d911ed081e3f587e910d622ec6e3820711de353447347338a3e148c399812f0976141a32dc7111c0a18ec317863d0e8e2fac32d86bf0de228e448346f18e8e2fac702863b0c5e2cac78846bf8dd21b94274895d11de234c4908da31319)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30b2173c9a1048719844e741198b5e0462026c04d04863a4c3a78bea848701341688e9311e6253c16c82df124a2434323821f803e006444b89610e0e267c7208e930e9a39544ca8351024f13044bf404d91e6235c172894f1d2601347408924809b23cc16e88d680130d2412182e70706293416380070646092c0b6821f0f11001e0048127000d00260268127001128063488a00944f16ac1ba873e943f0cf465f4a178e92205a506c2f910f127be1798b14888f205c20c8751088e00544f2c30718d52756682840c86c70bb443c8e0d17de01bc1d98b2900320314113840715fe023c01483bb02aa1d241b149b185da0b1c4f6812d1b79263e17681b3131d080e1a68dcb0e360604101816e931f0b1c4f6898d825a027a4bdccaf125524f66058503187a204449cc483094919f633e89b884ff106478b4245840608b40b7824504fd24be340892e8a331bec5bc88bb108221a428c8a750c2124de05980b500f601442bd8506926b09dc5a781b892670bdc40a41c381320af40fc8cfd0c7a04cc06181c28bdf08ac00944db89b600d425385ee925f0b7c140837103321b7a3f0cd7b186e06a43f0492b945e00543b0c63508321d8422340958366025241cc37516b90dce34383730e79000e5048003196116c651b85b10afa3d04758467f915a229c3f48a05138620e46d845e18cb219fc2cd8b1b15661b5c71544a589b612942db851e84d716246e585df0bc209aa24ec6ff0939015e141805681e703cc487419d855e06720dfc2d5037d00f637e803c88d30e3c234443985a610e2207c4f3081d0d6e377835a8d1f1bbc3474929819e332248bc30f18251ef627987bc8bd314342f443bf8dde0efa08fc6fb023d039637c80e4922b3a3479f44dd9d1a13720d7c71d035d1b7e37c86de91ff033c74446d1819e1b421d8c6ef0761061637c818491cb1bd469747fd8df21ff21ffc28907fd22de37e89d491371bdc67d48958dfa245a107c6ed041d168637f85a0903714a45aa43618dee34220cfc81906c1038637e819e80cf1bbc68a400d80ce003201dc03b0019002600480e0800f001c070409d800e027204fc007013d072617281c88ff723bc2b288ea8fc7241c4bd88d100ba30ca359c6250d651e5629989428eb31cec63c8edc895f233446a84af1891032e06588fc8e8f249c47a895117e224f2385ca4f0af11b0e4c0862711d91a9e4ce89570286237a326cab3159a25122f4ce3516623cbc28a8a9b010223322dac8b71196239c16e8918870b25444a488cb11ce24641c289448ab3033c4bc896d1266233c4a38e0912dd155e4d4893d131a23d446c8951132e14f6133818e89cf23c42cd88ee895f23542cd88d287870f2425783c281bf26ac06f8ad90e8d133e76f86f9125912be123827a88d3024c17c80190aae0d4473d4463880e00a2206c0191586103453b43b380de0eca22fc0930af510f62b08d1688733a4468843a187422a6221ac2f90126305c70c8c6314a501b604982f9136a01b421e870880db0b2406380c51a6e01b40aa44238c6a1c2a0e9c63503a51036182844b01920f762f48afe877f294414b43ab9642337c072438f85f230dc4da83ab11360e3a1d5c9b5084230dc098876a871f387428e8b6086bf04c452043118e2a0762177c10d03a90a4e0ec8640847707b43ac420980de2f5a0f6c34b03b107ae15e81f919d9076602780970e223a4c33981d90c4618fc025834d132a07ac36b89a31dae0c0c76a89611566221450287e30b2e140c56580b883d71c441a689951d2631540ed897f0a06156c39288ad115e229c4348b1f140a3a4c76a89610c9a2acc4d481e996f2070435241db9d26390476a896109822c044d441d98e22025c749870905a20c0c18382f7121a249414081d9102601444d28719142d076638881d58e061c24183875483a328bc4b041c18b2e0fec28f417d93c6187a0bbc63705ee07520abc1c1133904ce27388c711fa0b8448c40cb86e22402027c1570cf6025c31b870318d60bdc18382d11a3e383438880cb0eaa1a6c02781ed026618741048bfc82672d940c687191d062b4c36f892481bb3b5c625404f82ae18dc381871118d60c1c06587550d82013c0ed86170891013e31b809702ae1c0c3888c6b060e032c3aa86c1088605dc36189e305ee38344d2867b05a2347c76b861d03b21c640be800d026603740e8855b0a023d8c02788ad116601ec495417d800e388c75083ef087205f46f38a8b0051076631b809702ae1c0c3888c6b060e1d5436182f71c1a269433d82d11a3e15440e8cb651dae140c282843900a21c640f3817115762b4c45d88c10fba1db414d8eea8197055c04b86370e0631ac17b830705a21c4468f8ed71c1a204c1a6857d0e9a014465c8ea10ab23a4c38c859718ca3d242da85b1185a3a0c56981ab04923a9c21c81e702e2223445d87dd0fd20a6c0658d5682af025c63582f7060e0b443888d1f0c6e1c0c70681eb03d208ec01c81d30c3618640c681a703b2104c00680dd02ae15f42da8b3e82af2d9438187111dae26943aa8133086a1b3c32b87191d06055c735882f05263b920abce8316ca22b445987e90eda0742099c00d01ba140c283889d1d8e055c38c8551071e04ca11dc4170c3e076c22484cf09a21d520f5c637012e07b468c81ea83db31ac17b8d1f1c1a18dc03985b10afa) (ReplayFast.packedGroup 6 0x249412888d7015e25fc38482db028616ec027830d01161b7439083a50e320672128c71d114a02fc3a68995001a1d3c4a789250df218bc706870911e60c144868ed9194224ec6a68270823b1a6445340bf947e229204acba11219003600688a50c5e32a2032c65f1341011637b8b94801b1c7405f804512fe1bdc45284d7001a24ec6578ed8801b22943178065001a01144bf861907f6135c486894f0dee1c644c585a7155614bc04a40bf80ca18cc4524045823a02fc04d82c9001a22941c784d705e62f3c46b890d129e265402281430a7624ec38c85211316165c3d640bf823a02fc4528c51059e18bc1a4411d914a18bc05f842104a200e41c688a5023a2e5a128c38b114a2aac08ec8a509ae24ec022890c81bb0b1431040bf914a01943178618811f01ec0498c3911ad019645289e300ca25fc04d84d7121a2f3c4ca804512760e3416786170a45019636688a509ae2434317871d0cf626540228bab127622e44548ca901ba158413840598e9a2292006c8a5001a2584268841700b218c45068015089100364b0808f023a25fc02c88a50c621c7400684130c322dec33d86f709ae01944ca8e3d1db22eac49d88b9117e0e34454885d05920be417988d7129e2504298814312e2176c25c844280cb21f41c18014801b22944b0863106da00344f18ca70071003602c800d002a01946f5890d017e229443e893b008a265205fc8a50c62023c08e897f071a0b2438c8619131619ec2d386f710fa0bcc4ca894f0ac20cf457e406589ae2292006c8a50c622b0402c800d00ca0bac43f400d914a023c006811d12fe016438e840b086d00360068e19059100363188ac108460b3c0da803901b6094405f800d1b1d108e15f838d02f90db64b08a0d06d9102e45283838e9a0be4211436d87f6258446b86cd023a25fc4ca8531114a135c4868045127637dc4a786f71c7a09ce04a82718e32262a04ac4e90ac2125c288408f823a2294318827107f6105c2098095129e023c46b84d7121a32bc03d897f132a14c4022893b0e32262c2cc84e90ac2125c289408f811e325c239409584e2104c20b88a50c62195c642874f05e609cc04a82c684e32294318861d058621e208ec8a50c62106456089f901360e0a02cc657114a0bdc0d68de90c622db46fc812d0072278c12382711ca610ec3674045914a0474317804512e2004c1b6898a808b2294022894f0e9e31bc452811d0c5e18ec22c82910b921c7432b80a300b2262c0258ed919da2d8a02cc6ef01461c7422c804d0506229408e863b12c214ec479800f0c5e188c022894f05221eac4bf8ced1d0215ec492807b0dde26844cf865f03321bf43df8d6118ce1f9c02c8053186a326a1b6c8a5023a18bc31d89610e3a116402685351862072e10f88d6823b01144a788a500af1d3c38140458e3a116402688f306660a0c37785c9008a262c2b08a03077e22b4453821702e61f7440589a10cbe04744b8840b00ae115c1378546823b179422c88f306660c3c38e8045131615844d0865f0dde280c45687dd073239b442b8803114a18ec3178961043e235c0a18ccb0bba14ec1b68cd7023a072a022c45905060a442e488a50e3a3b6437b86f90dea25fc492804517ee1792022c3990b9225c40228c69071e235a2f2c71d08b20a442e48ed90df22494026833305061bbc38482f911ae33342f288050ab6306a22cc6ef114a0c3c31e845912fe28c44a78789131629d404b4a3199fa22923c4ca7114620b8446b44598b9238f437b8a870ac2262c22c892506ee2ecc45d87e9157a1e2222cc45911492a1e452863d06661bbc32b8afd1b4219ec4a7874f1a5928c6452863d0dde0c3c518896114e2235c29d8c3112e229d638482f7038529c615e88a49463158419982830dde0c3c00e8a3112e20174527c42711ad28c64528df303851eae14184e91342267c64586fb0f5620fa26bc2ed0c8d12ce56c8a788817229438e86e1146212f2046c6cd114a39044cf821f11ae023406789710026262c25e85651816243402e84b3124a053437e8785106632c427f8efd07c233f426b8015081512ce04680cf149d0236605871d043e229467e801511e60134356892511ae267c3a789a10cae24340a68a7112fe22544b0863b09ae21f404684b30d9529c60cc86fd0e06375467686230af6307c03d8d6894a316242824a4f92e21c74009898b0aca12f410f88d7114a0bcc62d89611dfa302c67e890d009a23cc02e8c31001e13ec49d883b149a1e8465d4a4b914a022c10f435b86b6087a21cc74f17e50d6e32388a4843f22947208ea5043e249421c8cfd0c7a0c2c4a78a4b002612f41ad87431219087e75288a50e3a0be452580cf12e2004c4c5856514a2293c6e281f9043d294617c88a50e9e1c1a527ce5515fa165c61b8252887323cc752899f124a293c0cc8309060a24344a789250b7610e2527c99f124a1bf45258013097a390447980cf114a3954527874f15da225c571886714ee05344254a4f91322e32525c8a50c8e267c72087070e12007c3a6874f0c4618f44b08e55132a2e34260806d12fd28c6009819f0e32025c73e478991ae229432b855b1c6e140c282844b009601444868d67129e039444987088d9b32bc45245af85e629321c1c9e311923ae2139c9e3007209cc3664349883e108404d8c971d710246291851f0122)) (q (ReplayFast.packedGroup 6 0x1344b088a50c7602344a782510dea03fc3a68995028605142cd898b01ea37cc52a8deb026d03d6452804d12c203fc3a68995011a253c0a180f5028a166c4c5863b0e120b44492871912760a240ce8d92828b01344b088a50c761c241688995011a253c12886f5001a02542eb871f0e4615844c581450b762afc26e41459be6295409bc01118ad0256046894f04a21bd40268961114a18ec006806510ae21544548a05047e13740628a5705ce295404a40f5811a253c45280ff0e9a26540a1825112fe03d409b84b90fa6268209bc8a5009a258407f874d132a02344a7897f015e24946f9863b14aa37ac12886f5002224ec48680a3002a03d422483fb04e503fe452804d14662582078c565000503161ba8b9a817f16dc6db40a18b7233ca047c2eb15310136214808d129e02844bf806d1316013449282c511ae0b6c0478deb121a0cf414080bf09c625c406280e2817f24944868281011a253c19e8deb11ae094437e800d1c8202fc3c38971115a0314590408f914a07e404740e3924a02342dd8aa10e510316006855b015b14142818a590af6164428f408f801a10a444b8197009b02844bf8429001a023c22f808d129e0134486833d014225fc2148deb011e01b4128800d1c820194452871d11ae0b8406289950e9a04fc1f983f90af61c0c07f87071a5601ec04d82c10c46165c2db82c311e600e4007871b0dea0514117815501c61634173850506ea04dc02880f10f3602b20aac0291aba09b40fe850504ae156c33d8afc827f009426a8487102103fe28f83d90dc90316026890d00da262c046894f0ac2050c29d8b21116221742cd85d6811f02844bf8429011a229404782bd186e0be40498019018e031409280ff02aa1d34383408f809a2434036898b014225fc214808d129e003446b8ced12e201742b2853910e5013638e806d131602844bf8429011a253c00688a505da28f40fc874d11e6013400c8897132a0d442cd856111ae050c29d867080db02844bf8429011a253c00688a50cae1c74009813f132a023c0f5850711e6013402881cb00da2bc446b81430a76003c05a879b100a2e4462b406d801a22940f5808d00da33b20e5c00d002602844bf808f085222940f58897032f02345c6408f8cae22940068013027e0234128808f0dea065c2dd8ee8832f003400986570096229409f82510e3a1bd4046893314aa3b6462b413f81860386025834c811f22ec070879b014225fc0068429011a253c38e8995126623cc026813f08be15ec46b853b011d04fe38e808d014225fc006801311760384499804d11e6265445c88a90f36253c28185070ab60144590890d15e2235c0a1853b14fd03860068013014225fc21488a501c207b403940e1811a1c742dd892510d21fa412886f5014225fc0068e4111e601340cc8dc713ee0aea039c63d03f20af403940a1811a253c128800d1c821014050892501c2262c2dd813f117621a46e388f303da265405781ca827f02344a7800d0026094437d865714de1cfc4ca80f5069a012c38140e181422494128808d129e003407088f31262072a070c0e1132a13a4050892504a2101445289f111ae2d6442088bb04a21bec04685bb19dd0386050892504a21014046894f0a5e167c5a48841117629b2050c13f132a167c050890d05da038412884050a32268209fc0a1121a2294088c74d1479028645280a1022226543a68d2a822309444d080a105ee0384202859f0a3102860708251085202344a7800d114a1aac47988970142065c16288d71342044420286a513b221b44358375104a22f42d68334822309440068e411caa1302050c00d01c202840e5800d0852225c38e804d11e6094420286fb1c82183443787c710da20943cf8867115202344a78065114a1aac00788650222073c24a89a104b6090c19a8575164103d6452874d1c79038607088a48143229405080e18a5e14cc4ca88d70e9a2fba050c00d0852225c38e804d11e6094420286fb1c82183443687d510ce1f6c454808d129e0cf43778065023e071437484ed052e0a6464d80f5164102360708961014224346f5871d011a22943a78251001a3904032865719fa27ec479804d112e24940cc86fd050204fc4bf870317d6235c676800f009615ec4c5807b1ac21efc3f387db109608745cc84f1193504fe452874f13f6249467e88f301c22584050890d04a2003444a81ca81c337dc45240a196562292046c349114a1c743a78251001a019406789710026262c2b2821f05fe02344ca838312c214d44d08a4b11ae27cc5a1862311e6013400780a10f321f0440f885710ce38c4201813f05ce065c07081cd124a05c469940a1843e22943a78b43019e0e0c4b08a4b11ae2684330808d132a25c429a82ff001a004c4c584e30aca09447208a09014232c443886fd00a2056476789248707087c452874f0c76286210fc90d12e20034009898b09c615941a48251011a26544d0821f16f227443d94349801a0e0c009898b0b360d221c1c349114a1d3c00686570b36167c4c5897f17d628cc381804b06db2cac6764349811a2652162c00d043d0946006899e817f1bf41408a23078d00360068925114a02fc3a7874d129e16ec4ca825111ae050c16d82c5131615846a688b9118222a43b68b21074a2434390808a858b229431780bf0e9a26543a7894f001a) (ReplayFast.packedGroup 6 0x32e400583d907e60094013858506ce35e476385210af62f3c2cb8c7f004618dc6c58d9103563a4c0f38ce70ffe0c8c49d888d117222a441789a48047140c00583d90a0a00f400383f3004a35e4763857b179e31fc050803b08d6342c105890d0ea21bc42908597179e28dc28280510e92008c2aa850500a203d2011c74918a20b3c1c589e1049a269449d865500b235da005c03d000e1414028850301421d243a8851f0a46041c2db85b9004a008c082803909760fcc005818900ea1c2432282f7121a235c4d2894f1dae23cc0d789a304ce1c5c06f893a80eb014476b80170e0201d44f581a903ca243446b893b04b2037e141894f064e0dbc170829914760e8a03accb900a21bc43208cbd00ea1a843278323134a3a4c71f40a1807a028428f85230b72037c03484bb14a1037e050851f0b7216dc01c87030c461c1c003803d0d5a0bdc32080df0b12372c2c6858b1dae041c28383f3001632f403a81870cf61a8412489a51d2619cc116832516de268a083cd5d1af23b2206fc03d0a0614146dd85f31c5e1292050c7070e0600f442780df0d5a0bdc05086411b7610846eb851d0279037e38382d10e06001c01e805101be0f640838cd114b2342c012802708d638bc241863701c235e410f88110076165c1db87350aaa03d638b8e931dae23cc4d2890d029a262c49289a118ee316437c83450e7622ec45c87dd186a326c14d40df80a21c1c1688703000e00f4676834d0a06227431b84210c26107c2c48dcb0b1635e418684671d8e052c290803904d624ec38d81ff0caa195c76b84cf1aee2432003c03d000e1c0c383893d147a0c0c2c48dcb0b1619040348cd1083e18542838ec10546365c10140698a3e148c2dc80438976143c1f98506800f30f401e8017000e147c29185b70b72177c71080390a0a12ec1768a55008619040da8ceb03fa1882021c1a91c0e091c0f2818302fe00a41f68eb8800f1d24605803d07f6010c52a8709140e0b4400380690ab6037c38b8c0b01e9037e492893b1d06037c144894f12c2268c1968c89033a22a43a38ddb0f8901a62818a590a09001e02187091a1e108400385030a0a0fcc1518ec1090606c468140079a1e281c542870905a229543a48c3d181600f42ad857d0bbe16246e5852107e601ec003850705420a8c7608dcd0722080449d8e8304061c6c0c682450cae253c4d188d7124a1be415d867f0fd61cac3b489691a8a23ea021c749187a00f400b870100863884283834d0a0614846e58007028e02840d2864117ea107c30a803900d23b041c58202834b3c6411181a9034a106a0a3c34d0b12370c61e8521000e01ec6e587011816005c6e6803500660e44034864111ae10941a78183001624ec0dd81e5028e1aa411287ff0ca9051e4928e8d1daa253c16d8d6b17f101a66e58749083e185476082010405010e605803d19a20f642c48483008616dc28e84250c6e04f2021cc3d1816148474b85ec807b00f453b87430086112c4d985df0b12334428f4043807a29dc3a489a504860e3c01e87430c6e010c0af89a30e32033c18280a30b92253c74f88f3124a25c44c582d90aca051c03487248487010c38c803d019e1d0c53b830502be19044b887e11d1a24944a783711632267c4c585530aca10b4034c71706b5010e49d8043007a29dc3a186410fc23a344b8801302be268c4a78b1906de033c1968cdb1ab5010e01e874314ee0c140af894f071e18dc00c8043124a0b644794043871e18dc49d874913463a7c4d28925179620143f48bf900f6090a01ec257007a1d246f8870708fa010c389890d1276033c7668b2480871d243d7858b017a17cc49c8502807b057c139890d04fa010c4928281129e0b4c1b88c8902be095c1398637129e09f4021892506e224341698e8d1dae268c01e852100f620243f488bb18f61c5c034403d929e24944548e8d0b2e160445d87e9134a00f44cf4043814230dc2db8042807b1bd4590803d0756039427b897084fb269412b815f04e618dc4868ed71ec209f449280a1186e16dc3b5427d92760a0c1578e8d1d06253c1698c891152267c1d585530026356c4b8427384ae19041c782730aa909564928ed704a909ce12b8641071e2694492894f13221c5c749826d1219095e0518a1b1b121c241e58e5104ae096c139426d850209b2139c2d1112624344a789a5029a09b61b88aa11381096e38b8e9284af3b5c051893b1126095648686f9015509460cc8886848729ec290421f8052372c2f584830a0507f612a8ce083d7143c21241cf91fa240c46286b511c1072e32c827c832f15943e241558946231416e88fc828b1594438402d9dae24ec016813797ca2242093cacd01ff22d41b040f58186281c52a85c481c722b445d8b9d0d1d03162b084e90bee192c6cd40959c82267c72a8961024e2652032c6890981013602682c511ad013607a804d12c202344a78251114a1bd403289250b760b6c07f874d132a14c44bf8095121a28bc479819913420fc445d87e910d20aec4fb8610812b03d445280ff0e9a2654298897f011a253c032892505b616ec12886f5001a1bbc19e82810ece038c2e584dc80cb02344a7804d12c2229431d8a55121a0cf46f582510dea019435580ff1be61d344ca801112761c644c585610b362c8457e8095114e1a4c3488bbf140a132c06289c481eb))) (q (q (ReplayFast.packedGroup 6 0xccc4a7435f8d022914622433b8676391a1adc90709d224221a4c90712062314314834886af268c04c89a486a30dc404085e7170a24221a7c99f129e23cc497890c808f011c0df434d91da081c47088c311d22af456a803a869310140cc80810a660b745ac8a67108e1b9c62343478102235a19bc98701ca241a19ac8ed11de23d447c88c30f2a23a2114c2291a4103f64d5898712d23a744d788df010203f2199c0af13290c5605788c485d70b7447942e98ab606fe4868925029a253c47981bf13490b1e165898d058d0b9e6e5854e85b728145da42cf82560c8a158c6e90b3e29241588514858b23ac06788ef0ad6303a048c63908320242161c63505832f8c223428b8516183a14fc549062a1cfa14ec1ad1c1e0ba46c642559cfe242a11bc01b11710836492876f11ad07460238c4a8347328c38c858e832f0744486418380de35bc0c18e0282bb0d5c7374125986e2bd40928e2c8213017429c8a8081d70d5c1b240c1861601bc54c844b0456141c08480c080cf067c3aa8ac6808f37744b8402b98ca0d7a00dc06701d61d44356801b0e0e0c1c49286f91bb1006e015894f00ce006c657874d0fe61f6c19986ef05061ab467e8e8d17d605e44f4829900a2204c0ae898b032e24945b58377008e0cda0cbc21d133d011e3ed86ef0d5a33f43a68beb02f20a6401f80e702e601446578e8d1152326c3af846b0ad21f34396865f008e08dc11c82b50fd222ec3a288130e9a1ab45f58253143637dc427804282bb1f6c19986ef050605e414c89e91d1a1fcc47188c311ea23bc1bb8053043a0cdc106815d0ead05e6148815511c60b5c4614067932a22a437783330e52156c6b6847b0cae2e8450180670d56006c01587f30fb60a0c0268643129e262c3a785cf042e31b414e837700a22494284804b053d019e45486ef0666265450186531315006e454801b12e232944ca401b92e203ac03380130fb605e4199871d05060a4458a862f0c6e23cc00d813711ae339412a417986661bbc14182d106122d4c14c40eb8056253a033c98b12e222a41998cbe805700ac35588a916421fcc1b78a5d01d6270423d86ef050631b43bd887b0cce190c026402b91522c843f9836f14ba03ac4e0847b066e1bbc1418c6d07321f6c1998291058200fc3bd87770ee61edc3e8878d0f460b0c0338b3905be0b840318197194a13dc06b802b0346212c37b81790ff6366437886a311d905e6188898a80cf05740bc8b2101d60dbc4d180671812011c400802b0d0e281406b854315290b0e45489c1164211ec3f9836f14ba03ac377828318da0ccc3ed833719be0b063778299053a0b7c0ae8c5c85770fac75c42a399d63d7c164429b963a277c69d414f84fa033c0a78755053637fc40b8a77147a26944a78971132a09bc746892511ae16d42c083710a6e050c1d4429b84fa053c3aa8817002508c638a8c76829f268c1188c770e2a08c434286870cf6053c682892b04fa18d452a8b6512e2253c14d88df18e624b44c38de313250a6e4b880cf12fe0a6c2da88390546169c75a42a3985e2484469889f0a5a2a9c33e4231829e3414495827d0c6a29545b28231194625c414dc8bb04b7210412988d7124a2c2c4bf4231846216d45b2871912763a0c2c788c10eda253c1968cc484632d944bc895711be31cc49689870e7a020429688bb139a1fa44c9823118ad053e2e4827d0852004c4a7897104b6268c66d8ea50e7622e445e88a9108a2c7c4d280cf1a86083c4c5899f11e63a7c25e85650c4e1ce435e814f0a8d096e4d185970026094c4d2899f12e209f44a780130dea1a044c588f30aca189c12d892506e20b640cc873d110e22ec37388691cb9096e4a780cf1ece24ec17688dd086a358c3fc836904b610b213ecc0b04fa188c31a8013053625c46ff826f134a268c00983990522033c4c5899f11e612f437a868115fa1cec19288bb117222f4755883710d222a44228b1f00a2064c10785490a8e228c27f8347079a214a14dc2ff0e963bbc13dc15301bf0d5c06f82a5020200cc13d427d85fe1c22139c3690bf909ae3a8881682272d2c29483e10baa3aa466c4005917e217445d8841106e2d2c294856d0226317c002842a84b312145d74257813e2bca05dc0bb0af509265058432848f32fc09e8cb08167050c17280b2848b04bc25d87f484872cb41b640438a3e148c0978042845b06040b742258ea20042111c2911bb23a1210fc2530e7503fe07f86bc842b00dc01985c684171b0c1de41538e960bfc1ab83c10792048c6838152841302d444742038cb22dfa05ac2e5001e18ac0a1853b098e1e7c412885d016a10cc691805115590806184870883ff254c4b289991a46236a0fdc48707e5079e29d875d0cd507963eb8a0e8377167c37b85170bae1abc22888ad1ab106c631582630cca2ae20d5c5331cf106a61eb80df071204020d2c5331931062629d8599198e30aa0c3c4e9178105fe18284070411052e0708708828f0ccc1e3413d80a203d2083c4c71b0103d61928a5e81bf0d5c1e182a4814308542a6854701aa16a45ec4075886610c41f083fb113a041c283405993f2106422482c30d82187a01dc4050a662f1a012c08107f628746d8402393ba22da005c03d000e028400585df0b121634290851f03f62124283400b800e02843a48ed70ea200f400b85030a0a) (ReplayFast.packedGroup 6 0x1c4c63b893b06ee1d1445d88b9117a22fc4208781163e217441e8c830b423ce44d188d308a6131c0fa8cc706ca176a021c00712fd00861e3800708161b5c4d188d712fe26547268961098e14cc34e884110b222ec6c08bab0462262a003c0211dae008417d81c10722001c06780170dba1c7438787110e2631dc49d88f3001626544b0892506ae26844c58155098e0ddc229845716b61b7c644865d0c9206443f9832080430bec0e08391000e033c021800b07f6008454488f3124a235c4b089951346005c1f482dd001e14ec218881d104228144e3888907d624ec38b8e9318ee1ada1f5cbb318822fe21f4ce671345008606780210e0e07041c8800b05f61b5c3aa87310e1e1c4438982a518ee0a6a010c2ff07220bec0e08017004202d64d180b5134900861c881c105f6033c00582ff0e1e31dc389893b0e221c744d1802111e50bee06781c1000e0fa468f8043140e0fac52c85030ab60c0c086899f0722002c4d182910dae065c40a88d7132a104c17d835f0b061b221f5c0cf0a0a106c28343e9819e043476b41c18722033c01e81c1021a030476b41c18722268c01e8007019e1b5c2068ed711e626544b0870f0e263bbc63b81c112750e4600380cf01320e4415e840d1dad0e4604c839103f23b5a1c8c0990816001c2da8ed700860fec19586470c5e0faa195c8f3124a005c36e86d90dae267c0cc860d10de1fbc15a8e83048b1c5c5c64043819e148c02182450a3d008600b80cf09e61b6c36b8021119625144a9894b129a003c29d859b08a6131c56488bb11722084422878107d233040fa85cc8043005c06784f30dae2c7413388bd11822c7c3b68acd0d7a3354379802118322662010c4710dae2c7445c87810fe60dbc36e81f50c920c6c1958020800f033c003871d01321c3c389810d1de2002c63b81b112750a6e0b889a3127625841c888d5129a0a6c47843918382230c27388f711de239c29d8ac91486100a0e0ce1f129d06c636b88f3132a25844a78e1f06ad001e4d28ed7019e10ac00389a30262024c52a80170db61b5c46b8961132a14ec26384171b1623cc00781c10e2e1c5449d898b04de360442c885710b621544108845163e28141c8843319822fec0d8837b08de273a0e0c4c7001a268463b8ab3111222144108a050862070456444179346267c209c99512c2005c20b8715082510ae0678ed7026201ec52a80170c5e044459581f9133e23cc00c81250856235c4b08995129e003c29d82e501661e743cb879b10d6281440281e91722268421ac717127504c629089ed144a148c0988da48857033c46f8969133a255c353800f0a760b9449b80170dae1e743cb886b140a07a44d787170e2a24ec5078992884b22244428869140a07a2211cec1172636f220dc48719a2010a20bc9950dae09bc450835e882725844d082930bc2262a0bbc6ef02ee2402205cb2b1dad101e196886287df0c1438483ef0882118a1a7c34f1249095e12b89ec867714ec19d44059be625821aac99f0047008c1aa42578ff226c4096825684bf3be453b413b8db21b5c2638adf1bfa26044c18a010275050636c86d71e7a25f209dc1410276097a201c4c71cc50fe63408126875306641d441f3804e07ca1f8ced70e1e31dc76b87110e962fac13088411176262c2cc83c8835725fc36d893b11ae23cc49289611c9a06aa05ac961129e23cc46b80cf0016265405a84c7111e201c599872110bd0fae68f8a5500d6269208dc8d7023623ca1ebc99d0dde242a1e4c6d70e750f1e19988d6874b131c4458ab2867723444a48a5b12b50ce648688d704c2020445542619316098449242cd859a240218ac8530a910b3647e8177862a241a050c8d512fa248c0408d64802f0f1c38e8623079202646c48357132a243400b8a8511e62a0c31387030e12267c3a582d1129e3a7c0bb80a3112602840e9897e81430dc438e83570dba1b6c36b859f14de0b3456e88bb1172230404180850322065442088450eda2f7466a833b074e0e8c28883390ba61c444c580a1187505de31187030e96253c4868d89132a1b5c46b8711131607943414017819e188c6c4871d06ae04344bf83d712c218944cf8e0d074a235c00b8177124a2f0c19943d79b1237cc21387a7124a235c3a5833287930f1c38e8623019e1b743898d8919c624ec1e4810d0e121d0c4a78a5505a20dbc492819d06ae265451a88f28793188c6718d8912fe1c2452a830511ae0ccc49243c78c46269476b8a0700db0f1c76b88f311320bfc18288d700da268c5428627133e24ac08dc97f1346253c49286dd13ae1fa440288bb1ae63ad449d871904a501b676b8899060a235c17f894f05a223cc1e389250c461b74035899f112e06646ea899506e2307436f87e91caa201438b85bc80d70c1446b82ff129e347447989250dae32bc4ca833312fe01ac4df89f90b2e04bc5e68e9918ae170a035c6dd05fe0c1446b806b195e253c4ca833312fe0b441b88c891152050c4b0853b00da262c137811a80db01ac4a7871500da1c64395893a878f3b5c3118a54878709c463841e782862efc2eb846d0922079a1e0c95b0c5626121dbc95b0c5226021d5c95f11e218ac4cd43a99a9a2b6460e43a5834e19ba1c8c499092210c2190c85306410e2653e89e31b5200e21c1c51f0842375a1b6c04d0e490d9612f8bde8667)) (q (ReplayFast.packedGroup 6 0x2064035c64700d6022a09dc71d02ee0f5a091c0071bf5047e3268ab311d103f617e82ac81bf04f439440bf8a0622742c94021940a29ba00bc86910821aca003c0210132268c00b8021000e1c3c389893b0086253a00bc0bf019e001c010870f0e2624ec02180990e22029c06f8c77002e1b5c58e8267117a2c7c35e84b901fa235c4c5818f132903f63a4858b187a204205fc00700421c3c389819b014f24ec021809918ee1c7436b894f06ae2c7445d88c10fd21db405f88f31be6029a05fccd51219029e067810d084e245a021c71d0dba3bc43a58a11102e1e9c492835713420b44479837706a9008600380170db23b5c51788f3004218d431d899f1346010c6058681014e09bc05f83c915ae2492053c7150e32029a05fc0cf000e008431d89a30c6a267c76b80430d020bfc5e48c0b147228bc00b86d90dae09bc1e488bb10d2182c304818d07f60ee472b8e6f002a02fc12c8592817f27b43fc812d019e153c2818ec303020aea053c0cf0e3619cc05c8551164d010e05f8007004218ec06789a30c6a267c76b8a2f11e6005c4a780df11ae0b94021892505da294c1738027014e063412b40df819e2ca453b806f060a1cc45308e02817f033c0038ed7017e235c18283a1169902fe00380210c76033c4d18635133e3b5c51788f3002e11344a782e500862494176813114a6026c17380bf0072009c053818d0ff207f41c5824d0b621c6c1148654814f1a0436c86d70c1621bc43587c7117a072458e81711a4a24ea021c6dd04a1008600380cf1dae28bc52a870905a20c1468e82ff0042074c19583fb0a46147c2248bcd025e178c2e184bb0aa21412010c0071dae1c2417f830514aa28bc4d2897f124a046c6ea83c6800f001c22680cf0dae008402182ed01be135c6c580fd014e1c3c388871318ee0d8c4c7887f1d8226c430a83df07da1c1c77883590e920a6c55a40a781be03f40108d8b0032010c26b82ed000e11340678961014e1ab4383811f131e21fc76089b10c2a0f7c28083ed024604ec1648dbd0f1e090209dc02100860bb4067800701be362c00c80fd12c2029c3568707023e263c43f81231d8211344d8861507be0fb428081b509ae23cc4d1897f002e0cbc38c871718ee3a4c4c58127129d048e6dd812302420b2208fc3dd0895029e4bf82ed019e26542cf80a717de023c0bf83bb15fd029e4bf89950a5e135c1f48d8b11e60bb400b844d019e1b6c36b898f11ae21fc0078ec11362063430a83df07c20fb42198707103a209c411875514ca1f1c42d8e710a2a176c0b880a7039903f60108a550085037e010804314aa00840218007002e1b6c36c86d701be25fc4ca899f0b3e25845af852f1082047c45d818d0ff20da439f40df8042010c176800702221c1c06f89a3133e1a0400b80cf0db61b644bf8641133e258412981831e01037e38a823a817b0264176815d0e96054c0f081a88087008476b80bd0086037c04c87491d7d037e05e8ed701321c3c38987110042001c00b8bd51de224ec36b8e5f18f1010e05e8ed70e2624ec04c870f18ee1c440218021000e005c36b8d8913fe2f546e48c79117622f445f88c110d22c7c42e876d02821d4c5be89a3027633345a3854511a502f60108d8b12c223cc0108ed70e1e1c4438980bd01321c74021800717aa31dc00b86d7132a0d5c4bf89a113161cec2638c2108aa22fc07f821310ba09740c488d6817b24ec04c8c770e3a1b5c3568d8b129e0d5c479890d163a303466a40439dae00845f7871d01321c3c3898ef10e9231dc49d81b10dae00845f7870f013231dc00387490e222f5439d88bb10d2037a010c007019e1b5c01080bd01321c3c3888c771dde03f40218ca281fb0c042064043917621a407e80bd0e2624ec387809918ee1c740218007132a25fc1f881b081fb008405e870f000e037e00b8e0d1cb502f60218021019e3b5c060840c8087008406780431dae060c2064043819e02642c587490f5e140c38380bd1c5e1fda010c00712fe010c00386d7124a235c07e802101321c3c38980df18ee24ec4af895d06ee1d242d387070e8a0b4445d80eb8fd20ffa010c0fd11ae249400386dd0dae3b5c0108c0b02ae22ec65180eb0e2e05520abc0810fd221044eb8945034a252a0aacc0b04a60524299896080432494021802081fb235c49280430e221c5438c8ed701fa0086010899c81fb24ec36b8c0b01d6163c45d87e907fe07b42da40eb98ee32bc72a40df8dba1b5c04c870f0e221c4c63b893b06ee037c46a88db11a61d246c4845508ae169c383874505a222ec3f48bf9076a276c042808311b218dc4618191032a26ea06fc713127602643878c7702aa1c4c49d837701321c3c63b8711019e1b6c06f80eb0f5e01444a7853301022844168830707fe1fb43cf87d5016220f4007820681d71b5c4858bd51da5037e389893b01321c3c63b8711002e03f4605874b02a60bfc0758ce303c2037a07ec5330db61b644a580fd0b4e2fa44a841558dba1b5c4eb8ad9163903f636d894b0b4e347c73c88e680872494021859f0b92001c36d80fd119a14c441e88411176055404c870f1775055607e80430b9200844b440fd8086167c2e48007002e1b6c36b852f02aa3b5c01088df02ae20f417f8841117629e439d893b0e2e03f43238c7682ab14bc2cf80170db61b5c04c870f0e22) (q (ReplayFast.packedGroup 6 0x1e1a08ec717023903be3a7862f0e4a0db432b8cfd0d2e1ac4365817b105206dc0b68654818b03bc2cd8ecd01e21cec11f80c5134615bc37687290e4a0864342820f124a24345ce8ba1139d03162cd856f018a22c2077c59b09e615bc37682ff033e3b3405780f10e7e268c07788b110ba2b8448d87171e0903be2b786ed0e3a1ca4392821912c2249429a8d5101dd03c62b78d34818b217469889a2815f31dc57d836c814f26542b786ed014e22e4454871506d9029e49286f909e61c6449d8013132a1bb4053890d0022329459288ad0fba39440a388d6814f1c64009819f0e2a12aa033c021132a1c74279856f014e03144c580130e3202bc49d8e8311522924492894f12fe0a2464482d905a623cc033890c818b029c2cd8eb4814f15bc45c88a9015e029c4c540af8dda1c6407d40a78ade1bb445c88a906da190c3948725043222fc42e884509c6166c2a3854908e203a4051c96115c2173a048c71706d901de2eb814301e100864ca80210122028c279801313163a3438e80a7124a01dc6fb804680ef235c29b859b0ade1bb4595894f00ee1bb40898d4e814f028c31d84f300263a3438e8aed0e86011a051c4f30026262c2cd8e8d0e3a15bc376814f124a243414080a70146268c47982d5133e1a040cc83a9155e2bf439d86df0cca198c1a288bf06fa0dfc5ef84bf038d029e49282810b36138c746856f11ae05e429b805d188627f4619801d1066282410b8345140a215c05389a281231c7404880af1bee04c2057c0210e3a13cc06280af029e041638b802c818b2d9472680910c6a00844ca84f30ade1bb40cf8aed002238e449d871913162dc40828c53009a0db43f188ad114e20dc4208a051a8210fc39d82b1018904161fd810502271c5c026410590361f8a048c1d30042265438e84f30ade2d94048814f037d02465b2871d09e615bc0cf81be8043041404880210122044c67e8717015f1bb42798b868043109c0104091932a044c38c898b020a024445d88371bca293a048c0911d1a265408987191316166c31f80af07ee1602057c59b19fa3ad2048c4f302261c644c584e3020a0a444ca856f0e3a024409880af19fa1c2c4a04113820a0a444ca871d09e624ec00d88031172044c097859b1316074c009412f92762ecc0978cfd177a0244108412f82622452089c995020a32944568837003622e442b883f0c7e15bc3768e4d16ca2ecc089891e820b13cc213810500261c6449d81d31c9a25fc46b8925176627d458541058c7e0fdc082411d99d224ea082c98b084e26542b78a2f0b36231447e89010c062ba2057c2910ade2c8408e8aa880430a444ca856f1c9a274c59089bd1552229c01088d0814f08fc09c4079934a01f404c80a70a06253c29380af00f2041439a870f0ced02be02889a50e0e1c0c03e80990e261c3c51e8303054224ec63b87110e6a195c4d1898b0c4602bc58e8851117623c441b82c4815f1be45b28e8d1246103c48e40a7934a026438780a7025e02bc4a7412f996e0fd2057c9a50e2602644d189a501321c3c053893b0e0e02bc39a82a11aba0d72057c9a5013231dc38186230e0e01f432b84891a1633446ae8a3d06061ccc4928b6510a225fc47880af1185029e08286770e6901f64d280990e92029c0cd812f073205c40c5835700fa162c28185050f92120c26d407d92c2243426c807c83533a7c35e407d8e921c1c492830305a21c3c388898b013231dc49d836f03361be414489c30dbe22ec45c88bd11821fa458f876d156e2a1446b807d1342033c61a8265198625c41cc84e30f0e3a7c0b28c291391062e0978171134a029c0cd874901320d5c0c5871100161c1c49d839911ae25845f2897f04a614cc0a4879105ee23ca0c5c93b064e0a0c1b7839903361d2406788d712e23bf410d82e100ba1f643ed8a050fe2200c0c58cd511e63ab42718ebd0f9e150c75a41718e262692097c9a50e262694053819b0e92026449d894f0e1e1c4463b898b181606a46c486ad0c461c1c56982d1060e243446b8961124a002c76688f306ee033c4b88efd097a003c0e0805d03920fec03d807d02e214841f183e50b2e1d1445d812f0fba326c56741c9856e1f9405841c18a3e148c2cb807b16261d120d8c4e912fd06a64d280a71276253c60587111316066c0d4890d11ae25844bf892505ae0ffc0408533180d06a64a78ef11349069637c86ad1239066e3a48707061237c404c803d16ca30144d18a7711e6253c486871312761e443888252814f2694387818f134213644868a17133e190c26c8d890c7e026437a87131276029c055418f942e362431f86230e261c3c7bd402392a6255448c895111ce0a24011413185861d5440b412f9172211445d88370ace13ec07385488203289c11f89b8812f1c5404b40dd8e9e090c20d870281b30bcc00a818f001604c404d8101025e147c06c838701ba321434f8f4881b3026c097851f0b3a0bcc38489fb19d63a2c01c8eb9095a0fb473883530052088406c412f9c2e31443fc409d8a3e148c097809c831f09ac509417789662fe207fc46508ba137a017c53113160d8427480ff005e22fc131825d10ba06220b8c539168213f20aec27f0025055e1258e868167003c059409d813a143c5794155803620fa0a9cb6500210506220850a827b196443a88ad176e1504392408b8c5e) (ReplayFast.packedGroup 6 0x32fa078c4f30e3a028c48640e98e3a13cc051890d0e3a13cc051807701d224ec016842711ae253c5f28ea281d31c742798003014601dc020802c81bf262c2b2820d12fd01de00180771baa035e38c898b0aca1bb44bf85a70dee1c5c05740d38aca1c745b281be814728bc0a740778006375438e84f3000601dc38c898b0aca028c020890d129e2c8419e80a7915a1f7405340a985020dc41698c88814f37cc213870d1249028e38e84f3000601dc38c898b0aca138c3768717009a074c4868e41035e1ab44928e8d0502366a03bca2f1baa053a030c841007f09844bf402193462c7c08f40059da2268a001c0030dea267c0108077071e01844ca856f000a000c01f86e10dda312c4568091906e1ecc486407797ca000a030c0030dea008400284d7133d00fe37a8bf71951000e00280211d02001435580210e3a13cc4ca856f0dda000c053898b0b36368449d80a305da00fc29a85371266294c46684690d8d00fe148859b0ade1bb4030873f047e289c03b88570bae31f41cd8783197e1e3401f40778ade1bb4454809080c315bc37688b9117e217403b403f89c622b445388b1106e202c42e84fb0a922ba42b8803f00c1028e4ca856f0dda000c053898b0b363684051890c814f001437684f3014d000e00286ed09e6000c4c580a780261c640cf893b012e0042001c0050d5626542b786ed09c6166c001830f014e2814405873f0e7608fc1bd85470a92126c069831913721e1432583d5110217e43ad40a78042265438e856f0dda20cc45387291ec60c940534003932a166c2718021055e1c742b786ed010e20cc4538729064a000c48080a785da0a9c02884fb0a6a294c4a24003932a15bc37688a70e4a13cc394821910aa20cc2cd84e3000a1aac0108de50af22e8417c801f128a14d469f80030bae22e40878bde810f2814405873f010e1cea051c59b09c615bc37684f316420cf445688a715fa20dc502880b047e289c2a3854909361dfc4dc880f0f4a019c05484ff0a6a0f3423783e6810f08fc2a38549022a126c1c04005804226540518e4d014e037c279801316e2262c5b182af0ade1bb4486897f01ae02bc2948429000a08fc07488ad114e20dc4208a291346379408c88e5010d03a66528434800b15bc37680051345037e27980210146029c06f871d023a18d401686c70e32262c07882f3149a01ec0828c7701d10416010871d0146029c06f810481e3265431a80a31c9a13cc010871d0ade029c06f802d0e3203c45b886c70c020abc37689a317ca312c4bf873b047e22b445388b11452210442e811915c206ec043411d8e3a0474094c7550e05047601082f30e1103a64e6897e81bf1c7417b81ad0e0a1d545468637035a2dcc64240a78042029c06f86370539037e0518021132a1c74279856f0dda053c36380df117622e441b88a90e4a1ca41928a5f00a213ec3de8715190d037e05184f30e3a053c36380a700420bb4726899501be2f9439f873b06d219ec63b8a250ff20a8c0d9871508e6262c2df8465083a12dc25c8d511b01037e176898f009228941b483fc814f00840518e4d132a1c74279856f014e053c06f80e91345037e27980131c9a00844ca871d0ade1bb445d88b9125222a406f40e996c6340439d83690d0228944b1898100f609e457040a781462d8c72689950ade1bb44bf852901ae109c46b844f132a029c4bf40d781e2029e36a899e814700844ca84f30ade028c17680a70026262c2cd80d71752361206bc71d029e2c32053c02101460bb44ca871d09e615bc6c5838f0262149c05380d7131628f40788d510eaa17542fe8369075a1d0452f89a30d5e014461940d780421c740988d8b132a15bc376871506da01341d740a780420e3c279871d0262149c0518d8b132a15bc376859b13161c6438a893b06da22b406b88370dc2029a06bc04d18ee00844ca856f0dda13cc7b3894f04e610b2053c4f30e2a31dc38c893b0b4a168c2cd82ed0ade1bb427c84fb07c2014452f832511fe229c50287f1014e1cf41b48a250ff233ac04d8a931cca3ae2053c6e30e6e0c6c18e80e7007e035c3d487a30ef207dc0f88ee112c9028e01089950ade1bb438e80a701d222b4458883710ba04741c7813101461c6449d80110dc22434010838f132a15bc3d9411d81d2229c50288ad106e029c010899509e61bb4009898b1346138c2cd811d078a1bd4582411d8e3a2fbc3aa82f11cc103be752801081d326542b786ed06da1c5c09440a78042265427982f7175203a46c580131316166c053896312ce240c46686f50d02298c6f240a7932a13cc009898b0b36138c2b789a315c2216441b80a7078903a601089950ade0e3c4d1831112c209bc062c99f014f1bd460a40a39316268c257859b1bca2b844814067807e039c06a40218042029c4c580671d1a24944ca859b09c615bc37680c5117222fc454884510ba1c941b687290a8e1524238864301d2086405140c5932a166c2b786ed176624ec0628837115a0242062c9950b361cec66e89950ade166c39d8e550c862e7411f84e30dda1aac4b0899f0a6a34fc52b84f913720f8c415884d08b6151c2fb880d0cce22c410c872880cf2654053898b0b36138c03380210ade1bb430080c50d5603bc45688a7140a202c2a3811d009a249437c8b9d176610f439f823f1102126c3258783051a))))) (q (q (q (ReplayFast.packedGroup 6 0x141405080511a920a64493891b123e1ba45af4055807a3a3402a893b0e2e137203bc013119e24741cb8d7080b71c7401e89331d1a253c19e86ef00b6393402a893b0e2e0134334892480b71c7401e863f0e061d54499881505a2253c37781c30e2e0134136892480ab1c743778291061e004400d893311722ed2023c6f510d621a445e813d1bdd00f64a7899f008e1bd438a803d086a006c45c825319a500f602d874d000a00f45f787031baa1bd4023829119da04fc66887170a3e24ec2cb801b0d1500f6002829100aa1bd438e892505d200f202dc0470dea015402d405d93ea011202dc6ef015610d202ac6f5067a1bbc1a580551be6109c49288d706e21d9c2a9873c80ab00141a586f5008e002c38a82530e2e24ec11b8758808f001402689c1114e28144cf86f500aa0d2c0f684111bde0dc4023825280ab267c02689c1114e28144568869052201546ea81ae80ab225c4d081e91cb5011e4928df3001500f631680e4800b25c4001c005008e302c001400580ba011c03b84f3007a262c00987191a3e24ec38a8c77009a2a143768004807b011c03b805d0006025c01e871d09e61bb42718565014622b445788a7116620dc3e18b1f140a1db44b0894f13463bf446b84f91a5234fc1f1805500b6035c68f8a07133e188c37a85530ee2289c1b98d3d139d035e4d1894f12c21bb454288f31d3e0b940078d3b15a2056c0a2875b0e7234f46d987b90d0e0dc461140a38aca1bb4069409792fe01744d1804701ae0bb404b8369059201ec1e18077014614ac4b040a39932028c41f409781ae01dc4b0894f0a56025c4c58cf5014622e204bc05d00ee1bb42798719012e24ec38a8a85009a31dc26640d7808e13cc06b80df060a03a40098c6b124a1c6449d8b6500ba253c4798d731002281411881a281d325fc4c5856516ca017437685a7015e1c5c36940df80ee3c3406f898b12fe249422283471709037e5b2805d0dda1c6449d8715009a31dc6e940d780ba268a053ca41049e0c8a051c047141222a4123405d808e2cac03b804700061d345a18caf112e28f4122800309e6011c657801313161d3451e80a70146134c01c810b00ba035c6dc88a90e0e0b4449d8e830f26249206bc003195e13cc009898b0aca1bb4026871707b6000c7418caf1d1a12842c7893b008e000c3a68b43195e035c3498235047223d44a88407124d035e026864301ae000c023874d16861aac3b18883154a1a5206bc003195e13cc009898b0aca1bb445680d386da1c5c07d40a78146011c0018caf0e9a28f427980131316138c53b8b4300ee029c572825b115a1c5c65f893b1d060cb41c240a7814e16e42f881210a41029e01c85b702a1028e0238b2b006600dc0238003195e1d3453b8077014628f405385970a3e07ac29040a7814e137438b8bbc814f13cc009898b0aca1bb445c88a906da1c5c1ed40a3806600dc00180470e9a29dc5a184f300ba0bb457b809f009101760018047195e1d34279801314ee096c45d82531d69011e03b800309e61c7402380a3014e1d3469580d313161594486896111ae3bf4479800f00ba0b8c3ef8d29127620ec41b87a1115a02c4590807b0b5e253a069c0a7008e000c05186ed09e6004c38c862f127627bc38a8f61009a20bc45687dd09ca2432053c0a3008e01dc00186ed014e2a1406987191276268c356890d0de21c540268c771aee133402e88ca81a7028c03b84f31dfa262c2b284e30146011c001890d0d5a1bb427981d1115a235c41b89ca814f01dc05184f30e3a025c4c588d712c224342b2805d0a7230cc694804d106e22b458484348147011c03b84f300062fbc3a689a3007a028c04b8d8b131625844bf852b1286267a051c0770006011c5f7874d007a1c7406b802c808f000c023875117d6000c02387510926028c00180470ea201dc38e84f30b921bb47668a85121a05e46ec893b0e32262c06f84e30aca286c4d186410c021c5c026892506da02bc63b8675050222b42cb85ab0b5210b425c8d9b0f361fa45fa85210706040c1be85eb00f604d43bf87830b2a358441687bb08d6132446b816502120682051c0a313161594271807709e61bb405388ad106e243446b8efd1395029e03b80a31316159427186ab1b7232fc10c80a7121a1bb41b686431d9a24fc279814d1dfa173c23c823c814f000c051898b1b7232fc10c84f30aca1bb41b68643008e01dc67e86ab195e243444b899f127e17e44b088d71dfa23cc2e7814508f211dc12440a389e6000c6578012808f000c051874d0cb6000c02380a3921a01dc27980030dda028c01e8b65014e1c644c581d101a6229c1858a0518d6094c2c040a780ee000c48680a3007a1c74279893b005a006c18588b918d62ef40098252814713cc09980a300261c6449d8ad31d06006c3f388b9124a1be415a89c301d23762051c4f30dda262c0e880a7014503a633d818d1b81011e38e84f30e9a32bc6ba80131d1a011a053c8a9129e02a449240a38a7e028c4808907118a23f429683508147028c46888cb118e0dc464f40a38aca01740518a1f076222b4246891e814725243b7891880ef000c6ea80771276000c38e84f30146029c3a88041102e24343768ea50155029e074807712761bb407880a701561bd4082c1d3133d029e03b80f1000613cc074815d13161c740518f61014e) (ReplayFast.packedGroup 6 0x31dc03e802b143600764bf801d129d00ae38b8713134a0134138804f195e268c0008925009e1c5c0138713134a03546578c0b18ee1be401b8ef7117222f458f884500e6253c1b8802b0a7e156c01c88c10eda27542da806680731c5c38980d5009e302c6578001124a1be477b88c10eda22e445488bb1082269401389d50072002c05083251292232c4a287270a661a72050c001124a013c1b8802701aa275460585b5195e00e419283a31346099c4794073814219b201cc001009e03546058caf0016085451687171e9200e40958d130a0900e606a802700020c8c0ab85030c3618846df8eba80571c5c38980d5009e302c6578001124a1be401b8ef7117222a429f802713aa26944bd863502361c9c192894f00e608540158c6519f200e40ab82ce80e7013c65789a30e26269438b80d5009e302c6578001124a1be401b8ef7004e27542da897b02360dc4057855b11821db445e8b1f18ee019e74f86bb074e12e409a85ec806f14fc02780d50002009c4ea85a700ce22f458f803712f6094a01bc04f181632bc38b8c77004e00dc4a488ed130a0f04566403781aa00dc02740678002249402786f901aa302c657871718ee009c4ea801519461d84005404f8e2626940008717124a013c17f84390df231dc38c898b011a018e4ca80618b3602cc5ff404f8e26269400080270e2e24940458c770eaa205c030804f04e1018637c89991336253447883ab0cb20dc45d28acc809f1c4c4d280010116249437c87170b363bdc45c804d016500d6726818712f9009e68f89e50e26009c0e980d5006a00de657800a806b035431b8703000201cc3aa40338baa175c2638e74804f0004030871701aa32bc63b8b65009e328c45c88a90e2626940268deb0e4e0c941b6855b117621043f4898b1c1a04cc31b89250a0a140c0288cb901d213a42d380331b76009c1ec861902022dea019c03500662e3c67c83fb031a146c08180810f69009e31b8027006e029a013ccaf0c6e1c5c0008cf900720e540d38bed00c6009c1f9404f8e2e013a030c717009e00044928e0d02661c4c4d287170276262c026806711661db4065810f031a22b44208e4d0c6e25fc274861d07f6018428d410f8dfe0acc483897d129223440a18e1a81971c5c0008925134a04ec4c5804d00ce3934065406180c23cb44be40cb915a1fa40008133124a2d9451581030502032a085c8170c6a1d3c1604109928e15744a64103983a0ae423a8948820312d425485ec81e3122c53540e9866e2522073c48b09021952072c901120632ac47040df807a2432000c7190001036e401885e800300040b840bf94d202de1ab899f0c4e23ca000c0df0002262c38b89950b363a944c5804d016622e43d840b3915221142b08b7f01431b6c0038546810f14bc29d88d08013262c1bc80870b36158438e875517de1bd46f788bf10ba00240ff89ac80131c744c58379010e166c37a8def117621a42b0875517de1a941fd80a1022e148c03d80088143262c1bc80870b361bd46f788bb10d21a9445e8b1f066a16fc3a981cb0141021e4cd894d1332265c478865903960fe4212897c801322ec45c879b11520024590894e8013240447088c5120614ec059400181be262c0898009000233fc179843910f21c5c02cc9951bd60ebc5bf40018e2e262c06f8113001237ac38e80671162217445380d501ca18bc1e58d8b09e60abc18780591c9a26542b08001129202dc2748086800315846f58001118a2b9c48340018ac22f94479897f134213a4000406796fe1c9c485833d12990166317806700b2278c34d8cf70c2e1912033c62f0e120e341c582bf00ce00e202cc62f11920f2c6c580150e061c2402c83890c3606cc06d80bf07e6009c07340bf81aa140c05f81f301cf0d9c03140e58e3a037c0048deb0226262c3aa88171802258438b8c77132a2c6c4d1400981be1c7417684d7001239a206fc98b01aa1ab406f8d8b195e253c08988f31346039417688791132002c4bf81270e2e31da072c9a31b1623cc4a782670226262c48689c1115e229c58f8a050e2e268463b80e5189a37d444c40e5934623cc4a78267134231dc626889b150a1d844bf40df81aa1ab401e898b121a253c4cf811114aa154c4d1862301be23cc08983f9159a25fc21287171341037e48681111346267c6f981970306002c46b879512fd033665781d3001500761b088b911522704486400197122c8419e82df114e2bf4502880b0d1a00042a48547003a0404066845702e61d6a06ec6f710b221544208a05008a11fc39d405d80ba33d206bc4e30dea166c60a8903106a233206ac713015700144d240a3802e2652050c3fb1c86147c4c240978596358c6934089898a022203bc3691491019e210817c80131c5c00440638646093c102405f81ba02b200ecb21136e0cf41df805f052a1ba437182850a92151c57e80e70936007202dc2810f950006080878b0f4a2c84458885d114e202c45687dd0e7e0dd411f833d0dde0074000828501aa0a6414b854b00c605d40f3401d9642229c405873f06ea08fc19e81010f061e94277854900ce007414380d480ab00f438e894f067a1bbc1488003102a24cc1688e8d00ee016c02a85971c9a147c67680ad07b207ea02ac0030dde00f44a7833d1d1a01dc1488055117622e43ee87e9108222a4590855b015a)) (q (ReplayFast.packedGroup 6 0xb4401e8111060a24947418e8d006e01043f488bb16ce165c05c82528083000449d8925051234345fc8c611e6100f603e803b195e037a01dc03d0082011c000803b1b1631ac7068637124a3a0c56982d10df2013c0058419148e19ec0e0404f80fa00047b0871d1276252448388d101d2006c6aa80a5161d011e517800b12fd010601e8047000224ec01e80411a3e253c51789611316013c299818311ad013e1b78cf5117621044b08d47133d010601e807d000224ec01d8d8b18d638344928e8315a60b4402080478e2a07b2020c98b19ea22ec45c87e900362f6c462403d929e268c023803d0016000449d807d0082262c4bf832d06de33d4460876d19890106000893b00fa011c4d1803d00161c7440980510e2a01343398d7701c2052c4868a55060a01044924047929e00f4479800100fa0b44384864100161c7416c82e5124a00b41b188d6807b01f438e8001007a011c4a788f305b20b9449288d70766023c0378dd1044e0fbc285404780fa011c43c894f000224ec4d1832d06de23cc133899f07461bd42a98f5c808f268c000803d05da2494182893b00fa011c020c04112fd011e000893b007a0bb4492828900fa0674779894e8083253c4798d7311ae03ac402403d80fa1c74000803b019a00b201dc0df00f900de3a68707069637546578001127601f4157828906ee322400e88a90ab6162401b840d00d20fec4cf80011276034c36c88f312c2313c4a740378e3a3b5c7b1402b803a106c676401d8a0a140c05d80ac800300044928717003a00ac01e804100ae393401b803b130223b46fb8199076e1afa01dc04f00ae00dc3a7802b007a1c4c4d28e4d008e01040008925003a1c5c02988f511ee37dc5f588e9118600ec420806480a7013c02b80370e9e00ac01e8713134a3934023801d000238d438b892505aa01644d38df717d6258c46c852f001e0204032879b108202c45e381c500a610043f482d50502358403f805b032226ea032c8bb01c62eaa02cc04f00ae00dc3a787171bee2fac02c88db119a17d4314806480b3015c01b8df7000224940cc804705aa013c0158281003a38d438b8081112a0ae43f488bb166a2eaa027c057006e1d3c020803d0002249402382810056007438b897d132e266447885f51bee2fac4af8da311a900de015803d1c9a010400e80011c6a1c5c63b8c81117621a44d1820b006e265c77a8eb2806f00f438989a50e2e00ac00e8e4d190222e44548047174201642ad85730ac2262c38989a50e2e00ac00e803d00ae393464088b91152011c1a1803711761fa43778041000224941408e351c8219cc4798787009e0b5427684eb11ae02043bb82b903221d7a02cc03d0e26269438b802b003a393402386ef000238d4057404180b22694020894f00c70c1c5084059807a0104015801d0e2e1c744a7830719fa1c245d4899512fe188c0ed403d808e007403e803d0ea2124c38c801d133e262c01581b1003a01f4023803d1436188c3778001124a0a040158e350e2e39043c3877d117621ac02c8df708c2307c198405984a63202023c041129e011c605890c808f011c00e8001005638d438b892500ae33f43a780591222243c47085f51bee2fac1a486e9039d0166015801d0e2e27cc311863b0129015e020894e808f01044a787130e2e243402c89a50e2e00ac00e8e4d190222e4454803705fe011c384403780061c5c38c8975006e25b2023c001003a00ac4d28e4d0e2e188c1558c77190222ec43483bd1c6a3acc45e8b1f108224942e08015008e013402b867311ae1adc4c5804b0a622dd45e34047803a1902020c17102261c5c1cc8001124a0dc402388b91152270402088bb10d200ac00e8b8d121a28bc72d4047803a00040158e350e2e3ba2020c041000224941b8801d0e2e268472a8122808322e44548003000224941b8801d005638d438b87250e4e03dc19f80410e322b6c4b6897512d639cc2c3856908ae2f841458776808322e44548727064a27041cc890d0c461c0c3848303165200ac00e8717000224944bf85c511ae1d34199402b803a1c5c00089250056010404c89a51d1a0134023894f1caa2e341b8862300da10b406187191141011e03180410e9e011a031c04100bf02640554047808228cc00e800117d6017a020c01d0056010438b80010b89010638989a5000625c438b8673134a31dc015801d000224940208a1b181603843118ed71316268c479899f1c822b8c02389a08083015c138402b803a1c5c06a810d008200ac02cc1d91316015e38b8c77134a013400e80011d1a018a015c01d01aa010438b810d134a01340008cfd057a07e4099802b04e1010608689a50696002c2148041007a065a01bc97712de033c101402b803a00047468717124a00ac136894e805736d4030890a804f131c0d4401d8e2e00740268170803b09c401b862f00ae00040158037003a18bc013830d0e11007601580370132007431780270002249410086f9037d007629f80370132269400e88a0806f1c4c38c8037003a2694726802b1dae1c5c0008b65114202ba027cb27040100de1388717003a00ac0138713134a04c402c401d8e321c5c06a8caf18ee000449280cd006e18d44b0804f0e2e00ac03e8caf0e32262c63b815f0039013e37c821f007322ec420898b04a625fc0c388d6806f1c644c58717195e) (ReplayFast.packedGroup 6 0x24ec3888a2f134a294c02682d105da2494741806d051206746448f5911521a2409186df1a722622032c065145e25c452a86230c76019e0278c7705da14fc0108e41008e0014000859b0dea1d6445d88690c1618240c683fb13da1fe46ce812d0b86147c04f805880cb28bc01ec8f300023a0c2da800112762494144853f009e008445b87eb10d600f4720871d013231dc05b8ae2809f00840328013009e01fc38789a500ce000c217407f800224ec01080650026262c067804f008e0014045877500fe02644d28dff0006251c467832d0286166c57c407f81160084032804f0067004c4c58047000a000449d80330b361dd42ae810912e6233c4bb836f0dea050c03f8a430e7d00ce02380131316166c3ba8001133e1bd43ac8033117d01b60028e4d00810196032806c807b3a340008005134a00f449d406580ca022e00282ed0e1e294a036c04f00ca28bc387871500da2692032c70f00c901ae3408759117622fc00b885d06762342032c00500ca01ac181881480cb019401087070e060c0c01b864080cb013c01080050eaa01940458057006d022e0028755009e01ac032881480d7013c38a89a500422d8c035404180023a0c2da804080cb0004010800505a20c0c17680371d063934020c04115b22ef2019c85d0066268a02dc06f060a1c24002817f0002110454c82a91ba2142a027c0010042011c02785ef084e262c2cd805b177a22fc42e80650132268c180807992e215746984065860a001440a405b808e00842f7898b0b36109c0028001127614940eb8b63019e016c04c89a51bfe000c03c405b800a1b1c5b180470b3600043028758809f0084002805b16c6019438a8bd50e1e0014000893b134a013c6ff8003019e01e66d0894680cb016c000893b000a0c14010870f134a000c7268bbd117222a4032801f081a033c00989471bfe1f12032c0050eaa29da02dc005060a008453b805b0e1e1d52028c0011276249414481ef02d60c6c19282a48043014401080990e1e31da02ec0471316166c3ba8005000224ec39d88bf10ba01742ae84af00662c4202ec07912ed00860288099134600840288047000224ec02e80651a0a0e3c49289c300e722fc42e807280f3251c4ac8e1f11d501ce388897112c2262c2ae85fa80cb0084028809912560194388898b0132011c000893b004f253c1b7859b0e8222d4013406580a21c444c58021013224ac02e80470eea0014000893b1b1624944a789c30b3622fc42e807f0066050c2ae88ce80bb000449d805100ba0084086809900d224ac54280470e22262c2cd8027111222144108a05152a239c4a2872f098e140c1f08c251195009e542802712c10176010805101320004034892b0e3a011c49d8711147a262c49285b300f2156c2cd89c3117e217401989610a76235a010c02112fd0146010897f00ba001408b80650c6e188c02e805100022694002875514ee01b403980b501f6156c5d389e70a0501ce49286f9000224ec4538a0504622da2036c9250df201ae000893b000a00f2032c05d00c9019e4d28003000a000449d8f250ab10196002812880bb269440c862f09ae01aa028c005102e01943aa402180ce02644d1850d00420174036898b008e000449d805100e6233c4a38be7145e14f4475407380a218d4036898b008e15742868021000a017471c859f129e235c06e8ae880a31434010800500ba38e404c806d1316033c023859f1a3e25c42ae803310b2218441b88410eda2b140288047000a098407a885e80bb1bdc01080050a1a3414363809913460c140368b711316033c023859f000224ec03989251d062d9c0c2805d170a22ec45c88bf07a60fec03d8083010a1fa43f9885d00fe04d4045861d031a361c3878b8f091e253c1cf808f098a157c28b408f85122dac18d81670ebe214c0f88782811718dc700407f8bb6175c2ae816280e702643878021000a143468286c7060a0004036898b18ee273403d89ed144a382c0da8393003234da036c0210e2202aa033c021033e019c0028e6880cf1bdc00280cf008e167c286800112760b44181830505da38e44928e8316ce0a240bb88bb117e23045398081010a20dc3f4884110ba1db42708cd91196268c46180ed030a15b46f68bf107a60ca424e402180ca019c37b850d0e2a0014023800103b21c447498c770eaa2aec40b88bd150a0082033c06500da249437f80670002262c03480470b3e1434002870f134a1d542b08ac7102e06ac369406d80ce000403480051276362c38789a50dee00f2033c00100d21bdc033406986c638344ea4067808e019c29888d680cf011c000893b00ce362c17684d710f231dc03488cb1346230c70f88cc80d331dc023894f11e6268c4b082091955019e023859f0a1a00040a440658c8e02644d282ed0115016e002809914a600da02cc87f0846349a02bc005021a2052029c6f519aa1a047ae404f87960014000817f00de0ecc00c8a5f1ba20502023c005132900ee73b801b100500de04c89a5000625c44cf8099006e000463886f5003200141a080011276269401d8715007b253c4ca88f311ae09bc74c403b800224ec0028e9a806f026400280011dae00dc13a890e806f02644d28019000a000449d894f0036200c76c836f0dea3a340928e76800b00dc002807c806f000449d803b195e1d341a587030e0e))) (q (q (ReplayFast.packedGroup 6 0x13bc2a48317043a214a004c005000224ec004801712be01f4356875102be302c4928707119a2b4c481837705a2006c3f38bda802f143400280011bee005c40b88790e960c1c17f802c802f00146fb801705e6000417f8ad306120c1c49d89951d2a01f200bc00510ee1c1a004c50d000a172400482f312c237dc5d488791de21c245b18623003e262c4d1801711e5007e0028ef105e6000449d8ba910f22d8c4fd8ed90e1208ac05c805904ee06e41638169075a2ad200bc9a519b62eac03088bb117219943318869108a267c20481930b3e000449d84e90ac20c52004c50d124a1bfc0048961000a080477789a50b92000431f8cb3158601bc22085068013002449280011276235c04082eb02ed0026002830700110016002894e80132ea44b04005802e249437c8047003e00f4169800112760c9c1b58027037a00840048ad3000a25fc4d18e4d066629e40bb8add11ae22ec45c88c1010a020c42087f30eda0c6c1198161084e258429780310d02028a013c03b0043000401380330c02004c4c580170042007c023859b13462ef445f885d00f100ce4cf8027019e00cc00b892500120014000893b0df20042019c027001200040028e0d1061009e4a7803d004e23cc00b892505a6000449d836b00122b4c08689a500363222013c01f1346005c49282d3000224ec1b58c09100a20043f48a0507d5008600480170042007c4d181d3069d0086010801f000a18fc1774021802e249437c8001000a002449d80cf0c0e004200bc009000a000449d802109e6033c01380171be603ba00bc021008e13cc01380131316157400b8009000a00cc4cf846901ae00da019c0170042011c27980270026262c2ae801f0066268c61b8597133e1bd46c14033802e0bdc013801f0065009e004890d002e0e3c46b802100062694756801f0042005c0e989a3008e138c2ae859b1069008601b8021133e001400b801f0012000449d8d8b071e009c4d28f61121a006c06d4027802e007c1c78d8b002a1d84023800112761c443878c77004e262a010c02105ee005c02b89708043005c00480410852180400f8047000a000449d80190dea1bac09280370d02253c1b78021163a303435c40418dea25c42028009008200044d280051965010600b810d0e3a0024000893b06ae253c4798053121900de00f89a2802f007c0048047000a00ec6f98d8b008200dc48084c3120e244c12a89030a5e18942638c93002e0e7201bc01f1346000449d80410076362c6f9801f008e001401b8c0516c61d54388898b17a631e445d884112fe322c4b04037808200ec6c58df3006e3ab4000893b16c6007c023859b00d623340f28944808300ec6c5899e807b0024486403b800224ec00f8009008e268c4bf859f0dee23cc4a787911219008e01d802311a100ee29780488043238448188c512260824072401f8132000449d8009000a008476c86f9124a1b5c010801f0c5e02644d28009008e000449d83cb0de200ec48088c506de38246e7898b0e2a003201dc01f0df22494000893b008e02644d2862f0796253c00d8803199a235a010c01f00421be46c589248043001404c89a50006000449d8009008e0084482894700360dbc40188b9199a334c52485971c9a02a46564021803e362c00f8e0d000202644d28009008e249456981330076070c0ce86ef1b29007e0008099134a0024023805f003e0af40108037124a2b4c099803b033a01546ca403b8012011c002800112763934166823716cd00de002893280433a345b182f700ad007e0028099134a0024000893b003e008437a8e8d1e8a243c1e5803a8043001404c8009000239f200fc00501320024000893b0c763b6401b8b628013011c00280011276008400483050082026400f89a5007a000c06780131bfe25cc4ac89470f8a262c4568841191625ac15e803680830024020804d04be016a026c00900420104213804f1c82011c00280011276033c009898b12e2000c271859b030a249429280bf1902063445d89ed108201ec647897e808300243a186231346011c027803d0042004c4c5804118ee000449d894f0b3601cc54a4041819e31dc4d28e9300062c6c4ac403d801200140bf801906020302004c021007a00241818041009a00ce02b8032809b07e40044041801207e4027802116c6000400480411df622fc42e88bb10d2210401e8047000a1d4c0ec898b12c2021c4bf8d47142901060028e4c804714ec4ad4009804200f444b8021009e00f40048037000a0252004c041134a013c0108047000a000449d8c770eaa01340048707147a0b444928e8305121b7c011819d0332364c4614009809a00140208755004200044d2804f007a01b417680091d8a24d405c404d8042267a024c53111990106000893b0092249414485b5009e1c444c5803d004202641bc8c77008e00147418e8d0ba2166c36f802300ba155c02082db033202b442a88c311d2156c69140498042267c388898b009200f4010809906f2019a024c04f013231dc388803d0042267c37a805c807b00844cf8021009e39040238001127601344c5806509e6000c2ae84e3019e269404c8c77007a0bb46f98097016e01240ac8d630ff20da40968393045e166c37a87591b4e22e41478b57108a0c7c2a380d107a212644dd403d945e013401e898a809b013c01080050002) (ReplayFast.packedGroup 6 0x1417f800100d2004468f80d90b6601c404e841f1d821c2430a893b124a0ddc00c8bb311721fcc028816f030200a40788de7164d00660088003000a002c17f80011276165c00980190e12147c2908a890b36262c11580b91a3e107c30a80d90e2a2bcc4928c770ce60ddc4e1804b1172140c3f98de700a208b200cc0050016302c7264017800a002c0018c0b05fe00242148017003628e4384897f11ae01bc06487f50032078c1a980fc803b00444d1401b801600140088c0b001226542b189a2802f1804008800500160bfc00484290e121904002800b0c02006c0088c0b134a005c37a8009132a0c444c58561004d006e0028a890015005e2cb80050016302c17f80010e1202e41374015800a002c60580bd19c5004e0028dad001500460028b2b0015000e002800b12e2000c54489a48017005c000801100fa002c0018015000a1d440098a210da1005e005801100fa000c0d280048023005400580cf0026002400280011276005c3888bc313163bbc00889a30dc226544b8859b0aba2b840488858802f002c05540158016017a007c03511a9002e0058013000a003c70686371b162f0c50d8925002a2692007c00b00260014000893b001e0264657862f19523b5c0a9400f9346003c16880051422002c000802c801f23cc0058001001e2684387802c801f002c0048429150a000449d864318ee04dc005897f001200144d2807d0e223bbc77889951316235c49284c7007e003c37f884310820ce458f882310b2065479b849f0311002e009800908520014000893b165a002c00b89a50e1e04343a58eef1de231dc542892506ee1be439e88bb132a0d5c4798821098e00746374017801210a40028013165a002c4ca80131bd6000449d800908520014596800b0e3a005c00886f9124a0e3c486801b103e2a144d184c711e6235c00ec53b0012003c03a4017800a2cb431b81d4802b39340098009000224ec5d988bb11721fa4420801b120e242c462852f004a2f1a009c017000a1d3c3818005002a1c4476b8017003a2d8c0098cfd000224ec00f857d0021007e00a8013000a005c3a78beb0e22002421485050a06012c68587150cf2357200ec013000a1d3c5f580090852090c38387031d02106c00e4017802e1c5400a4017802a005c4ca8009085200141498a1a802f005438889a5001210a4000893b0b92007c00b8c81046e372200bc015001210a41498015000a1c442e480130002005a00fc015000a1c442e480130002165c72680b9002f080438482ef05e60c4a00ac01512e2007c00b898b0012000449d8021124a0ddc01589a50ffa241c487835b0d8900ae0108925003e2d8c4c580170b36002400280990e1e3bbc63b80390e7500864c580170b36007c0048005000224ec7788e81134a1584010897f160e322c0aa89128043262c00b85610012000449d890f130226a400d8857184d007e00b85c9131600242148005000224ec2cd801f05e63bc47408709134a1584010890f1352006c2638857188a176446c8135012626d461b80c7096200640ef8c8505ea170a010c005003e3bc474080210dea262c00b89a50ac2166c00488d7004f0d7c4d14021800a0bcc04989b5186e12c43b2401f802e262c0028001127624940108eef134a1ff44864017802e007c4ca4021801210a467680ad0a0216ca00fc01f002a25c200fc0050ea20024214870717d61c0c356802a802f262c00480050042005c4ca801f120e243c488835b02be169c50d85f50c4603ca010c005000224ec3a587510e9e2694485899712fa266c00d88b911c9005e00b890d003f01f44c5800908520014000893b003620fc00f84e90b4e00845f586ad11b214cc2f440218012000449d807d00361f9c1418429000a2fac3568707124a0b4418383771a1a0d3200fc001127601f400d87e7000a2fac35688d1124a1c1c1bb82d7060e0f3a00bc98b00120014000893b1216265c4be870f17d613a44d288d51c9a006c299883f15350056001807d132a262c2ae859b0006002406283568013258400480170042005400f8b63004e033c000893b01561c7403e8010804f0014010827d0c7632a2010c0050c7e27fc055401f800a0bcc31a8b23003e191c14e814e803f00141798b23134a000c31a801f12de00545f3896b000224ec4828ed9003606b445c80771519007e4f78004802f002400a801701562d9400480cf000a000449d8a17178635fc0084017802a02ac0c7865100262f545b88001127624940678184802b001400a810b1d1a033c000893b0156018c544818f002100560028ef101550026002800912c237dc4bf801f0042302c4ca8027020a005400b89a2802b00cc0028a9f002a28e464283ad1b6e10542538eab0a462ebc5d68ddf1d8d005e0028a89134a1a0401988f30dea0bfc38486230ff228940c6809b0afe147c2cb873b14d222ec45c88bd0e2a21a458f898b0326182c04486d9002d009e0028df7003e267c000893b124a0ddc144800500422a7c46b8033004e23cc340819905ba1b7a013c0051bee268a010c033000a37dc00f8021121a00c40134033800a0c1c5d440319dae0014000893b1d4a0892013c005000224ec4fd85771d1a088a010c0051bee007c000893b0e3a1c3c0868ef1008601f47468010803f0b0c00240178ac221144548001127613d42ff87771406)) (q (ReplayFast.packedGroup 4 0x54387800b18160064000893b06ee1cfc45f885d134a00344c5801700d2006c004842912fa26140118106800f006c4bf800d1316005438789a5002615840008019127613a437b801d107e2104454884511760a7c2a380071405007600580030002005c034801b001210a40098023003a19ec4c7800505fe00546c58c0b10fe3b0400685bf131600440228c9907f601ec07f8764803b002c0028c0b132a005c001800b000201a400d8d8b002200242148a85001a007426388f312fe00bc46b4015802a005c005801f158e007c00580030002005c034801b001210a40098023002231dc006898b00322a1401089a51d2615841d289a28043002c0018001002e01a4008800518160bfc13d401f8026004463b800d1316006c002874b134a3a4c5b28060802b003400580030002005c03480150e350036002800b1816265400889a3000a1c444d280090852005c00d8011001a1c5463b808d1b1625fc5428b00801b000400c893b124a2ecc45e8b1f0e2a001438889a50022002c60580090852005c0ec800d03b9005e00b899e8037005c4cf80050016000c17f8a890e12006400880090852000449d80691a3e036449285b3013a0ddc5d980710c26107c30a88b91d821fcc028816f030200a4078801b0e36039c13486548037000c00580090852) (q (ReplayFast.packedGroup 1 0x1be439f88bb1082003c0098007124a1be400880150e1e0064000893b06ee1cfc45f885d134a00344c580090ac203e2009c007124a1be400880050006) (ReplayFast.packedGroup 0 0x1c4928005000600344c5800b0002005c034801b0032302c004893b06ee)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  intro h50 h60 h63 h64 h108 h114 h122 h123 h125
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have good : Claims4 f s1835598 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3614,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1035,Z1751,Z2594⟩,⟨⟨Z484,Z3824,Z484,Z484⟩,(R u57 Z1220 57),(R u70 Z1940 70),(R u63 Z2811 63)⟩,⟨⟨(R u70 Z673 70),Z4050,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1415,Z2161,(R u124 Z3096 124)⟩,⟨⟨Z876,Z4126,Z876,Z876⟩,Z1555,Z2359,Z3384⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3654,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1095 70),Z1789,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z526 u67 67),Z3861,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1307,(R u7 Z1978 7),Z2845⟩,⟨⟨(R u71 Z717 71),Z4068,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1454 u61 61),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3176⟩,⟨⟨(R Z921 u3 3),(R (R Z4148 u50 50) u114 114),(R Z921 u3 3),(R Z921 u3 3)⟩,Z1604,Z2389,Z3439⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3719,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1132,Z1841,(R Z2696 u114 114)⟩,⟨⟨Z574,Z3886,Z574,Z574⟩,Z1354,Z2022,Z2893⟩,⟨⟨Z755,Z4086,Z755,Z755⟩,Z1497,Z2278,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨Z957,Z1635,(R Z2431 u127 127),Z3509⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3764,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1174,Z1886,Z2762⟩,⟨⟨(R Z628 u69 69),Z4032,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1387,(R u57 Z2067 57),(R u57 Z2921 57)⟩,⟨⟨(R u1 Z804 1),(R (R Z4106 u50 50) u114 114),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1530,Z2332,Z3327⟩,⟨Z990,Z1693,Z2465,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1056 u69 69),Z1760,Z2615⟩,⟨⟨(R Z496 u3 3),Z3828,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 Z1229 57),(R u70 Z1950 70),(R u63 Z2817 63)⟩,⟨⟨(R u70 Z679 70),Z4054,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u124 Z1420 124),(R (R Z2168 u105 105) u122 122),(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124)⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4132,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1566,Z2366,Z3390⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3661,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1102 70),Z1799,Z2657⟩,⟨⟨Z538,Z3874,Z538,Z538⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1994 71),(R Z2857 u127 127)⟩,⟨⟨(R u71 Z726 71),Z4072,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1483,Z2224,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z929,Z4154,Z929,Z929⟩,(R Z1613 u64 64),(R u63 Z2396 63),Z3446⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3729,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1146 71),(R Z1850 u108 108),Z2710⟩,⟨⟨(R Z579 u108 108),Z4018,(R Z579 u108 108),(R Z579 u108 108)⟩,(R (R Z1371 u89 89) u123 123),(R Z2033 u8 8),Z2904⟩,⟨⟨Z771,Z4092,Z771,Z771⟩,Z1508,(R Z2299 u61 61),(R u124 Z3302 124)⟩,⟨Z973,Z1639,Z2435,Z3517⟩⟩,⟨⟨⟨Z454,Z3787,Z454,Z454⟩,(R Z1187 u8 8),(R Z1901 u69 69),(R Z2778 u50 50)⟩,⟨⟨(R u6 Z641 6),Z4036,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1403,(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z821 65),Z4111,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,Z2337,Z3335⟩,⟨Z1001,(R (R Z1718 u2 2) u50 50),Z2477,Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3633,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1069 6),Z1774,Z2620⟩,⟨⟨Z507,Z3833,Z507,Z507⟩,Z1269,(R u7 Z1962 7),(R u63 Z2823 63)⟩,⟨⟨(R u7 Z695 7),Z4058,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1429,Z2191,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z900,Z4136,Z900,Z900⟩,(R Z1583 u127 127),Z2374,Z3424⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3696,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1113 7),Z1824,Z2679⟩,⟨⟨Z551,Z3878,Z551,Z551⟩,Z1334,(R u71 Z2002 71),Z2863⟩,⟨⟨(R u71 Z732 71),Z4078,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,Z2230,(R u125 Z3188 125)⟩,⟨⟨Z937,Z4163,Z937,Z937⟩,Z1620,Z2409,Z3488⟩⟩,⟨⟨⟨Z421,Z3746,Z421,Z421⟩,(R u71 Z1153 71),Z1858,(R Z2722 u61 61)⟩,⟨⟨Z596,Z4022,Z596,Z596⟩,Z1375,Z2043,Z2909⟩,⟨⟨(R Z786 u72 72),Z4096,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1513,(R u125 Z2305 125),(R u124 Z3309 124)⟩,⟨Z977,(R u1 Z1653 1),Z2440,Z3524⟩⟩,⟨⟨⟨Z466,Z3799,Z466,Z466⟩,Z1196,(R u6 Z1915 6),Z2794⟩,⟨⟨(R u6 Z648 6),Z4040,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1407,(R u57 Z2083 57),(R u57 Z2956 57)⟩,⟨⟨Z845,(R (R Z4116 u50 50) u114 114),Z845,Z845⟩,(R u63 Z1541 63),Z2342,Z3353⟩,⟨Z1006,(R Z1741 u66 66),(R Z2486 u108 108),Z3589⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3644,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1077 6),Z1780,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z516,Z3840,Z516,Z516⟩,Z1292,(R u7 Z1971 7),Z2836⟩,⟨⟨(R u7 Z703 7),Z4064,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1440,Z2195,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z907,Z4142,Z907,Z907⟩,Z1587,Z2383,Z3433⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3713,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1126 7),Z1829,Z2683⟩,⟨⟨Z555,Z3882,Z555,Z555⟩,Z1346,Z2011,(R Z2881 u64 64)⟩,⟨⟨Z746,Z4082,Z746,Z746⟩,Z1492,Z2238,(R u63 Z3231 63)⟩,⟨(R Z947 u67 67),Z1626,Z2415,Z3500⟩⟩,⟨⟨⟨Z433,Z3760,Z433,Z433⟩,Z1163,(R Z1874 u5 5),Z2755⟩,⟨⟨Z610,Z4026,Z610,Z610⟩,Z1380,(R Z2059 u72 72),(R u57 Z2916 57)⟩,⟨⟨Z792,Z4102,Z792,Z792⟩,Z1525,(R Z2324 u105 105),Z3318⟩,⟨Z982,(R u65 Z1670 65),(R Z2459 u64 64),Z3563⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3811,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1207,(R u6 Z1924 6),(R Z2804 u114 114)⟩,⟨⟨(R u70 Z661 70),Z4044,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u124 Z1411 124),Z2138,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4121,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,(R u63 Z1549 63),Z2348,Z3376⟩,⟨Z1022,(R (R Z1745 u66 66) u114 114),(R u57 Z2503 57),Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3615,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1037,Z1752,Z2595⟩,⟨⟨Z490,Z3825,Z490,Z490⟩,(R u57 Z1223 57),(R u70 Z1944 70),Z2813⟩,⟨⟨(R u70 Z674 70),Z4051,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u124 Z1416 124),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124)⟩,⟨⟨Z882,Z4127,Z882,Z882⟩,Z1561,Z2360,Z3385⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3656,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1097 70),(R Z1794 u67 67),Z2647⟩,⟨⟨Z527,Z3866,Z527,Z527⟩,Z1309,(R u71 Z1988 71),(R Z2853 u127 127)⟩,⟨⟨(R u71 Z720 71),Z4069,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1475 u89 89),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3178⟩,⟨⟨(R Z924 u3 3),(R (R Z4149 u50 50) u114 114),(R Z924 u3 3),(R Z924 u3 3)⟩,(R Z1609 u64 64),(R u63 Z2390 63),Z3441⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3721,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1139 71),(R Z1846 u108 108),Z2700⟩,⟨⟨(R Z575 u108 108),Z4015,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1356,Z2023,Z2894⟩,⟨⟨Z758,Z4088,Z758,Z758⟩,Z1499,Z2280,(R (R u63 Z3236 63) u64 64)⟩,⟨Z962,Z1636,(R Z2432 u127 127),Z3510⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3767,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1176,Z1889,Z2767⟩,⟨⟨Z633,Z4033,Z633,Z633⟩,Z1389,(R u57 Z2070 57),(R u57 Z2922 57)⟩,⟨⟨(R u1 Z806 1),Z4107,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1531,Z2333,Z3328⟩,⟨Z993,Z1695,Z2469,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3620,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1057,Z1763,Z2616⟩,⟨⟨(R Z500 u3 3),Z3829,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u57 Z1231 57),(R u70 Z1951 70),Z2819⟩,⟨⟨Z686,Z4055,Z686,Z686⟩,(R u124 Z1421 124),(R (R Z2169 u108 108) u122 122),(R u124 (R (R Z3103 u108 108) u123 123) 124)⟩,⟨⟨(R (R Z897 u66 66) u114 114),(R (R Z4133 u50 50) u114 114),(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,Z1571,Z2367,Z3413⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3663,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1103 70),Z1800,Z2666⟩,⟨⟨Z540,Z3875,Z540,Z540⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1997 71),Z2859⟩,⟨⟨(R u71 Z727 71),Z4073,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1484,Z2225,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z931,Z4156,Z931,Z931⟩,Z1614,(R u63 Z2398 63),Z3469⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3733,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1148 71),(R Z1851 u108 108),Z2712⟩,⟨⟨Z580,Z4019,Z580,Z580⟩,(R (R Z1372 u89 89) u123 123),(R Z2034 u8 8),Z2906⟩,⟨⟨Z775,Z4093,Z775,Z775⟩,Z1509,(R Z2300 u61 61),(R u124 Z3303 124)⟩,⟨Z974,(R u1 Z1644 1),Z2436,Z3519⟩⟩,⟨⟨⟨Z457,Z3789,Z457,Z457⟩,Z1191,Z1905,Z2782⟩,⟨⟨(R u6 Z642 6),Z4037,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1404,(R u57 Z2078 57),(R (R u57 Z2929 57) u61 61)⟩,⟨⟨(R u65 Z824 65),Z4113,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1535,Z2339,Z3337⟩,⟨Z1002,Z1721,(R Z2482 u108 108),Z3577⟩⟩⟩,⟨⟨⟨⟨Z187,Z3635,Z187,Z187⟩,(R u6 Z1073 6),Z1775,Z2626⟩,⟨⟨Z510,Z3835,Z510,Z510⟩,Z1275,(R u7 Z1965 7),(R u63 Z2824 63)⟩,⟨⟨(R u7 Z697 7),Z4059,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1430,Z2192,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z902,Z4138,Z902,Z902⟩,(R Z1584 u127 127),Z2379,Z3425⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3707,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1116 7),Z1825,Z2680⟩,⟨⟨Z552,Z3879,Z552,Z552⟩,Z1340,(R u71 Z2003 71),Z2865⟩,⟨⟨Z735,Z4079,Z735,Z735⟩,Z1488,Z2232,Z3200⟩,⟨Z939,Z1622,Z2410,Z3489⟩⟩,⟨⟨⟨Z424,Z3756,Z424,Z424⟩,(R u71 Z1155 71),Z1860,(R Z2726 u61 61)⟩,⟨⟨Z599,Z4023,Z599,Z599⟩,Z1376,Z2045,Z2910⟩,⟨⟨(R Z787 u72 72),Z4097,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1518,(R u125 Z2310 125),Z3310⟩,⟨Z978,(R u1 Z1656 1),Z2448,Z3534⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3803,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1198,(R u6 Z1918 6),(R Z2800 u114 114)⟩,⟨⟨(R u6 Z650 6),(R (R Z4041 u50 50) u114 114),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u124 Z1408 124),Z2117,(R (R Z2972 u50 50) u60 60)⟩,⟨⟨Z847,Z4117,Z847,Z847⟩,(R u63 Z1543 63),Z2343,Z3372⟩,⟨Z1009,(R (R Z1742 u66 66) u114 114),(R Z2487 u108 108),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3651,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1079,Z1783,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z519,Z3841,Z519,Z519⟩,Z1293,(R u7 Z1974 7),Z2838⟩,⟨⟨(R u7 Z704 7),Z4065,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1450 u61 61),Z2196,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z911,Z4143,Z911,Z911⟩,Z1590,(R u63 Z2385 63),Z3434⟩⟩,⟨⟨⟨Z368,Z3715,Z368,Z368⟩,(R u7 Z1127 7),Z1832,(R u124 Z2690 124)⟩,⟨⟨Z556,Z3883,Z556,Z556⟩,Z1347,Z2016,(R Z2883 u64 64)⟩,⟨⟨Z749,(R (R Z4083 u50 50) u114 114),Z749,Z749⟩,Z1493,Z2241,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨(R Z950 u67 67),Z1629,Z2419,Z3501⟩⟩,⟨⟨⟨Z434,Z3761,Z434,Z434⟩,Z1168,(R Z1875 u5 5),Z2756⟩,⟨⟨Z618,Z4027,Z618,Z618⟩,Z1381,(R Z2060 u72 72),(R u57 Z2917 57)⟩,⟨⟨(R u1 Z795 1),Z4103,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1526,Z2329,Z3319⟩,⟨Z985,(R u65 Z1673 65),(R Z2460 u64 64),Z3564⟩⟩,⟨⟨⟨Z474,Z3816,Z474,Z474⟩,(R Z1212 u72 72),(R u6 Z1925 6),Z2806⟩,⟨⟨(R u70 Z664 70),Z4046,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1412,Z2140,(R u57 Z3013 57)⟩,⟨⟨(R (R Z870 u2 2) u50 50),Z4123,(R (R Z870 u2 2) u50 50),(R (R Z870 u2 2) u50 50)⟩,(R u63 Z1550 63),Z2351,Z3378⟩,⟨(R Z1027 u5 5),Z1746,(R u57 Z2505 57),Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3616,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1053 u69 69),Z1754,Z2607⟩,⟨⟨Z493,Z3826,Z493,Z493⟩,(R u57 Z1225 57),(R u70 Z1946 70),(R u63 Z2814 63)⟩,⟨⟨(R u70 Z676 70),Z4052,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u124 Z1417 124),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4128,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1562,Z2361,Z3386⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3658,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1099 70),(R Z1795 u67 67),Z2653⟩,⟨⟨Z528,Z3868,Z528,Z528⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1991 71),(R Z2854 u127 127)⟩,⟨⟨(R u71 Z721 71),(R (R Z4070 u50 50) u114 114),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,(R (R Z2221 u108 108) u123 123),(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z926,(R (R Z4151 u50 50) u114 114),Z926,Z926⟩,(R Z1610 u64 64),(R u63 Z2392 63),Z3443⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3722,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1142 71),(R Z1847 u108 108),Z2706⟩,⟨⟨(R Z577 u108 108),Z4016,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1365,Z2025,Z2897⟩,⟨⟨(R Z760 u8 8),Z4090,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1500,Z2285,(R u63 (R Z3237 u61 61) 63)⟩,⟨Z965,Z1637,(R Z2433 u127 127),Z3512⟩⟩,⟨⟨⟨Z450,Z3784,Z450,Z450⟩,Z1178,Z1890,Z2768⟩,⟨⟨(R u6 Z635 6),Z4034,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1392,(R u57 Z2072 57),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z808 1),Z4108,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1532,Z2335,Z3331⟩,⟨Z998,Z1704,Z2470,Z3572⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3623,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1063 6),(R Z1769 u3 3),Z2618⟩,⟨⟨Z503,Z3830,Z503,Z503⟩,(R u57 Z1232 57),Z1952,(R u63 Z2820 63)⟩,⟨⟨(R u7 Z688 7),(R (R Z4056 u50 50) u114 114),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1422,Z2170,(R u124 (R (R Z3104 u108 108) u122 122) 124)⟩,⟨⟨Z898,Z4134,Z898,Z898⟩,Z1572,Z2368,Z3415⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3689,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1105,Z1820,(R (R Z2668 u50 50) u60 60)⟩,⟨⟨Z548,Z3876,Z548,Z548⟩,(R Z1321 u122 122),(R u71 Z1999 71),Z2860⟩,⟨⟨(R u71 Z729 71),Z4075,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1485,Z2227,(R Z3183 u61 61)⟩,⟨⟨Z933,Z4158,Z933,Z933⟩,Z1617,(R u63 Z2399 63),Z3470⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3735,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1150 71),Z1852,Z2713⟩,⟨⟨Z587,Z4020,Z587,Z587⟩,(R Z1373 u123 123),(R Z2035 u8 8),Z2907⟩,⟨⟨Z781,Z4094,Z781,Z781⟩,Z1510,(R Z2301 u61 61),(R u124 Z3307 124)⟩,⟨Z975,(R u1 Z1647 1),Z2437,Z3521⟩⟩,⟨⟨⟨Z460,Z3791,Z460,Z460⟩,Z1193,(R u6 Z1909 6),Z2783⟩,⟨⟨(R u6 Z644 6),Z4038,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u124 Z1405 124),(R u57 Z2080 57),(R u57 Z2952 57)⟩,⟨⟨(R u65 Z830 65),Z4114,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1536,Z2340,Z3339⟩,⟨Z1003,Z1724,(R Z2483 u108 108),Z3578⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3641,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1074 6),Z1777,Z2630⟩,⟨⟨Z512,Z3837,Z512,Z512⟩,Z1290,(R u7 Z1967 7),Z2829⟩,⟨⟨(R u7 Z700 7),Z4061,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1431,Z2193,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z903,(R (R Z4140 u50 50) u114 114),Z903,Z903⟩,(R Z1585 u127 127),Z2380,Z3427⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3708,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1120 7),Z1826,(R u124 Z2681 124)⟩,⟨⟨Z553,Z3880,Z553,Z553⟩,Z1344,(R u71 Z2004 71),Z2872⟩,⟨⟨Z739,Z4080,Z739,Z739⟩,Z1490,Z2234,(R Z3210 u122 122)⟩,⟨Z942,Z1623,Z2412,Z3491⟩⟩,⟨⟨⟨Z425,Z3758,Z425,Z425⟩,(R u71 Z1156 71),Z1866,(R Z2749 u113 113)⟩,⟨⟨(R Z601 u5 5),Z4024,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1377,Z2051,Z2911⟩,⟨⟨(R Z789 u72 72),Z4098,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1519,(R u125 Z2316 125),(R Z3314 u127 127)⟩,⟨Z979,(R u1 Z1659 1),(R Z2456 u64 64),Z3543⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3805,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1200,(R u6 Z1920 6),(R Z2801 u114 114)⟩,⟨⟨(R u6 Z651 6),Z4042,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1409,Z2121,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z850,Z4118,Z850,Z850⟩,(R u63 Z1544 63),Z2345,Z3373⟩,⟨Z1013,(R (R Z1743 u66 66) u114 114),(R u57 Z2499 57),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3652,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1086 70),Z1784,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z521 u67 67),Z3849,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1294,(R u7 Z1976 7),Z2839⟩,⟨⟨(R u7 Z706 7),Z4066,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1451 u61 61),Z2214,Z3158⟩,⟨⟨Z913,Z4145,Z913,Z913⟩,Z1595,Z2387,Z3436⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3716,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1129 7),Z1835,(R u124 Z2691 124)⟩,⟨⟨Z565,Z3884,Z565,Z565⟩,Z1348,Z2017,(R Z2884 u64 64)⟩,⟨⟨Z751,Z4084,Z751,Z751⟩,Z1494,(R Z2247 u60 60),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨Z951,Z1630,Z2421,Z3505⟩⟩,⟨⟨⟨Z437,Z3762,Z437,Z437⟩,Z1170,Z1879,Z2757⟩,⟨⟨Z619,Z4028,Z619,Z619⟩,Z1383,(R Z2061 u72 72),(R u57 Z2918 57)⟩,⟨⟨(R u1 Z798 1),Z4104,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1528,Z2330,Z3320⟩,⟨Z986,(R u65 Z1679 65),(R Z2461 u64 64),Z3566⟩⟩,⟨⟨⟨Z477,Z3817,Z477,Z477⟩,(R Z1213 u72 72),(R u70 Z1935 70),Z2807⟩,⟨⟨(R u70 Z667 70),Z4048,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1413,Z2141,(R u57 Z3014 57)⟩,⟨⟨Z872,Z4124,Z872,Z872⟩,(R u63 Z1552 63),Z2356,Z3380⟩,⟨Z1032,Z1747,(R u57 Z2506 57),Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3618,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1054 u69 69),Z1757,Z2610⟩,⟨⟨(R Z495 u3 3),Z3827,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 Z1226 57),(R u70 Z1949 70),(R u63 Z2815 63)⟩,⟨⟨(R u70 Z677 70),Z4053,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u124 Z1419 124),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124)⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4130,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,Z1565,Z2362,Z3388⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3660,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1100 70),(R Z1798 u67 67),Z2654⟩,⟨⟨Z533,Z3873,Z533,Z533⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1993 71),(R Z2856 u127 127)⟩,⟨⟨(R u71 Z723 71),Z4071,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1482,(R (R Z2222 u105 105) u123 123),(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z928,Z4153,Z928,Z928⟩,(R Z1612 u64 64),(R u63 Z2394 63),Z3445⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3724,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1144 71),(R Z1849 u108 108),Z2707⟩,⟨⟨(R Z578 u108 108),Z4017,(R Z578 u108 108),(R Z578 u108 108)⟩,(R (R Z1370 u89 89) u123 123),Z2028,Z2902⟩,⟨⟨(R Z761 u8 8),Z4091,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1502,(R Z2297 u61 61),(R u124 Z3301 124)⟩,⟨Z966,Z1638,(R Z2434 u127 127),Z3515⟩⟩,⟨⟨⟨Z451,Z3786,Z451,Z451⟩,Z1181,(R Z1900 u69 69),(R Z2776 u50 50)⟩,⟨⟨(R u6 Z638 6),Z4035,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1402,(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z811 1),Z4109,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1533,Z2336,Z3333⟩,⟨Z1000,(R (R Z1716 u2 2) u50 50),Z2471,Z3574⟩⟩⟩,⟨⟨⟨⟨Z161,Z3632,Z161,Z161⟩,(R u6 Z1067 6),(R Z1772 u3 3),Z2619⟩,⟨⟨Z506,Z3831,Z506,Z506⟩,(R u57 Z1235 57),Z1958,(R u63 Z2821 63)⟩,⟨⟨(R u7 Z694 7),Z4057,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1428,Z2183,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z899,Z4135,Z899,Z899⟩,(R Z1582 u127 127),Z2372,Z3417⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3690,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1110,Z1823,(R u124 Z2678 124)⟩,⟨⟨Z550,Z3877,Z550,Z550⟩,Z1322,(R u71 Z2000 71),Z2862⟩,⟨⟨(R u71 Z730 71),Z4077,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,Z2228,(R u125 Z3187 125)⟩,⟨⟨Z935,Z4160,Z935,Z935⟩,Z1619,(R u63 Z2401 63),Z3472⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3739,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1152 71),Z1857,(R Z2721 u61 61)⟩,⟨⟨Z590,Z4021,Z590,Z590⟩,(R (R Z1374 u89 89) u123 123),Z2042,Z2908⟩,⟨⟨Z784,(R (R Z4095 u50 50) u114 114),Z784,Z784⟩,Z1512,(R Z2302 u61 61),(R u124 Z3308 124)⟩,⟨Z976,(R u1 Z1650 1),Z2439,Z3522⟩⟩,⟨⟨⟨Z463,Z3792,Z463,Z463⟩,Z1194,(R u6 Z1912 6),Z2793⟩,⟨⟨(R u6 Z647 6),Z4039,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1406,(R u57 Z2081 57),(R u57 Z2953 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4115,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u63 Z1538 63),Z2341,Z3341⟩,⟨Z1004,Z1730,(R Z2484 u108 108),Z3579⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3642,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1076 6),Z1778,Z2639⟩,⟨⟨Z513,Z3839,Z513,Z513⟩,Z1291,(R u7 Z1968 7),Z2833⟩,⟨⟨(R u7 Z701 7),Z4063,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1434,Z2194,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z905,Z4141,Z905,Z905⟩,(R Z1586 u127 127),Z2382,Z3432⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3710,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1122 7),Z1828,(R u124 Z2682 124)⟩,⟨⟨Z554,Z3881,Z554,Z554⟩,Z1345,Z2005,(R Z2880 u64 64)⟩,⟨⟨Z745,Z4081,Z745,Z745⟩,Z1491,Z2236,(R u63 Z3230 63)⟩,⟨(R Z945 u67 67),Z1625,Z2413,Z3495⟩⟩,⟨⟨⟨Z431,Z3759,Z431,Z431⟩,Z1158,Z1869,Z2753⟩,⟨⟨(R Z602 u5 5),(R (R Z4025 u50 50) u114 114),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1378,Z2054,(R u57 Z2914 57)⟩,⟨⟨(R Z791 u72 72),Z4100,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1520,(R u125 Z2318 125),Z3317⟩,⟨Z981,Z1661,(R Z2458 u64 64),Z3550⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3806,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1204,(R u6 Z1921 6),(R Z2802 u114 114)⟩,⟨⟨(R u6 Z653 6),Z4043,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u124 Z1410 124),Z2124,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z856,Z4119,Z856,Z856⟩,(R u63 Z1547 63),Z2346,Z3375⟩,⟨Z1019,(R (R Z1744 u66 66) u114 114),(R u57 Z2502 57),Z3595⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3653,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1089 70),Z1786,(R Z2645 u123 123)⟩,⟨⟨(R Z522 u67 67),Z3854,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1295,(R u7 Z1977 7),Z2844⟩,⟨⟨(R u71 Z714 71),Z4067,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1453 u61 61),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3175⟩,⟨⟨Z916,(R (R Z4147 u50 50) u114 114),Z916,Z916⟩,Z1599,(R u63 Z2388 63),Z3437⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3718,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1130 7),Z1837,(R u124 Z2693 124)⟩,⟨⟨Z567,Z3885,Z567,Z567⟩,Z1353,Z2019,(R Z2885 u64 64)⟩,⟨⟨Z752,Z4085,Z752,Z752⟩,Z1496,Z2276,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨Z952,Z1634,(R Z2429 u127 127),Z3508⟩⟩,⟨⟨⟨Z440,Z3763,Z440,Z440⟩,Z1172,Z1883,Z2761⟩,⟨⟨(R Z627 u69 69),Z4030,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1386,(R Z2063 u72 72),(R u57 Z2920 57)⟩,⟨⟨(R u1 Z802 1),Z4105,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1529,Z2331,Z3321⟩,⟨Z987,(R (R Z1687 u105 105) u113 113),Z2464,Z3568⟩⟩,⟨⟨⟨Z480,Z3823,Z480,Z480⟩,(R Z1214 u72 72),(R u70 Z1938 70),(R u63 Z2808 63)⟩,⟨⟨(R u70 Z670 70),Z4049,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u124 Z1414 124),Z2142,(R u57 Z3015 57)⟩,⟨⟨Z873,(R (R Z4125 u50 50) u114 114),Z873,Z873⟩,(R u63 Z1553 63),Z2357,Z3382⟩,⟨Z1034,Z1748,(R Z2511 u50 50),Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835598 ok1835598)
