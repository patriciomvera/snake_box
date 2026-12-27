import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2453518 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15638257833) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 3457315) (lf 15235080355) (lf 15235080355)) (node (lf 68723839311931) (lf 102266795671606) (lf 68723839311931) (lf 68723839311931)) (lf 14698569923)) (node (node (lf 1433745) (lf 61030076833839) (lf 1433745) (lf 1433745)) (node (lf 128104984289447) (lf 3342673) (lf 128104984289447) (lf 128104984289447)) (node (lf 96716463925156082222497824) (lf 128658162139236) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 123709622395033)) (node (node (lf 118209782145171) (lf 141303956185273) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040468655) (lf 57349) (lf 16040468655) (lf 16040468655)) (lf 118210990497987) (lf 52232909938719)) (node (node (lf 10537361557) (lf 141304224751841) (lf 10537361557) (lf 10537361557)) (node (lf 855785096552530086) (lf 15704580202) (lf 855785096552530086) (lf 855785096552530086)) (lf 1053962173398212802) (lf 15772475619))) (node (node (node (lf 73733) (lf 61030211084363) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 3309867) (lf 125905692598437) (lf 125905692598437)) (node (lf 139101174472877) (lf 123157785346106) (lf 139101174472877) (lf 139101174472877)) (lf 120960373522580)) (node (node (lf 1450129) (lf 140203773485287) (lf 1450129) (lf 1450129)) (node (lf 96218878664867) (lf 3342687) (lf 96218878664867) (lf 96218878664867)) (lf 141300197728433) (lf 122610379350171)) (node (node (lf 84628054252200188107210760) (lf 141304224653501) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11879702697) (lf 12885426181) (lf 11879702697) (lf 11879702697)) (lf 48933703852103) (lf 122610245099727)) (node (node (lf 4228112411) (lf 3285391) (lf 4228112411) (lf 4228112411)) (node (lf 11511308765289750265880) (lf 12886089792) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 14832738501) (lf 130307766132933))) (node (node (node (lf 1630343) (lf 1071986469458690218) (lf 1630343) (lf 1630343)) (node (lf 100616656707747) (lf 3391803) (lf 100616656707747) (lf 100616656707747)) (node (lf 69823216705591) (lf 139650862661696) (lf 69823216705591) (lf 69823216705591)) (lf 999917878962176150)) (node (node (lf 1220629) (lf 16040730801) (lf 1220629) (lf 1220629)) (node (lf 3288703019) (lf 3539303) (lf 3288703019) (lf 3288703019)) (lf 14161600707) (lf 68725987057693)) (node (node (lf 50029859676187) (lf 1720444884026638398) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685090995) (lf 16643981317) (lf 12685090995) (lf 12685090995)) (lf 119311039013061) (lf 70925010329633)) (node (node (lf 35736342749209) (lf 3293455) (lf 35736342749209) (lf 35736342749209)) (node (lf 16711622809) (lf 16644186232) (lf 16711622809) (lf 16711622809)) (lf 14027448523) (lf 13208364209916567142438))) (node (node (node (lf 1286289) (lf 139104127639781) (lf 1286289) (lf 1286289)) (node (lf 57727649128487) (lf 3227975) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200551866543) (lf 138552827412566) (lf 140200551866543) (lf 140200551866543)) (lf 14564384969)) (node (node (lf 30238650343447) (lf 1859795) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906218149) (lf 3539321) (lf 15906218149) (lf 15906218149)) (lf 15369609413) (lf 139103322218653)) (node (node (lf 837756402579759250) (lf 70927023611969) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638441930775) (lf 12483354682) (lf 34638441930775) (lf 34638441930775)) (lf 12175256455500821782594) (lf 123709890961617)) (node (node (lf 123708011454617) (lf 3473689) (lf 123708011454617) (lf 123708011454617)) (node (lf 105016045559979) (lf 136349643374616) (lf 105016045559979) (lf 105016045559979)) (lf 114912858317001) (lf 66527500755045)))) (node (node (node (node (lf 9518817198302440767492) (lf 16712016101) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 3227943) (lf 1351717) (lf 1351717)) (node (lf 12953559227) (lf 119858981978166) (lf 12953559227) (lf 12953559227)) (lf 14564352149)) (node (node (lf 1695879) (lf 69826438291503) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123428) (lf 3473751) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 96718788228421268019740704) (lf 128658296356966) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1794139)) (node (node (lf 7896026202252887867526) (lf 140754200363192) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819226791) (lf 139269) (lf 12819226791) (lf 12819226791)) (lf 127008023060679) (lf 69825364418591)) (node (node (lf 12684894365) (lf 141304224555201) (lf 12684894365) (lf 12684894365)) (node (lf 855784546461073558) (lf 16912539772) (lf 855784546461073558) (lf 855784546461073558)) (lf 7315497035) (lf 15772442787))) (node (node (node (lf 1122437) (lf 1630363545496281162) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 3178801) (lf 1368103) (lf 1368103)) (node (lf 9298023808194401632412) (lf 136351925076026) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1540282755513507862)) (node (node (lf 1812111379) (lf 140203773485231) (lf 1812111379) (lf 1812111379)) (node (lf 129204227498147) (lf 3490145) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595480224) (lf 122610245001371)) (node (node (lf 101715094462601) (lf 140754468831420) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953460909) (lf 14362001413) (lf 12953460909) (lf 12953460909)) (lf 99135164195684672269221896) (lf 140202699612319)) (node (node (lf 10805829787) (lf 3514795) (lf 10805829787) (lf 10805829787)) (node (lf 16711622839) (lf 14362484822) (lf 16711622839) (lf 16711622839)) (lf 1695823) (lf 1062977070778040516))) (node (node (node (lf 6198790635083801870468) (lf 1941613) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875314855) (lf 3350935) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691405495) (lf 125357748158536) (lf 106115691405495) (lf 106115691405495)) (lf 1777753)) (node (node (lf 86321931657363) (lf 17248919761) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315267629) (lf 3309933) (lf 7315267629) (lf 7315267629)) (lf 8338874188302428700867) (lf 123709890977997)) (node (node (lf 10404224882845128286226) (lf 140203773386943) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12685041813) (lf 17046683653) (lf 12685041813) (lf 12685041813)) (lf 128107668971721) (lf 106390194929471084095537184)) (node (node (lf 53328528777241) (lf 3178773) (lf 53328528777241) (lf 53328528777241)) (node (lf 136901614182553) (lf 17046839422) (lf 136901614182553) (lf 136901614182553)) (lf 13893198023) (lf 128108608643239))) (node (node (node (lf 1417349) (lf 139104127639725) (lf 1417349) (lf 1417349)) (node (lf 57727649128457) (lf 3408201) (lf 57727649128457) (lf 57727649128457)) (node (lf 7084410014100092207262) (lf 126458467762266) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 136904298930391)) (node (node (lf 47832446984211) (lf 1024121) (lf 47832446984211) (lf 47832446984211)) (node (lf 3288719403) (lf 3391869) (lf 3288719403) (lf 3288719403)) (lf 47833655337027) (lf 1826911)) (node (node (lf 981886983952621714) (lf 70926620958785) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1396149973103861782) (lf 13422878792) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 129206509478091) (lf 141302345441489)) (node (node (lf 8265006124671624741008) (lf 3195163) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105015911276715) (lf 102265856147496) (lf 105015911276715) (lf 105015911276715)) (lf 15101206735) (lf 66527500754985)))) (node (node (node (node (lf 1204359) (lf 136904835899561) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 3408169) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12685107373) (lf 128655075131446) (lf 12685107373) (lf 12685107373)) (lf 14832836805)) (node (node (lf 927837191354318982) (lf 17114718443) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034107016) (lf 3391835) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115691421857) (lf 136355146301546) (lf 106115691421857) (lf 106115691421857)) (lf 52232909840411)) (node (node (lf 18143619768329) (lf 2072701) (lf 18143619768329) (lf 18143619768329)) (node (lf 1450033) (lf 10200743941) (lf 1450033) (lf 1450033)) (lf 127008023109831) (lf 123710025195727)) (node (node (lf 14832607389) (lf 17248821441) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023607) (lf 10201735192) (lf 66524816023607) (lf 66524816023607)) (lf 7315628109) (lf 6778560549))) (node (node (node (lf 1105927) (lf 131407546245323) (lf 1105927) (lf 1105927)) (node (lf 56628003282983) (lf 3359031) (lf 56628003282983) (lf 56628003282983)) (node (lf 35738356244511) (lf 117660629778496) (lf 35738356244511) (lf 35738356244511)) (lf 122610110882003)) (node (node (lf 10403094675) (lf 16040960233) (lf 10403094675) (lf 10403094675)) (node (lf 129205167055019) (lf 3391845) (lf 129205167055019) (lf 129205167055019)) (lf 5033730115) (lf 999920078253801626)) (node (node (lf 6789122479188201341064) (lf 2089087) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1532083) (lf 15033171973) (lf 1532083) (lf 1532083)) (lf 114912455614661) (lf 8265145767599913156766)) (node (node (lf 10671579287) (lf 3195149) (lf 10671579287) (lf 10671579287)) (node (lf 101717107875993) (lf 15033573472) (lf 101717107875993) (lf 101717107875993)) (lf 7449747535) (lf 1062977070777794724))) (node (node (node (lf 368657) (lf 68726792478797) (lf 368657) (lf 368657)) (node (lf 127005875364007) (lf 3506497) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115691372719) (lf 138551887888456) (lf 106115691372719) (lf 106115691372719)) (lf 66526426882121)) (node (node (lf 1220755) (lf 15638077617) (lf 1220755) (lf 1220755)) (node (lf 11879686315) (lf 3482023) (lf 11879686315) (lf 11879686315)) (lf 13490495683) (lf 16980353243)) (node (node (lf 120407194837147) (lf 1153061708313116862) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416491669) (lf 1187975) (lf 12416491669) (lf 12416491669)) (lf 8560262138234951729288) (lf 123710025212121)) (node (node (lf 87046200935750735069642768) (lf 3162391) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 33539064422427) (lf 105563317338136) (lf 33539064422427) (lf 33539064422427)) (lf 16040714439) (lf 127008828350631))) (node (node (node (lf 1679533) (lf 16980484301) (lf 1679533) (lf 1679533)) (node (lf 89464347826474012186542088) (lf 3539273) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 9371810785588483047582) (lf 139652607492186) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 136903762043033)) (node (node (lf 87421443301523) (lf 8658034793) (lf 87421443301523) (lf 87421443301523)) (node (lf 3154468903) (lf 3539325) (lf 3154468903) (lf 3154468903)) (lf 56630687899719) (lf 53332690034719)) (node (node (lf 4093878299) (lf 141304359002305) (lf 4093878299) (lf 4093878299)) (node (lf 105015777091763) (lf 14630838362) (lf 105015777091763) (lf 105015777091763)) (lf 120410416439491) (lf 9445746397716005191840)) (node (node (lf 2886000675) (lf 3359007) (lf 2886000675) (lf 2886000675)) (node (lf 855787295844221098) (lf 119858042454056) (lf 855787295844221098) (lf 855787295844221098)) (lf 8265082710607389065360) (lf 57731139051561)))) (node (node (node (node (lf 1597587) (lf 15638012073) (lf 1597587) (lf 1597587)) (node (lf 11611185315) (lf 3522857) (lf 11611185315) (lf 11611185315)) (node (lf 139100906021021) (lf 105565599039546) (lf 139100906021021) (lf 139100906021021)) (lf 120960776290500)) (node (node (lf 401425) (lf 16040911055) (lf 401425) (lf 401425)) (node (lf 58827831894059) (lf 3178845) (lf 58827831894059) (lf 58827831894059)) (node (lf 106115691323553) (lf 139654620758136) (lf 106115691323553) (lf 106115691323553)) (lf 1558296054712582170)) (node (node (lf 84626873552489231146975240) (lf 8389500989) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11215908654132681342992) (lf 12214255621) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 8486466157489772093574) (lf 140202833862871)) (node (node (lf 2214846487) (lf 3195139) (lf 2214846487) (lf 2214846487)) (node (lf 35737953443865) (lf 12215001142) (lf 35737953443865) (lf 35737953443865)) (lf 15906480331) (lf 128108474425509))) (node (node (node (lf 581639) (lf 131407411962027) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 3506487) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823350956079) (lf 126456722931776) (lf 69823350956079) (lf 69823350956079)) (lf 122609976631447)) (node (node (lf 14161207443) (lf 16040927441) (lf 14161207443) (lf 14161207443)) (node (lf 1053944579064430763) (lf 3408231) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13624713411) (lf 53332555817037)) (node (node (lf 7969822190145161576584) (lf 1720445434923434078) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12282388643) (lf 15435874309) (lf 12282388643) (lf 12282388643)) (lf 119311039013063) (lf 9371950412022486253726)) (node (node (lf 14966579351) (lf 3162383) (lf 14966579351) (lf 14966579351)) (node (lf 12953526425) (lf 15436226662) (lf 12953526425) (lf 12953526425)) (lf 6375989319) (lf 61029808136231))) (node (node (node (lf 630789) (lf 15906726117) (lf 630789) (lf 630789)) (node (lf 8486322024707362447494) (lf 3178821) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 140200686117023) (lf 125358687682646) (lf 140200686117023) (lf 140200686117023)) (lf 53332287234073)) (node (node (lf 1286293) (lf 1071986469257216176) (lf 1286293) (lf 1286293)) (node (lf 11879686309) (lf 3424633) (lf 11879686309) (lf 11879686309)) (lf 15369543875) (lf 15101305037)) (node (node (lf 102815008776339) (lf 70927023841377) (lf 102815008776339) (lf 102815008776339)) (node (lf 101167016476820) (lf 11275395112) (lf 101167016476820) (lf 101167016476820)) (lf 58829979623499) (lf 123710025179345)) (node (node (lf 123708011454623) (lf 3326231) (lf 123708011454623) (lf 123708011454623)) (node (lf 1414164371881811994) (lf 123155503644696) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 53331750412361) (lf 1044962122311188646))) (node (node (node (lf 647185) (lf 9298226494919463764140) (lf 647185) (lf 647185)) (node (lf 101716168335525) (lf 3359055) (lf 101716168335525) (lf 101716168335525)) (node (lf 35738356162593) (lf 136354475212896) (lf 35738356162593) (lf 35738356162593)) (lf 16711885001)) (node (node (lf 118208171548823) (lf 8121032761) (lf 118208171548823) (lf 118208171548823)) (node (lf 91277957943850287122169894) (lf 3441023) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 98531217785703672605851654) (lf 69825498701903)) (node (node (lf 6241361941) (lf 17249067233) (lf 6241361941) (lf 6241361941)) (node (lf 105015642841255) (lf 15301927012) (lf 105015642841255) (lf 105015642841255)) (lf 981897982156300482) (lf 15504023779)) (node (node (lf 12013838499) (lf 3211553) (lf 12013838499) (lf 12013838499)) (node (lf 855786745484361882) (lf 128654135607336) (lf 855786745484361882) (lf 855786745484361882)) (lf 1728659) (lf 128108608659657))))) (node (node (node (node (node (lf 286725) (lf 136904835915977) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 3195173) (lf 12013887651) (lf 12013887651)) (node (lf 68723570860077) (lf 105565330604086) (lf 68723570860077) (lf 68723570860077)) (lf 14698569875)) (node (node (lf 1695889) (lf 69826438324303) (lf 1695889) (lf 1695889)) (node (lf 128105521160359) (lf 3359063) (lf 128105521160359) (lf 128105521160359)) (node (lf 96718788228421268288241712) (lf 136354743648356) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 136904298930329)) (node (node (lf 118209782210711) (lf 141303956054201) (lf 118209782210711) (lf 118209782210711)) (node (lf 11745452199) (lf 1105925) (lf 11745452199) (lf 11745452199)) (lf 127007083520195) (lf 69825364451407)) (node (node (lf 12684861595) (lf 141304224751809) (lf 12684861595) (lf 12684861595)) (node (lf 855785096552530070) (lf 16643981319) (lf 855785096552530070) (lf 855785096552530070)) (lf 1679437) (lf 15504007363))) (node (node (node (lf 172037) (lf 61030211084331) (lf 172037) (lf 172037)) (node (lf 15369314469) (lf 3457325) (lf 15369314469) (lf 15369314469)) (node (lf 139101174472861) (lf 125356808634426) (lf 139101174472861) (lf 139101174472861)) (lf 120960776175764)) (node (node (lf 1712273) (lf 131407411994831) (lf 1712273) (lf 1712273)) (node (lf 102816082665643) (lf 3375457) (lf 102816082665643) (lf 102816082665643)) (lf 7121298999747529801888) (lf 121510733439179)) (node (node (lf 84628054252200188107194376) (lf 141304224522429) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12953460911) (lf 12885991488) (lf 12953460911) (lf 12953460911)) (lf 57729796874311) (lf 140202699612375)) (node (node (lf 4228112407) (lf 3350935) (lf 4228112407) (lf 4228112407)) (node (lf 12953526455) (lf 13422362641) (lf 12953526455) (lf 12953526455)) (lf 15906480325) (lf 130307766132901))) (node (node (node (lf 1122313) (lf 1071986469458493610) (lf 1122313) (lf 1122313)) (node (lf 127004935774371) (lf 3440955) (lf 127004935774371) (lf 127004935774371)) (node (lf 69823216705583) (lf 117661166649416) (lf 69823216705583) (lf 69823216705583)) (lf 972895731106496662)) (node (node (lf 15944596496403) (lf 17248919785) (lf 15944596496403) (lf 15944596496403)) (node (lf 7315234859) (lf 3391851) (lf 7315234859) (lf 7315234859)) (lf 15235342531) (lf 12839492372788972978204)) (node (node (lf 50031738724379) (lf 141304358887647) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416606373) (lf 16644087928) (lf 12416606373) (lf 12416606373)) (lf 128107132035269) (lf 70925010313249)) (node (node (lf 53328528793625) (lf 3326223) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288604825) (lf 16912449553) (lf 106115288604825) (lf 106115288604825)) (lf 14027448519) (lf 1612349146650951718))) (node (node (node (lf 1417361) (lf 130307900350669) (lf 1417361) (lf 1417361)) (node (lf 31338833174537) (lf 3260743) (lf 31338833174537) (lf 31338833174537)) (node (lf 140200551866527) (lf 139652339056726) (lf 140200551866527) (lf 140200551866527)) (lf 16711885015)) (node (node (lf 47830836387863) (lf 1859763) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906349229) (lf 3187075) (lf 15906349229) (lf 15906349229)) (lf 8412634141899923931268) (lf 16980353229)) (node (node (lf 981871590655615122) (lf 70926889590881) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339772698647) (lf 12885426183) (lf 31339772698647) (lf 31339772698647)) (lf 12175328513094859710530) (lf 141302345474265)) (node (node (lf 7084274890716363292816) (lf 3490073) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105016045559963) (lf 138548666662936) (lf 105016045559963) (lf 105016045559963)) (lf 123709085573325) (lf 57731273498697)))) (node (node (node (node (lf 1204357) (lf 15638241481) (lf 1204357) (lf 1204357)) (node (lf 24741763391523) (lf 3260711) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115557187757) (lf 123157516910646) (lf 106115557187757) (lf 106115557187757)) (lf 14832787653)) (node (node (lf 1433759) (lf 13503516619794991923246) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 3490135) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 96718788228420168508112928) (lf 136354877866086) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 52233044189259)) (node (node (lf 7896026205551489900678) (lf 140754200232120) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16040452263) (lf 1187845) (lf 16040452263) (lf 16040452263)) (lf 118211393151171) (lf 105784551419033653416149022)) (node (node (lf 14832378013) (lf 17249018081) (lf 14832378013) (lf 14832378013)) (node (lf 1515577) (lf 17046683655) (lf 1515577) (lf 1515577)) (lf 5436448837) (lf 8634112179769926238370))) (node (node (node (lf 1220741) (lf 1630363545496281130) (lf 1220741) (lf 1220741)) (node (lf 30239321546787) (lf 3211569) (lf 30239321546787) (lf 30239321546787)) (node (lf 1564735) (lf 138550948364346) (lf 1564735) (lf 1564735)) (lf 1540279456911376406)) (node (node (lf 1812127763) (lf 140203773452495) (lf 1812127763) (lf 1812127763)) (node (lf 129205167038635) (lf 3514795) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933327044768) (lf 120410684874907)) (node (node (lf 119309428007063) (lf 140754468700348) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953460905) (lf 14362386518) (lf 12953460905) (lf 12953460905)) (lf 99135754527523827993837576) (lf 140202699579599)) (node (node (lf 10805829783) (lf 3547567) (lf 10805829783) (lf 10805829783)) (node (lf 106115288719529) (lf 14630469649) (lf 106115288719529) (lf 106115288719529)) (lf 5436465227) (lf 1062977070778040484))) (node (node (node (lf 7379382255801213173892) (lf 68726792478821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059360931) (lf 3375425) (lf 100617059360931) (lf 100617059360931)) (node (lf 106115691405487) (lf 126457259802696) (lf 106115691405487) (lf 106115691405487)) (lf 53332287348809)) (node (node (lf 10268876947) (lf 17248919729) (lf 10268876947) (lf 10268876947)) (node (lf 4094009381) (lf 3342701) (lf 4094009381) (lf 4094009381)) (lf 1613893) (lf 139103322218715)) (node (node (lf 10404368998033204142098) (lf 140754603065566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12013838485) (lf 17046741118) (lf 12013838485) (lf 12013838485)) (lf 8560262142083443769540) (lf 106390194929471084095471648)) (node (node (lf 53330676293661) (lf 3195157) (lf 53330676293661) (lf 53330676293661)) (node (lf 9150449853405433495704) (lf 92369177608216) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 14966972619) (lf 131407277777095))) (node (node (node (lf 1679493) (lf 16980484325) (lf 1679493) (lf 1679493)) (node (lf 89462576903014139050622984) (lf 3424585) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 9371810785588751548590) (lf 128657491050586) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 123709622509721)) (node (node (lf 47832447049751) (lf 991333) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288719399) (lf 3416479) (lf 3288719399) (lf 3288719399)) (lf 56629748359235) (lf 53332690034775)) (node (node (lf 1286173) (lf 141304359002361) (lf 1286173) (lf 1286173)) (node (lf 1396146674501730326) (lf 14362001415) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 120410282221763) (lf 123709622460577)) (node (node (lf 8265006124671490523280) (lf 3244315) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 105015911276699) (lf 105564391079976) (lf 105015911276699) (lf 105015911276699)) (lf 14027432137) (lf 57731273269289)))) (node (node (node (node (lf 1335431) (lf 128108474212521) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 3424553) (lf 95119098552483) (lf 95119098552483)) (node (lf 12685107357) (lf 136351656640566) (lf 12685107357) (lf 12685107357)) (lf 14832836757)) (node (node (lf 1187857) (lf 16040943823) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 3440987) (lf 1400875) (lf 1400875)) (node (lf 141300197744829) (lf 138554169589866) (lf 141300197744829) (lf 141300197744829)) (lf 1558297154291458122)) (node (node (lf 31338296188951) (lf 8658067565) (lf 31338296188951) (lf 31338296188951)) (node (lf 35737416622121) (lf 10201636888) (lf 35737416622121) (lf 35737416622121)) (lf 7896134315035445444742) (lf 140202833862875)) (node (node (lf 8117414157133615939732) (lf 9482770506747171569856) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339772715033) (lf 11274616849) (lf 31339772715033) (lf 31339772715033)) (lf 14027432139) (lf 13134568226422339960868))) (node (node (node (lf 73735) (lf 131407546245291) (lf 73735) (lf 73735)) (node (lf 56628540153895) (lf 3408183) (lf 56628540153895) (lf 56628540153895)) (node (lf 69823350956091) (lf 119859653066816) (lf 69823350956091) (lf 69823350956091)) (lf 122610110881991)) (node (node (lf 14161191059) (lf 17248936173) (lf 14161191059) (lf 14161191059)) (node (lf 129205167022243) (lf 3424613) (lf 129205167022243) (lf 129205167022243)) (lf 5033746499) (lf 990912328639266970)) (node (node (lf 7969714099905612644488) (lf 70927023726687) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1466531) (lf 15033475168) (lf 1466531) (lf 1466531)) (lf 119310502125765) (lf 9371954918371161194654)) (node (node (lf 12819095707) (lf 3244301) (lf 12819095707) (lf 12819095707)) (node (lf 136901614297257) (lf 15301640209) (lf 136901614297257) (lf 136901614297257)) (lf 5302214727) (lf 1892455))) (node (node (node (lf 630801) (lf 68726792478765) (lf 630801) (lf 630801)) (node (lf 6715398561535624495238) (lf 3522881) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115691372703) (lf 139651399532616) (lf 106115691372703) (lf 106115691372703)) (lf 48934106505241)) (node (node (lf 10537345173) (lf 17248690353) (lf 10537345173) (lf 10537345173)) (node (lf 11611234469) (lf 3252619) (lf 11611234469) (lf 11611234469)) (lf 125907571876035) (lf 14832853149)) (node (node (lf 102814874558611) (lf 140203706269886) (lf 102814874558611) (lf 102814874558611)) (node (lf 12684927125) (lf 10200743943) (lf 12684927125) (lf 12684927125)) (lf 8560262142083443769480) (lf 123710025212113)) (node (node (lf 87046201075363972919820304) (lf 3211543) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 34638576050203) (lf 109961363914776) (lf 34638576050203) (lf 34638576050203)) (lf 16040845519) (lf 131407143297191))) (node (node (node (lf 918828892453732484) (lf 16980484269) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826477860678582280) (lf 3162443) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 9371806279240076607646) (lf 125359358771296) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 15101272265)) (node (node (lf 100615582834835) (lf 8658034777) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243495) (lf 3359103) (lf 4228243495) (lf 4228243495)) (lf 56630687883331) (lf 53332690001999)) (node (node (lf 6241361947) (lf 17249067257) (lf 6241361947) (lf 6241361947)) (node (lf 105015777091751) (lf 15033171975) (lf 105015777091751) (lf 105015777091751)) (lf 129206509461699) (lf 9445746397716005126304)) (node (node (lf 1306066984232058915) (lf 3440927) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 855787295844221082) (lf 123156577386536) (lf 855787295844221082) (lf 855787295844221082)) (lf 1761491) (lf 66527500509225)))) (node (node (node (node (lf 1597603) (lf 136904835670185) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 3162411) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953559213) (lf 109963645616186) (lf 12953559213) (lf 12953559213)) (lf 990910679371776148)) (node (node (lf 663569) (lf 16040911023) (lf 663569) (lf 663569)) (node (lf 58827831861283) (lf 3342685) (lf 58827831861283) (lf 58827831861283)) (node (lf 141300197744817) (lf 139654889193596) (lf 141300197744817) (lf 141300197744817)) (lf 1558297154224209946)) (node (node (lf 84628054144109948558278664) (lf 8389369917) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 106114751783085) (lf 12214902838) (lf 106114751783085) (lf 106114751783085)) (lf 8486466157489704943750) (lf 123710025162911)) (node (node (lf 4228128799) (lf 3219847) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023593) (lf 12482723857) (lf 66524816023593) (lf 66524816023593)) (lf 14027432133) (lf 130307497681093))) (node (node (node (lf 1122439) (lf 131407411765419) (lf 1122439) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 3522871) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956063) (lf 128655746220096) (lf 69823350956063) (lf 69823350956063)) (lf 118211661586583)) (node (node (lf 12013756563) (lf 16040927409) (lf 12013756563) (lf 12013756563)) (node (lf 1053944578930204834) (lf 3424615) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14161584323) (lf 68725987057755)) (node (node (lf 7969822190145161560200) (lf 1720445434923434046) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12282388627) (lf 15436128358) (lf 12282388627) (lf 12282388627)) (lf 128107132035271) (lf 1843297)) (node (node (lf 14966841503) (lf 3211535) (lf 14966841503) (lf 14966841503)) (node (lf 16711688377) (lf 15704342545) (lf 16711688377) (lf 16711688377)) (lf 7449731143) (lf 1612349146718330950))) (node (node (node (lf 368669) (lf 16980484331) (lf 368669) (lf 368669)) (node (lf 8486322024707295297670) (lf 3195205) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105015911309487) (lf 126458199326806) (lf 105015911309487) (lf 105015911309487)) (lf 66526963769369)) (node (node (lf 1237015) (lf 1153052362329948336) (lf 1237015) (lf 1237015)) (node (lf 12685025453) (lf 3449251) (lf 12685025453) (lf 12685025453)) (lf 13758963909) (lf 16980386013)) (node (node (lf 120407194820755) (lf 70927023841345) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366039732372) (lf 12214255623) (lf 103366039732372) (lf 103366039732372)) (lf 50033081278531) (lf 141302345490649)) (node (node (lf 106113677893785) (lf 3375385) (lf 106113677893785) (lf 106113677893785)) (node (lf 11584834534455803985946) (lf 125354526933016) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 53331750395977) (lf 1071984270166769830))) (node (node (node (lf 647215) (lf 1957999) (lf 647215) (lf 647215)) (node (lf 92919941079177) (lf 3178833) (lf 92919941079177) (lf 92919941079177)) (node (lf 70922862567481) (lf 138553498501216) (lf 70922862567481) (lf 70922862567481)) (lf 14564270233)) (node (node (lf 118209782161559) (lf 8120901689) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879702699) (lf 3473791) (lf 11879702699) (lf 11879702699)) (lf 98531217821732469624815622) (lf 69825498701855)) (node (node (lf 6241624093) (lf 17249067201) (lf 6241624093) (lf 6241624093)) (node (lf 105015642841239) (lf 15435874311) (lf 105015642841239) (lf 105015642841239)) (lf 1053955576194228418) (lf 15772459235)) (node (node (lf 15235063971) (lf 3277089) (lf 15235063971) (lf 15235063971)) (node (lf 1548349) (lf 136350717116456) (lf 1548349) (lf 1548349)) (lf 14698602707) (lf 128108608659625))))) (node (node (node (node (node (lf 548869) (lf 136904835915945) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 3162407) (lf 15235113123) (lf 15235113123)) (node (lf 68723839311917) (lf 109963377180726) (lf 68723839311917) (lf 68723839311917)) (lf 14832836819)) (node (node (lf 1302663) (lf 69826438324271) (lf 1302663) (lf 1302663)) (node (lf 128104447385737) (lf 3408215) (lf 128104447385737) (lf 128104447385737)) (node (lf 96718788228421268288241696) (lf 138553766936676) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 136903761928345)) (node (node (lf 6715326495144419672198) (lf 136904835801273) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819226795) (lf 1089543) (lf 12819226795) (lf 12819226795)) (lf 118211393167559) (lf 69825364451359)) (node (node (lf 14832345243) (lf 17249050849) (lf 14832345243) (lf 14832345243)) (node (lf 828762948696850582) (lf 16644104312) (lf 828762948696850582) (lf 828762948696850582)) (lf 5436448843) (lf 15504007331))) (node (node (node (lf 303109) (lf 59930564976683) (lf 303109) (lf 303109)) (node (lf 15369347237) (lf 3440943) (lf 15369347237) (lf 15369347237)) (node (lf 16980091053) (lf 126456320278586) (lf 16980091053) (lf 16980091053)) (lf 1761367)) (node (node (lf 1204243) (lf 131407411994799) (lf 1204243) (lf 1204243)) (node (lf 129204361732267) (lf 3408225) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595545776) (lf 121510733439131)) (node (node (lf 88520954929301) (lf 139104127525053) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751766697) (lf 13422362629) (lf 106114751766697) (lf 106114751766697)) (lf 44535120453641) (lf 122610245099679)) (node (node (lf 6375596055) (lf 3449251) (lf 6375596055) (lf 6375596055)) (node (lf 12416639145) (lf 13422960712) (lf 12416639145) (lf 12416639145)) (lf 15906611405) (lf 128108474179749))) (node (node (node (lf 40134926082057) (lf 1062978719843958954) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059377319) (lf 3522875) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216705567) (lf 119860189937736) (lf 69823216705567) (lf 69823216705567)) (lf 999917878962077846)) (node (node (lf 1243008891726479364) (lf 15906709713) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 3288703013) (lf 3441003) (lf 3288703013) (lf 3288703013)) (lf 14161633475) (lf 12839492374438441746460)) (node (node (lf 50031738740763) (lf 141304358887615) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416606357) (lf 16912449541) (lf 12416606357) (lf 12416606357)) (lf 128107668906181) (lf 70925010214945)) (node (node (lf 53330676293663) (lf 3391763) (lf 53330676293663) (lf 53330676293663)) (node (lf 136902151184553) (lf 16912621692) (lf 136902151184553) (lf 136902151184553)) (lf 14966989007) (lf 131407277777123))) (node (node (node (lf 1679505) (lf 130307900350637) (lf 1679505) (lf 1679505)) (node (lf 57728185999399) (lf 3342663) (lf 57728185999399) (lf 57728185999399)) (node (lf 140200551833775) (lf 123159932829786) (lf 140200551833775) (lf 140200551833775)) (lf 14564384921)) (node (node (lf 47832447000599) (lf 1728691) (lf 47832447000599) (lf 47832447000599)) (node (lf 8707709976289488486564) (lf 3219847) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630279) (lf 16980353181)) (node (node (lf 981886983952629915) (lf 70926889590849) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34638307581975) (lf 12886007872) (lf 34638307581975) (lf 34638307581975)) (lf 113813212455107) (lf 141302345474257)) (node (node (lf 8264866511433774596240) (lf 3522841) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 103916399648923) (lf 139648178307096) (lf 103916399648923) (lf 103916399648923)) (lf 14027448525) (lf 57731273498665)))) (node (node (node (node (lf 1335429) (lf 15638241449) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 3309863) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557187741) (lf 125356540198966) (lf 106115557187741) (lf 106115557187741)) (lf 14832787605)) (node (node (lf 1695903) (lf 13503584176538449985582) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 3539287) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115691421881) (lf 138553901154406) (lf 106115691421881) (lf 106115691421881)) (lf 52233044189211)) (node (node (lf 7896026205551422750854) (lf 136904768684216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16040583343) (lf 1089553) (lf 16040583343) (lf 16040583343)) (lf 127007486173379) (lf 105785658223678075989245982)) (node (node (lf 12684861589) (lf 17249018049) (lf 12684861589) (lf 12684861589)) (node (lf 35737953558569) (lf 17046757502) (lf 35737953558569) (lf 35737953558569)) (lf 6241787981) (lf 1876069))) (node (node (node (lf 1351813) (lf 1630362445917274154) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 3260721) (lf 56627600613411) (lf 56627600613411)) (node (lf 35738356244535) (lf 139650460008506) (lf 35738356244535) (lf 35738356244535)) (lf 12617996333166656798742)) (node (node (lf 1234000593027235859) (lf 140203773452463) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 102816082649251) (lf 3539297) (lf 102816082649251) (lf 102816082649251)) (lf 9445602263833815416992) (lf 999920078253867210)) (node (node (lf 88520954912905) (lf 139104060407996) (lf 88520954912905) (lf 88520954912905)) (node (lf 7084346957107568115856) (lf 14630469637) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 99135754527527676485877768) (lf 140202699579551)) (node (node (lf 12819112095) (lf 3383707) (lf 12819112095) (lf 12819112095)) (node (lf 106115288719513) (lf 14630920282) (lf 106115288719513) (lf 106115288719513)) (lf 5436465223) (lf 1044961022799544484))) (node (node (node (lf 7379454313395251101828) (lf 59930565189709) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338427555) (lf 3408193) (lf 127005338427555) (lf 127005338427555)) (node (lf 106115691405471) (lf 128656283091016) (lf 106115691405471) (lf 106115691405471)) (lf 66526963769431)) (node (node (lf 10268876947) (lf 17248886993) (lf 10268876947) (lf 10268876947)) (node (lf 7315365933) (lf 3285391) (lf 7315365933) (lf 7315365933)) (lf 55530236715075) (lf 123709890977949)) (node (node (lf 87421711769747) (lf 140754603065534) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685090981) (lf 1187847) (lf 12685090981) (lf 12685090981)) (lf 7969930299079227113608) (lf 106390194929471083827036192)) (node (node (lf 53330676293657) (lf 3227925) (lf 53330676293657) (lf 53330676293657)) (node (lf 1531963) (lf 100065759117336) (lf 1531963) (lf 1531963)) (lf 16040714443) (lf 128108608413863))) (node (node (node (lf 1417373) (lf 15906676941) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678582308) (lf 3457353) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9371810785588751548574) (lf 136354072559706) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 136903762043081)) (node (node (lf 84022336846697872777953286) (lf 1024101) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228259887) (lf 3441021) (lf 4228259887) (lf 4228259887)) (lf 47834058006599) (lf 53332690034767)) (node (node (lf 2214830107) (lf 17249067261) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579666835849238) (lf 14362402902) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129206375243971) (lf 9445746397716005191888)) (node (node (lf 1335331) (lf 3277083) (lf 1335331) (lf 1335331)) (node (lf 105015911211163) (lf 109962437656616) (lf 105015911211163) (lf 105015911211163)) (lf 15101206733) (lf 66527500738633)))) (node (node (node (node (lf 1597575) (lf 16712016073) (lf 1597575) (lf 1597575)) (node (lf 11342749859) (lf 3457321) (lf 11342749859) (lf 11342749859)) (node (lf 16980091067) (lf 138550679928886) (lf 16980091067) (lf 16980091067)) (lf 14564237461)) (node (node (lf 139273) (lf 16040943791) (lf 139273) (lf 139273)) (node (lf 32438613270563) (lf 3490139) (lf 32438613270563) (lf 32438613270563)) (node (lf 106115691389105) (lf 139653681234026) (lf 106115691389105) (lf 106115691389105)) (lf 1558297154291458074)) (node (node (lf 48930482233367) (lf 8658067517) (lf 48930482233367) (lf 48930482233367)) (node (lf 35737416605737) (lf 11274616837) (lf 35737416605737) (lf 35737416605737)) (lf 8486430125394151096454) (lf 123710025195679)) (node (node (lf 1302559) (lf 3162371) (lf 1302559) (lf 1302559)) (node (lf 66524279136297) (lf 11275477032) (lf 66524279136297) (lf 66524279136297)) (lf 13758980293) (lf 130307766132963))) (node (node (node (lf 188423) (lf 130307900334251) (lf 188423) (lf 188423)) (node (lf 30239724199971) (lf 3424567) (lf 30239724199971) (lf 30239724199971)) (node (lf 35738356211759) (lf 123158187999296) (lf 35738356211759) (lf 35738356211759)) (lf 122610110881943)) (node (node (lf 10403111059) (lf 16040960209) (lf 10403111059) (lf 10403111059)) (node (lf 837765199746654370) (lf 3506533) (lf 837765199746654370) (lf 837765199746654370)) (lf 1450199766641705027) (lf 999919527894007962)) (node (node (lf 7969822190145161576596) (lf 70927023595583) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1466515) (lf 15301640197) (lf 1466515) (lf 1466515)) (lf 128106595147973) (lf 9371954918371161129118)) (node (node (lf 14966579355) (lf 3260685) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297241) (lf 15302008932) (lf 136901614297241) (lf 136901614297241)) (lf 6375989323) (lf 61029942616135))) (node (node (node (lf 237573) (lf 13429720636300764741676) (lf 237573) (lf 237573)) (node (lf 8486285992611741450374) (lf 3547567) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200686117047) (lf 119861129461846) (lf 140200686117047) (lf 140200686117047)) (lf 66526426882073)) (node (node (lf 10537345173) (lf 1153052362330144976) (lf 10537345173) (lf 10537345173)) (node (lf 12684992683) (lf 3375481) (lf 12684992683) (lf 12684992683)) (lf 13758931139) (lf 139103053766861)) (node (node (lf 120407060603027) (lf 2105473) (lf 120407060603027) (lf 120407060603027)) (node (lf 103366442500260) (lf 10201653272) (lf 103366442500260) (lf 103366442500260)) (lf 8560262142083443753096) (lf 141302345490653)) (node (node (lf 106113677910169) (lf 3227927) (lf 106113677910169) (lf 106113677910169)) (node (lf 11584834534455803985946) (lf 117657945423896) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8781650092566125297862) (lf 1071984270166999238))) (node (node (node (lf 253969) (lf 139104127590605) (lf 253969) (lf 253969)) (node (lf 89464347826477860678565896) (lf 3195211) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1581121) (lf 126458870415456) (lf 1581121) (lf 1581121)) (lf 16711950553)) (node (node (lf 118207768879251) (lf 8658034745) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449468967) (lf 3383707) (lf 7449468967) (lf 7449468967)) (lf 56630687948871) (lf 69825498701911)) (node (node (lf 4093911069) (lf 141304358969569) (lf 4093911069) (lf 4093911069)) (node (lf 105015777091735) (lf 15033491552) (lf 105015777091735) (lf 105015777091735)) (lf 129207314800843) (lf 9445746397715736690848)) (node (node (lf 11208532131) (lf 3522847) (lf 11208532131) (lf 11208532131)) (node (lf 855787295844155546) (lf 125355600674856) (lf 855787295844155546) (lf 855787295844155546)) (lf 1794259) (lf 15638257893)))) (node (node (node (node (lf 873787397950718084) (lf 9150634525732254580904) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15369281699) (lf 3195179) (lf 15369281699) (lf 15369281699)) (node (lf 12953559197) (lf 117660227125306) (lf 12953559197) (lf 12953559197)) (lf 120960776290452)) (node (node (lf 1187977) (lf 17114718415) (lf 1187977) (lf 1187977)) (node (lf 10994520702001000833058) (lf 3277151) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115557171377) (lf 122610379350227)) (node (node (lf 84628054252200188107210772) (lf 14020102025498287898684) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11879702701) (lf 12482723845) (lf 11879702701) (lf 11879702701)) (lf 1646665) (lf 140202833862863)) (node (node (lf 6375612447) (lf 3227907) (lf 6375612447) (lf 6375612447)) (node (lf 66524816023577) (lf 12483436602) (lf 66524816023577) (lf 66524816023577)) (lf 14832771277) (lf 130307497681061))) (node (node (node (lf 1237127) (lf 129207851638955) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 3178809) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576148527) (lf 136352327729216) (lf 34638576148527) (lf 34638576148527)) (lf 122609976533143)) (node (node (lf 14161240211) (lf 17248936145) (lf 14161240211) (lf 14161240211)) (node (lf 1053944579064422562) (lf 3457383) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15235326147) (lf 53332555816989)) (node (node (lf 1269787) (lf 1720445434923302974) (lf 1269787) (lf 1269787)) (node (lf 12550824099) (lf 15704342533) (lf 12550824099) (lf 12550824099)) (lf 114912455614601) (lf 53332690051105)) (node (node (lf 8191210140627843104918) (lf 3244303) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416524441) (lf 15704662122) (lf 12416524441) (lf 12416524441)) (lf 7449862223) (lf 1612349146718330918))) (node (node (node (lf 630813) (lf 15906726093) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 3227973) (lf 1384489) (lf 1384489)) (node (lf 105015911309471) (lf 128657222615126) (lf 105015911309471) (lf 105015911309471)) (lf 66526426767385)) (node (node (lf 30238247673875) (lf 1153052362061512880) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906250925) (lf 3473785) (lf 15906250925) (lf 15906250925)) (lf 125907840344261) (lf 15101304989)) (node (node (lf 120409073901723) (lf 70927023808609) (lf 120409073901723) (lf 120409073901723)) (node (lf 103366442385556) (lf 12214919222) (lf 103366442385556) (lf 103366442385556)) (lf 58829979639883) (lf 123710025179297)) (node (node (lf 123705863938201) (lf 3408153) (lf 123705863938201) (lf 123705863938201)) (node (lf 1414163272302936090) (lf 126454038577176) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 12396576851988690042896) (lf 1071983720075411622))) (node (node (node (lf 9961593105864873607174) (lf 69826438324327) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402149) (lf 3211601) (lf 128104447402149) (lf 128104447402149)) (node (lf 35738221944865) (lf 139653010145376) (lf 35738221944865) (lf 35738221944865)) (lf 16711884953)) (node (node (lf 100615985488019) (lf 13872528070709319761976) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702695) (lf 3506559) (lf 11879702695) (lf 11879702695)) (lf 98531217821735768159698950) (lf 52232909938767)) (node (node (lf 85837127663781805736280084) (lf 141304358772929) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015642742935) (lf 15436144742) (lf 105015642742935) (lf 105015642742935)) (lf 1053962173398221003) (lf 15369789635)) (node (node (lf 11476983971) (lf 3359011) (lf 11476983971) (lf 11476983971)) (node (lf 35738222026797) (lf 138549740404776) (lf 35738222026797) (lf 35738222026797)) (lf 14430134467) (lf 16712016103))))) (node (node (node (node (node (lf 548899) (lf 128108608430249) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 3211559) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11658900734477227884572) (lf 117659958689846) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 14564352197)) (node (node (lf 1433735) (lf 69826438291535) (lf 1433735) (lf 1433735)) (node (lf 6789194545579406164104) (lf 3424599) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 96718788228421268288176160) (lf 139653278580836) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 9150593986187843141784)) (node (node (lf 7895918115861830975622) (lf 140754200363224) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040452267) (lf 1106053) (lf 16040452267) (lf 16040452267)) (lf 127007486189767) (lf 69825364418639)) (node (node (lf 10805813397) (lf 17249050817) (lf 10805813397) (lf 10805813397)) (node (lf 855785096552431766) (lf 16912449543) (lf 855785096552431766) (lf 855785096552431766)) (lf 5167996997) (lf 15772442819))) (node (node (node (lf 565253) (lf 61030076604459) (lf 565253) (lf 565253)) (node (lf 8412490009117514285188) (lf 3522863) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16980091037) (lf 128655343566906) (lf 16980091037) (lf 16980091037)) (lf 1540282755513507910)) (node (node (lf 1543675923) (lf 140203773485263) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 3440993) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595545760) (lf 121510733373595)) (node (node (lf 101715094462613) (lf 140754468831452) (lf 101715094462613) (lf 101715094462613)) (node (lf 11879686313) (lf 13422862408) (lf 11879686313) (lf 11879686313)) (lf 99135754527527676485877828) (lf 140202699612367)) (node (node (lf 86441664369572614550798358) (lf 3482023) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416639129) (lf 14362001425) (lf 12416639129) (lf 12416639129)) (lf 8707854109071898132676) (lf 130307497435301))) (node (node (node (lf 110512261243017) (lf 1071985919098699946) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338443943) (lf 3277117) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216672799) (lf 123158724870216) (lf 69823216672799) (lf 69823216672799)) (lf 999917328870719638)) (node (node (lf 1243008891927830532) (lf 15906709681) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 4094042157) (lf 3457387) (lf 4094042157) (lf 4094042157)) (lf 15235375299) (lf 15101305051)) (node (node (lf 50031738707987) (lf 141304358756543) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685041829) (lf 16912523388) (lf 12685041829) (lf 12685041829)) (lf 128106595131529) (lf 106390194929471084095537232)) (node (node (lf 35736342732825) (lf 3424531) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184537) (lf 17046683665) (lf 136902151184537) (lf 136902151184537)) (lf 16040730831) (lf 128108608643271))) (node (node (node (lf 1286277) (lf 139104127639757) (lf 1286277) (lf 1286277)) (node (lf 57727112241161) (lf 3375433) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200551833759) (lf 125358956118106) (lf 140200551833759) (lf 140200551833759)) (lf 123709622509769)) (node (node (lf 47830836371475) (lf 15168323762) (lf 47830836371475) (lf 47830836371475)) (node (lf 1433647) (lf 3375485) (lf 1433647) (lf 1433647)) (lf 43435608825923) (lf 9298167940976811278492)) (node (node (lf 981886983818403986) (lf 70926889394241) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1396149973103861798) (lf 13422362631) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 120410416455883) (lf 141302345474209)) (node (node (lf 8265006124671624773776) (lf 3162395) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 103916399583387) (lf 100066832859176) (lf 103916399583387) (lf 103916399583387)) (lf 14027448521) (lf 66527500755017)))) (node (node (node (node (lf 1597573) (lf 136904835899593) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 3375401) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472891) (lf 126456051843126) (lf 139101174472891) (lf 139101174472891)) (lf 14161584277)) (node (node (lf 1695919) (lf 16040943847) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 3359067) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115691421873) (lf 139653412798566) (lf 106115691421873) (lf 106115691421873)) (lf 51133398212635)) (node (node (lf 1253401) (lf 1153058409375531192) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715651750) (lf 1187973) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023044291) (lf 123710025195735)) (node (node (lf 14832345237) (lf 141303956119745) (lf 14832345237) (lf 14832345237)) (node (lf 35737953558553) (lf 10200743953) (lf 35737953558553) (lf 35737953558553)) (lf 7315529805) (lf 7315726437))) (node (node (node (lf 1613957) (lf 1630363545428901930) (lf 1613957) (lf 1613957)) (node (lf 30239724216359) (lf 3309873) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356244527) (lf 109964048269376) (lf 35738356244527) (lf 35738356244527)) (lf 1540282755446259734)) (node (node (lf 10134659219) (lf 9372022478413690945710) (lf 10134659219) (lf 10134659219)) (node (lf 129204361715875) (lf 3375461) (lf 129204361715875) (lf 129204361715875)) (lf 1597507) (lf 999920078253867162)) (node (node (lf 119307817394325) (lf 1153060608667254972) (lf 119307817394325) (lf 119307817394325)) (node (lf 1499315) (lf 14630821978) (lf 1499315) (lf 1499315)) (lf 99135754527527676485861384) (lf 9371954918371161194702)) (node (node (lf 14966595743) (lf 3178765) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184567) (lf 15033171985) (lf 136902151184567) (lf 136902151184567)) (lf 6376005711) (lf 1062975421309026468))) (node (node (node (lf 237585) (lf 59930565189677) (lf 237585) (lf 237585)) (node (lf 127005875298467) (lf 3440961) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200686117051) (lf 136352864600136) (lf 140200686117051) (lf 140200686117051)) (lf 53332287348761)) (node (node (lf 10537312403) (lf 17248886961) (lf 10537312403) (lf 10537312403)) (node (lf 90673421238059478307651620) (lf 3309935) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 11953940561512599404548) (lf 14832853197)) (node (node (lf 102815008792731) (lf 140754602934462) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685090965) (lf 1105937) (lf 12685090965) (lf 12685090965)) (lf 8560226109437932765320) (lf 106390194929469984315408416)) (node (node (lf 87045020344130017658339344) (lf 3277077) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 34638710399003) (lf 102264782405656) (lf 34638710399003) (lf 34638710399003)) (lf 14966972615) (lf 131407143526567))) (node (node (node (lf 1679517) (lf 15906676909) (lf 1679517) (lf 1679517)) (node (lf 89464347790445215167578120) (lf 3490121) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 9371810785588751483038) (lf 138553095848026) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 119311441666201)) (node (node (lf 84023517546408279781031942) (lf 2039929) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449485359) (lf 3473789) (lf 7449485359) (lf 7449485359)) (lf 56630151028807) (lf 69825498701915)) (node (node (lf 1946378261) (lf 141304359002337) (lf 1946378261) (lf 1946378261)) (node (lf 1396149973036613654) (lf 14630469639) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 129207314784459) (lf 8302034753247350751392)) (node (node (lf 2617548835) (lf 3522845) (lf 2617548835) (lf 2617548835)) (node (lf 102816351084699) (lf 117659019165736) (lf 102816351084699) (lf 102816351084699)) (lf 15101206729) (lf 66527500738601)))) (node (node (node (node (lf 1335443) (lf 16712016041) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 3506473) (lf 125905424130211) (lf 125905424130211)) (node (lf 139100906021037) (lf 139650191573046) (lf 139100906021037) (lf 139100906021037)) (lf 14832672917)) (node (node (lf 270353) (lf 17114718439) (lf 270353) (lf 270353)) (node (lf 58827831877675) (lf 3539291) (lf 58827831877675) (lf 58827831877675)) (node (lf 141300197744825) (lf 138555109113976) (lf 141300197744825) (lf 141300197744825)) (lf 12765570287955624935450)) (node (node (lf 48932092846103) (lf 8389501021) (lf 48932092846103) (lf 48932092846103)) (node (lf 11215841098488869093392) (lf 11275378728) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8486466154191170060422) (lf 123710025162959)) (node (node (lf 2214846491) (lf 3187075) (lf 2214846491) (lf 2214846491)) (node (lf 66524279136281) (lf 12214255633) (lf 66524279136281) (lf 66524279136281)) (lf 14832738507) (lf 128108474425541))) (node (node (node (lf 319495) (lf 131407411962059) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 3473719) (lf 56628540137507) (lf 56628540137507)) (node (lf 69823350956087) (lf 125357211287616) (lf 69823350956087) (lf 69823350956087)) (lf 119311441649815)) (node (node (lf 12013723795) (lf 17248936169) (lf 12013723795) (lf 12013723795)) (node (lf 1053937981860438178) (lf 3359079) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13356277955) (lf 1810525)) (node (node (lf 7969822186296669536392) (lf 69826438225983) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12550856883) (lf 15301910628) (lf 12550856883) (lf 12550856883)) (lf 110514274869385) (lf 9371954918370892693662)) (node (node (lf 12819095703) (lf 3326221) (lf 12819095703) (lf 12819095703)) (node (lf 12953526441) (lf 15435874321) (lf 12953526441) (lf 12953526441)) (lf 7449731147) (lf 61029942616103))) (node (node (node (lf 368645) (lf 13429788191944442740780) (lf 368645) (lf 368645)) (node (lf 8486322021408760414342) (lf 3424579) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200686117039) (lf 123159664394326) (lf 140200686117039) (lf 140200686117039)) (lf 66526963769417)) (node (node (lf 1253525) (lf 1153052362330144944) (lf 1253525) (lf 1253525)) (node (lf 15906218155) (lf 3408249) (lf 15906218155) (lf 15906218155)) (lf 125907840311491) (lf 139103053766813)) (node (node (lf 120409073885339) (lf 70927023841401) (lf 120409073885339) (lf 120409073885339)) (node (lf 103366442500244) (lf 11274616839) (lf 103366442500244) (lf 103366442500244)) (lf 1663051) (lf 123710025212065)) (node (node (lf 123705863954585) (lf 3277079) (lf 123705863954585) (lf 123705863954585)) (node (lf 1414164371881812010) (lf 119856968712216) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 1712209) (lf 1071984270166999206))) (node (node (node (lf 385041) (lf 139104127590573) (lf 385041) (lf 385041)) (node (lf 97318121824421) (lf 3342667) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356228129) (lf 128657893703776) (lf 35738356228129) (lf 35738356228129)) (lf 15101272217)) (node (node (lf 100615985504407) (lf 8121032793) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449600047) (lf 3408255) (lf 7449600047) (lf 7449600047)) (lf 98530627489893313900199942) (lf 53332690001951)) (node (node (lf 4093878293) (lf 141304358969537) (lf 4093878293) (lf 4093878293)) (node (lf 101717107859607) (lf 15301640199) (lf 101717107859607) (lf 101717107859607)) (lf 129207314768067) (lf 9445746396616225063072)) (node (node (lf 11476967587) (lf 3178785) (lf 11476967587) (lf 11476967587)) (node (lf 846779546229620890) (lf 126455112319016) (lf 846779546229620890) (lf 846779546229620890)) (lf 1728707) (lf 136904835916005)))) (node (node (node (node (lf 1089541) (lf 1925227) (lf 1089541) (lf 1089541)) (node (lf 11611218085) (lf 3260715) (lf 11611218085) (lf 11611218085)) (node (lf 16980123837) (lf 119859250413626) (lf 16980123837) (lf 16980123837)) (lf 118761350267028)) (node (node (lf 1319057) (lf 17114718383) (lf 1319057) (lf 1319057)) (node (lf 10994736874783114616866) (lf 3318163) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197728441) (lf 122610379350219)) (node (node (lf 84628054252196339615170568) (lf 141304224653533) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106114751783081) (lf 12483338298) (lf 106114751783081) (lf 106114751783081)) (lf 44535120453701) (lf 140202833862815)) (node (node (lf 2080595991) (lf 3252619) (lf 2080595991) (lf 2080595991)) (node (lf 66524279021593) (lf 12885426193) (lf 66524279021593) (lf 66524279021593)) (lf 15906513101) (lf 125909316706469))) (node (node (node (lf 1368199) (lf 1071986469458690250) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 3359035) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638576148511) (lf 138551351017536) (lf 34638576148511) (lf 34638576148511)) (lf 999917878962176198)) (node (node (lf 7748434236364146507923) (lf 17248936113) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1417261) (lf 3506535) (lf 1417261) (lf 1417261)) (lf 13624729795) (lf 68725987057741)) (node (node (lf 32437673631771) (lf 14093889002892771967038) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550824083) (lf 15704563818) (lf 12550824083) (lf 12550824083)) (lf 128107668906183) (lf 53332689952801)) (node (node (lf 1318945) (lf 3260687) (lf 1318945) (lf 1318945)) (node (lf 16711622825) (lf 16643981329) (lf 16711622825) (lf 16711622825)) (lf 100949364644900102929465414) (lf 1612345848116068390))) (node (node (node (lf 9887797121271134814212) (lf 15906726061) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 3162439) (lf 26940786663433) (lf 26940786663433)) (node (lf 140200551866551) (lf 136353804124246) (lf 140200551866551) (lf 140200551866551)) (lf 15101272279)) (node (node (lf 47830433718291) (lf 1153051262549885104) (lf 47830433718291) (lf 47830433718291)) (node (lf 12684992677) (lf 3506553) (lf 12684992677) (lf 12684992677)) (lf 15369576645) (lf 139103322218701)) (node (node (lf 120409073868947) (lf 70927023808577) (lf 120409073868947) (lf 120409073868947)) (node (lf 1499191) (lf 12482723847) (lf 1499191) (lf 1499191)) (lf 58829979607107) (lf 123710025113761)) (node (node (lf 123708011454621) (lf 3424537) (lf 123708011454621) (lf 123708011454621)) (node (lf 1414164371814563866) (lf 128653061865496) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 12396644407632502292496) (lf 1908841))) (node (node (node (lf 1302673) (lf 61030076833871) (lf 1302673) (lf 1302673)) (node (lf 101716705222823) (lf 3244369) (lf 101716705222823) (lf 101716705222823)) (node (lf 70922862469153) (lf 126459138850916) (lf 70922862469153) (lf 70922862469153)) (lf 136904298930377)) (node (node (lf 118208171532435) (lf 141303956185305) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819243183) (lf 3539327) (lf 12819243183) (lf 12819243183)) (lf 113812943986883) (lf 69825364451415)) (node (node (lf 10805813403) (lf 17249050873) (lf 10805813403) (lf 10805813403)) (node (lf 7010591510958326464662) (lf 15704342535) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1053962173263995074) (lf 15369789603)) (node (node (lf 12013854883) (lf 3391779) (lf 12013854883) (lf 12013854883)) (node (lf 35738222026781) (lf 139649252048936) (lf 35738222026781) (lf 35738222026781)) (lf 14430134419) (lf 15638257865))))))
set_option maxRecDepth 524288 in
private def p2453518 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x44c0cf8055000234fc53689a715ba23f44aa847f1a8223ac4748b21132e2cd45a2841f13ce05240a584fb167a0dfe430892885e308a406d82f10b7e1d0c1198b1906fe1fa46a54a798cf2241a362c97316910dfe58c819f022a044c06d8055161200940108b0104ea283c50a89ad134e2a0c5478ab715ba0cbc6a98b4111fa23ac4748b35168a1b1453c807d1372265c4fb8d371642074c1d1895d06fe11545a44d3792aa073459886db10d6249a53cc4f50c4e16f43dd46c596320cbc0cf80db00b2015c02a8b09000600045808b2901de27444e989d5070a265c4cd899f07462a644f48a1d137a2c840a5829f00fa07342ae8a790d8a1a4a3a1c5bf033e0bc469b83d30452045408980db00ae0154584800300022c0459c8d6d163208fc5028a071412282c4cb899b133e268454c89e9143a26f44eb814b053e01f4077855d0dfa1d0c6a58d778fbe1fbc59a87790fae1f6443d889709ca2d2431389411aeb2a1c56d8af88e87016402a8025004209d45078a15135a269c5478add0d26354c5a088fd0e8623a43624d6d967208a408a8113037e036c5858b0300b22c240138021160203945948d670fbe35ac5a087419a7a2c943f88b350ef21f5c3ec887b112e226c2728b490e8222640488af3135a299c2948d6d00fa26e44cb8a7b0bbe07346b9cb211ae30eec6b7c98d12111d0649d894112aa1d044838669166135b62eb85d9166219a44c5871b0ee935ae3ef87ef0fe62cd459287791ad314243ec4d6796522ce45848027004a00840028b0104ea285c4d48a6f14be2c9469f852b00fa13f44de8d6195a629822dfc22901b616fc58c8d611a95359659284f10a55358619788eb11d22cd45a28d610709358e43e893a9ac30e8c59081cd1662357e36d886b1abb26144934d598dfa13d43134d4b9aa62d02516c4e50f75287e35b86928b7f01540cf800105e234dc50f814b04c20f4c11481150226036c58480270042001458080e504662ca459c8a2d168216fc03e89b9137a265c4cf8d4114c223f427e8add134e29b42958d49964a297e2848a1b8be6198432145bf81ca2ca41198b3904c20bc411481150226036c02b800309f62cf414f87811436265c6a088fd15aa2b744d689a715e629b469f8b250a1235643ee893d11422d2227dc0e5165208cc1308229022a044c06d855d1a96265c52f84fb12aa11fc59085bf164a34fc53389ad151e23ac4748b35168a107c53c86930d6e34ee435892e94f317cc37486ed0c82197c59845bf96522ce428488eb166a1de43fc87d889f715745948b390622001458088fd15aa2b744d689a714f22bcc5368d3f164a13ec2848d59127a2d246a485bf1aba34ec5904d5d8bae25ec3ff8d5b912e23726acc6e90dda19143338b30945b2ca459c8d3707a6015c5848b011a7a2c94516807d1372265c5148d51063128b602b8b09000628b46a8829f1436355e4cb8a29063134fe01380211a7d28b62ae8311037e01545848027004235445908d47145a26844fd81d30bb21bb42978a6714d626b44d28a8f15e62a9c6ab87430d25355e1dd8747127a1aec5a48b4512ee355620f84ac943f09841788229022a044c06d80571612000c58089e713d227b44cb899b134226ec4e98a07143e01f414f8d4b163234e455b89ad15aa354c5a08d4111f9354e19783a90709352e51482610452045408980db004e0084072823316522ce46a58b251aa62d046a088fd15ba269c5368d3e9aa7351c6a8c1cd166219a46a7c7fd1a9b262c4834d4b9452142469e8b411a8223f456a89ad15e6351c69d8d4990f61ffc3ed4d4780ae2c2418c4d4592e2350e20f89289a8328a402b8b0908fe0c6269fc52b0b5a14ba69ec509100619b43ec88e10c8534ee0e6847f166233043338b490e32191269cc00300022c04077823f09ea21fc3dd4d3780ae0154001800102920a7469ac9ed159a287a699caf5156d34c64ba8683121534be068861c9a5b138430a835b083a34ae20d80729a27165c6894d298be6198c3204d2785d20a72692c7ad0f56168c43780729a37174468d4d238566211a690c30d1132024268fc88f108d347642588289a370c340484d1992e6252a68bc7850039345655b8af5141d344e2cc892687cb23941f286ae9a23118c23080909a1f25b44a74d0d8efe239a685c96d1a1322744a54d0786ce1ef4682ca371a072b4455e4d01846e08e465eccbd001133fe231872d12a533f64b6894c99f7057c3574cf989ca175267bc0e506d133d6119836699e720d44734cf190b620fa677c78111cd33b636a807299d710646644ce9867a0cfc00e4ce79082211c171859900e533964b6892899c719bc3214ce19122210266fc96d124d33764dd89b180be266c4d84cdb848e0c3a4cac995001133663c385771089335e3c3878900393356004805f132a2b8c4d74cd395aa334657a8a30999f21cc0394ccd90e201ca665c9ad09e22adc3dd4cc990d2219c0394cc78aea1c9c3564cc5866210241f94cc391c632ba660c441127532fe284863e997b01f44cc8ae5137532ee4dd807c99732bd456a4cb7897a12e441f4cb58bfa17fc00e4cb384861f62658c0fb0c8532be12487d8995b1f441c44cab81a2187a654c4d90c3d329e10a8358994b035c30f4ca3980632861cd8be6993f327c62b86571885327e3268651188d327662c864d18e5) (ReplayFast.packedGroup 6 0x24f26cec5f3039a257c6d48b308e8b1ba432044f7865e0e8c1c140059652009c0128021000a2c043d98dbf162a36d43f489ad04e223ac55b8a15142e2cd43de87bf134e26a427285bb15ba29bc50d84f711fa36742978745166136fe5858b03003e23ac4748b35168a0cbc1d28da3044609041aa8359084a109c0688073003a138443a877d0f5d36f61388dbb141d34de69b8b151b6a36ee4d68a3106cd36d60128021141e09c46d9c7e90fe6352459c4d9792be2d2269bcb0b1606007c1b38a31146a26b44d28ad515f234dc3ef8d971b662ce41218cb51b6a2c8447588e9166a2d143bc8223076e107c3d5835d10ea21dc06c80729b730cac2564db78e561cb40484db5839a2cc46d78b4912be36a649e86e91b5136ce69b87df0fc21f9c59a8b2511d22d146d3c4df044621ac3d84d979a6e1f7c0878d971672369c0e68b311b5e2d244af88eb166a1de449d8db190f61f5a6d7c7190be636a632f86409b2f34dc3ef8d969a6f06fc585801f11fa255447588e9166a2d141118d371642107c1db84ad06ba0c9406c89291b0f21d403940578bea361a001c057000603946d44dad930e2d126d4cb19162a08a406d8da29b0f1b1c357400380ae2c5411480db0006368c58c40039b0e2ca402b8b15022a067c06d835f06ca000c6d48b409b570f146c04da98fbe3662503c72d047b227c04840038fbe2c54114810f1b52000c6d3407b90d6237a001cb39037e0734598800311c21de459a87ed164a1424333864280072cc423a8b390fbe08a409e8b0b1606016402a8b09004e0084001800116021f643eb84e50a12144443d8b251136225c0488b490e36257c0de893b08d62bcc1e689ad0292299c4f389e90a52265c4cd8a7b140e177c03d823c9b531f7c1148d97821e1f843f38b35164a365c6d3cd831641369621080729b470cbc1d283849b0f2ca402b8b15022a044c06d8d871682368640b8d989b3f13943214d999b322c841e28d6e9b33073459886691b1b0efc4864d898cd235326c3cb151652043c6c481cd1662361c1148d8d11d62cd46cc8d9d960623a45a285f30cbe1b6c32086430e2e14546cdc4d90c31366659488eb166a365e0e68d931661365618380909b27199c4748b450be6137c36d86189b1b297c5928d8d004e00843ec87d709ca14ac53689a715ba23f44af88971691364656a8d8f95ea2bca6c4cb21162a08a46c48d8396162c0c00f88eb11d2362c59a8b450096088c1db8d829b1b1de43a04d8b91d62cd411183b70519362658a8d8791d6203459a4d8586560a226c1c4df083e1eb447183549b030cac1474d7f95ba23f26a5c4ef0f751d064758b3488ff29b45688adc80af08a408a8113033e036c02b874101ca2c6423f8d4a940b19d4483447f963209843ef8229037e2c2c58187e90fde1fcc59c8b35164a1de43ec87d70a06141c43d8897113611fc0488b49163a28146bb82f31afa0e242298b21039a257c598893b0bde2bcc4d68a4b090610045a289850db619cc3bb4d7d9606007c6bdc33b067200726bbcb0900062c0403e823f137a28265698a08940b1fa459c8b190fbe08a43f78b350ef21f5c44b8b490fe62c943ec850708fe2c745858b031136024431281bf027a0154584800300022c0403d8707047e28145038997133627dc4f4814b0d1235dc2158433037a074c39d872e8e83015c114819f01b62ca427d8b410e82354c58c4d6b875e24223a0c22909f62d043ef8115037e036c5858b0300b22c24013802116020d94119822f0e822ce26b3c98d1ab3198c48344fb8fd235ac59c40578452036c27d80e51632015c6a54d57901224226a0c9ad147d11fe19b847f071134e65858b03075e0e1c22984510121015e27d80e5163208a408a811301b6009401080571acd0bc6435892880af13ec0728b19022a044c0df819f027a036c5858b0300aa2c24001800116020bac1788b1d02920cdc4f389e9132e266c6a089bb13a6281c47e807d047e2b542d489ad15062adc02b8d591a7207345968b3d166211fc1fc82b101221c540de447f96162c0c22e845b01210bc627d80e505e204540898d5708f211f423f88fd15aa26b451f83d69aaf2c6411480db16420cbc1d1838480af0bac0cf805700aa2c240008a831ab2052c6ab89e694c31ffc44b87da941725c449344fb85e208a408a8113033e036c02a8001160213ec58c80ef13a2274c4eb8997133626844f48a0b14c605245308d4a9a8f0ebc4854a61963208a4012802114c208c46a38d6784ea28544d38add11fa23ac474832f166a2d141c28d3707462c826a3ca291a8223f456a89ad147e351c23c847d07ad34fe26f855494c32ca40138025004200140018b01167208fc52f807b05d62c9427e82750a5616fc50b44fb96520bc411481150226067c06d8365046608bc59c8d6709f62d0469e8b2516522ce402b80551612009c010800500022c0469f807d137226ec4de89971336267c51489e914c2052427e852b14ce26b451f83d708fa0c6269fc311037e34fc53389ad147e35f41eb8b1d1aa22c844c684091af535f618881bf07f611f4590898d1af70eec2564d798cc635b63fb890689f7036c0cf8113022a08bc1198d6716722ca452f8b2509f62c240138021000a2c0403e89b9137a265c4cf8d4114c223f427e8adf0e8714ac2dfc9a914dd13ee1178365022a)) (q (ReplayFast.packedGroup 6 0x3946324810f1616196c32e8b31164a17cc36d86190c3a17cc50d86410a621c6c3bb818703c5393e3248e3f1c9b38945a04e4b9672206c722c2331629390e1c789551c8a2d247238b411c862d147188e49949626b4579893d0dd234a2721c2290c9226047214e478cb62cc44c28e149c8b08a43248e3f168225d4721cb310cb22c9469e8b3904662c54720c81b1b1938fe32d8daf1661383e4b7896b1662196c5a04db796320e3c00180230042048c4ed89ad146236dc21583670856277c4d28a4f13b626b4579819f1c1e2d1471f895512ca259c5a08b310cd2389271fc42b16162c0c02a8b0900022c04242848908020bac58e814913d2266c4dd807d0b5234445a48e3b927a16f449d4e0f93c626a456f89df134a293c4ed89ad15e6383c71f8b491c4238ea71fc9df134a293c7198e3b968238de3318e249c673764715c9691b422cc26eccb0b003e12141fd88eb125224ac6ec8b349b6f277c4d28a4f13b626b45798a31033e04f47158e33168a38fc71d89df134a293c5858b031c5e38dc242842d163a0cc44a6894f07f20c1c6db4e3792ce38da71fce3b11d238f64b98b409c6738cc70f8e3b969238e621b83669c6725544b68b49086e24ec2448d5f85de357a715c19f06ca38ac5a28e3312aa256c4b38b491c6f2cc471ac719129d38ce4ef89a5149e38c609e84851c5f0fec2008b1d1c5b0cc41f94e2b93c626a456f89df134a293c4ed89ad15e6015458480011602383c70f8b491c422d04712866916622584244893d12760bac2de86ef1c5301f40a589bb1c4f2b944f44e259216241c71283bf162938961198e238ffa2ce2710c95f091224ec47e831110f61f7c4758b3510d6235a70fcb0b160608f64a6894f0e5a1cac11e4e0f92aa12241758d5f1c1b25b45a44d5f92aa01545848001160224f449d85bd00fa26ec4cd89e902961bbc002c9851661000e06d8113022a000c00280e51abe2c8458c81bf16162c0c01280211c1e2cc4706842b08aa11442298b4901221bd470c8b41075e386c5a28959127a2bcc4d68a0f131a23b44848b350fbe20446fc4e1d84e2205c58a4e1b875e260c484801f083e0cbc6a98355095a07d413e82d91012089a70cc6f516162c0c00f895d127a2be44d28a8711d623a43138b35168a139420f832f07460d5c1aa80d101b2089410e801d00e61df42fb8e1789b215942644e0d963238346f78b409c1b2c8458c8e15130e3832707cb21163206fc7078e171c2a06fc4c48b0b160611442298091003e107c19783a3095a0d541c282d903ea09dc113825510d617a43fa8d2111a9383e5908b191c1e385e5a08e01875e263c7004e0f9c1e38564748b449c27189c2dd89389c2326b4579893c9c1f2c8458c89891c1b107c705c3a3094d382658e845f1691381e20a83f29c0b0cdc1c14d5f839a2cc400280e51632357c6ff8b409c070ea44854e018cea242a6ffc6751bb9357e0e68b3111d623a459a8d5f168937f63108dfb86a61eba6fcc271162937de4c58b309beb14ac58a84f104922ce26f9c71d1a1537c627080729bdf0cbc1d483829bd3269c50a4da19616007c47588e9166a2d1436d896f1b0f24ac4938425084e361a29dc7210aea1ad2002cb29027a036c002842b1b422d0429d8b211bd237ae4bb8dea9bdb135430c4deb8776377a6d0c005085604f406d88eb11d22cd45a28da11642107c6f38de99692331458e844109ee2c626f3cb0b003e25c46f2c92b1252376637186e51b9321dc0394da19652036c0e68d99166236bc5a4453b965206fc06d8b03039a2cc46cc8b491bb214ea6ccc19f00aa00045808433086e052407789e915ca274a6b9c897129935be28786469aa31b8c4934ae98656128a4d0c32b09550a065758ae8800b2ca4001811301b600145a08281167226841b38b191aa22c845858b03003e354c27b8251049e114c65a80910a22198c3214d398ef21fdc3ea49a1934235cc58a49f7931e241a4d0c8051b310a060028b411652000c089819f01b601540008b010f66368458c80ef13a2274c4ea89971336267c4fb89e9137a05240a5828113422cc40e68de1164126863348ddc85030f3459487b305022d245858b0300aa2c241d989a11642074c3778d6f0b5234e4122809108a613da6b7cb09160201f4444894115f2269455d8d6f0f79268623a81cd13422cc26d0c02500420d9c51889ad141e368458a8dc904e1376e331890c85030a046ed4de385de09aa6f0c3af16060cbc6a984f7061209540fa83550926377e331890a9bbb0ea44c5890a9bb706fc581853b1662073459083af12ee11541c1838709560ce417e82548a7719a44ba87190eea190432285fd0b86241c29d8514934319a41d98b03003e0cbc6a98383048a09042378cb50e361902140c3b3037e2c0c4d08b31039a2c844bb8455070e12ac14089089bb319a44ba8dd78ffa241a6b7c7df1add37563fb890c9ae700940108a31135a283c1388d510fbe35ca6e9c9771ba30eec4844dc98fbe1fac592866d120e262c6e44dcf8cc637362f986429b9719b44834dc99662371e0e68dc5931a2c8269bc44f1989298e40b8d8c934319a44ba87190eea190432285c30bfa241c40d8514800b2ca400181150226067c06d8001160234dc58c80ef13ae26845318005167223ac59a87791b8717cc6e0c32f11cd36d64ae8da98dde) (ReplayFast.packedGroup 6 0x12240008b4912d62d14717840108be2c72000c05516120004580893d12761c1c37f82ef1c5113ee32486550c9e194c5a08b31164a0d864c58e6680b3000c0cf80db00aa00045808b2906c20d7c07789d113a627544cb899b133e29ec4f489bd0292052c6748e771abe01642158b2901b613dc5908e1f1b322d2202cce79021e008c010812313b6277c4f089e3135a26944d389a915e6293c50a8a6d15be38cc59084f708aa2d2427d895712ba01645a24e339c422d247198b4512ca10042424de39156252a02ccb3116162c0c02c8b09004e008400f832f09ee0e8c20f838508a2114c1aa809103ea16a438b8cb50bbe191c27285050a522c9227dcb09004a0084580893b127a13ec6df870304522c546f1807c9c43388470a4d5f9cee33a402a819f00022c041b0835f01de274c4cd89e90296052400180db12aa357c2158e7d07160cbc1c14e7d88562ca400180db0046008409189e313520cbc27b8adf07062c8447e83a51b321f7c58a8b490fd21fbc3f98b39166a2c9444b87791cf714243ea4d5f9abe39e61cf8e3f9b7e2c526afc0230042048c4ed89df135a26945798a4f1abe2c8471f8955127a23a43778b4513122cc26afc955090a12242008b451c1a25546af893a9cef33a4718ce31165133a61b080db168233a4736c42b1bdd397e4c68dbc9afb24e469ecd8f1545281e4a68a07129d33a65a08055033e0004580836106be03bc4e9899b13d2052c0a48b290006036c6748d3d071635f46ef4e4f8612024271bc38b073236f458a4db7934a2a9a6becd3d131a25545908399162a37bc72f8b49128e34a269ec0230042048c4ef89a5149e2a9c6a98def061234f43318e029a7b255469e8455131e260c5a48b31168a1bbc35d87489a7b25541e68b21090a10045a2896b1a7933a65a08055033e0004580836106be03bc4e9899b13d2052c34481491652036c3248db7075e242c1d7898f12ee33a45928a1b0a0234a42e78d7d0e6a114c1c14db78c922d045948e031c3a36dc5a44e1d9c9e37ba6dbc931079a354c6f783091a7b11bc4ddc1bb1a510d865948003027a2c644dd8b211a7a0d841b28db71c3a2d0471b8e3f9b062d2271bc42b0882331458e4d8391d2360a712c95d0df21d342d8c5b11271387601280230042389409189e1134e28546ac87df1c39389659086491bcd37e601280210fbe206c6fc4de78776242a6dbc42b027a26345a088e9168a25c46628b4908822c7269ec003033e043c01180211a7a36dc11483631c4a048c4ed89e3135a26a45798adf1c7e2d2471b8b411b4213ec59889631b072d144758b35083e379a27dcb0b1606007c47e84fb0fbe360c0244e3f9c6e2d047368b3104522c2c581801f1c7e012c27d8957168a23ac59a8d8b90d61b6c20f892e89f723f43ef84fb1b162c52736c95d1cd938fe73b895d1c7d39de7368e3f9b262cc2712ce25168238c632d865d16622c946c9c8eb1b262cd2712c6491c4936de69e80031b6e36ec1c58393072e2c545a08dbd902e24226dbcd3d01b6192408b8dbd168236dc71f8b489b6f19246de8b4111e617cc6db4dbd804a00844858907078a1f7c6de8b149c1f33445074d3d8006067c06d80230042255471883631a7a048c4ed89ad15e6383c5988e791cdb01545848001160224f449d86f90dde0bd47144e0f9312263c73b4d3d99d22c943248e0f1436142459c8233162a34f41e2890c9c63000c7188e6c9cf32d244b889771cef2d1473ac8e9168139ce0918e7195be39be55589e29cdb36ec1cb898d1681397e01380210cc617cc6948d8d0c861ba43ef881b09ca38f649e8b250e862bf26ddc0230042048c6dd89da9c63036c08b8e31169225dc71f8b409c6317cc32489551b6d383e5a0865b13222cc26dbce5f0c8133a632c865d1662263c5a049bb96322ca4001819f027a036c5858b0300aa2c2400f8001160236dc7188e0f0856366421a842d16922c740a489e9133626ec03e85a91c7a25344a787190e5a2cc40488659060e2c941fc8a1b0a0233a271ece3f1c7939466998aa29c1f2c645948e0f1ca239ae5a48e3f168219246d789071662196440a8b249ca311d47358e51168139ae324838f1cc939a65928e67902a241a732cb031a5217cc48386e90c86173c72e893d1c8f256c4b08b45166220543fe86db0a2a12dc30c4e0f96322ca409e8e471c1e2d144748b19071e2ca47278b2916822d244aa8e611631352632c8d489c8f04f47234e638a121912730cd291cbf1ba449e8e5d95f2396e4d28a3506cd393643e87c29c8f0e3c7238b4112fe2d144aa8e2f1c99396626d86189c9b0d9c2428e4b9462392657a8a4a9c632ca46db86491632000c06d83651c62392472c8e4c9a7b08a469e8e4a9cb311d4728ce511c29394e4d28ad89c932ca44aa8e4f1692394c5a08e491652394c727813d1c1e2d144aa8b19071e11d424283fb08022c741988b29168234a40dd8471060a0fda729c13d1c1e38524f3cae313cd393e32489471c8717cc3204e0f92aa2c641c784751606007c7078b491c862d044c08b310cb22c9450d8d290a021ba40dd893d08da11c45798ce9060a26b41fb8a4b07f61212721c65b000938c6324838f1c86393c5a48e53168a17cc7184e5795b22b6c5274e3192b638c43208e5594961ba47084e538c9211d47288e4c9c8b1ff440b8e451671))) (q (q (ReplayFast.packedGroup 6 0xe746df8b151b661edc56a8add15be26b44d389a9147e2bcc50a89e304ea09c4091847908fa08a46ce83d91c120e223dbc8fd133e365a2d8c5af0b61001627d8b410006036c585801f000a1edc59088eb11d22cd45a2841f1bc92c9630b835a963b0edc4d04ae9876e36e23dbc39716522c2c5818023004223a45a287b7169236845988969039a048c4ef89a5149e3764215842d129a253c58e85d30e5a0cc420a8d9507e11ede2f988eb166a009c01084370f6e06fc0e68d9d16622bcc6c9865f0db626b459286430eee299c57447b792be0e5c011802102461edc4f288fd13562b82574c4e50bae14a2002c00516422ba46d64b09866210241aa4ae989f639d24e9c3b715d1001627d8b411cea2d144758b35000a255427d8b41072e000c01180210246278c4d48adf11fa38343dbc7df0042008c09189db135a2bcc21b8dbb127608a43db887b16721de43eb4005839a00124d1caa10e8701f44d189c289f7036c27d80e51632274c1c580030e86357c5908df9135a242c0878af31c5237bc22a8b4908a610ac1978b0b0e76266c4ac8b45083e386c1ab818703c91d0e3a18dc50716043c1cc8b15065e23fc5848b0b1606007c4768b350cf2088c025835906aa0a4430a80d905b6387c3d84743871624346a98743162a0e646e247438fbe009c0108e41100a2c943a18b3894df2adc57a8a6693a713ec0728b1901b6000c6e38df713a62c841d789090fbe00840128d53045236f458a8271142e26a45378df493a7274c0e68e2893a7008c010812313c2269c50a8a6d13a537de7018b189b8f37dc58c8dc71b8a0084011812313be269452789db135a2bcc6f78955085612144cd8b4912d6117c5a28401163937860af86b489f72ca406d84fb1c620e2c4848e371642205c3fe8b151bc20e4c58c4e318cc637145858b03003e0e3c1cc8b19162a37bc6a98245048232d432186410b9e06ec04844fb9652198c27d8e311bce2c82718c4fb1652000c06d8023004217cc69486430dd2242c2e78e3f134e278409181cd166236bc5a48e33086e38c271fc9070fbe17cc32184e5004e0084536852b1cd138ce27289071606391c7194e3d896e1452719c9070fbe009c0108e671c7938c61d48b1889f737144aa8b290006036c011802109f62d244ba896b16622d140e6812313be26945538d290dd21c8c3a486bb165913ee27d842b01b610dc6f78b188d8b221c49c44fb9b8a13ec3624e2f87522432715c6e9127913ee4aa8b290006036c01180211a521ba427d4e239c22276a27dc93d15e626b44ed8123039a37da001c4fb0005387e43680729c3b107c4954d499a922b82001c0031c622d026a4c271143326ac50c411590b22362001c64900062c8402ac98d1bcd000e02a8b1900060452509cadb142504563248e028007015458c8b29022e045406d8e6d000638745a4423d8766016640b890c80070cbc6a983a90c9224343ef822912aa2c0c0128021003e000c58a8271141e284c4d689a515e6293c49e84850dd20fec320835503ea32d202acb2916162c0c02a8059085610dc11e8b4880b3036c73581170c92036c4838e451cc90156594811701b6015421b86c480ab1b1402a8b391a9237da02ac003162a25541198e608007192453140018006067c06d805901ca2c6427d80011682015470f8741873e0e7458a8b21065e0e2c3a04e1f8042008c09189e1134e2854215832f1b7e2c546cc822907113666012802104e21f7c3f487f30fde2ce45928b3511d21de45a2886b1a43137c3d4405580aa2c8470f8d209b0721b446f4d2180aa2c846c180230042048c4f089a7142a366458a83a3065e2c2c5818025004213dc1c2845108aa114c1148b49012209c41358e190fbe1fa41888b31167217a469088dc9b330eac6cc4e2190e2333a6c1cd831c3f0e2c1cf8d991629385622a84f69b330cbc3a0c741083e38523a0c35504461d026c1c9550046008409189db135a2bcc6c188e916922d1449e89891b3101560118021073a048c4ed89df13c2278c4d689a5134e26a45798a4f154e285456f80551c422d244cf8e3f1acb1f7c5858b03004a00843f487f30fde2ce45928b35112e1de43eb87d504520944283826b01220c4423388dd12a2175c2f786e9166225a43a6499f9c5623f202ac95511d2267c7068b44800301640728b1901b639b402c80e51632000c27d819f01b601540008b4912e6357c59084551bdd357e1c5802700420e6458a8d530492242459c87df10362c943a1ce1f09e209be3a18abe8003036c0cf800300b2039458c84fb00aa0e2c6af8e37164237e44d68ab715e6067c06d832f1aa637bc701845112121f7c70f8e23162a08a4581802500421ecc6b2825514de07d44d48355142e107c1378b4500022564714c6751661387e3ef82290492206c59c8b251c0b13c43df4df98716299c70189090fbe37d67118d65804e008433c8d649abf37144aa805507322c546a98d5f127a262c6ccc6f51661357e1248b3913162be44d28a8716621bd440b8d8d0cf22c94674c4f10c4d2c264bf8b4480ab008c010812313b6277c4f089ad134a269c5798a4f142a29b402a89d29603112470249e984921f5a4e9c027004a00846a983a9045224243ef8df904e237d4592499f8002122202ac95500aa2c844c7897716622d244cdc6f5127901564aa813d090a) (ReplayFast.packedGroup 6 0x20c5a8837506e2190c47384c30a293c86032872300c21c64373896d0146028404f8f2111b624944358f2509593c9e78d8eb29e4b3c8c1dd8bc09e4723ac5da4f218e46018403287190dce25b4050809f1292107c254483990720fe278fc6711b2d3c7605180a111ba247c46c4f1b814602844bf8f198ffa237278bc509100619b42a94f158cda2432789c1cd0e913c4611987bc9e1f2be4786cadb14693c2e57c8f0995b62aea783c85b115d3c1603d8bb49e0703ec1d6813899e703ec09c4cb581022d440318b0f03ee32d467982b69e0321ac3d54eff95162aac51c4efd802e00643c54efb84662e5268bcb51161e1e0c68b4ef9924a12a26dbcdb715b13bde1e0813a9deb13ec56a4ef387522e62778c07f00c202f40b14eef97323bb607286289dd701fc5a880b9020d3ba6485848d010201fc20a8e0308d13b9e05180a11122216c46d4ee5885637bc5cc4ee381460284032806312aa25fc49c88791dc321ec46c4edf83f6239a76ec87b0f753b6e4b08b309db31b443564ed787660e1250aca15172219f47594a15942a3afa76ac3bf12113b4e51f8bb89da31f7c3fe8ec517713b3e12787dc9d9b093c3ec4a15942a3b2c309892a9d9725fc7594ec98af61ad2763c4331b5128567598a151d453a463c588e6942b285433a8bb0942b043c75f8625018201fc5a8806106a6034420a841f0c2605840838a151741294e57f8485135726ac5294a15839a19e45d287910c923a445ca8a150dd21bac7418bac942b1fc402283990246276c4f089ad134e2a0c50a862904e203941148d5317313b162788ec390fa1eea760c6f512713afe4768bc49d7b0734022839902453aee1d4832f06a93ae643e87bc9d6f0e8c2564eb590f61ef23c8c7911d6723ac5e04eb18d6e188274ace950a553ab60728ea9885a0da274cc09f013a01fc5a880d706b204c419a832f02193a56265862094db12143a4842b08661ba44a78bc88f233a545ca82090f223a6475186490cf219d433e8ba517622e443f8804511da2f1475480c10c263ab41aa841f17420e640e6812313c2269c536852b09e22ee4757c7fd12fe2422756c3491d5725fc4954ea986ba0d6420f8415065e2e845ce8b990732073421680e506d23a9e0908a3194622bd44ed4ea581820d6274cce991d47198c5d44e9987822e441dd8ba107522e64482838b0f1a192407286790cea2e945d88045039a04844ed89ad150618a431586f509e22f2474c8bb89d43080412a4e9f882a11ba4cccae513313a760e6848a9d37072c66eccdd00f93a6605180a100ca018c44b8d5b10f2236274bc2cb058a122a74ac2091d211626417882b0b121582749c87d086e24ea748c0a1013a23ac5e088171d1f0efc1484d5b814602844b68d5a935f26bc02f4e8d8dd22502745c9870951265e45788d8932b265c4ca4e89895a2e82743c455095514ee2fd853a911701f444589c1153e2b3a742c29705361a543498143028e157c2ac8cd494e72b8c5394e838bea1aba6a8c9871d0236944388d509d0324ac49486e51c41360e2f68d829cff02dc0824da58846369273ec59f0b361ea273cc89b049a1f5a73bc94b129e116468d4db38a2236ca73ac5a500e61b8443c4e6d8036143c3ea87d91136094a735c89b11b939a604f80a317522ec433487749ccb018c03280a310f2237a71bcc530fe2321a719ce3310ea21dc71b4e6190d62ed2723c7df005a00bc59387eb0fe22cec59b8e458ef21eb271fce3310e621c471bcced00e6108c4954e33924e24a42108cec9c6301140914e298cc6318a70dce1918961fc45fb4e198fc61f945f64ced8dae33b270bc5cd0b822372706c89d0bce2372704c455129d37e620f83569bef238430f4dcd8cca37326fac7170ed937963ff87d6826b035c33b8134999f062c2d28cce9bb30cac2524dc789a61eb26e2c5ef0aa536fe19282909b7709041c24db995a229b26d9c8990fa936b640087d69b43225c3eb4d9d8882266a6cccb3d10962cd26cbc3c1121536561e0890884df09bc3dd4d8784520e126bbc9ad1506189a6b2c8911a31345640a890c96631bd458cc43712792c5637a899b160735d431349a995b62a1a3a0cd1504e113ee57a8a8280072634485400189f62d0400080e516321d0400147b584521f022f1c5d70ee5135e111880d0f55000e00080e5163213ec5a0800301b61ed459084d71c2a2d2226bcb2116162c0c00f88eb11d22cd45a2832f09ee0e8c20f842b08a2114c1c2835706aa024406c80d103ea089470c801d00e62cc426b88750dc615942f185a68f6b00040728b1901c613ec5a0800301b6008c01088eb11d236fc59a8b45162a1ed45a48da1166225a40e6812313be27844f189a5134e26a45538a1515be23f44b68d648f6b2c2c00f87b516621b6c4c28d868f6b257c0118021039a1bd409189db13be27844f189ad134a269c4d48a8315e62a9c50a8adf0c4e266c49c8e2511fa10e46cc87b51aed364e4398d5f884a24a2666c427084a333251fc4f10f75267e3bd88e6800b03440af80be80032ca427d8b4101b62c2c581801f000a2c641978001164213dc1d1845108a60e1404888eb11d236fc59a8b450be6107c1ab835501b20344112821d003a01cc12a87830a16385a3dbc223101a1dec42c87aa8003001458c832f165213ec5a080030002036c01280230042)) (q (ReplayFast.packedGroup 6 0x1bbc3248b4d01261adc08786650cfa2ea45e0895d0c522a145418a8b15d62bd45558a9115462b5457e86950e921d1c4cd893902da065c2d8887b05ee3c7403e87df137e23f4566847713f6073a41ac7c517921bbc06d86490146028404f807f16a21adc5c888351752042c3148a8315162bd45558aa315fa335c5e089ad12aa25845d083af095612b421589251282356e43d88da935b028404f899b0e9210ac0e68ba1130626b266bc0a1013e25744cd8749085607345d0841f0746128a41acb910c22181432486b70cc2198c5d28bc1106a247c4c38ba11e4236dc47587df0fe62ed43d88223172920d65e0807f16a220d46e08e7f11cd32d677c88da93c734f43a44835814602840408b0f16a2020c41a81011a2e335c45788eb176a21ac46d48359792257406d807f16a22e640828f47002e02d441a89e3173a110449e8f0f06d1278e4718e06906b238c040807f00c611c4239840f07ee24a441a82b68f8b181432489a50d6e32d45ce8e870cc219943318ba517823d643e286ed0de225b44a78d5b11ce278c5dc87791e45356e03f8b5106f639fa4f1ce891722036c4a7894b085621ec6ad8f57174207344b488fd15ba2b6456f8ad115b62aac55e8aa713c61eec3a785250241356e06d8b4d012601fc5a88b0b173204140528369146e2b4455e87bd0f7613ac68047c59d122e4406d809f00fe2d446db8ba11eae25c45cc8e7f129e252c473842b10f61f141b48bb9146e2b4455e87bd04662e5420f8ae88f8b1f146ad4db7839a25a43a48db711f93d667a38f2117323a667ab8ba09d131f7c3f38d5b17713a1e5d486eb1d123d5c5d08ba901b6192403f8b510c522a0c57a8aa315aa3a1c4b6894f06f6239c7ac8b91020e005c00c8e989eb3192433d867d01e62e945e08d1712d223f43f38bb89eaf25c47044e99839a1d244aa8969129e252c5e08375112e224448488090f153a1e551864907163a1c5d08e99172207341ce83990e922f045ca89551b793a661c5867d17820e6c5ca8e9904463c8a744cba90dd6036c3248b4d0142027c049807f16a22c2c5cc810b0cfa04ac3148bc1150a2a2c5758aab14822a4451c896d1dce2ef47428f5707ae0da41fd83911d113d5e050809f085610b42558ba0996b269465a8f4d129d32d606d864900fe2d44215844f08be2e845cc8cb51752042c375867d0c522f045458391155628e41b44cb588be01fc5a88665020a39fc05a841506b60fdc65a8ce49eab2aac5544f538be632fa7a8c01902be3b227a6c973178225b47a44f4b91ca15dc66c83ef0d693cde04f809d078219f47a24e51839a3bb455bcf4f0e9129b64bb80a1013e11544d6c3af095526967a58bc514da26944b98f42934b3cdc7a58bc514da26945d486e90d6e26b45d08ab717323d245e08f3d01460284483890911ba192433e86790cea0ecc43d889717222e945d88b951772073427887eb0e9239443dd4ab78d6e26945d48a6d1e963cdc4d68ba1178a1ba47a18bc5156e225c5dc8f4d172a205c48386490cfa19e433a8b91174a2ec407281cd09e21d243168f4f89f62a8a7a6c2331e7a241c324867d0cf219d45c88ba51762073427887eb0e9239443df4ab7978a028c0508f3d11b926b65e280a30142027c7a68b991e9e12ac256894907f6237446d87df1092247457389ad156e23a45e087fd102e20545dc8b95174a08cc7024f4f87763d0a7a6cbc50142027c22a84ab075e3d0a79bcf4b178a3d0c4aa8f4b178a3cdc79e89089e6f3d2c5e28f370cea2ec44b383bb17413d2e4d2808300fe1b4436d87309e6f25547a54a6d934a020c03f87370d8e1ce24d2ca6d17923cdc5e289a512aa25644ab895b17622f045d086751bcd26964d28a6d1e6e2f147a186631e973cf44834f4180fe2d4409380af020926967a08b9914da2f2479b8bc50dd21adc3aa8bb11e962f0433188ed176a2024486838b07760efc1e08ba1172a2e4421b8b19039a2bcc57c89ad134a2a8c51a874906ce0da432c823301b62e9452f8bb89e9729b479b8f4991d22f127a3c09f013a0e2c1cb8b910cca3d1606b813a9e8329b479b8bc51e823d0e4748bc09e8329b479b8f3f978a198c1d4890d1e7b202479dc8ed17693ce61da81389e6f020c03f86d10db61cd2743c0a1013e25c47434f3581b6367a799c42b12993cb62728edc9e5303441ad4f258be6020403f8b5100c60184587832f11ce34343bd877d056e00740688101017e059422f841507e13c8604f809d07160e441ce8b99172203ec332813894db018403287190e461b9c5d886b7014602844b68f2d1e4a339446f88db07f61f7c43d88971e422ee45d08f29178223ac5da880b101a10545d28b95173a195c1cd88fd15aa2b644d689a5156e293c55387bd0f7629b411984e5039a2e645c88f3181f63732794c5f30cc6202440a8f2912153c9603080650e321c8c373886b176a3c947594f2f81ae0f2a792c06100ca1c6439186e712da3b9c2f98663120e22c47908f249e5b018403287190e461b9c4b68ee7176217cc7908ba112d22f04331890b120e20544048f2511623394794c065161e0d041a788e70c3e12f42714f25920e1ff45dc8809102e2e5440a87df12160e2c040807f16a225342158f25173211a41198f290c86365c19881051e573bf44734f29977213943df89a7957a269c51b83669e4b) (q (ReplayFast.packedGroup 6 0x3dac7518bc09e7f26346eb483780f61b1c5d88f6b178226945d485fb0c823cfc03f8b510106019479b8b91020a39fc05a8f7b1792239c7b386b5106e3d344a54f7b8bf6190405a8b99010601947be842b08823dec5ce4f7d8bf6190405a80db178a01545cc8931010201fc0418065174211c40e6838f1ef62e7420084851c960da27bdcf5107f2239c7bcc83d0d693cfe5d48f6b1e7e2f027bbc3a91eeb20244864a6b95b629aa7a9c6611ea53dce78683689ee303441ab4f6f8da201ea51dca5514753db668187ba9ed701ec3688f489ed3139406d86469ecf006405a8ec89ecb088c3d74f63907a0fe27b0c07f00c23d7e05d81609af72c3c5a88d7a9ebb1de46e04f5b8032143c082864688ef185c099407b88ee2ed403d8eb29eb325b444b894a9eaf189c3dd8f1d9a062a22783c0a3013a2d4404185530aaa134428d4ef18146028443d887d11b6216c5de4e8b882a11a203dcef100f626947ab8e8b1792253c483894b11623ba44944e8b9de21b6c5d88bad0dde24c47ab807b0d6e3d646eb8bb91eb62e844b0893915f22bcc56d8af515762a8c7838e8b17323d744854f078146028404080831e3a3c1c46f4e8b8fbe205c7454f5d876a241c5c88815039a2e9432c87489eb73d5c5588ef09eb3028c050887b11b63c6c42d8bb910fa2ef27abc97f1de13d1e78589389e4b04cc5c84ef1978a11dc79d4eeb9ca623f269fc331133d270e32e88fc88ef018403284770dce2694051807b013e1dd44e18bc495b3203c69f49c391d2262c5e0447780f62eb44d280a3013e270c7698bc108ee25544918f1d1dd61fd4405880d12da261c3ef8bb117722e945ca8bc91742195c377839b11fa2b6456a8adb15ea2be4541893d1de233a45d44f059dea23f2778c42b00fe018421b843317322e7419b83f302c63bc405a864088ef270c23b4d3f8146027469f4efb89ca189a745cefb0f79270e43d807b175a2694051809f0d6e21ac745881f1122223c3bd8bc917723b4c5e08eeb1762270c32b8ba51df3202c6904eeb930a1dd2769c86b014602844bf8b4d9012237a4e1c6ef169a028404e809312ba24e457c8af715e62b6c5758af515762b645488aa30e8e1d2476988fd07161ef43dd86930d2a08a42d684b30b0a065c2b18a771492270c03e8231172a20341474ed38fbe1f9c3d484df17493a2e435887b00f62eb405180a1013e027435b8e8b0ef21fd444b87a911be2f244aa897f130e26145e08ba117621bbc26f861712722e9457c8af30cae2b6c57a8ad915461d240e68b9102760e2c47e87f3077a2e52745c07b134a028c04f808101062ee4457896d0eea3a2c5d84ed189ca3a662f9863e9d1721ac05180a112da237c4048bc110162e9432b880d172a1f7c672887b083e2e844b4839b11fa2b745688abd106a1ef45d482331e4a2e62744c77904461fec3d64e87886624ea23bc86b0146028446d407b80f611dc33a8bc09aab03941c78eed086e32e677f8368996b3bac6f74ab18142027c1dd8d5493af0ea46ab447788ee01ea4dec9bd00f920d643d88971da51f16278862a8a3f1fd43d4447791d21b6c5e2407b8c922eb44d2809f013a01840328bb10dce184c3e2807b0262199433d838b17522e943758477179225b441a44778cfa2f043328ba90cf62e94087847712ba1adc32486eb1562266c0d1893905ee21ec5a680931e3a1f7c47e8ad715aa2bac57a8a9115061a4c34a86270b6602ac278807d177226fc28f8acd130e275c5d08b1901d92ac657c8af315b62bd45438ad91546189c47e85238a461d1a28fc95d0c92028c0508cb50fbe1fd447e8bb515ae2b6456a8aeb15b62bd45588aa715f22a0c3a389390c4e147c43d88db1092216c3c88792996b028c05088df11ba21ac43d8bb512721fb45798cb911f901ee5d887c5134a2e4403d8bc10cf2198c5d28ba90dd632d45e48e8712fe2f2432480a301422ee4278862715122a2c5688aab157a2bf47448f1d11b6216c7688bbc9d1325fc5e480a30142027c040808310f622bc49c894110b6258421588df174224142554e8792fe1bac32480a301421adc78d87fd10f6223c48488df177a212449283a917323bb45428a8b15d62aac5488ac315fa1a544158941027a0a4c1e9842b07ea2e7265ac663175219e45d2864912d620d64a5887b0146028444b8bb909e2189c5448ad1157a1eec3ef87e31e0901ee5d88835179201ec4b48ba111d62ed44d6c41f10d6339203dc83517922e443028bb10c92269435b896d00f62b745688abd135a2ea43308ba50c8e252c74484e510f6225c3dd8bb8935b2b5457a8a8315b22b6c55386eb1dda1d245cc81cd1d3101ee4b689a5014602844d688eb176a202c03d49ad91de19245d286871d123d6447e4835972218445d886490d6e1bbc4ae88350cc22e944d68adb15b23a1c5548aab15fa32d2743c0a1013e1d240e68ba1130e107c2568ae907162e5466bc7f311f932d64ae86ef135a2b6c56c893910f63c743ef88fd11d60e7c5da880d172926b64ae80a30142027c35b8aa715f21d2449c893d039a21ec2158ba1130e32d241acbb112ba1bbc4778b910c922ea434389ad15b62a9c57c8834935b028c04e8a8715b2189c272854f0fbe23f4475839f176a204c5ca48358dde25743a481cd1742266c21580a1013e107c74547c581b61f145e4883508ef) (ReplayFast.packedGroup 6 0x177e04d85de8bbb026c2ee500b87762c227d7c3b71f5d18c605186309c7b010471e4ee792da3b9a73fc03d1cfd146e020851a8a27010428945178082145a28cc0410a3114560208514809b00ec02645f1814617c2196c0a10659078e04f81e283d3027c0f44049807601220f5c09f03d5012e01d804a9a4f0b0469341e5813e079268dc0411a35041601e8104820f00f4083410b807a042a084c03d0211096601f825884a700fc129410d807a04320f3c09f03cd095e01f825684b700fc12d4255807e0952271c02f09c5089e01682269f6f027c7db4f3b8b2a3cea804c8111219401e32a8eeca00b15d4356500383c21dda800c85b12513ffe2e985c511b93ff646b85c711bd3fee69e874c958f2b445634ff99b1e24e27fbc04702752b0e5758ac29feb05fc2534ff390c620fc2ca87a89fe306d41f94fef8bda1dca667c929199e24aa7f6c85d10be01ca7f5c2ab07e126e64dc807c9fd315a441f4fe785ae0ada7f2c2f705ea0d9a7f1c6fb12793f860fb83f09fbf1bfc3134fdd91ae167c46e4fdb85022a127ecc1df095126664cc800894bb2b4c52e4fd785da0bac1b34fd585620fc252dcae514b53f4e0ff81fd07e13f46471877b0efe3f3e15b83f09f9b1adc3a44fcb9aea3bb27e4c2d307e13f1e43e89389f8b0acc1f84fc3903624327e0c229051d3efe280863e9f7b1c8c4a94fbb8bf6239a7dcc9db02413ede0d4817f03c93ed640889089f6715cc2644fb1932217bc46e4faf84462c227d6c4dd0f513eae1fc83f10306339a70fc86f1c3d3cae05e8f2a9f5324b4461892a9f4f09241c04abb95b62aec3de4fa588820f627d1ccc112763e862198c029f3f093c1c44e498bea1b444958cb99d061ab417181831a2601ca4ddc0e519723e6a236c1b7137511ae236808b08d52a0e1c781cd1dda12147248a829f3b1c2449e4ecd8f0a3b327cdc0e50ca618aa7cccabb15b62be449d4f97823e04740e68bf3008a311a7cac5130b86174446c4f93860e0ada7c8c6e50dc601ca36fc6df0dc201ca379c6f30e9a16b43134f85893e124c1c04e8b837611ba55ec45301ee0e0a318c59f0be110864b98631084200f401f8085010e2c1c6a98abd1d02107c7454abd9f0a10845be803d007e354c5ae89731f122d641198dcf16d21fac4a6887b0f7a2af45688a371f1622c4672841f082a2d945b08f8f871a3e3621683669f1725cc6ac4f89902e3b527c3c2170f553dfe1198d069a2308cc4d387ba940f20246ac44219efe18c44b98a071efe18c4688866308413e167bf863112e6225c7ac8dd70ffa253439686330fb6393e01f8e4e9f07227c7c0c46112993dfe3958d0a9e370c8444f88dc884325cc21086310be63a04774c02b005e187a6e7c66d1ccd10864b986310842227444f8dcf01221cb44a781b71a512bce40487b0884325cc6ac89730c6225344a5872b0e5a108438c881515e63ba423280911b9f00f40208dce9dd311a417f88db124a3994750c5f30cc61872579c8c50be22ac62ce89268843115c2108423091e02445838e2100e6249c2ce88da8c6325cc31280a1014620dc66f8f7f15e6252c4a68f1b11ba205c31288371256020403f8b5115623ba423489050c6a18c419783851d42239a579c97315e53dfe4b98625106e3df620a892a9ef7119c396894e9edb2e140484f67836e191a7a6c6af0d6213142bd4f3d83061aca4dccae313713cee25c857a9dcb31b433c8c449ccb00ac0c68e20999b2cdc6664bbd805600bc3104af391623562554c1151e462f02543c45f071128d64c18ab0906b25ac4a5411580f61b4403d8bc50d8e2ec408a895512ce2e844768bb51012374208ac07b0d8e2ec42fa8bc5106e04545dc89a50d6e2bcc32486130cfa19e45c88ba51e7a13c45e2883517921bd451a898d174207343a48aa715522b6c5558a8715fa18b44cd8b1901b63b9251ac0a30142237c5de8f3a906b2f1405180a1010201fc4b98d19129e224448488df08563994424883515b62bb448e83fb07760ea4234833111ce1e741ad4835871628d455d88350fd62e541d98cf717312bce7b3880915e62f24792c973120d2bce35b807b106e04543638bb11ece20245dc86251e0e2e94278864b0146028404f809d0102020c49886f5177a237c46c898d10f622bc5d08ec10ef62be457987a915b62bd430b8a87154618b43a480db039a3c925dec6f510b22ef443e8b031d813c1e40a8f069ddf08a43df4ee386a21eb208ac07b0da204547b34b31911e1f5208acb310ffa028c050888f02292b6633c8ad896631ff4777883700f61adc4838955131625cc4c68bb117922e842fa86f516622bcc57a8aa31e6e2e443278f129663262c5d8897317921bd44c68ba112aa2cc47a68ee29ed70cdc4734f679d7e2ed2777cf6f178a3bbc3fb8f3a9ddf192441b86b71dde25543b18bb10c0a19f45c88973131a2f245d086f5039a1d245548aab15fa3b8c58c8f4d9eba2e62777cf6f1ddd2ace56d8ab29ddf242403d80a30142237444b8bc91dde1b1c5d84eef906e028405188dd10f62f1432486f512b224e433e8af917222b6c1d48a871ddd3a8e4d48626906f01ec36888369cd32be44efcadb13bd29b67b68afa906f2ea47b58bc100f617ec4d2807f16a2020c0328bc51d46190441b89551cd225644b38bc91742252c536890b11220f1c7b381049d47))))) (q (q (q (ReplayFast.packedGroup 6 0x17d45de8e491a26218443a80730306063435986212197172c79d4f3d93ea0f62689c6d11256249c17185f5177a392479e818d00e6344c35980b120593cf617185f50da22ef430e86210cf2168c271807309723cf2864ca7b0bb927d64fa8afea18f19c448550c590d61eba861c7f71c89430637480db1a5142fe5db8b7b19b942f63f98c48a177196485cc045039a048285bc5f30cca42d607d8640a16708c41168cbca163199430c50af935e42b635c90ab8bb61d1a854ce7d0be1429e07d8382847f09d413981ef047d42961198eb8a14720246b550a19aee2b5284fcf550e8d42765218a931d0a0f5a84dcd75127142664d58afea12f13c47ab509590121eaa849c3c7121d42462208368a11f2bdc49c508d8ba2144a845c5f709b21322844c7f50fa9421e222844319b942164718382859f083c1fe8315052e0b3a841c67d076a242a66ac14719a9389e33e8e26a1031ff448448039006241a83fc09b012e1d3283ec85b124d108e21186e50dc633246d28928a0f731cc62c86eb18cd2eb65d680150022004c5204e27878e242a0a4ce2702910b3e42782ce8847249c4958423199141e619c8254a0ef073c4ce89fa9c4f389c65d5075879e1a52839d07320ea319437f8c56a0eb1bbc37a8c54a0e731f463186eb18e141c61528842a0df187c25b8642a0db31e435d8c6ca0d71cac3968014a0d317142e78552a0cf40e42618642a0cb10b42008482a0c70acc7d545418a82151446c506191d22a5282fc0d9083a0d5a82ec0e50c59416e82d8be7073e2f3282dc397072a2f2a82ccc111096303282bc1b502c541561cf804504e9414e63e86bb18e1414664387ef17fd413e0d781e4a09b387c039904b89c21eba824c3070616081a823c24d0fb941161598fed1081410e7f6883ea083202c3d4503f811e172c81ec847160e0ad281dc7ef1b6d40e6020803d0c8540de0dc810aa06b07343a550338b9e146a814cfa1205140c6219844118053e8649e90271f4140be64a884b190d40b60da8160a05728545da502998322c646005027888224f2812c08b0e6d408e016802b06b140863c487338666239a397c733011a1cba80fc089010a1cda80ec8b7118620fa80dc5f70f0e239a80cc1b9020d405e77f836aa02b405480b86570cba2f6280bcc470cb62f4a80acc7917c219646274b7989a215325b6cb7916d9404e0dc810ca0231e0c3ea500f8666239c0fd8354841b0d5c1ae8333044d013604e804c83e708ac106829b06d607cc51b500d9fe62f9c1c78bca9fe70e641c68bcc9eb731cc32d8bda9cdb31cc35d8c66971b2f5c0728c0896f32de462b865517b12e2630f818f0c312e1619a85f911cd2d864d286cf16c12e06080838296fb0b444204b798c9a196c5ea4b75953e193400e4b7194821aec54f4b5d802e0cd45ae4b6d98f2317c3278be096d300b4015835c96cb010401f87dc96c31a7c3698b0700e52d760688b5986b20d5c16f822696ab19e4401890c96a310b41c68482969f15dc2644b478cf22cbe407890c960f20fc16b884695eb07341cc848a95d710b41c6823306ce392c2414ae5996e1dec2708579107d2b8e3c18e6c95b717f47ad4ad392b23b0200ecb2b00392b465918ad0959b2c6c5664aab968e2aaa54fcb33153d2a565a18a9495232d2c5484a8f967e2a3a545cb27151529d65898a7494af2cec52b4a55966e2952524cb171491291658f8a4494832cbc5204091961e0242513cb0f144d28965868a24807700a401d4031960a00c2026c029009901260148048809700a40254091960e024200ac0150121004e009809080230044048401d96da0072568cb6500392b365ae801c95572e2400e4a9f96ea007254acb8500392a465c6801c951f2e0400e4a8b96d2007253acb550039295e5be801c94ab2de400e4a4996b20072522cb61003929065b8801c944f2d4400e4a25969e0072043c08700390216042801c8083010400e403f807e007201dc03b003900c6018801c8113022400e403d807a007202fca4900bd276652489d880fb2a7c03e49b5959a26d24cecacd13390026569800893ab2b4c4ea49cd95a62732511cae514e928765728a1c94072b9450149cb95ca272a4e8cae313a112d656d84b4936f2b6c4db49c795d6271a056caeb015928065758a9093ff2bac52049c595ea27124e0caf5138127f657a8a8e85f3295417c41a794aa069a0beca5502f927d652a8a4493cb29544f249f395562a524f8caab15150b3e56882ce83e72b440f944b594ae12d217cca2705f127be51282f8859f288c16741f3940207ca4e3c9ff03e527164fe81f2834f27d40d349c193e2069a4dfc9f3034d05f64f7817c815b271405649b7938e02b203ec9c100f926d64df807c80bf26dc02f49b39366017a4cec9b500bd00264ce80089a471e246914d2d805e34b2736c0151cd9340601b8d00999f027c6674f9580823e52795c0bb1e553d6e00a8f5a9ea3180c7a84e77808239da71fc9871c7d3e7e3bd8ff2999b21ac6664f078cf23c1a73cc95f1d25381e19c8f9e957b0eb455e4d1f8662381a27ec7851cf10c6604c8318862f1e0468f421181320c5a0e7c097039d074e04b81d283a3025c0e840c580460312012c025042103be01a80ee81db00d4076423b806e08ea11fc037047d13e601c84fc899f00e427c4027804e133a063c023018d) (ReplayFast.packedGroup 6 0x29045938eaf14ae13c46748a85151226a45008d0315f21a4c2ab8b050f96255448447cb91c6003c006800b0fbe3d5c761887b0f952c16471800f001a002c49c887b10fa1f2e6788a8e8f6b2cac00f8b4b1666002c006800f23b62394774867d0c9229d419783bb16363554591447b902a2a2a00fc3310016003400791e5155625ac23d894d112e002c006800f23ca2aac4b5847b129a21ec5958bbd003e2ccc8ed88e514ae2c140dc8ee90cf2192433e8b2714ea33a45468a3b0f6a2c6c3e580e507160efc1b58b0d846629223dac649164e33a45448d0309e22c3448483870fbe1ed2586cb2709e21924007800d00160ecc5248e471ead2c16595800f001600345de91e51556007c4b5847b129a174c44f809088f72cac5de800b001a003c8f28aab003e06ec5b4847b0da21cc223dc1bb011e0cbc234401f906a225c8f68b1f12d6253c5b48b23106a0c342158b3323b61adc4728b0d160a003c006801f0016295c8f48a411dd219e4324867d164e29d42788ce9039a26a455387491122227459f8091213a119c23d89bb163547b64b5894f106a0c3423191eb913a02428edc00f001a002c37486f50dd62d2c8f48a4096d3113c22a91db16d147a64b991e8a3cb47944768b36a3d32394007806b1a3235944a7889f113a15ec04891e783661ad28f2c8e3005e00b48f24bbd91ca2ef28f2c8090f592da61dd8b68a3c7172c35951db883e019c007800d00160d048ed87cb14e9478647286631dd11f2e4b58b1f1636003c006800b16d2242c20f8649164610b41c787cb0dd2477c210801ca3bf03941b48a3913e23bb23e5cb1b16d2107c5918b1f085a25ac484890b11ca003c006800b106a253c1868469011a06dc4d1801d0cda191c3e58514934720d443d838f0fbe003c006800b01ca0da451b8d031eb220544d18a56a3b725ac485802b0052002c69891db0ce2404c09891dd835e079a8edc835129e0c3423481b7035a04c28ecc9610dea40a28bfc65f22fd2196432886300e5475e1e091d581ae0d5a8e9c06f00da21e28e8c62b1e3b3c743df51cf94de14b28e6c23301ca13c43f580451f362a245468de913ca28ec139812108f20db28e5c4c10b86146a279c4f309ea32f28e4c425084e01ca8e3c1570d65471625b851aa38703945f251c187e60b541fc51bf9c5a0fdc1828fe6a37b088c3d551bb835e078a8dcc3a91aa60e04057845d020d46de22f83f0a36b2ec40098011153d2cc63c08b30a3670ea41c051b18e5622ac4a951af836204128d6c7830f0a2a3a179c36905e60daa274c4e90c55428e4c690a29be3187430f81911be134ae82f8d2aa3571e8c3d285a6a07b238c81e51a989b6456a8d3c013002a00f28d2c88f0fad468e015802f0c4537d62f48df4a343190c2e78e3ca33f19743298c5ea33b138428f519b8e0624e28ccc4cb22b9465e37f8c58a32b17b43bb5193865212a28c8c32911b5463e4358c66a31b2614495518b824246264f28a8c95932b2442a518783c21dc229ac535096e138a8c2c5f50d8e18724d1ca3f164d1c2e4d1870aa3073c2451f517d8e361c5c86d4dc990ea372204fc09f22f92696015802f0db6188a04fc09f014626943bb51818db645fe2f9861c9e0707843358f02a2fb027c0518774a2f7175c3bb517987f6129a8bbc5f3220132fe3338cbea2eb1ff44865173873244928b8c2ef05ea09ca8b7c27304e20b1418c516d87320734244516b845a1ef28b4c4b922cf16542715165939603128b1c433223d44763fc911c9bef19e440784df1bee1eb28b0c4e90c4d457e0e581790e9145760608620a2b717cc3308618a2b3199430e515791c21eba176c2ed04e527ee2fa86d10c3907464fd81d0a2ab1a1459751538b2a1aca8a8c5f30bea41ca536c88709de29b4362514f89be187a79cc0fb0ce23ce28a6c9fd1545452e219893ca29319e4880513ba2761ab28a3c8590f513c063fa87791e01450635e9140a28b0ce48a1c78911cd45060a18694a27f280434d513d808a14aa89dc1b50d65073e0e789fb936a27ea2c6c74d0b1a1d2289cc2510fb944de42d892ca26b0f64899c9ff149944c6430892ca25f261c5cf512d90c21eba895c9df154d44a62fd90b4a24f11142218cbaa24b10cc89051238b2617c2890c401223f0734242511d8ef2348288dc4df1c8944662f9861ea22f062c09d51158346066c090511380262922888c0131529441e609910717c1443e4ff83d8a1571afc855510d8652237a885c87d191544262ec874ca20f1ba437a90b718bd008e331867d17a9008601180210002047a882c4df0f61440e5d1910189be186287fc0ab0c51384e3838e12a1fb1c1c58186c49a6b1be469a50fb925624a443b8cec9cf71ffc73d50f98ef21dec63a90f790fa31da87ac77b0f5543ce0fe82b4a1e328cc57b8369127a1d1606d8744a1df31042168c16a1db03ec87550e98bf643a412786470e42436a875c66f0a12190a874c24f0a22436a873c095013209d269ac5b10e8d0a7e0a58d35053d43964048c36a18f0f1c86350e38cda1552870c7890552210286fc0e5179543760d784a8a1b70054008803ea1b3011413950cf8ef2216486750d790b21eba86ac77b10ca1eba869c0450a5d43463bc90cf8fea1eaa866c50f0d0d2a6e02f8a9b0d8532e64958cb9124d392666489289a271b44495892705c6)) (q (ReplayFast.packedGroup 6 0x23f456a8ae11b1e26ac1ac835b074e29d40338b4b10fa3a1c23d4067801e0034005920500ce2c3c4b6921680cf0fec591802900d2019c215845f08ca119c2428429012207346f98b32961f00a400f800d129a253c8f4889f03722c3612a8388934b25ec22a894c924b00a400f802b005a0e941ac448190d648a2134c77b225900a600f8b0f0056003c006800b005a09a454a8925166e0d6c0148b172452333490b4029801e002c0068b0d14ae249459b8481163609a454a80290c92481490989a511fa2b546688cf4961b249459b802f005a48aa4d2c00f001a002c1348a95124a2cdc90984810052480c5918b1b005a25544b2896912be2aac5998b4b10d6434466f8a570ea22c4c4a54925801e00340058269106b23ac54a45ad8b5a177a240c00f001a002c1348a9524062c8c58d842d08f7291423d921684d3003c005800d003e00ac0168359078229d41ad9205163609a45a58481155610549108b2b163e26945994481801e002c0069223090200a437a8b0c8903480c591895b163610dc007800b001a007c015802d06b20f0453a835b07f600a4324920516322be457f89a9135612140e68b330cd23bb459542698052007c015802d06b2240c9018b23163601a4007800d001609a4215842d148a25347c1894f23d2224415b81b507f109a6007800b001a488c007800b001a249452b801f005600b41ac83c114ea0efc52480290c9248149018b23163609a4599867f239a2c9a134c00f001600344928a571636007c015802d06b20efc5248233240a0f0453a80e506da3c345278a391cde0d6c1fd80290c92480c59181cd09021214090896704d22aac8ef86e9106a2c4e43d920c924b00a44928b0d8cea2cca492cb1b240a00a400f802b005a0d649108b2b001e002c00683c114ea039448189251ee6293c1ad83fb24062c8c0e6848512ce2aac5868f58924b10ac6b9447b803e00ac016806b882a0d6a014d20316462c6c00f802b001e0034005802d005210b4522847b06b61054035447b801e00340058029249a2c6c9018b23086e2d2c4ba9056805348149018b231636007c03480670056003c006800b005a00a44aa835906b611ec5a183bf14922494555842912ce256c5998b4b1bae391c7c18a57241a21ec68c89a38e3a47b2492c00f0016003400f802b005a4814014835908f62d0c1e08a7524062c8c58d8925166625845a584211e4a2cac4d18b0d8dd2477a492c47b134a2d0a23dd2050052480c5918969241d00a69018b23003e00ac007800d001600b40148a371e1a340c527892516860d641ad83bf07820fec5248a75090a0734599924b1316391c007800b001a375c52b87bf001e002c0068dd714ae488459584f108f6241a492c01f005e00ac007800d001600b41ad88e911d62aac59b91a31dd224948ab40299636003c006800b06d20d9c0148a4f1ca6494454a8b1b003e00bc015800f001a002c016835911d22aac90f8b13077a29241198b3b24a623f44759207166e2a2c5868e44a4a71fbc9098b36a43f2c6c007800d0016487a928cb1b06d2007c015800f001a002c0168359078229d490fc0e5243e0072927c97f1bad00a658d836724062c8c00f802b001e0034005802d00522d0c925835906b62ccc1e083fb223e29d2014cb1b06d2036c9018b23003e00ac014800f001a002c016835b07f612140df813314ea0734907cb33001e0034005920ea49b2a54907c8e9241d492e58d801f0056003c006800b005a0d641df8a490466353c59d523d81b648f2924c2c50905491e44b8952a233199488c524585620fe22dcc5b90f75490e1868470a0af480c5918b1b003e019c007800d001610ac216894f129a291438e871f0e26415a920c2b108c20fe272bce57090948fe38384ed0c4d48f60df8132a47706ac0865057a0ae024491cc30707f101ae033802f005601ac30f91a30bea1b9a91bc11f14620daa91ac3c70d0a48ce4c68815121d48c615b889b06061f5a917c883137148b659d922b8fea391286bc77b21ad484e017802d0fbe1fa49094447888e03841b45229805e00b4913c80d0f6148962fa8620a3e71bbc49e8695085604f41f94a47933a291a6ecc9871bb1391e01780290fbe47cc7235223803a4886331921f8be63ba258fcb1f08821bd48ef49a58cea269290ec359091a0d6a2b0c4b10ac1486e51d836aa4330c8c25451df8c9e477a905c0eb0c51480e007800d0016480c54a800f001a002c905921791d22aaa90ac6470cc21452909ce4516754846017802b0c92187a901c01f005600b4901520f934a2aaa906c233240a341a905c01f005600b4904c41f06b5481e3248657134a2cca902c01f0716408a901c3bb06b1480620483f0a3ff1ab45b851fd888a3f8a8fdc44f12fa47e6389894e961b003c006800b0ff2204c5868a56a3ef2b342198337148943161588840803f003c006800b003e2a54471802f005a23a44758aab218a2cda8fac8990fad47ce2f78554a3e306ec0da83f4a3df06dc09851ed8e3e02428f5c94b23d3227c8f551e58cd2263e4c78de6a3c3238c8edc7d5177b1f6444d8252803f478400f4b6981f2079a582c32b0521007e00f88e50cea3ba23e5c67f1ccd007e472802f0056007c30f47b5827604dc0d581e6803f19243da801f16962cac599800b001a003c8f28aab23b62ef435b86d10cf2) (ReplayFast.packedGroup 6 0x1dec9518bc501460284040808310d6236446f896d115d4a8e4cb8f42a543202c2a7529f82be0fda94eca7d0bb9345e3289096932f265c5da87790ef6202468b879b0efe1df4513811511c203443104d1781460284040808311b2237c4b988ae932f265c08a80650f1a345c81587890f0e034451352979a062bec5694d1791c219e494a8620932f238408a8619252e028c0508081010625cc68b8bb50ef21dec3cb879b132d345e47081150c3a4a740688d16a53b019447081150c3212f43c684e3102a4a5c4b9897f0c3a028c050808100c6020c0688a270f1221e44cb529b92fe3afa94cc15f0d654a5e483811511c2019440488150c324a5625e84e2a52712f4903529191ce17e4513528f885624f2946c4fb19d14a2e2ee874ca513035c30e51c58aa647142aa528788924a140c08cc4a50b0e8c1ab52838656235a940c41506620fc28b3ccb722cd49fe6008c2d214a309a93ec38500d20e0a5a8c42d16a244ce89983d6a4f70acc422527386b20d540c69272a4f30cc41aa92778822104c039527586661dfc1ac83550f561eb40c685a324e70b8c0395271867a0cfc566526f900a3632936cd330f7549ae1df83c1009149a64f98afca4cf194c84b52638be6498a932c77f0f5d498e3318618a4c316940c88072a4bf0cc48ea525d8a12297c73d87db202203d43c2803ea4b70bf446c46e1a4b61b8436f8e21082e24a20a4c69b0d2606840b98148a4b724ac49384191c41496614c882ea4af17bc339876ca4ab2004929c2470fad494622c894ea49b25c4456924b88ae2532916cb990026004400a8acca4571df43bf8acca453261c19588de9b9b0ccc19a8dcca44724ec71d802f05de32ea910d21f187e257c64d521f92ae25946205213987e30ac7c68c14a07b0cd43c0833316ca0cbc198903d097e1f543ee880104a548462f789910eed215602f8acb10a9483e06880d902c5478e2fa91e31d0502e605c9018a41b2e440098015002229d28e5c55523961542901d1f706ce0da411980e517b947de67a8c5a9a57020403f80830bea189c3758bac8017002c69551c9801647228bec00b22f9469e00591a69b93002c6e4486580162192724c00b1c91108e00584229be3002c6f84cb9801632e287dc00b21f5436e00590daa1d3002c874504d80164132822c00b2089418e0059062810f002c043501f8016407a821c00b20852d860058b60810b002c042403d801600f2044c00b011100fe005803ea073002c81c4041801601025b2c00b16c9419e0059066999f002c6674f9180163e4270fc00b1c3d1b7e00586de9f57002c7d54e33801638ca7f6c00b1fd93a060058e809ceb002c73a4e21801638826a8c00b1aa136960058da49c7f002c71f4ced801633b2692c00b1a4901ce005807299cf002c6734cc980163322675c00b19d547b60c8818507e90f968fb8a5524060f9433c883487cb47b41f2892b241a25fc54a520da3ee48164758a5487cb47b48fb83e5144e4812903c5a309c5481647288711cca138c310520380160f945138e2100160f9447291ed0c32168c8fb84e30c3a010401d818d1256480c4618552a40723241f251f790d60f928f4c6ff1271478633d81329b9b002c4728dcc9cab16542bc4e4786220a2a6e6c66320710f960058085007a01040448a271aa2477c5688a9f23da249c4968cdf12aa25fc1fd8a91152a47dc72383e50e6e373453a839d039a395424243e591ca1abc1f291a383060582723c00b144e35445688a9123ee391c54f803f0082021c01d808914821bbc49e8af91ca6468c3ef832f23d20d1c1a0828d23c229543f08a56a3ef10dc8fb51ed8016289c043808923da47a452a51ed8016289c7c884251d0225fc41a51e980160cc4471886b23d23e4436886e30dca109411285791a4a3a04467901d23d70af417251e98016239449691c90692138431051df8db635728d1c8fd11d22aac82b832f15a20e445664e478016391a8abc6170c261532896c2d30569415e20f898720ae21cc4945057930e107c82b892aa187061c25450578016289c7c85023830a058a7b9c7810fb93ba61ab835b077e089a723c64916ea239481c4dbd874a089a6c3c6f50e8d2d2e4b789269687039408e4b3f876636f259dc67f24652cde40b890e93d31e0445290c4841f22844a641a78362041a015c80113d100a63758626803f1454323400f828a10c40d3400d862a083c136400b8016003c006801f00562cdc01483a910692cce081838896571c1c3624b27894e233c2514b2381b6361a58fc6ff0c512c6e2f488d4962f16c42ef4b1388be2532587c6ff1279268e3758628924b13c48e845e392ee242200fc01f2045120635680918ba620fa017c19b033a24f2016c953116e253a015c00f001a002c0178a95242e003c006800b005e2a54015802d090221ac868809124062b42048c955005225a44af8b33169637cc587846508ce024223dc1e30ee9019e091852d037e178a017c067005200ac4aa802f001e0034005802d21462bcc4048b2310d6242455583b312ce256c5998b4b161e119423389a323d501a6184825480cf00bc01690c28057019c5a18029003e00ac01683a906b1019e017802d245a003c006800b005e00b403387af10d6485a033c8e124221dec59f920316461ecc007800d001624945249205242600a400f802b005a))) (q (q (ReplayFast.packedGroup 6 0x4843dc873f0a593a3e0328bb510d6024e0498bc49c333c8447e4dd5901235c208ac8091e49027626c8620812723a45e0809300ca2ed440880a1013a04526d8c0d71af70ef41ac4ad9901a1eb208ac2231d1d024e7a18b95012636c45dc87df00ca2ed478c8bc91c322e648518ba1022a37541da8e94822b027c5d88959172a265c324867d0cc62e441cc81cd1d2e093c08a8d7b252104565ca8065176a2b645d28b91008a2ea408a809f176201fc00c84d90bee041c3108def018210ac0918e6913353a5e331867d00ca2ed456c899700fe020c3ec85130032041c6a94e1981261f7c5ca8db1177201945da8ad91e322f241af8e97132e02040418e1910f634e43eb82530036144c3318ebe9d2f045404f8bb10dd21bd45d48ea10cc624347a08d289c332e540498db117723c645e4809f1762256449c8af913523afc324867d0cc62e447768ba89b6301945da87e90fd62f0456c8ba48127024c7a14a278fea1f5a50bc1ff04a5024e5ca8065176a027c5d8899715b22e9479b8b910cb23afc3318ba91c322ee43fb8db109ca1f5443d8a1709b2024c5cc8f1917921bd47e58ad2812701945da87f7132e1f5443d87d90452027c5d88ad9174a3cdc5c88659008a3b3451380a51e322f244ac86f515a62be457e8aff2146277c5098f5513562e840e6839902461d241388e970125285e0328bb5172a3afc70c8bb90fee265c6d884e50fb2198c04087ad03ea285c1294db1972a3afc70c8bb900ca2ed43fb86631752027c5d88ad9174a3cdc5c88659008a265c78c8bc90dea3b9c29584cb0f5a082450b8b990726417454489a91bd22be41388ad3045236c250bc99700ca2ed43fb87a91e6e2e448518ba1142e22cc779c3a91211285e1cc809f176207344cb8065176a1fdc3d6820915b22e9432c8045022a020c69c87d70a2608a42fb82710c42285c0608e6f02453b9e04f8bb10dea4af270cc065176a2b645d28663175213c479b8b91014602844048e1917422634851890911ba2e641c5887b046603943e08eb3a4362b0270cc065176a202456c8ba509e23cdc5c88045022a027c5d880a3014207341cc8eb3179225cc48488dd10f61eec55f8e6f1c323bca759c09f1762259c1cc81cd09e2196402286f51aee2a8c4ed8a670e92048c2958eb323313afe0328bb51eea01945da88091e6e3a560328bb50146028404080831e4a3a545d0898d1ada237c46e8859115d3a565e4809f176225641c58b9500ca2ed456c8ba51722011408a808100fe020c0e683a9173238644ed8d8f25962c645d686e922a23d8270cc09f176201945da8ad9174a196408a8123024203040728ea1175134ae4c69092956b25dc7134aaf8c9a268a554c1f7044d291e20a892c880f291c2034a3581ae188250ac2b31081273e06b835a8f2309041c04421877a19ec06b8ff680cb019496a8b9080cb28d45e4878d013e2ec44e78bb90f222abc55a84fb0b7e3afc47688eb178a2f04554892b1dce10847838f8917522e940328b951c32193c2788045142a34ac74a4ebf946a2f244b68ebe9d67027c5d8808100fe020c35d91b28f231e4475f4b0b889e25323c8ca3517921e345548ee712da24ac7598b0b0f2201963c6806511d62f0496b834f12152c2e4e78bb91d662e943f18a35179225b43c68aa9124e2124773809f1762020403f80830f2623ac2658bc1161610842fa8ba9175a1cc43758d1910f6499a759d2db0cf23aca96dd2db146a2f247928eb2a5b7205475952d992e23872815c5ff0bfa289a585c619205618824e7ca3517923c647594093813e2ec40498b0b0d7e1b044ce89cf01893c664b98f189a57027c5d885f31a562ea26f2c8971bc928d651a8eb2881f103c65ac987125d28d665a8ba111da28d45e252d78c4618742fb84e29c1f0dac70782709ddf3c2477750c79a8e431c08252d59e6e3aca969c67d22e94b4640a8e2e85930b24166848aa59f16442c7874ea213040405f46f98df2442294dc66322e946ce2fa8bac9de30cbc8d94ecb8bf63daa65accb51d7d3aae0fa8226996b1e3476588eb17820cbc554899711ce32d45ce84151d5532d6765807f010224c423a83cd08de23ac5e08f370be632d2765cb9925362e547658f2717723bc47594f27871a1f9411987bd158228ec71c4ef19d7e3b2c5cc929b172a0e3421b809f1762258479b893b17222be47868cf71752198c9274ecb9d962ee475f887b1e4d3b2e75f8ecb1de14b367868e3880c7180c3008a2680c301fc0308063002e0acc0b040638102018c513815f05694b2e4b086ef16314b2625f8514a5373acc94d8f88a58f2a8c3a64e618dea193c67b8eff20b9027e04f8bc11cc23d2204fc98b013d4b1637f8ce8a587005c0b0409f9cc22f1404f86751e854b061c8836ca0f30e0c83c83869e33028c05088971e314afe27892bd9aee299a95dc0db1bdd4ae630088e6a56f038c38486289c2713ec6c78e1299f7180c67d52b5843a0d6a7b0c9970d5e239c1988f60a56708241384405880a120a958c33106b539864c28e60a55f10dc67b52ad8aee1ab2657c7fb195d39869568e611d6619d404f52ad924e1b2c03d52ab83861d22954c4c30a294a9e4b6894aa547130c28d4f238592120a4cbc99717824a8c79152a587120a0c1c152a3a5462f14470877d0efe289c06892a50f2e3dbc31052a58ef2) (ReplayFast.packedGroup 6 0x560308014a0d701848354f9180c23e4270fc0611c3d1b7e03086de9f5701847d54e3380c238ca7f6c0611fd933360308ccc9ccb01847324e8180c23a0273ac0611ce938860308e209aa301846a84e7780c239da6d2c0611b4938fe0308e3e99db01846764d2d80c234b2692c0611a4901260308048809701840254d1b80c2346a039c06100e5339e0308ce6999301846644ceb80c233aa811c3f707e206cc81153318ffe226428387daa65f31bc5878c9aa65b01840498011002a004c02087da99e70ec4679532b90b6210a994c0610da61b3c03953278dd633a2992c8e50bee17e41ac821500794c8e06b818903164754472861ca6430e7432a88fc8f8b19443e25305874e035c982413f936604fc4de531f8efa1dfc54a531d80c24724494931b85c20d6a888c061002a44427b6c0610e4e1ca47b65319929a40ac1c4531791c24c562d185a50c414c4e0308223237a1eb42d19272a62318f481b530f9a664b5a986cc0b046631d2985c77f0ef2095a984c43706d14c1e4c58dcea4ef018493b530580c247541ac800b26070b7c980c19108514bfe17182e106b94bf60308cc91081444e0308015222540fe03083850fb240fc3eb52fb84460d6297cc18521b5390e72192f7815e04127f8c1bb1fe14bd621b8441187e402c61552f389de176429652f191c61f64808830b04a54bbe30e86210ce6138a976c0610db21b7403952eb8d9e1aca974c437127d4b9e422883f060e0ad2972c0610026004400a8a44a5c320fc9708842a5c70184448904310862534970c78925bf0c1415a52dda442325a96dc06109be44043d487ad171216941708072a5af08cc3f587be966f0f144c68b36a5ab172425f8578a593006c2b982b69ad3201c6b452bd82020e22824c21720914abe28992938032041a948c8ad12a5436e0d890daa51b1dc4464876ea4f7061c0f152558ff21f5a8ecc15707ed4736282863ea3730c9c14751b79a7a266a8d9c71d1a1146be40c88dea35b0c7446d519d81fe02128ccc5c122454606220836ea2e703c4042516383b21dc28aec243051944b6334863ea24b09443eb512190fa3c9a445cd8f13fa24f449c869305ee16dc44550f38b2e15ea86dc0b502c142fe1c7842d1d6942ce0308011234d424e122838083d3079c0f48187008e04da845c3b307f207f412a506f88ca4152833c72b114e252a82ac8a91299411e0308013002a0044555503f836e346a81dc047052140ae18580929ee7040c320409380c2024a7b7c0610e5a41ac0098011245a00fc01e83889e83194c7a04f6188ea476279bc39b1e6d3d261c792ae9b6f196c6db4b8186762e027a1c061030201ca541c64f15053d061c691cc89e700e42794f378cb640ea790c0372165345e3f38d169e330cdc8dc4f0792c245ca773c96122c53b4e4b391249d6b259c89041cf812e073a74dc5f720dd2ce659c90be9b6f0e746db4e9790da4672747c5d3207d393e3f990549a8b23848334cb5913649525e4c785208d2f163c4927a978322847b94bb98cbe46025dac337236d2ec63be908a97530c0c8794ba58b924b223cdc79b25252e860fb912c973b02d48d74b958f0246b25b2c0610026004400a8a56969b01840098011002a2b420d3c0b5034d265e0308011002a004c5b240a197f60924645409f80c2393a049c01321b5020e1da91548103137c310407f874611541c0406588820d9a030c065176a01845d284df1d1e01945da8061174a265c820406393be284c0908b2304e101860498e8f00c22f247b78cde80c3027c5d880a1174201945da8ed3178225a47478063132e020403f8083172a2d3456a8d8f1ede24b420a8b9d0866452c743899b0dd21bbc43d8ba9175a17cc35686af1e7612e40308840972b01945da8ed317823a3c4cb87df0fe646f45ca4b4d813e2ec40508ba112d2195c7478065176a265c47e839b09ae2e5241bc33d11cd028e0e28e9a81433a3c41b898d106e01945da80a301422d325ccc5f311cd20de7478bc111d22f1420f8f6f1969018e0318065176a265c74787a880c701945da806310122f02031c065176a1fd403144c5898a15e203dc33708be0e02031c83717522ee4278809f1762192c3ef8065176a20347478b9500c62e641ca8eb5179201ec47e896312d22f146a28ba080f708cc56e8d030f7d018e3ef883717522ee404f8bb10c9613c40328bb5101a3a3c74b8eb51792265c3d7821d00c601ec66f8f4880c7265c0318dc09d7f192c6744eb5813e2ec4325895d0dea23f49468ad49d2f2e545d48065176a265c040838b07362e8419787af043a095404f8bb107020e14215845501b62f244ae8e198dea2e463168d75133520de0328bb5132e202440687f517822e54747883707160e7c1ca8b9117320cbc07d8e950f5e07d493e48379d1e01945da88090fea2ee44068b950fbe265c04087af043a095470c8065176a265c74787af043a40ac312883714693a5619780fb074e0e1270cc065176a265c74787af043a40ac104809f17622f0432b8b91008a3a541198e1917313a5674780a3014209c45078de91a662b7447e89551d6a236a70ccb91008a2f0404f8bb10cae189441b8e95174225a40e68e1915be39bc8ae81229d2b0cbc022809f1762195c1d183850702036c21584551792257447e8add15aa2b7c6f48db91b1e39bc138893b127a)) (q (ReplayFast.packedGroup 6 0xcec008825125794fee19c8084a7f303ec33586451c6a252c2338d1aa7ef227c67e51cd8cc247329fac24507114fce3ad93f29987201c2818cc2a7e71d5430c53f1802a142c9c94dad912e36b29f7c577107d4fb62878040a7d7040c9cb53e996660e2495e939727424f8c01e4b3388ce2cca9f3c1cd18f94f669ea93d8995f1de465753e58f0a1f7444c889b00254f3e288845308a24f3a9f1c50f0fb94f8622483f2a7bf369449753dd94be4f6e08093a0a6c320043ec522185fe236a54dc18703c905e6620864917fe321c3ef86e9178e2d245f28c53008a48844e18add15be2b841678e6f1eaa26ac32f8c7d0e6a073475a8db70d12048c2c68179153548866208955244225a463e8751231b249c9b0918ca7b306ec2e9830d27af004400a8a90a7ab174c0dd830d00250b2e165831504e94f4e08085ff0c8d4f46229809f065e0e8c22890b307094f3e00993c0a79b17fc2fe8a90a797226444d90b2a793237446a82dd06594f1e396810308ce022c70387d32726191c2ff8084a733225c9cc53c58aee4b9a9e1c32f074a3e9a9e0c50f0a22004402053bf8312078a9dec0150022004c00e53bb865e4ee61d29382a76f4cb44cb87c711c2191a9dac96916994ece618896918ad4ec64bc8950a75f029c07753ad913a40aa9d5c749229a1a529d4c41d03c9469e44f889d234d16b629585ad0a5d4e9e0248552a74b0cbc1d29092a74701cc2708618a7431e143c1803c9ce30e7c02288fd1ce2047a6a4c39f008a352447e539f8b86144a9cec67725da18729cdc21d06b14e664bd8950a72f22ac45690b2a72b06443105393a0d617f4323539188be254a9c7c895064223629c6cd7d0e954e2e19a833315214e26421883f040a0ad2917c885245d345e43e8d16a70f3e0c4a6889d21654e160698356a70709241c25381919e230c172537f883a106c039537d9d42498c0c6937b8b4601ca9bcc0d500e54dde2fa8e830d5a055c2b78072a6eb0ed41d98048a6e7198c74c4feb882e3faa9b8c81b0cf20ecc486536f874a0cbc939536ba6d62f441c88bcca6d70e741cb8c02a3771ddc8dd876ca6d33a049b0935ea6c719e440a8f24a6bf24a449386e323912aee16a82b89303085c3d640038be617d49a98c5f0bf217dc00e88e511c224c4001842b086611046188c071c020ebc1c09073045207f40fa8241049e2fbc62d898126be3d1c62e884110f624e455d8af89e8f21f47a38eb8a6bf1f7c3f287ab18b126062f985f90bee00740018441180e10ac472843318624d4c62f83af0702093c62d82290bea24c4700907318ae31545d38b6b165221244c08c5d10fa24e457c8af71e1228045618e4d228220a441585b30ab20a5c84349818be617e42fb801d00061104603842b11ca10cc618935318be0ebc1c081f503fa17d44988e0120e63154470898118c241d64c184229303212462b8441180e10cc61886bb130224e457b8281140241d448e4981875e21ec423859924e5000e2f985f511c2000c618898118c210049af936326d624f437493690be64d4c62f898b1bae241c62d88c51ac61db462e86dd1fd94da62f988e1130231849a98c5f0bf217dc9b4801ca6db0f5c1498840a6d723842f9898118c2000c618935f26a6317c2fc85f7003a239457b89ff15f23c3420088ed07ae3164149821d040e08a47ba838b075238e4603536991da316410e9094a6c724c462a8ba716d62ca462b90730d7624f457b828113fe280448e86931092155c1eb82931d0a211462e535f926217cc9a98c5f0bea315432486750046315c83981cd0d76278c49e49818be64d4c62f88e513024d7c302860906ae25fc9b1535f930217cc9a98c5f12fe242a9aec21506a926062f9800318624d4c62f85f518aa0e2c1e083a9077e2f546038bef26ba4d7c62b898126cf1b6c9b2c92b26c7249c9b0c87123914d7e9658af91e1a493c8fb535d871617cc9a98c5f0bea31543028675120624ac62b83fb1dce426496540038be64d4c62f800318ae002e33a898e800717cc2fa8c5526a6317c47286ef127a2bdc1408d5118c20eec00583570c12000a005c5f326a6317c1dd88e5001542363eb908d0fb1002e1fd800b0be617d462a85f90bee007447086bb123a23b44248c5909c24d6e10e87aea6a717cc9a988e918c10abe1578012a6b31b6c5a5535791ca0864212835aa6ab22b44a653538be617e42fb801d11d6316410e9345a6a610942139344a6a723941ad934d0c1a37244965351919a1dc29a7c3f70366058a9a6c8e501b20d6a205c40d081601ca9a5c4192693105c03953478ab233729a2c8e100e6412e6e4904aa68725b499f8e812683105c7c8533f92da3df2924c3551e5e0d6a370c9850dc13c8e1668f2285970b2c924533d871a08ac71c533b82c601cc0d9841726730a9c1f8533787160d6299ac893112a0042999d3330f0e1e245245333907e21141838893222549869308bf50fd231fa930c7e10fde2fda030c06124c149ae030926aa4e70184939527980c249e2370c0610dc149d603092748017018400551c980c247228bec06122f9469e03091a69b9301846e4486580c22192724c0611c91108e03084229be301846f84cb980c232e287dc06121f5344e0308d12a1d30184874504d80c24132822c0612089418e0309062a0870184821401380c2004a008c0610021) (q (ReplayFast.packedGroup 6 0x53de1ec8c28a9eb13c489e54f3993232446278c5f1916358c2788b119e163b0a010c021162153c6a7681790f2e3b7c26c85f52856239c05d80871b8211a2a77d04711d23db2a76c08d1e76522aa74c13306ea04eaa73cc3b1ac630e2a70c08f08d1531647386af0d5a02ec6ee41799dbe17d4a5281792856057c1f183eb125a377435694e10896113ca6294e729da407aa62c721298953862fa81791dbe50ac0af8ddd0d5a0f8c49683eb294a5384a748471010e53b625e88e6a9d717d447354e988c252cca6254e188b6117ca7094e78e22531600a94c4a9c317d4a3888e7097a407ca6dc6632071535ea3191109bbb3cec25c808882f352942fa842b0fbe3774496942b124e0feca4a818312aa124c4fd816121b619242a288ff017645a435686e9128e1d6c237846b011e0c2439b86651b460e141c58179127a2be457f8e53135623f461e8c79223e2f820bccc2d192a05e464c54d1865e0d62a64c65f1cd152f62fa94e10d6137766ee94bd294a535ca6d8473061a0bfca6894c9131e51c2a70d4950c39536e6ee94d71c0251c2a6bcddd297a5294a6b8473011e0c3417f94bf11b62634a3854d79bba52f4a5294d729b61854a7087370ba6171424b9471102e263446d8329091e0832a72c87d1282538e8c18af8a9c31144390866329bf0044a6ed04711d24442a6dd4711a8f26346a354d98e4200540089038a9af17d4a38881522d21ab2734c6411d3242cc080850b00813776a5294bd08de534417f830d011e11ac2158e6929923774a3854c98eb21d6c46d4e698dd217d4a5f87372992236c4aa89931d42205440b87fd018238f432180db01f653546498c3f193632345fe8c7b17c631446b183990cb239a47cb54d591da534e6118c37190e2fd46398bdb295352a48a554d18bea023ca67cf3b0d59533625b8512a997324c43e8c8ca99352fc46d88ff132552f676f942b036652f43938949128e1c4ca5f9221298f005400894c5a08e530e4768a54a9830ef41ab54bf8a86166c2f854bda85606cca4a85f50d5a165425c948709c552ee43e9096a97340e480f54b7865e37e2a59c7270d5a52c630086030111528e8d1892ca92b02c4a4a54a18c02180c043549f91d65272a39c06f00e210a276fcedf294a004ca51949f294251caa4fc77f0f4a527aa39d4a31dbe5294009942b07c617d417f830d28e6006ca5894b2a96b086417254b3902a236c2cd84e2a96324048075473a94651cca1554a39dbe529400994a30f4a027c00983050efe0ccc10354af8c66144aa52c1bb03663a0aa51d4a10116528c2a280170bea5292a56c1df00e552ae6b194a9a1323c1aa53c8ed1935529630e94952855528e045801b002e138c0378161285552863c4949aa93f0cf418482ad040d52765fa8c7f190230346b18f0b2149526e1868305108152664c888daa91706ec0d986b0a90b119c23280129dbf3b7ca42948b0a8a136c046808f08e611bc2fa861d292f0ce4a3f80d9043201caa4ac18102c1522e0468edf011e5214239833908de522c3d284e128fd524e03682b8a923173446d548f993e313c62f864b18f151d6a2e8c9928ea326aa46cd8f1ac5522e0468edf0036005c271806f02c2478a702cc63191e381462954899936324c7a38c8ca90b17d476f808f011a005c39386ad23c6159c2e6816103025214a43c5450c3952162fa801b09c61dfc4738339129625ec23454838bf618faa40cda5125951fe9bf947787460d52a3ac96318f93b7e19e85f51a1a17d419e801b28ea205427180710b2a166c76f9476a8fb23b4762547b993651e64768c86a8ef17d435685d323c60f8c19e900b102e023c19688db12020d52762cc8118b231fc7628c48a8eb478ca39c3e3125a51c6a36946391d2518a24bc497092a236aa2ed46f28ba325aa37c95712ba31ea96ec3b923a9487e90f92dca8db320c4768c96a217442c648546b990221f463f546992f21db2a33cc5118c2345c6495465993223a464d546391d63212a30cc9928bf23ac643545d92b231e2a2dc8ed1905516619694579326236aa2ac2331e8d514e1df935ca8a30efc1aa544f9936318437a8c7aa887510c62c544d98ea1bd462d544b8f0a239aa24c87d1ead511e62f86f518f1511664e8c82a8871bd46395441a6a64402a1fc8e9208d50f6198884110ba3fb48ecd27723b150ee0db81b107f150e60d880b502194ab630092aca86f10f421f8cbaa86b088c1db835ca86723843bc86430c82173c954543183861d240d28120a85f08c444087bca7af004c9eb519593224652a16c451095501ae198806aa85717d48f18f3b0d6550a644988952165509e46d88d505f60b44406832ca43f487c61e895b19314e16039937f2709457610a915ca84b16849bf5423901a4c4aa10c6eb0c9a189aa0fc8a112a55076395872d2459506e4738333066a0102a0cc8e306b14e5e3bc8105272e005c3ea87dd0ff6094aa0bc33506664fb2a0ad3532827199494454118cca502c06b861d0b423e448e4940f843e0d72a06c63f0c82144407c90b2a817035c88c54098ef21fec3eb4cd582863352a03c30904a549763ff925c824b049497b54058f0a1e0c566540392da4da2a00c7790ff24b6a9ffc1b5066e0fe47f882d5056d4ff62e193c8a7d31cb439593fd04a24fa4471833927da1f729f4c25107124fa431e8bc8a7fb) (ReplayFast.packedGroup 6 0x30546308be3088228fc1cb8d0519ed150e2a285430ed954f66158c8d1926305443e8cc0aa77308c2198c36aa7345a427185a10d5954de6158433187d54d643e8e86aa67309c2198c3aaa6351c43688cdeaa5f0c8c46d552d80220582a85c6ad2a16023479d552b8f1608140098201113e2534467830eaa5330a44758c22aa4f10b461b417987760d5a034c06902f2549630084bd22a70cc44734179a2a605e42d094daa9f717d49b994fb0c85536e40494daaa470c1417f82e4aa4311843938014aa3f0aac422551d913a1752a8dc80d1032138aa86cc5d0dea31daa7dc721216553a623884938376124aa6cc8e7067e0cf481c4835906a29528f5d0fb18f6325c4b48c3ea2a701a40bc950d0c2e16843d28472a1f743ec61e896718f143ee4b1896518693a3e391948288e70cc48a94417836e42ca1b8cced082e43ea034c17900d21e5c1b8949b08e6006c2e38e8f03760052239c5f523d60dc403487972936370476f8472a8af2b4c60e51eb86e201a43cb817923d61a7c4a4883ea3d705e4363817906e2171c99486170bea01a43cb83711b82526c3d28891107e21042ba82d5297e0d7424b8edf08d1171e30085c69dbf239c81083350109171e00c85771dbd0dc603484d906e11236366807286e301a4404837102f201a436385c703761e942d0848d0e6e023ca63947f08dd12361b881790d8e1b4430b80690b8e1e942d08721297e06eca2b94fb2a064874199808708e50dc60bc93290c22185c369806909be1b1c2e381bb0d3a1e943cb86b7128e1c9ca5f94e912160dc422b848d092a004c8f5437191ce0dc40dd94d908d153a64a4894703761ba43ef880d2322488402691dd08d2004c00891b522222d34a748db714e9546619983352071542617f82868b8f171c26c8068a9af063c0c8835aa98f0234a8453d9874a53422e3c5c702f2185c03485f50f4a1e5c2d093d908d6540c90e84190666531a9ecc5f51b8140169bf94348b8f05e403487970bea535c3639005297e171c466894aa00b4ca436985f52a32115c9ec9004aa3317d42498469011e3cec35a8b8502c1535e23294d6aa2f3d7c35a5515865e0d6aa88c3a729a1535e80294a511cd531e6ee86b480d305e403494d703761a7ca6294c7196e174c00a5507836e06cc042833b017d01a60bc86c72652541c03481bb2a1a544439b808f0b8a174ca4f846eaa274dfc1ab551180d21c840dd81790b4214d42fa86112a1a190c859830d0d8e52fca839329102a527c94a94eb06f611aaa2bc46f13264886186922080d3543440a950d28ae05e42d086112a0e138c00d88170ffa01a402a846f08d606dc6a9550faa1e31ec4b08c3eaa1f256c4ac8c34aa1b05e43689470a8af05e42fa808f1e76515c00c8edea93f26348c8545782f21b1c04794bf0b42541c36884e3102a515c3ef946528ea10ac3ff8819293e51b2a2bc2ff061a1144a2b5509811e11caa83c1790da21b1c2d094d70376251c4a48727297e51c4910801529b7205427154d991ce2e141998086a9af17d40bc94c7003212e476f54c782f21b442d084e3102a51c2a52c33906760222a43cc7b0c9a31829ecc97b113a4642802c4931e76004476fc4190d69124e04681b31e761ad220cc185036605820bccedf02f2124c80287970f4a526c20c84d9294a4f64a768089290d4f669bb8e8305560f8c42088bb05c91066898841708320f8403985951089454e93b835aa00b124c2fa9005125a105c20c83e322a601ca802d4d7294a124ca63900529da05e476f87df27b21344a40ca5511da2aaa9ecd4a529da1ba42fa842b22d25204359887b0ba64f641f68015108a2a2c96f878116ca250457c8f09147e536c9de54d7a94a124ca63900529da05e476f8947129232dca409169124e518ca835005892605e476f830d060a526c802948111c6057c2b7927707ed531ea52849302f23b7c9568cfb1d06021c52a808907c624b44769046a90320fc42188e107da1aca802c30d196e021a249c1791dbe124c3cb87a52936529427090052902124c26c8edf294a05e43cb949b0f4a13848028e8f290f202496fc0112a094016a4d8e83200a058403692df10822244237947f08e552064939481290d401630190050021459e0d980850c061aba249d4a52a12459c49689272a16124ca43c94708dd459ea848179294a17d4a8594c7003200448f185d3292a521c8b354c7aa123b7c0bc94a5298e11cc23785f52a1a151426894d90112407c70094d6aa1b45a4359816100de01b494a92e6a98f542476f8179294a17d466394c6aa0f205454a5167a2ce541c271550b8bea1ab43579169292a521aa84cedf02f217d418694c5196e459c04385451a5d541e03892e0a98b0c3483892e082f353140bc892d07c650aa0bccedf02f2531426c942b02be2024a82d061155554067858d62a9e333ec6ee86aca9db00442e592998c064a62a62c17909c21364a6294f129da1e9476f950108e6021ca81d37f1e530cd4794550182f21384a7887a528ff0cbca3f426f9922313c6458bfb18be2f8443e84f1008a09baa7acc4d17f2322462e94f517bd53fe41183d6a9fb324c60a8c8d214a2ff293fcc2524fe2fa2a7dc4510e42537aa62c1790bea1384a1594ed292a53c40bc87a50f2e3b7ca62872712921c4ca5f937f092e0d728fbcc0723ee2fbaa7cd37f06b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49fc4769590ab27560c93e5591981a1104a4e553f8eda170479d551b8bea5584a158f3b2a070234a4a4e618726398299ac32f075253448fcc8e703f62d628dbc8090175413e47286b322763d7a131c97523f102ee05d86d12a361fd41314d8798f2523c62f91b71b0d098e05d904f04c61b1ca3a4263a09e02ec30885a12a361e943cb84cb0fbe202c40685f50c2e4ca436382631852322c64c8bfb22f630f421992df2a320d6c16a8dc1182608cc7c78a371a061ef443d88411d72324296fcc79189e3264a478c5f2a86266c6ba8ce8a2f7540ca7c83331529098e36393290bea098ca3288e92a3245ec6158c8d17fa31ec6288c3f2a6e0d6c32b839b05aa23f456a8d8f1d0e358c43d8841192545eea8c94f884c7523ca3288e9191a31845fe8c7b18a213c437a9559151227c46dc8d0315be14ac3df826311f9413e05d85a100d245ec369932925be413c8f552df80d202ec308951b22f6137c74793290da617d42d0879725be30a46278c8b18be13c44068bfb266a304ca9e8c3d209f4dfc827553d9f1e564451b5335805a239c7b683390676021a7c7c2331f1d4b7e03480bb0c22546c8bd84df1d1e523c2fa87970fbe203496f504f865225ec25484a50772413c01652df91d237046468c6117fa3054628959326693a3e7478fbd0ba21452936cdb91afd45ee36380bbaa3602ec76fc92d09c247225a8c29316a134462ca91c8817702eca8d84cb0fbe3b7cad6880b0fea203493685f51a2256dca3a94652b8e132c2fa8d112b6e51d4a3288e91a2f53f4785953c9a235194688945d1a2e4b7a688d4652a7e30a46488c4f17f6322c6098c5f25be13c443e844112aa487c688917b072619249448be0aa7f519447495bf191a324c43e953eab8f30a46488bfb1916304c43e95c5a14a3c2c660526daa3649b42fd87971b8154d663a8c212a6a30d2ae1cc27192631dc61d8bf91e0e2f7a936c0bb2a361fd44058edf0f4a1f7c270926d28fe51d4ae194f31931570ea328d1791d231ec6468c6118a2324c37a8d16a2f732446458c5f189e13c47618abf0b7e09bc293867703c245ea936c7df0f4a202c3fa85f509c251fc90f946529e656fc4748c3f191a31846288c9317c64c8443e926caa8f551c8cf86551885570660d8433185d56fe33b9288ab7b24f4adcd5b92a6556ee04990b3070d56e643e95a8ab6f1c3c32f94bd1e76172474c55b58c4a50549b5901511f912761ac849d06b556ce1c5835cab630fec060835aab5f02d401e55ad9dbe56b2877d0ef185956b60468f3b0bea44eaa79cc2929e610cc61e55a9984a10cc61c506183724182ac4c4371831550ea238c98a66b23a447e8bfd072a305296fcc292a8653ca830c1b10d613b7ea8d87a50f2e17d427084811dbe4b7c83095692b51418644a93350026418482352df9dbe546c3cb85f5090202ec3d292df297e562276fd51b0f2e17d476f5589ab5a264cad555658ebe12a296fc5f5090256b442095692b123a0cad7861d2aca4b7aad7c75b0eb256aaac4d589209a0a94a9655ad912a4cd4a6e55aba84e2102a2bc8e919193b067608e871856515c61055a9aa065412ad3c0d5273912062ba8480812315d404855a58866308437a8c1cab472d34972914b27ad568619783a506a9567e9ce83ca8177337c05d559d8d5e1acc3938f3aab3731d451f8c46ab33316c7768bdc87ab308461a8c0b085a0f5205dc0bb0e5201a4016559780220554abcd57900e556564488950a4db13c49368ad4817702eca8d8797112217d4663956911ce0cd4a824ff583063fd205dd51b0bea50ac3cb80baab2713c456e95919a064b5a05dc8e7017656441998aaaab230ccc8304b2187b20f74216843d087e0a6c5908b631979563e60e8c07186210b48fb558d980a33a4607558b92c6411a861c18d218556260368155010e0ad2ac3d07f175d561679d95310e4e2542ac1c0af007956061e58b58aaff0edc1ac5565aafa15bcab48841054a5592abec83f060e2112abdc213040d55e645482a5108155de0ad8084a7f70cec9fd555f92a654c4356554b843e0d52a85d50b2856553430e55318b9a3ceaa94c2d506b5546e034953128e21b4466f85f52abe546c40c806f0b2a54e43599561227624b46a886e9027a40b405a8f5f20fa0fec99a954b12aa210c14994612a5255d68188fa113ea0f6aaafd5312abe51c4368892d2ae7136c8e45571983210dc600556f83b24842ab6c9f507ad55ae32180af207155a63c482af1081559e3c482a91089556e0a8815b2ab601ca760cc4118623b0461a556580e60ad40678086aac7190c47381010f1200f2ab0c6ad2a9a1acaaafd169103a223c3c0883eaabb2ea41c4555ba1c20212aaccc61191a33a46285557885a3052a98c5f52a615556472838907020e9c05c555398ba31dca99899aaa9f0e0c1c0803d049642caa98d4710da2542ca9885452a9d554684c8ee6aa9f50ac4fd954d836a5252a98d4710da2542c374953100d21f7c8b484e30d6601bc4968d51027a40b486d892707f602c405d895513f61924aa5954d10023caaaa6cb5d071651848148af915ee394c4ff88fd18523e94609554baa9620741d293d904fa0e1aaa5c8e70f920e22aa4cf0b1281551e5ea865117a5551686d86b2aa87110460955419856110460a523b82762d7491d8136aa7f30ac6288c8d192e) (ReplayFast.packedGroup 6 0xcc443e8eb91ac620bc114842b05260e1c1a783f0a3f3416c47388fd0efa1dfc9158add14ae2a3c8fc8a48abe715c404455f18ae20052af7cbf318ee429460555ed9f26509aaf3d4bf0c8d5166112821d00e6159c2b58593010e5162aecc6b50b2e49dcaabce2d07ee0c1415b555392ae53f2a6ad31f11ce1ebc300821d152937865d28de1008152fe3be877f0079527e6458ec319213a3e03487fd1d1d464e300801502ba1ad2830c89f12a140c681890ee8d3b309c6168c25183239e46004263a32601ca048cbef18b63c446034069812201a40168e8f0122098c2d088090a6a4dcca6d8019102a205c8b486c70da24ca430b86d30bea01a43ef86b50d3a22ec86d8161011a022ca5f88af293e554a45dc47306620b4caf3469d9d1e202440a91690bea024435a82630b4214d49b98817009a4a54a6d86c70da24ca430b86d30c221adc03487df196e3364abe951f203a21ec44988bb05aa0b4c00a90db03521a7409994e51c060d741c5906129aa23b4a2192bea0c3539463d8c6119361bd48305349aaae30aa863c891196d404e626865718ed3bde4258c369d37010401e864481770ca420582e4812302444aa8e8f04c6168430886170da21b1c3fe80bb0e461c94a7294db0032431c74d40bb84c63a3c04889550b4201a405d95d929b502ee13186c70da24ca404889551d1e1a7c2d0806929ca02ec8128329102a4a54aed94bf0e6e527c0d788af09520b54422469d8952240425140bb84c61a8403484d9265202ec9a491c1067e407a048ce8f04c61a742d080691012205440b94db009a006430886d30c2e1b1c80980910e4a3a6c99a8055020a477477b501392e65762048c2631d1e20242d086c70da24ca430b861129b6006440b87fd0d421a7403487df012257ac99a901300aa554aaf5c331238102461318e8f1012168440a86c70da24ca430b8611102e013494a94db0ffa1a7c34e86e90d6e01a43ef8cb719b2024480e887b11760aac16a82d30e6e06e40d7813309524cd41ae838b28f641867608af915fa3c347848f552b1e549483095dfab6e31eaa92cc1b17da312c6028f8f185d41863258a3f0e92418461c51ad913e46b2a7dc13307953a3e74782630da2577a9a4c33d054e0fe2131ce8f04c612e430086aca36f19f4944502d8cea4d4280cc66329f5379e1f882fb0949098e9a491b700d23a3c00c860109724d2425e95d704c654946f387fd102e20243ef902d0cfa198c47f90192aa657663938729129a227c00a5553a8f637bcaa9502da6923a3c30084b9097a575ca9288092a15379e4c68de7120a1acc7fa902ca9cb543c64d8c7d12ce3102131d3491316249c74784b9097a1c5438880152afa01a49a4870f0dd25494aec82630ffa20244c588150fbe19d46f3947b29ca256caf0c8ed186d53966498c51191a3184a9b94e4abb31c3c37482631316202433a8de728f61ff440b881510121f7cade8af91e123b144768e031a2d5496a928e8ea94724e443e95d8a6a34d443b753499d1e12e4300801926925784359913b2945549ea938c22ab7b56f449c55e9abd2326461e896118f157a6af4895f12ba30d2af4cc7d12d231029a4ce8f09aa3a3c25c86010d66055caf093491259579e93b83f0abcb304c21b8c3cabc730dc58c8c0cabc33a3caefc4d928e1328e65195dd87220e545f555db8b8a174c46d55d998762c6460855d78c0244ec240957d002957564b98f82aba70fbc4224f6392e622444a646a991c61aa47b14fc5867a3f127e4c33d1f915746394833f02be4904a76552f913e25eca9755cf8d5a1abc2ca815700e554ae60884371875527619e944aa8d325b4a38424d849a004aa2ac2a7040d4afe6478bff18a6318c60b8c411e822f92890cc39086e303a830c1cd17b93f2615983f89d1f02ec03483311d1e168430b932924ee3f242394e8f8bea02ec19894692b9e3a3c2a28615120a138c1ac88e700e207ec40b82269d1f51a43fe85f50c3a034494495d1017651a4ae7833100d220548b484e32a724bac74790612242407a830c7210a2a41845ce8642a24351a426580bb148e17d4ae795d1251201a430e88152a721ba48b48e8f178a205c06887df209e37bca3d915303f6402ca87933322424afc4768bfd191a515460a52bf989a31dc5ef8659189a322495f94f4a667303461b843729393a3e37485f522761874068928906623a3c39388e720c254ac5458a9f14ae29d400e878b159a1964278905d1512340c96b8817266554ae5e2952aaba351a433a918501b201a42fa95bf0176573c40a916909c654e489d80710b361c44ae888171316089c80591baaba30cc400982ad07e210244c591baab9f0cc4ae6c79711cd572e198840925b9572661b884b187551a605d94690c2a57245239470ab931e94aa7c4e108e554163fa9470a6734ce403954698176291c03485f50c3a51c406880d90662138493b807307e20a9ca825459915e5162890cc5b17de30c462e9121180d41866f783a920c2553a8fccd03214908363899468817702ec10686d1236f25fc493504fa0c2041a106c0bb236e0832812c08f2049083640a916929b601bc2d0904f102e17d4106898d0776242c30a91f906b156de4768c72841b1684038916928e656b430a8905041956b62fa95610c39554ea8795ad1d82554c814887d289956b668b8af91e12)) (q (ReplayFast.packedGroup 6 0x1ba45f080a5008a3b9c0e6800905960ffc2c689b28b17162ca47469da4fe3c2c34e525990d61b2c6ae4a738cf632922c5c6490bf6162c3d18a7328661df43bf8101297145e6079803ca2530cbc3d783590efa1dfcac94a2d8bf6162c516922a994b17d46524d178c8e14fc3204a738e1e1e8a52dc1850d691e8e32485fb290644a43208ba5202a1ab435a86cd21b504d6b06813510b21dec3d782250f460874973856f0ac201ca2c5c5fb1b8115862fa80d92bb109be3a18a8104dd06760d2819c85db08c417641358f46345ca3a921f026a51920cec19d024109be295852d0b16177a09ac95510162034b0687df026a323464b8c2b1926314443e826f0746583c6308651147e2ae455f89ff13e255642fa86c70dd224d43578621027a52541ec81b3035245e2137cbfd191a554c60a954115820e541198a3b06cd04d639d880b101a58343c687df0d12255c6458c91189e30a443e81350746583c62f8a3f1a062bec2b08a7314b6250438495c704dd29ce62785611916324443e8c5f147e2afc4f8923e8ac3467cae38be084df313c6458c9110fa317c51f8abf0b7e2ae456184f117f62efc5c18be104de0114296858b0bbe29ec53989b90ac2496252dc957189e322c648887d18be28fc55f89f115722b0c6148bbf170624d48938a5b0bea1b1c31095bf0c325584324855704de45844148851004d04d66148bfb1922322c60990a5046611045608a3b06ce0dbc1c5839301b62f840f081349a2f345ca3252178ca2038c7384f21838e337268bc7a3101620343ef8f21191a325c6498c511a2e21f4a23960f18c228fc3288d03242e2b74a278a8f2b8f17d436395bea88f0e2c1d183a72a6e2f8c6b191f99b22270a790c7a310162034b0687df2b8e0cbc4748c8b1922313c614887d1e4253cc62f83a3147e340c57d89390dd2511c2fa86c720be015c31086ad1c3e03448fc4f219916324443e8bfb177e2d043ef85fb2c1e37041c583a3074e4c7c61e8be1014a3a1c200843315f22bfc78489ab293e3ae424284ef09d60704790560f865e17ec6e0877d0efe1e64ac99418ab8f23a4ae3560d8f4201a23d1c0670f4621b4b05d6091c3d4f8619b93e0ac1303642395607a652478aaf2d5e5193158169948e82abdb00b4405877f0efa238c47087130e4657b40af91c12bf74ca46f055ed8e521c9c04394dca94308cc1b646ababf6019c74787af043a1aac2308463294253b6a768cfaa94352cca6e46ab9d1e1ebc10e8225066257ec033960724ee10241a694a1119a169c355960507f11aae93b8567043a057c0ae83e70d563704b0454a180ce582c1fc82b72bda52842c986b2ac17057c0ae83e7296658247c195baac13203412b94dd113e021c187856b11a246aab03c33107e2581615b94a111cd57ce44f8323061d52ceaf994b2ac071c9c684560198a213c463045718ae21ad2affc89d11b557f644e8950abf73a3c3d78225265157e62f288da86e30dc449355f788ba116c009406780ce57d63688a46a9c7538c49c550d9b1e3844a268d632a19579e368892ca53f0cfc94f55d9a6521882a7ac6010d5e1ab40ab856b00e515263b985490ee1519e1dc938480cf019c3bd90c5164e3a3ca33911106621ebc10e94f4a2230044888546780ce1dec74787af043a0cc4a3394f5933e18043018084a8cf1dec8628b27287d515e009801500224ef43288a8aa4e30cdc93850c5912a43127ead49b1fa91236364848ca4332e94323401f802a42cc00f4b278aea224c41f4067a8ca019c374880b1d1e1f7c59394571916313c6488c5f10fa28fc6818afb127225044aa9475243e10ac36387110e2a10242fa8cc50c32057c3ae9219222151662259218a8af1ba4a2b921791d2519a884c6c70c312c9e03386e91016203474787df0bf61c3ca3a8331281640545938c8b17f632447a38233182653540af80d122112c9ea0586e9151e2b546c78939164e21f4a2b4b2791d2324a547c8fd11d22ff41cf8be280cf519403385f510163a3c54793d31bc24ca411287af164e4c7a6f0c6190c42035c3434b27a65208943d7877d0efe485a547c5f510163a3c9e98b271bc23a0c3568621151e47e29e9c3310bea005c0af8cfb01a257643678ecb844a11ca6f0c5f5164e3a0c3568621174a579c3d78225043a3d0c2b58a56964f0cc42fa86cf265249dc112835b0f5e184c7654a8f80ce51d44058e8f281640543ef85f51bc2203482d88fd164e31345fc8c1117be08cc6a482090f5e1df43bf8a8f19f603443678472964f2b546c78add1a060cc403394750bea1f7c7618d6309ca10ac593801702be33ec8e095d8964f3a3ca0580670bea2034af387af044a4ca474186ad0c42055c7db945906a20d4c5934ecba97e19026f0cecb0efa1dfc6f0922ba7a6579a58bd1c126510c664dc8a290631019e2fa8e8f0d8e015c67d86ad0c3218840ae85570c9219dc32f810723f25194060880b101a1f7c58b895512ae32346498bfd18a231845f1887d09e20e7c0228a3f157e39bc2df8066a3f34c7c3d78225043a3d0c2b58a94962f0cc439d880b101a1f7c8fc88e9191a2ff46288be3162e0e7c4e14b1795be39bc56a8d8f15ba340c6dc80c124562eec5bf8c4d18ba2fe4a7a8bdf165613c40228d770a5a162c58b8a7b073e047c0d289b911121eea915cad51b1e2b746818ad71586) (ReplayFast.packedGroup 6 0x48940d99494ad2b1dfc15e56938ef6526c42095d197421eba9f7cf6d113e11849f795d12d230cfc58b4a5b8aea5a2c52d8cc6aca315d4b28538188224e02b47c96d2cc95a36888806712f6580ab45cfed164d5a267c78c12ad0f119c232960322214c6619b9318a70f2edcb208ba2a633117c9c39318ad03004c00a8a549a2f1c8c68b9680962f1a8458b5685a44a2d641ac8219265159d661f8c7b182a3184b3a8be2acf359e4a4f94709a2f17ecb318d172c0600b444f8416ad070234047889d08d22542764d52d002a3b22b40c5fb0e46598cb01802d113e486400f567dac0659f2b3fc465129959f64a5802d2cf7227c2339046a4331c8c0db81b324321ad2b3cd46900cd59de5fa8c371f1e3032b3ac1cd168559ce0578106ace30674b37c0450421486668b9218acdb077c3b945458bea019cb3190c3244a18742a28687103a076c1e184aaacd711848318086acd317d435794950c41599eb3287270be14b8e037807125c55996448894aabaf1e1c2bb95d69ef323840af8f79253d15860368560abe7115caf956638e46252a971d2e300e5598622c872912a12d3e3008b4eacbf315c6308c1d1d6a30c2b2ec0f500794b8e2b792e2acb755849124a5394a6358a675cceb1255596618181fd04b5595e0af8088acab0b7c16d82868acf159c2b5851aaca717ec19790b51d2a429c3908725013d59465839376ac9f4bfc994551998f6196c5f154258cde502ca1284d12a315096a059649284a4b72b26c2b3040d3efe0c3818906ad01a67df951880cf019c0349460a247236c8918842ac97261c49784ad03b63882b24c67b2511587e27287beac232174b0f5381854e08649c05455867a5152afac33d07ed43760dd90dcab270c141f954f385460fc2034c06912aa564ca4fc6d11d0241f44938e211cca060ca159224a36b155c149882ea21300548da4f2b9fda225483843638816112c254406980ce1f7c88488192b265844b258c8b189e324443e86d11aa230f4a7986e91f8e3d1c57c8afd13be3c247aa949f147e317c39295f506c601a4a1588c31e56468c74043638e1e31e411486e90bea186491286490c6a19940608be1039a1d342928da30246046c1b18c12abeb1b44b2454f3ab26354436885f52c22592c884881900ce1f7c74186ad197245a45d288c3244a0604afa94f321b6191ab25c0672c22564c88488190fbe592c37488eb18fe51ac6248c811f8e2be47848e531d8a28fc38786d11aa231cc61b865711fa0e74a0a8bdaac975844ac980670da223aca359649184617d46a88e83186e54ec65c813d1d0e230c57b892d13fe0fec1ec56499efa230c52356478bea1862b08d59310b63a3c3688927119a5844b0d564598861bd4623479186721e429f7d0630bea4fbc54a885f1fda15dc99491c6ac870a4c1ee5641813602545d384f10a59585619b844908165852b1fc3bd17c158f69bf84a4a31b217c8c6563b8822087c1988354ac7302242bd53c580361e1c9e2563793222ba2b1ac3c303c212b2b18c7870aee2c1ab14c99103b22ba2b0fc56f1789476619891d900e5463620883270556087c1725109a212230cac9887310e233b48e4892aa21346345fd8c8b00ce207474795932c3e324443e9629185258c449c8aff135617d43688d51125a186461e910907f619ec63c8be12c670e6477356318da244248ad9542ac5357d4ac9562794fa58a2b0fd5931d1e019c40e961f2c4d58be0ae91c12c094fbe8318a950f0e4fba831c789067a418ab16d099229558a665d85dd038a1d2a8c6c067231a58a4b15c85b28e158a6033881d231a588cac996278da2586a9bbd32926ed52d615494b4ac4b0cc493b9614ac4721742b785eb09b61b3c2d35621812e026424451138022444ab0fc85b0ade17ac36a85a6ac3b17ac2d3561ba39224b2b0ac3f307e2055cb0a561981b604725a7c787169d585e11888890f7958561558072ac2700e401b87beac2315bc2d34405862a1012884c5f50ce64422554c2d315514636033881d28c623ac71f86cb0da24da4a358bf5186e31cc461839b1d1e24b45238a7307f6308c5ed95511d0d1b2e36589852319583e4c2892eabbb06a40bf81e2ab6b17bc333876cab27019ca3855538d8e495aa6acbf51e223032a23c0db09ed4dbe06d8120a263036c1c25013820214040204e33a7a20e0a669d36f28e6568252bc39b073a2f2a516c87d187504d6612887d184d019e09a8a2d026a38fc033458b81a24892033c58b193204d44358067191e20345ff8c41185a0e6c3ef880b18a6496463e865711fa2b546688f8f182e21acb0686d1125a295c89483532449295e1a792248b1704d42c58a2d92aa38cc92c95e88f471e8ca47469d958e2bea2c5c1352c1a21ac033858b0ef61ebc112821d19da4b9c898856f2391162e09a925910d6019c71f880b101a58343ef858b14ae1a742fa86d1125a3784310834f2c1d1a76516869c94af17d4368892d0c4247241a980d12ac215ac3d7877f14ad28b6516887d17f2304461d90132bba3e3c66988fc945b3e8c57c8f0d1e12394ca928a3f01221b44ada458b826a496443580671c7e202c406960d0fbe2d045c18bbf191630a45fd8c4f187a324463c94f3086621f46b18af915fa2bfc5098f0d1e123d544d58f8f293e3ae48b58c1309d608a4197858b2c1e28b474a94d50716))) (q (q (ReplayFast.packedGroup 6 0x31246118bf518e631642788ec51c4e30345ed84411cc15a96787836cad47198ca414b1589e22c52b4fc4f10dea4172a6acd9d1e164b5aa41c5fb2d3e1902762c3a920420cbc99a88e724fa1e1cac14b118a862024b4685431d8a263447f895529aa20543ef8b111856326c6498c51299630fc7438af91e123b0c51f84e529063182588cec50a8626344aa94d5101220543ef8b1128f156460e68122962356444768c49162213c462c5591a6e613944768b1199022c44b524ec58a862024b4696a329aa150c40a87df1d8a30ac64d8c9318a231eca659591289e3184278864b1ead564664d86631a524dcc48580db09ca0e2c7618ac1147642447018c149d8b1f7c2a188151012205ca6a96a311da321c6408c2318e62564ac88e030cc6510c7628f0b1f8d5a96640953b1ac55a8e2a185f50d8e19d43b68619118a3a3ab50c8ed18c15a6600c8104a05b17d436380570cea40b4b4c861cad3f18fc5d292f8ad37318c43e8c5cad2b313443e8c52ab5751ac64354d58a86205c40488150fbe25cc4a78d172c06252c43d889f11623a3c2fa96970d9e1b4c764846708b206cc35a85572d1a535460e8c612b560242b46cc7f2d1323b464654d593b223b461195ab29a948667868f09243127666158c5117fa30fc4ec8c14ac1b259c61755ab95722b045618a3b2b563474b3b5219947e549254fc95512a247ac55096610c36004c0088015153e258c888454386e225542a48542997330844b48c188a9317d43688cb88a87150c2a4880b28c5152603383712432255468b881d2c1a5a248f58aa10bea37842b086cf2652387c1948548ad13544c45c969a8a934dfc1128548aa27544c4a852198a862034a31454386e2255403387df1916345c62f969517f6486440e854323d6382460982332d1a21ec4588f111d1e2b045398a3b2d115a36033837112aa20742a191eb15425984b46521980ce0dc44aa960d1296227c45c889d22225a6c90c91eaad2b2034a3852f98d5a4be435a568997c233b6072839306d51a8e67686a310d2559ab43c45708b24442b3dc87704361ebab3cc2250f5d57b62e6857aab57322461d8c111f1e2fe2acbcc5d19ee2f7aa70c22327b10ba604694e0853f120c24282e9032e0a7aab4cb4d085a48b2a94c21f2b41544e3639696a9bb25f492853d385a63362583d5692b2e021a2b8c575160d152686a87af2d2a0b922a1c6c700ae150c2a481a90ae14b8eb3d894ea4b3308c2008c36934f339c16a8428919f06b40db81388d570edca89461b88ae116482344a3864a128a2b8c5f50d8e015c33994950c350dc6b3c857106e259e49718571acf2202c3558c4f1916019c2b8872318be13c47b6889f0e26523c374880d17f6583446789a718264f4c96b49a7ad0e2532467c97b187a251c467880b189e1c8c62f84f11eda227c389948f0dd230a44068bfb0fbe17d492c953d1826269c11494a58f7e4f4e55f89f119d1269e1878dc111c61dfc3cc931f05760344a9447a3ad12322a2b8c0671afe1aac64580672cf230a44058c4f101a2fec2b889a718261e8c68b8c5f09e254f461e8aa12222486622c802c9543227c22b89508f471aac0338571134e304c64596791852202c627880d17f625ec3d18c3d18be2766278953c934f269c01684672221269e232802c8f471aac6148c9700ce25ec61e8401116e15c464596792c1a269c64885f5101a2fec3ef8fbd08565a5c90c86b7222211946098f8f146628dc14089ff1a0624741eb88231e2115c6033960300ce22742d4808f011a1aac64b8c8b2cf25834614880b189e20345fd897912f630f43d18c5f09e215c4a9e8c128ae325e404685f5005a5a5c36989d911ce52947af857093b3202c3cc931f01a2187ca8886868f4730f463c8c29189e24c434486251f7a10acb4b84690d6e0d7c3d190b717c207341cc8eb5008a293c52889df1eaa048c09087492862029c38680ef13b22a824d3c5f510161dec44888592b621ebc4a88fbd12f257ea355d679134e4f4c1b8c0670e521c9c405960d24b21aac03383711f06537a355c06706e2583446189472bda1aaa1b8c86b06e14f4eb3c89a725c7019cb3392e306e325b41b852e380ce599c971960d0d5657b4ad593d308c2118ca6e566790de387c0ab9604ab57019c971877d0efe4f4c04452e38ef6224442c884105564dda593c77b164d269e03389a71aff25b4a4f49a780ce269cb3c880b101a1f7c6bf51e78ef6224442c92e32cce2104ab495ab232254bc15a4d7f8e261c8c64f87290e4e1ba44748c8d17fa31448238c6109e2227c8f389a5182a4b5c1ca8d031afd49662fa87130e461dec4488b611bc1479e64f8bfd187e0e6c47e8ad509f655624d3d6791016583403389a710d649644b6968f19be33946858ced0daa1b5c16d82df0be21ebc46d88e10efa227c0168ec90af6479a4d3c067134e00b2b4ec6af0ee654b60d4817f2a595a6e3638057244a1dccb4cc1a9292957ee11295faacfb165c35a55b191222164b4949a780ce56c468b842b2cf2202c40688e9191a2ff46288c6109e259f460a8233072a269c96b55b180ce25ec4bc842b2cf2202c406960d0fbe5a5c99486cf11d2323461f8c2b17fa314463d839b0cae23f456a8adf15c2334473789ab1f1e3054ad88be3260b0cbc98255b1839a01142428123044a0cbcad856979d06) (ReplayFast.packedGroup 6 0x3144a658c93182a1fac78884372a015dae08190b2a2870cf48a1575fa946448449e57558bf618fc32097550a0a5d7aba9c5fb0c7e19045d29752aed3387c3d45767917e0a3ab70c3c92dc15d961e096e0ab130da48489588ad9b2044b6657639aa6027c6f7576187663ed2bafcb9d21e71ad487986aea6df4dbc323575d98723d1c61d5093866e116c849575baa023b0abacc74d1a7a3f1ababc2210f555d562fd863f0c8212fcba9cb9d0d695d462fd863f174a1ab2ba7c0fb1b755d36491934b0ade4a62ba5c4ab094a06240f24e5d9cba24eaa58c57529621acaba4c3c722a95d16aea89732c065c7c9de573f91da3162a28c22328a13c9e64d94cb1e4d58464b98f88a87b0cc43c482b32e8a50f4449801302ba0fdcb0892769ef3057c4708f792e7e1ad2ba3d4e512713c9e6468c3f190a326c5fe8f2718295d1644a82b128795d0e62081cd17c95d06554822705be4a7ab9fc56f24ed5cf64368facae771dec198821d2c995ce603682251a495cde93b807302ae5bb2b9ac4f125ad5cce3f59096ae6317ac2a7572f87824de2b96c811077e4c4a9bcc33124ee49e41ab822526f15cae3d78e8f0f555ca64b9894c950f024c00a90b3245a49c45435727a3820ada974c6f525d15c9662687eb17f15c8eaea89732c065c7c90657219012451ab8fc7292e3b118c4a7571b83921d2276bc3371dad59ae01c8035006e4742920d66b067e057c92056af8d0a206cb5757198aee464ab35c8a9056259ac3c38577108d422e19b838321160e22b8bc93d127210ac43d9062a5731e1c95c5715902a1a144865713a08e004400a80132985471640a91c4ae2320448de51c5931619fc2f7890f24d64712b7bc97b2e22580c7b696872ded5c464bd894f2c065a1ab65c2232d952d0e0e6838f1d5a28c45a151478ef6451ab87cbdb181a5c367768eff1d595c2eb678ec4ae135becb83d0b30126354ab82c9d918c15c0e1148ef0ae03218487a8ba110815bfe46e86318c62235a82ac45720a95bf622b96f8adf71194b7cc9732def227c4a64a8b802200540098a8aadbb5b7463156f58ef62164a4d56f385b6236ab06d60d188d5bc65ec896717a15bbe62b89671861542e2fa950a9d83543c76050fd802e43f23cac7970f294fa623293e89ce319747384d498fe635229ffc1bb27fd57ee3f18a3ea8230ef4a08537d80c24df295ec33b25794a1e2099286a6cf26149b34d8b9312362aa85d50b0c31479e59391e6a95317d4afd4ec192623b02911c09924452c563258b14a6772564a5450fda676059a27ac4f521f91e563bc87948633026418c52178fe6485a6f3c44b1bcd5bb619895569cd317cc73454c98be653229f4c8ad27d139c63f98e709a9319746a453b7a1664eda9ffc08b27fd4c76038931c9edf1cac7b751bf866246fa52dc72714b5585e3f29616add71b5c7be40bb80e202ea45dc0711175546e30b951aa2cf06ec8b354118be65042978c01b25e13d861e68f60a1d30944874406991ca01a2b29c3a72ca53cae0368f2aa84b17cca12566b915259aaa6ec71f29b948ae470922a8b8f171c956552183765482a29c33328a54df6171937c9d9f1e1476751cd8be6473292ac77924a950563129414a7f31c649fc50498efe4122993c64b264d4bae2fa92eaa50f0cbc94350458f124112818c3cd20612a864bd8aa0acf71dfcb3d56478da2591aa5bc3a3296d551e4779546a95f173ca57539b86664e6a964c08f25913a5e3bc8e96817318e405c4e5589723952030c2e300c140ee1e1903aadd3025c04c848aa1eb218487a56e791025b9611c87bcadc71bd47e34b2790b22c9aaccd599181d404e3368641202618fab70c67112195b7e46f8ffd0be15b76618896118ad279e4f3814aadb73c3c84856d9988231f45f290ef182e2ffcb548eb483f317ec320877b10b2239c3d580b703f23a6ab6bcc151f1e2ff2b6acc0b1f1e2fcab69c97312115b4611195a0ad9f1dec6e05275843a49d2b64c6832d915b3611183bf2d9749d4148828d0642096ab64c3c9121d5b1e43787a8ad8b262c33f8906ad870b6446f56c1aafa2e8442256bf82aa02fab5ed09913355aee1748952ad73239c0fc87aaa92725cc4a785431212346444e889f1aca3e2412c96b911c223943018601010a08746929493040d5ae60d984930d5e1ad42cb857b0efa239c1a187acad6f3ad4725ce4b1d5b0e3c75656b591be237442f88aead672bc44d590bead630b7c03956af87922432b56cbff21222f9ab55c5a50b3a237a689c7eb17e9150e2a18b110bea344c36888ff0c3a3a0c30c81811d1e3324a8d55ed8032180caf686b4a57710ac95d51f7812234148fb56a78612096a90ccf0924320242399c77f0e6544a6112941925fe1eba3cac7990f2a44a2b51c5f50d8e19d430c51cfa39e1eeab40d58316b1535616c82db06b5534e0089680a43725dc704502d84120304a684b118a862024588968c9cc32b041c980e524352c462a1880916223594a3d8b110a86359440b8809102a534c6158c510bea40b4b518c7b18c213c4a6a895529ca17d45fe8ec51c4e3054aa08e6117c553562788c7b17fa3b14a6a8c14a9a72c442a18d65102a205c02688090bea40b4b5196a729ca23b4a2194d31d8a48eab54ce4b1f1d48ee06b83c10cfa48eab53c543102a2c44b51902d0bea205c404898d11da)) (q (ReplayFast.packedGroup 6 0x21a3e6c8970f065484b068d7305460c74461830f1d1e1f34264533fa67e3e043fa9193956a51c27c0c5f51f0251a48b491930e4e1ca4bd394cd112e5e449969011252a021c0af92eaa8d31de426c88372fbe239a8c9d7b32a7245a4bd891929f032ad42fa8f812f6658bc44b8f5912a6118c99697b128d24ca4a3888372f1551a63568cfb28d15e2e044815f0d6a17042e487db04a60c9c46c82e32f155ec63c197b0ac5f5ecc1af939108be0cdc455962f150d5f7e19f9794a8d35e3c3c294b29f032ad439387292da6225ca348f80af933244641884b192d5eb63f687ef17d95c7e99486cf0d420a8c18e85f12f5a0fd2b69c713156a1de4a5487ac956b4d8c55a4d178e4e1ca4be14ab5ada6345c55a971f12e61ff444b97c91e495f7612387daaf935bf44a5894d0e5211a418497c92f315c7e68b89732c061ff444b971f1f033e0499657db866211cc20882d307ed5f660e68bdaafaf254c0d990f30d6a5f5625f9010afa7144c3ea56bb91565aeabe8c97321015f263ed8783295d5de644b8d18ae671e0c04456d387525cccb6957458672512ab99c7fd1a2f25cc68b5723839a2f3ab84c337162d5bbe2328952acaf0ce4686564fa856162ab06c7270e520052acec67d2ef155a62fa8727114e15d4b2886b50f0e595aa67c011002a00ea0c3c1e7030e062c30e54938ef64b6a972d56925c94966066861ea43319f42fa928901ae0f04b27867d07823294747890ca3cf012cb664e418cf23902725ce4b217d3bf68b4921910852d3e5a7858b010d345eb088efd1aca1ca468b93632c0617d402691e72baa4c64ba28a8715162d948898331133e48ec730920ca3cf3bf4448894d1aca1c4c39493632c06527c8f3925908ca5c4a92ccefd1aca1c4c394936323ce22444a69603156a5bbc18282ff22463fb42b09219a2d21e6c4234efdac063bf28fbc3bf2c753bf668b959d1df9345e68b8d589dfb4d8c77e91f7167e48644a7894d0dd21ca443d8b65241a2a2c9de91130ca65cca90cc4672e1147de9b18efd23ee5c7c54397452e462d945458e612c22444a8fbd611156a3bf4b77936323ee48644a787292fa148662348949292547de55a8efd2dde21eca4f9363299e17d468997052fa21ca44a785430856124c0d989092d2e1ad41c586b70d9e155c8fb85f12d1a5f2490c8a4f158a5f1492c884920b2237c188960d1232120ab06d60d2de2259c7308bf2a4b320a492c896718ed5f465b2920d15164ef491696f99cc2444ab77cd19129a1ca42344efd9dfa567633e8d969dfb2ad4a67949f26c63e0cb7d889f2cc65be417f96ff102e2024b82808b0bea3bf447397c5201a5bbca8586492f96474c7af959d018223b4be7cc7317b630346118b4318b15f2eb7f85f511b63a3c2f886210b265582b77d49f2e0a10ac35b86cf2dde17c44249220af8b30e45e88c31185e2fac7308c029dfb527c40b88092e0a10ac4718efd2f765f1435b93290d9e17c4910884900c20b841aa838b2ddf5f2cb0696ef2de25f3427888ed13763032be6cc7512ce30e2be5d25915da3c24bc3c8ed2f0d496648e88ed24b15f265768af11e1248644d5959b17ba30e461290bf181d5f162fa86190c42558448284c7010e15eca39900eae0b5c1464657bb8f363a3aa67c5f50d8e5a8c38994ceab3b17d4ace9224adfb1c9c6f14a79901e29e255ad7c5156a25dcb0193632dfa397c0099113216600540088a8b241a010480c801d2f762d94be38e6115995f1e22a83af20f139862788e60af771ff4bdd4e61a5ae08cc73057c592ee1ca49285253866a239a452c8a524a55f0e2899790af8309241d9903f1f4d5efebc784bf2f215ef64528846af77225c99657b98036004c28988ad17915ede45680870a064042bdacfbf03cd5ece2309290af6322ac28687d4af5f26346b557ad80c22362bd5c4712e4d5ea60458085067e5c9abd3c4fd00255e9661f843718295e8e2e785d30fa95c9eb9383f8af430c0417e87d6af3f0aac42f88409ea3057c7a88cfaa5d330dc9748c72af3b17342e48eceacfb0a9c1fb4f51acfa3d42bcdc6010c065e52bccd791013e346c3eb469d90521a7449d5797821207ac0de5795807e01043ec57938a064bc2974cc59190e3034581c6f516064ba2bc8c7d920561f52bc7c5cd0b921f52698c3c11a615e06bc69780ad2b5a546255781a1665e02b64c98b102e5b22bc6c3b3212550a6a148fed10850d8633f8360af170b5c94f57898efa1dfc0434e1b8efa1dfc044448d8bd21c4446e8329093212343b94d139c36344c624578798b2312463f8c0d2e6a2fd2689cd1318fd5e160d383f8af0730dc4ad93329def4164a9584371ded0d8e19682d105b60fc218dc31b06c55e0619b83b31dae027c1c1577f80960a42bbed6c70f5216640394f4198c232346288be317fa3d0460a571981160234b8c577b844a0d6abbcc3c920115d2e227894e99bb0c8c228974a967b2cf45bf8bbb19b95dde59a8b7717663372bbac041007a191a72fc3c51cbd3f0e3368fc2ab7711bcadd577386420914147577184662faabb7cc9b26225b667879028adaf5b6461656d598425b5461a531198565b5c61f4f798bf60cc447391430082057c7bc87252622004405f834f2b2520de3bf8836ab27564c1fb576d91be2354180832cabdf31d45f987eb2bdd54066468c3f17fa) (q (ReplayFast.packedGroup 6 0x57c42309060825f25e402b86c7041a1dcc33b95dc816b16bc55a8527019a07e409794830a8602d4994861128e22a56112886f0f6102d60fc94830cca17d435686af174a191c5ce81b1016a52548d391a31f7a0dd41bd8356825f16bc55a812f0a4e325c0fc80cd06e22a5499486cf1c2e516a54ac1f90bea1ab43578cfb2ea22e940ae86650c8e2e748d393908b5f2ad409796f703f22ad4097852706e2313c6458c5f09e2523c64b8c79019a30f454a8c291a2e1b4c99486cf28e2387cb9c82250f62238c265951b06b20e2c8c98a4f0b5e304c98293d917c22fec75a87eb008a10ac295895314ce21ec66545afaa7a42fc2d751939852322c2788f0d14d62a1c98293d917c22fec3f5913c950f304c3d18ead0b5f58fc5fd4527819a25b42a4412f819a07e42fa85272326149c0fc80cd150e520c332812f26520afc36886b70bea23a4a418649191a2d145e18b8718f631446498c2b17c630fc3f3839d138607346db8add15be2b846818e6f1eaa26ac3a785af0bb614943dd887b11023ef4215848509120ffc4d88a2b2ce232ea292c4e50a4a4dba543c0cd1dde149c1988b99025e1b3c93b9329019a07e455a8371150e385c94a940b2ea6184c2398357043e0f2a8c9caa112f6253c7a8d60308b2007a70bc5f52cce20dc70b97750efa1364b634a8788be2a1a293c8e90a4d3b86193821f0521149e55a81f9025e4ca43688a95019a150ca4786d3191a318462884f10fce518c70f9739044a1dfc3be88e30f622aac265951b1e520d6416d838b11fa2b746dc8d030a4e28fc2eb8ee0952b033454a8eef889e25ec4a74a95825e1b3c99486d3156a2a543088617066249dc45d97db08e60d5c231845f2872087c0f3804d29f5385e0af8f512bda1ad42e088d905a20b6c94f4a95956a04bc36880cd03f20dc4a38966729521ec2543c35f066e4e448e0889f113a0574543412f819a07e42fa86ad0d5e2e940978a952ea2191c33280b5036242cc5ce91a729664e44b34965722d12a560fc8ab506e217d406686af0d5a2a54777897b1c122076a1c881d2a363cecac28e170c3a125419584990d0e430e02681309ddf2a5468bcab50bea0334356881d2a3645a479d861d0d0e557c1748dc10f3e544254ac1f9156a0dc42fa80cd0d5e1ab40ab881d0bea45a4a7895cf1c3e086e3bf821b0f55207655a8d168a8b1f843f38c48825f07e42fa80cd0d5a2e94357889f025e5d4432386651f7a11945ce412f956a17d406686ad011e3cec6f040cd83f22ad439387290e2635fc06686d326521b3c2f8812f12aa47ac67f8329132e115ca9780611c3e0b5c252881d050657ca097c7130e4e033436785f126521b4c35b8d7f156a07e4391872906e215148888c4f18be325c645889f132e0c7409784f1187a5bfc46c8c290802251c4248e1f05ae2474641830f15da1f8c777454583f22ad41b887130e4e033436785f126521b4c6bf8545113e0c7446c87cd9c3e51c22a2c7290e4e50fa097c7130e4e227c230971e819b35fc38987290e4e2ad40668cff1afe1c4c55a80cd23d625543e687270e4607e444f89970646115cbe5812f0f42387c8619224825f17d440e85452a161a1c1e184ab094a04bc171937b0c4103363e68d7f0e261ca4393872303f22ad42fa8371276e4444a3680cd2a3650ac26c84e10be2464c70f87a702aa060c98f8a94a83f265ca1f53b783f22ad41b887cd1afe1c8c389948f0e521c9c37485f52c5e345ca8d942b09b213842f888e92ab23234628904713e21f9c8c98adf1c3e1e9c47e81832b654c7e199835aa327227c46c831d00e60554bc496b9010d345e2fa8de0978323aca6947cd9afe1c4c3948727156a1f345e08cff96c23db25e0c7cd12aa3e0a5b0d58b22111f366bf8ab528e21ca455a87270f9a44440fc83710e261c8c2fa8837019a432c26c9299010d03362fa92250c321a1c06a80cd1c3e4c7c3d44997913e25ec19196fe8f9b2ad46bf87130e521c9c39185f528c623a41988de1208e239c86592992f11171e193829105c22362234cc8918ba3134b9a8bf8841f0ef498941f9841e1c8c234941f0f9a171c5b089970fea56c430881f896c3083c234872314b75a3c8c94997a83e1e042fa8cc70d5e5a5c0d987a12f311f3645087810e465eccb288cff276d11a610787230bea58bc3bc88970fea3ef46d997d72f310de6308864082b7056c879420f8bea0de410786c70e26015c66392ad283e06cc289809f1781083e1bc88a10f021f342fa820f283e252c2e38a5b0a262f043ea809f0612200446181b308ce2104b0282a904a5083e1bc88a10f022ad43938729132e2d8410795391a2d083e450878108d215dc2898bc1013e0c0c10788c3108111a63c097bd203a0c1410743798f9a17d4a9097132d761de447388971296254cbeb87d712f60de423456bbaf721b448c9446992a65aec23487832f3111a64a984692d760c2428987daafaf0234beb57b9aa421f342fa86ad22d25a5c923578b8f061e1404257138fea58ba3d0c7a11d1d5b4e6bf9470ad2325bc2a45521ac5e1fd4a90562f9afe464aa9cc5f5202212dc6f055218ef25b4c26c8d16a8d3302c7c68c349d473a8c55349978e4e1ca44cb533fa9a63e0647591108f9b1f347c08ab51eb254123e6cf810fea17d439387292f724cfc99486d10d3e1f34b8984612d22) (ReplayFast.packedGroup 6 0x4422706c08d02125e5c0de806f03163d326d6c4bf0a252cce9e38b329aff05748794cff90de2362663c779211132861148e4709112f061218dac96c308a46d64b4f839a0c442444ab5adaa31d254fd2a91c7a1ea254ac459150f25ecaca4a2783fa094a4cbc1f504b520763c28b588e530b4c15b40b5865e02d2393c249281102d607b80b48e47549c60647138ef2289a37bcd25044201ca2b3c6f7241515161c88ca08a4f0ff44d844198fee1de4bc843719b46444a131c54518961fb463f415ba8d23082066c8072fb9015e02b80cd0e2625e4aa940cd82b62244066895504c62d844a5426382b603344aa8d7f156a41548f540cd8a4e4ca40ad88910da63fb487096310832015cb1185f5019a0214aad833501a202fc0db8952819b015c0ad8891156a0dc429393290da63fb406682631afe537a066c5e70aea0332293c26308322ad40ad88911afe17d4663881d29bd098e55a805702b6588c6bf85270da6098c3bd94708a4f10640ad88912482022c02b96230bea4ab435794952cd218742b381552042021a20cc7290e4e2ad46bf94ef02b6106402b8ab502b60dc46bf8bc10a4d159e7f68073063a1502293c5f52042490439180570c42162c5a795612f6e265a20cd3290d3e3caa131cfed2af1058646582fb1081056e6bf8057156a17d40b0895523d61064550852704c6134426d8a9f26fe1ab435a86d326520ca4543815a84c735fc0b084190a4e2ad48f589551c122a8402b85f50ac229cc54a91fb112e227413186cf24a23b22131c54314e615842fa96690d5a1abcb4b81a904c510660b0856708312d8639487271afe2ad467f4a8780ae2a1c7064a9f80ae136c26f8d7f1e762a1c98245678e521c9c6bf8ab50ace47aa54ac1610a4e35fc55a91eb1542255454f929f150f5bf42a14567913e2d84b7b44198e521c9c6bf8ab523d62554b7b894d08ae2d820adc15b2a5a106425442638ace4dfc13145678bd616642b388df0a9e0cac024416180ae2a540b04a6198522a1c61e416182c24ca43698ab500ae0dc4b178e1f1ed9058655a8057234e17d402b8a610d5e1ab455a83711afe162c2b08e1b113e227498d94712efa1dfc3be81612c714c6e6bf8ab502ba537a70dca611c365a5c4a94e1b80ae456c2b0858b0bea298435786ad156a0dc4198815d2c5e5df470d8b270efe1df4bc492a3299e5cc4b1c530592f654c479d85e71c1a23541948878a53f25ec02b85f52cc259a436993290d9e0ca47068ec882b7056c7644f519ea21ad2932c2b7176947ee02b86612ea9469e26f96d2a34714c446c4a6180ae2a5453043718ffe0dc25e0c4df28e1298653080572c5e202c19a858b01a24ca48c98f6c94c3015c5308a9589be58ba530c7290e4e015c55a85612346583404980130082533c53083710a9e17ac0398a9517813db611287b097831c9c3948ab517823db28d1c56100ae58bcbc48e1f1df1092e232824b06720e2274ecc21179e3a7460c519380c24c6a8c3c7bb191926064098980a18f11949fa5061af9e30da803c22105113ef63fc87792d8d3d462e484bf21e50586037856b010a0582777c21d24c9385e29f8bb09a2f23a46308be3200e3052593c77911cd2c1e1988b1694b7586c8e4931a932f12fc81948b58a061322246c7830f0a021a0fccc0b179a5644601412f8f56236417d8ba080af04bc02b81f912aa59920fcc12f00ae07e44488979129507e6097805703f22ad44488371091a265c45a877b10b22c9c8a397391f3e1eac42090c72c0a2c1c5d049978bea023440e86d326521b3c7f690e10be2236416882db05b233647948084916b015c0978a5a903b4ab435686af0ade05447f6955a891b07e455a837100ae04bc4489377091a4e44038885f2f3e3bbc2f888d911c60b6c16c8327249116be11290d48a931decb63448d914e15d469195688847315cafd8c72825f015c55a87270e521c4c097820d084633fc02b8423025e255482a4423825e1c4c39381f9156a108c7b68371132d108e02b812f041a2ad438981f90e521c9c1b8941e841b25c4211412f8e26015c55a812f12aa47ac368907c825f2ad43918713291e1ba402b81f90bea35fc1b8812f189e4fbc6458c5f187a30a4a388ce90ef621648de8a8d1b822fec51d87a2825f015c0fc8ab506e235fc39185f5025e518c474877b10b246f46468c611b822762097c7290e4e4904a1f40cd90860b4446c40b5874e0e0a02bc1f9156a17d406680b512aa152402b9663129e0c340978f5123d504be363865f2ea1015e06680b512aa07e42d7812f0bea1b1c3568057154247ec2a1848c825f17d406685af0d8e1ab405a89550a9207e455a812f041a17b42f485430af63cec2639513116a1ea4a3847cd843e0a2a2d7c0cd016a25542a48ab523d607e429385430b5e1b4c99486cf06521f34b6f45af83f203342a180b512aa152455a91eb1c1217d4356881d0d5d149e4aa8549156a5d2c8f540b5816a149c4be85f5019a1b1c356805703f22ad41b88aa10b5e1236246889d2a6254b4b4e96690bda23040a8845900e6106c254448d92fa17d436386ad2a2625442468f3a999719dc8c345af92fa5d2a293c5f5019a02d436386ad2d2207e455a85270a8604bc2f685e91e7615ec2b084c700e65ce4a384527819a02d4106c05702ba17d436386ad12f204bc2f685e90af6))))) (q (q (q (ReplayFast.packedGroup 6 0x241c3bc87ad0c0e1ccaa77d527131653baa93c7790ffa470c10e87ad06665cb427e801b1ae2241c2998d59273e144ca7dc899279153be8e1821d21a221b443588490ffa49d41e083a907161de4692833329ae35c44aa8973120622cc389822929de036475054efa9ae1de4b9680d901fe18741ad84730bea45441fd902915f22bdc57f8f0d050226ac0ad94ef123a1aec6048c55171a56228e1d1c3131625cc4aa94fb0ef21ff4b9c8d711d2e13642fb80730f522e2406c856101fe22cc3248663120619f431090731a721adc03084e5276e0d5c19795272051470ea7d87790ffa35c47798ed5120e24246ca8ae3177a192427284b70a0613042868e450f520d444358e1f10da19d4310856121521adc73593c910f6225ca7291c320e624e4a93caf915fa26a47aa86272a432f5462b8f131861544e630895b1861542e81883669cd75e847354bbd8ef22ef466354fb8ef21ff45c29794a9df2f8c5fe8c3f2c6630aaa6fcc9b188231f460b8c63276a2f92a67c08f065910666638899083152ce200891ca953181c30a9506a49f241c4c5924f2bbd520e38c876ca8db468471e808d25ed079e0c481a903cd43965768a9306be40a449e89390d761a54349813d11d223b461e8c3721ca51b41fd9277123a138442488210f521deca95546d86be40a4198893d08560fcaa34cc0b0dde3022a2dca4b1b1e293c7869029218256229e3c5f30c8618fc0dc93c6a8a34f4c97b541f83724bdaa04cfa32ae224ea9fac33d2cf94fbeaa58072a343198c2f991a11a514f4e04681b91c7a4dca9e3d2f7020a187400c86e309c54c3e072864f1345496633e85f924b1470e07f916d844a01ca81dc1f521193fde4358ef89f5b19f48e18e289f0b13ac2778cbc9e4326347334d818d7a5c6a467c06126bd0a1619783b523ae420c06b867d1b62243413e828507023e1409d88cf2f692a46bc7857a8e6f120c24283131e411cc60dc831e8c7701cc6e48fac89ff238c47284c881e319ec02383c301e2128e06b8136863f1cc402b873681e3206407840f380ae019a078c0f103aa1082078c0f10cf60f0c02380d7261e0c7c859850509fe45b400b80f304b6360218fc67b261e03c41e18047063e40ec1478215048a2a4407a85010c7618f4bba40f18cf60f0c0238807048e03c4859850701ae4c3a078c8070786011c8ae867b01e206dc0ea80851fee140c06985530aa2166c9bf84a300e5091e123831f051d4e566338c7313463162574c97b15d14e2e185825aa61f0f0c0238ff70aa615440ed859b25774dfca0780729523096c047808b152145b601e810d042a09041464a918a361e8600c810c8d1b0c4c217916c81ff036407f867909be37dc5c4821d257d03fe06c806d18a64f1c5f28dd518824e2c3d092bb182e0e3c346835b28a208745ff8045272a1adc9769329030a31f49e98659039a4afc5c484d90f3e1e943d38a91017e036c09089db13be2a9c3a4874f0dd241cc2eb863f01fe13949878c8f27964f04bd088d8a57f17dc95f53958c46187426c92bf8bf22a42346d3c717ca3754620938b0f424aec60b838f18a60364036806f07f6472493b81911be2326c61690ef1d4223842fb85f90bea318cb9692bf152231c467b86530fee35b410e8a332e1a25543d5828113fe21241ec868d12394aee06c83a91c5e53441ab87a50322188a3d0d38b1baa31049e38be518a6036403786490cea198c63e81cd27a64e5460b94e107522ffc1ab87a1073201148e4927718e241cc64d8c2d0d761d245538aad13be26ac09092bb1d694e566ea867527a64e549f753d380da01bc4aa94e523923e444955395a78e2f9471480e51baa31041c7867518fa0734324938b18a601b403785f50f420efc5ff80450242276c6688ead185a267c41b97368f434e2c2b087a10cea31f47148dd518824f1c5f280d906b21e9c9e99394a7df19d463e8e290cc619249c58dd518824f1c5f280d900de41cc9da8e5119361adc8e4892b12060d5a9c5cdd518824f1c5f280d900da2394197938b182e13642b0862117123e4497686491c52326ca7293b518f94f161dd905ea72b4fd4647806d278a4e549e383a927de2f929cac8e311c20364a0c83570f3e4e529facd210cf2137c4708b88a7df305c0878c8f18a6012cb668e6117fd4f4e629865910121de49e987a90f56136410e8b8515214f4e6ea8c41039a189439d880901b221244358c9b29ca4f4c3d3856118e241cc35d93b50e92305c55283a9065e0a041ab83fb12394f4e06c806f1c8a11cc26c8c2d271649cc1d48e4b182d4f1eace804d26454f1662984f10c961ea48de87ab0996138426c8bff009a0874039938b15221fac06c85f926462f940e68399008a14ac5338a7109f62794993812118e2036cb5f532381b20f0433e932302754ede198835724f203641708072a76b1cec3128c7120e61aec728518981824dbc08e918913454dbe63885f501a2454ca4e878315213a0674088b312594c7e3328cb0a63723946cd53058ef621943d78225043a4b9c2cb8072a53f4f4c9e24199833606641b45241871e2f825bec85f16fa235a905c2250f550dc6859809306e147ee45496ee83a31fec8de4197832e05b40e851a790a2214c4d950e188be253a844cbeb073e2f42456c8ad12953db63bc941a9e9b227cb3f4e47901617c270dd111276a) (ReplayFast.packedGroup 6 0x413e7838c229d7b2f8c5fe8c7b187e3af46284f97a09e522c6f7403f800a0ea48e18fb916ba407cbc587fd1c5e198c5aa92d31d5e5f4419795391ae241cc81290531f2e40fc127803f0bee239a7cbcef312aa38bc324832f07523bc46f7824f007e036c5ac80c11f2e276c6c784fb127218b443d84e520213e5e83f91890d762f8c5fe8f97187d462661a8bf31f2e2f6283fcbd718662fc47cbc3991f2d414e8298c9aa04b315c63086bb18a9407e00283a923863ee45ae87fd1c5e198c969832f020e5d8c1c28899049e00fc28690109f7300141d492d316aa012c3fe8e2f0cc63bcc4aa8eaf2fa2192419786b72a72470c6b893c32f8209249c19773085606dc9d080db08de4f2ca7687db20e6139453a8b31127a414a598caf9135223b49ca4a7598c24cbc6ba862c84bf06dc77840058ffa097c6c686630009162e598850f24a5001612f87fd1b1a19f412f83bf1d5e470c0028405981a23b460a401d8bea0cc447394050b1645a494c40058ffa35c48e1953904be58441df8eaf1f122554aef8005080a0efc35b8e4123ee012c8ae801d14ea3ee461f86bb186617d467d89b694eb1adc5f186bb17ae53d467d8a74803b1adc63086bb18aa53d467d801c9f731adc1a386bb0d822a0e95f936f18e2573c91243479936513c1a34405a38654e412f83bf1d5e577c3fe8d8d0c923e241df8eaf2c22470c6b88e41009610145418c9b18c62f94711ce4b18592a0e35f8a83183a1b063608eda95072a0c568d6a118b12a0e76d8f0f1d5910164aa8bd1188230c460c86f501ca367457c8f0d13522a0c8c040058ffa35c4a9c825f2c220efc7c489551b1a19243749037080a2f446208c3101ca3904025915d000a40c48148af91e1a26a41b78a83a0ba08a427297670fb5101681b87fd1ae2470ca9c825f2c220efc75795df080a326c6318be5071e3904025915d000a40c4b5b8c2c880b1ba47c48955163254e4b0890250e5e1ff47c48955077e3abc8e18d71080a1afe5ed88ed17c5001639785f50662239c3c18005203d101657f89ab15f23c3421b86b7071e07347a484852cbe0fec19885f528a63fc4473831f29da5cca1a3c6c11631097e35b953923861ff46b8955b04be015cbe889731e4a225c9b1838b078235643248341068e30d46058bd918ae10145468a3b1d5a3084aea8d731a324f2423185c5063d101677686e92ef10d1e02b86bb08090d065f18bfd18f630fc60a8c6f18a231840e6930f008a03948c5425f8d6e556ca9c87fd1ae253941a0917507160f041a386bf17c62ff461f8c151506326c0e68437289e3184708864f01ca266c52589db15f212240908f0d04be0db235fc6b706820d1c8ba83c10ffa35c4a9c955b29ca1aec56886bf20e631c46048c5517ae30cca77893d0d832be47868f488d7f1adc1a083470d821afc35d8ad11c4645d4a9c85f50c3a1864068834509a2494ca258ddd8bea3774a5c808529e252f2711c34722ea0f041c587fd1ae254e4aad94e51c4617d430e86191f72034483f9253297253c4a8d507f8f0655a27dcc5f51f5b0ccca254e2398e2302462a8bd71866193c0634ad18d6e0d043fe8a8395c6373475085f301a2512c81c440591da319a1a3c7fd2386493a1a0c7fd1ae254e435b955b29ca470c324867d0cc619e41a083471506577c33c867d0c9210146208c1717fe38a45f28c531f5a40340e680450242276c6688ead185a462495844058d763ca4331867d080a2f446018beb186230cc1c980e50dea17d44db90292db630624dbc33111ce512c3c18ad0880b1aec79486630cfa40342028c0717ce2f3460494050dea17d499d91531801101635f86c10cf2198c33e86492e7e031e21b8edb0dea2be457e8aff13be3c344d48f551356008483f8f4917962d4c5e9933d080a45844d989cd0012031c07490ff136d2a0ea728be317fa31ec61f8c151936513c6308c5125ea07341c7804501ca38447dc43478cc619e43fe95390d6e556c8e1834700361e0c2fb91db096e18841a588e6868f1adc1a388e10f021e14113807109c618840688aab203e58e48ff4347a11a3aac0fa82d905c23e548ed43418cf2198c8e187fd0682240c5418353068e0b7c5ac881d1d56006c8464a83a3860d044818b5d0cc619f432487fd1ae254e435b955b1506030471195710f061e14a6155718ffa1adc1a0890323862d7454183490c12239aaafcbe5168630b25c6cc7118122f5c61994ef071e2e32711cbe3187e305464d838f1c452a0e1ac941911ca0ccc31091db096e5e521a0c3fb0cf254e48e187fd1ae224241a78341069a2a0caaf92070f36006cab4c4b723b5557eaaf807129aa5b7a541c7fd12120e2c6b895390d6e556ca7291c30c4248948a895df0cc619f44778a830d7631c4a778b8c95072f8c61f8c151936318497a8a82aabf5db42cd96df252a5e84196555b92fe4d925c6c6491dca31c462a8bd718662fc45c6804512c238440e68fb893c7278c96552538ffa2cc43c0902124a60102872c9a915f24392a9cc7fd140b262c502553187ee0fc40d99242a9f710ac1f89030a1df144c9cf808f29f540c687790312ae154b6611952b91da30aa82cd059182940be8178c9aaa2724ec4a086ff2a25549e6338c6f109631aaa77cc09086e30ca711d4e5182a4bd4a278e232ce9470e3fe94ef198e470c10e90d11166)) (q (ReplayFast.packedGroup 6 0x197474d8d452212483438c85f3263e493c944875708ed493e30c861f27e61d5c976875302725ad419383291e5d47fe3248013002a0044020803b0aa2137c99f4d459a8a1f628fbc0850112021c4af896527ae2aac4358cdea30b137c020803b230a19cc4058550a30b137c02080850112021c01d910910163fdc43585510a9e1ec43bc86790cc219ec2f58d5116ca44449de920d169a586c35b86d11f222eb411086eb22261fa46db517580da0aac97e50e591d2444283fc0150026004449e899b1b6a1ba4793d3bd148217ecbba4f1789ca4b5a2c5c3bf0039018e63d907f0be6298c2c587fd22ea018c872861c9b9b20242f9972129264682655c5cf0a0a5d4a5aec63f0c861c943908b9d216639fcac9458b98f641fc33185f329ca162c655877b133e37345ae84d9171132ae33185f31936202465595008b17323433185f329ca32147938f170662450c80d858b155603448aec61f0b423a82655d2db0efa1dfc26f8cab15553c5e5fe87e5182a08ccbb793110dd228dc9b98d032c3d162e33185f324ee450c2c58aaa80c731ec83f8663121a17cc5f186b729ca326c61f8c15077e45740248ae30c3e470c2d084e31ea63c5c37485d700c640d28aec7fd077e4396068838b22ba439402b93631e4a1924331867507760d028aec7830f0a2aaa872d5391ae20d1463d8b9920fd265e4cb8290a13f0f04b8a507f8e760d1e63094e5068d34be0dc8107017234ba731c6671cc5414e71080d9177141265258d8f127a5182816c32f262522feb7f88bf2791407e07c80f52f4e00f2318ce6b2f42226c3184fb98c7a06e4bc84b6988565c0a4c1c66307824c8c06b8a55026e04ec4c18b689e730f041978f39214e06b4bda4f9780921552794d0eb1cf603e49e54f19995e143c12487fb0ef247d439392bd2f2a0ce470390492ed53b264b08c1d06ce3c3457c899a9d7b1db43ba818b03c53abe9a9861c9c470ecc8044e0d8aba21fc4144d3d8bee136431080610f5d34765d58057178d2e5637a86eb182e015c6044b8d8be63a8430f84e10dcd2d762f98b850e66239c8a9903909b24c1498d4b558a8a2cc632b88fc9507427c57e4a75a52e28fa52ac5f30cfa4c8c90c940b2512168437349b78cea461245fc5f100e20cb23e7d02f00ae549a2c5c331002e03442fc858b0c3e187477485a10d4f01b4373458bae823ca2293c29907ad031e1ff8526807f17ec3fe858a8047326c3778c6e803b3abca9c91c32bbe00fc9698b5500961ff4011915d1dc245d43318eaf2fa254e48e18d71003a41cca27868926525cfc37486f51882305c5f28a831c45007601f91750cc64b4c3fe890912aa192475797d1000a54e48e18d71018e0d1c00e9478868f0d1c5f1401d8ffa35c4a9c80052fa23abc8ba8649121225549698663007e031c5aa804b00463b848e187cf0e92007457c89a90d3f23b43148bdb01ca303200ed02913361a7ca7785f52652007421b9153136e1e040af964e8d3f1a7c96586a68f9f470c3fe8d711546363c47695e2818f318c6188c072a42018e69e8b18807f008c9698b55009645d433187fd121225543248eaf2fa254e48e1832f27865f041249383085623843c08783051e036c0d388bf0fb61394a578f5120e629d401f947917222b4201fcc7d18ae31945988b0e80473abca9c91c32bbe23bc3fe8d71238654e400291752fa23abc484895525a62d543318b5d007e031c19790730c921f3c62c8c3117de008c6219521073201140e687f100c51f3e3fe8d7123863abc3e795e1187d1f3e47787fd1ae2470ca9c800522ea5f44757890912aa4b4c5aa866316ba00fc06390730c921f3c52a8749039a1afa52ac32f154e2a8c4ef89a91b1e24f42158ef11bde093c06d8b59163e030483f47cf865e2ffc71b8be518a60e640e6816d808a1d24031caa713be018c8168122818f1924a6f95df20e619245c680c71862301ca908d3d2595031e839869f201a0d043e789a90c4e139452a8af715fa28047aa86930d2a1d243a3858502da07340638bcc94ab5d1c76d887b280a1f523e7caa715f21d2476d86a7839a2f3234fcc3f17a2300c8728eec891b30d46058bd91d5a308201fd1750cc64b4c3fe890912aa192475797d12a72470c6b8803f091a21ec34f878329d60cc419792f120621394353893b15f23c344d48ad10f9e30d46058f4917b11f3e37a8626868f30fc1a38c148d4f40c463e8c41182e326c6318be5185a4034b5b469f96ba1a7c3c294808d3f17d45ae86a6891b17d45ae869f091a1a9e7d697948d3f17d4331801b0f0640443eb84b70a1a158434f831f29d60cc4a8b469f96ba198c0458253065e3e5c3099684807f470c5ae91750cc62d543fe803f2faa1234bc797d2891b1e14bc5848d01124cb201fd1c316aa45a42b085570bea2d748ba866325a61ff448489551d5e5f44a9c8d7110f6226444d888f007e1f3c2358a550182489435386cf0d3e383476447cf96aa45a42ab8b5d06625a1430987ce94ab198c3248d1d18fa310460b955f18c51f3e2fa8689066200744db936f2896454c21b8783172a1a74555884b14a900fe43d8b5522d2155c2fa8663065e5a140608ebd1e321f3c8a94005a38600141d4832f1f722d7480f978b29d600fa75ed47b1a3b198c3248ec115f22bdc57f89df158626acae18ebd1a3a31cc61b8bdb17ea) (ReplayFast.packedGroup 6 0x4d5a3a7c5a30c31019e4bf806688ef023c23843e58c8219b4954437f87520d5a1b8c64f1ca1024e30c861d0b463d0a033c4151256024c368806681271054494892b0b4a007c19880170126392403991bf01624c72049c06d031e3ba2033c415125224ac198902305ae3e4201dc33102c6564c2388e2c80630cc420a934f2501007e1988415125224ac1bf8dc910ee0614a6b821d2dd9005684684c10fb1004e0e686590e9d004601893d7002600540088041003e2d940c39111112e331c9024031830e4444018895f1c2100c60c39111287e3844008809300260054859801f16ca061c888837122260e6c01d8ad51b1e0104018887b0fb61fd441a403b86e2444c0c3911108ee0054009801111d6335ca699185151500c6743893b148a10ac21b803b1599007e00a801100262eb45668093006210ac8598d45169a007c9eb8433148a00ee9388388806300540088013030e44441b891131a8a2d341cd87e908ee007c9eb895f11fa2b546c787b3008200ec49e907f2212386c9de8b0f1482019c01884f107c900c63d9801f030e0044009801522220dc48898d45169a0e6c3f4847727ae257c47e8ad51b1e24f483f8e1b277a2c3c52080672212010401d803107cb0f945454031803e4f5c0c3911106e2444c6a28b4d07361fa423b895f11fa2b546c7893b111238ec00a8013002200c4512893d20fe386c9de8709161e29048848add1b723714ae3920c9c37442437480150022004c5d694c915993716022826e975b061c8888371222635145a6839b0fd211dc00f93d712be23f456a8cd1046638e2555c395046601921f2c6731b89007e0c39111002a004c0089205030e4444a1f8aab06e2444c0c391110fd211dc00a8013002235445a6839b11fa2b54668801f1f1e4d0c522401f95560dc4889818722221fa423b8d51169a0e6c47e8ad509f600540098011230a2a2c1f28057175a1ecc8598093159a0e249b4896f128e442499393bd26a6007a555caab1c2335145a64aab830e444400a8013002211d44b28e1b15561b6c8fb43719c220dc2782c7e71e0a1f12708cd4520710dc60498013002a00440208f8129a647845b290e5030e444423b8e111556461454587e711fa203457089ab15aa0dc49168f8129a6088c8728013002a00447e78f2727ae35145a6803b2166024c146828b077a0c449068489039a44246d79057277947863fd87790fb10dc612e8370a1cb35145a6825d030e444400a801300220e441b88acc9f03061c7c05039969a061c8888015002600444b28e1b26ce2aaa7e7c42b1e4e4f5c02b8d4504ba005400980111c222aac7e7837125c93f3e0088fcf1a3e216c0b18185148d3f3e009801106625c9c0b1806d08263f3a0a4c6ff0292189c25985629e4f3c9c81c505799a233da793cb4f26ce44225a7c187222235145a6895f08ee004c00a80110082024c5a7887b1e4e23a45559057072223f447587df29a61f6c8c28b650fce2a2a793cad51b1e061c88889311a8a2d344af8f272b46005400980112166024c58c893d159a49c42158388a08f0b4414550399c22411a5a7c187222250fc6a28f27030e44445a6895f08ee005400980110076024c81c8af915fe394c4d59057072210dc47e88eb0fbe534c1f282231b620a2c5a7920ca0af061c8888d45126200540098011159a0e94add88eb29a61054b685039830e44445a6895f12713c9e00a801300221ba437a86ef1e4d38460c390e49bbb33244964d45830e444400a8013002223a482b8aaa994b0cac40c8fb096e327c43144a49963e1bfc84d467f9bd24aca0c3c015002600446a28013002a0044020803b14922a2c33f9109102a40e45a69707245a4ef418f867926c615449eb847109b62dc452085f5030e38446528ddc9c2300540098011007642cc30b91e10d824832652c5f51d061874b12949496e30054009801114922a2c40a803b008219e42a884df0cfe442481c8b4d26c64f5c9de8b712e0e48b49658af913524c3c91d920c96e3004c00a8011008200ec5248a8b0cfe442440a9039169a5c1c91684770cf24d8c6a2855327ae4ef42eb843712c21bd4b57920d039a38449634a49802a004c008929729a6493c9068b712b3a29225b8d24f241a19f40088013002a35149de8041252e534c20c8b6509e25c1c9169039169a2dc49eb84772a7a4b5c5228abf13e24b145208ca509c25cba927c013002a0044020929729a610645b28d45277a5c1c916924f2df14a5e0088013002a23b4555925392fe4da2927c81716e24f5c81c8b4d2e0e48b4360910923ff262c33a83bf121d2dc600a8013002225cc5b8936915552dc602b8bad0022004c00a8d45277a40e45a69707245a11dc47694d310123c9433a867d22122dc490689670dd6394281cc0150026004482b90471ae22024a614dab902e36aa74dc6791e4135163318e9a8cff19fc6a2447788ee40e490683c12072483432480150026004401d90b3094540e60088013002a192423b8e9b277a010401d86530c9e44245458d45902a37120eec0d503ba04ca5bac6db0c3911de23b91110c92005400980111a8a2dd474dc5f320713516009801500223514906865d23fe2a2a6a2c0150026004474d8d450be6515c8ffc80b24093a6e36d943e9a8b19249444477a222192400980150022010401d90b3012647fc54594570cae))) (q (q (ReplayFast.packedGroup 6 0x21de4b78876a7e7034c9f94b4b8dbe2d2a9f9c3a706ad4fbe592892ca7af2b2c42b4877925224ac43b86dea79b21dc9054e7d9cfa5db29e5c9690fe62d5299fc71d267d4ef62e9831ea76b1bbcbac53a3850224729cac80f2d894dbe4ba8906a69f45b41aa4b918dea036c5c850958ef6216484a53438dd65c3299fc71f00214c7e51f8f0b23d10cfe19f8084a637173c0dc8010a62b006c3c2908ca627259c32793b4a0e3048409180a70189225644988950021402e2ff8b269ef306b40d5838888ef023423b4d0586620fda29dcd051e21091e47088410b9a211201dc3310076091c1f2c781173100ee29d8331011e0ac4ac983f108b60c345ce803b06b60d5c721866307c9390e47085fd0bf632ae42088470b3215e21f2c08f0662450c4738643044e22943c38f7900e215e4838403b8662564c15883f108b62e74230808b0162060401d85f30cc6406c694870f228652e2123c331048e0d541ab8aa907e20fdc0d98cab0021091e29d83310752390c55482b306b617fc4738787010a560c05883f3201600440dd83e5048d402e04684710e56419c48186409c870fc41fb92bb03662e74008872b114e419c48186410c8a23842e48846995702c40c081630be6198c3908ec51c8514ee198900b08120eec554835707e21aac1fb8449089600440588181173a058c2f986630c8614ec65545ff8bfe17f40425305929625347c181bb00214bd647092e5a4ee0d3c30e92d58b42187a922c45b2489128e33e83c109454b1e28897a326e54afe33e8d2aa57b0234047846e9f873f0c02552bb87ee0fc40d98470a56335d496252ad95f24b2a94cc46308c2004294bc72d0021033e06780849ea348642088331173a239c35a83f7107a3d4267dd2ad19f60212938cc8f1882305c5ff8f8f1859493e19783a924fa022c0db82551de102be93a832f29a23efc93e80af2b0652fc906c4d90f593efe3bc8e450f56168c93941e59f7e07928e9c2b32be946ce4c8966ca2eb116422b8d44a23725e48d9504789224efa4c0c5f90bee021447084df1301084e10990472af540f62818fcb89a2152a7b3c6431f7218fa770d54718be2f843298c4e960b19243bc8e970fea5ce40398b05280232d480a4b058fea17e42fb85f3160a021462f8be1043a194c72284df189d36fe97693a29b0b1eac3d4822509c201ca65ac0d90dba1872582c5f90bee17cc0429547043a446a452c2e1044d20c6bd1979081131fec04447d3988e1bbc62946d7990e31cc3778c668d5711341f84603889a0042300cc9918be2924636450d8c061804042424783763d9a044c7792625021e044828d0b46169412383b7010e090c10a88011b09091e06885f90c41021e0438089051a168c2cc83b7010a1e0c2fb88b50d56035c1a9804b10022c12043c089076e0d5c1aa80d1042a02144008246810b02140434247876e02241aa821506ae03448ea828d0b4616942cc87830bee22d42648619009614349f6824700220edc00e96290d0d0a361db905f26fe4fba044c3b711c60ccc19a88012f2a0a346a8808909b2168c8e992bb01ae0d2c36b408990020cd419988e32f2a23941db832b011216642d288b50c42035c1a5977e81133544400828d1d120cac8e983350666238cbca88e5076e4dfc95d807301ae3b840258503116a1f54bdf88b30fa5021e044808700211f4e25681ad2c7918ee64c8be118da304c6148c5f0dfe3f2c813428d8c760d2c19988e501b2035c0688781076e5e5436b828d00e60c94148804b0a0622d441887d48daf168c2688073009636fa146c781114a23942cc903d099222d43e9804b051918ee3c088010dae229498a863a8d570edc1ab86ab00c2168c31046d791ca17e42fb957f042a5e5231dc6ab111e40f20a6c6230c4217cc3434041a41a519444788010082235c19388d50f02210441f859300e644243ea8ba92dd64b52020c801111e1e04a32885b108220fc65a91090faa5e3c12184bf008200440a686d700e22ea419f88e7279a18ec28946d79002519442d8781111e210441f91090faa090c65a978f0022053403991752e0251820a6c4bf00821e04037806d029a4b545d4979b0dae5d34357833f1fe118ee31d9460a45b0544359520d90b258aa902c40b089a12a28fbc249100244224cbc8170cfa2cfc0258997051d444e44d9112a34b45f432351858dfe31ba889c8990021444632f863e8a7714ec2ba87210bf61ab40c287812d1544263c091a4a1cb309461c8c0f1d5a2f72859c3a7214d11eea418daf0e321b74081847aa0ff19cc88041258cbe25e46d787190ee206ac0925057912e39ea81cc9790e322542811cd9119ad1d163a290909f9f039467b8eff163d3e0643584d69ecb07d41294f2781b636ba78cc0d71dc719dc5ba4e51961e35d458f4e4991d230fa70dd0a51a0a2aaa708c8eb186d346e4358f6499e70e94b1d8f91148d083e6208057186507a61de80471026088c10792752d96391419a84d32f2906be02390b501f633cc0d781e8995f1c9c78c8249195e346c0db83850a1e4fea5d6d41d16cb1cb43958bac969b4ca4b2d4acd806a00dc1b58b5a85ef24e417b893c93430f0c4d04a8b8c9a1d22522c6ff28911d964078b4709be29e493585550eca452431188e11dc529062338010944b316461b970f184525fe174894d0ba6253a41acf910c1a) (ReplayFast.packedGroup 6 0x308c929952aa1832b046818a3b15f60db48609028ad77494c61556b9ad825caa9d4c67d121916f62de82ef137145f6a1f835a9ceb17fc74a90b5048a45f258ec32b12f6115470a8e75163a06ac9d44e7588aa0eac2524d45865617bc40c8ca511be216c43588731c4239d48d981df0ba64374254830d1a895ade78c9345a68a5ad610e81669cc71c6c07c8e629f3b10ec7ce56a18df600bc3a452ab8df64aaab4ed33f129d557e7ac8801112e35cc4bf955f0e324cfcb1c809f1e361e0c3ed85ef273d5a5e3c187852b055a464328d84a86f198496d4999810e46f2293c009133226f4a1b8526ad1f19dc30e86a301951d5e27286e91d310c6e36c92ed0eaa1d5c18d50b58cd642d2b45c7c9049e5a060b388e6a80b1faca02473787321cdaa2dc35f28b50d06806834096bb17ec5ae4b0392c22c0ab2fc9312e8d5636312958c9e9f193c7a74a8392c22a0aab1c0d12ac546962ff91a4969b17d45a653138d824c4a782c6511e092d564b48b54aa170d7ca8553cba87e5a02835c5fd20d5386e3f48e1a9d8f09749e5430192c23b1a0b0c30102c155ae19c974ea9e30564bd44b438c9e2d0a8e2d53923894fce2ff956aa48b1434a78523b8666597a2fcc5f52475128e2fc84a2994f0ccc65350b3865e4fca809c5ff20253d2e7a5833e9b370cdc9224cc3865e42ca351c5f71b3517e6351850c8677330c06841678bee0cea068c33902cd0216068808482a7054c042415982b20212080c1010109032606480848197032c042415f82be021205ec0bd010902de05b8084816702cc042433b8bf20212058c0b10109059e19d8084814b029404240198032059a0b1c01902c505a600c8168821300640844017802e058ab42c01702d1041600b8104820f005c083410d802e0432b3ecbfd1a923142b3acbe317fa39c4628567192f21dcab36c217050e0a24409804aa3f7023c045831f23f559a606a86dd09be188ab33cc6f18f61bac6305665867e267a5b8c6ff16e1598ebd28c9aa0d741ac31f4bad975a5c740c3505592ee41544a5894f114e11640c3559998f630fc0e68be29e833d0461f558dab3256343148ce901ca2f4a806d00d17a22fac1c98c02acc330846058c3517b25c3462b565f843a081a5c2cb8520360212b2dc6ff180e10dc618565197e61bbc5f8564f993630ac60a8c6117fa530c5f15579aaf2306a5c0cb810f2202120aac155010958fe93a80cf06ad58f630b977b265153a602b959323a653a219fc33d067d00c60c78f910da203441698030ab67107c0438928a5171634945556791c60e14100927ca4b3021c0e8523b81aa1b4c30e44a38bee1b8c7c888692ace0aa41238578866b035c1e0867d009a4c8c7a284a303564964338810d24760cd427091d52d620d62338c5f30ce23c7a92cc4a3078219f47a281ab24b2502c086551181ae5442a6cc0fb23414e860fa825693072bdc49e47678cfa242a07ac0f5274119c61e086712512260c3b38f44a58f56cc3e380f50c853d9e96394d90a1e3d9ab1cc1bb2f3158ce06b87b4ac5f015c6299219009658ac02b921917ca323c60b88092d9a24345ff8e611c51583633c8d14a94f1ecc02b95ab24a65834a53562ba4a651eab14d0f718e9588e33a88171a9943de87b8c7cac3f205c1e28b37131a0cac33c8997011e5bfab07c1cb0e99583602b858b24a6580ea6595f591da56aaaf9c66314c557c67e38ec30dd213949b94f7191c63dc4ad955ed8f061ab489d94af2bbb444c3ed4b9598162e5460355cf8bce154aaddc8e327db0ccc9f651dd8c82477409955b38f061e140424ca7877e329aad1c50f202122b64a78de3115a565623180109e9f1d347a78eecab230c2412c558b8e32252aac2c5150b86023475e4d098e563422721c5ff055e390a454c8a711520042a42d4850a223b3a7e1c8112dc25b341df8fc2aaf71bbc7e353ed865e0cd49f691daa68f15749a35579979e196461054a589e2529283cc01101ee114c83c53c78c7e190c9e381b925ee187aab8c66300a955a65f68bef19d22fda9fbc44119ed37ce046808b115d343e6f98d0f1e9a290205fc0bf0109343e9fb933f1a1d557e4a681bb1295556e008831f113e3462aa3c4590951546eb6e952081fb06ec4a6403d81fa00f2a8bc8731f2154061df8356a32f465c63354f586160bf446b4b0b92ee2c2aa76c331082a01ac1fb80b1030200c2815c1e1132212b266ec08b19b934be405973c89570cbc22a83811a5e4cfc4a89399113a40ac12a81d903ea12aca3f88c10db21dca697ce15154250b438c875d0eae34ba14acf4d0529128646c84a111a9537e5fc884b17e953769de894ca85b0c8ca1642959c12537414a54d38dfe452a87fc6db2c1d41be306892c93db21849f7826893d7107c4cec989125d0a5638e801082970f641eb90ff029627ac4f68009052a2672541ca8322953dee833906f1ef60042a61c0e507263bb477f90909a73139469c54bf8cd24dba88bc0d3222d52f62878f6ca4d349a434a4d3990f634e2a5cc1bb063d522e072930f072608cc80b548381ca405c987548185b20cb2a2bc4e52a790be6118831305f1147e3bc851ea8973c343d15449865a2362a1fc333066a0212a0ec89d002150162168f8f2a7a28cc51b8f0d13fe340c84e83d72dce1bc414d8f84a7f71adc34a487790ee10942138dc91695)) (q (ReplayFast.packedGroup 6 0x147495f91e52ae248d427883bb10921f7c40b87bf29be08a41199059243a3bc295fc98d21064afc40b83349bd7244447497c92ae248d459b8ce923c92cde48888e92f9237ac59b970e9bd7244447497c91bd640bc37a9571246937ae48888e92f92015ca93949d2e1e1bac6f59234a93b244447497c9166f23b459b52978e564a5a8d7c991065617bc8d751e5915a5c4a88fd2ed199527de2f495fe915b244447497c90ffa22b444b902f223e25644ad970f13ee572288fc91111d25f2488f8b3b2b91447e456887b1222225c81788e92f925cbc82c843712762bfc4d5801d2a720e2c1e0970f1232447cb8048ad922223a4be4972f20b222b481791e512aa26344c595c91dee5c3cba09701039a0e3ca4e952725962bfc4d589190909527648888e92f921ff48f2898b2e1e2634ae488ad205e5cbc82c97412e021b0491a85f32b460e3c0e68ef712aa50fc48c8485149e516c7869309293a036c042974582be02faba0c91111d25f24b8ec7fd260b0f049d451e5915a5d048f2891111d25f2433e8dd6a3cb2444817970f11d25f243fe972f20b25c046b88d592b921b0456848ad922223a4be487fd109225cc46a88ad180236548f29700915b25cc45685c52609479648888e92f921ff4b978d7123ca5c72ba0c91111d254e4be4573f92f25cf67c1933f1295116638f8458a88f10aca238b1eae6f3b3c080837d0f061f72b9ac7170e360042b99c80104921f6a85cc0db01f642e4b80572f922249fca3850f3a226027c3ed4fa78bea43ca29ec24926620cec3ff8fa7270606dc008911305fe5dcc066853d11b157fe4bd95feae5b1c943908010ae3f235c7fe88aeae3b356491a571398fe212c64453fd8a32023c44e93fca3cb494c82c95392e1e392cae44d9d9e1e367259dc7fd1ae12cde59b87fd13ed2cde969970118fe2444700867520b22cdca6f91e5077648d459d8e6118994b4e47789112f920f0448897c925a624443b393a92e2a25544b9898d0fbe205c8179491266547be1dc937f01a647bc2534b1b9322444c58d971288b311649cc571b93221c5c38d9713a226004419188d681eb32cc321863f01f203d44184cb391c232cc2ff501f8a1e144480f570fae1e31caafcc6250dea5c3ca21448fa6fe123cafc4925924a51c2b87c84b18ed48463409210a46b31744258c58924b5c3c49292352e260cd2626cc4d10963122719c32f1c655c4e4c69082ae1f24941c5971317fa5c3c61f5713924a0e2ca6f88ed186e5c3e1cd838d2f924164b83d715292301346b5508194ea31626b5c0d70cfa420c991898b0f692496a4894df2e020e64ae4970720b25244b8094df073e5f241c58849131a35ac6a390810fbe2054324921d1de237bc11480db2e1e212c3318c8918ba2494626570fa922537cb80839f2f925c1c82c898d1ad62054624838b210231fc424921d1bde036c77882291a8e19243ef8663124a316290ec45108a600444c68d47065e4872a48d70720b20e2c4248bfd17c60e641cf8c3f2f920cbc4c68e032e1e4f44229921d83ca5c4c75d921d28fe123c2f286130c2a52442d35713844e3aac6a98663020d07964c6832f08360ca475b8e0103c95c3eb83905917fa2f8c1cf97c91bde036c7788229073230fc4c68ef3102a314470186490fbe0e2c00e8c8d0cc624946305707ae0e2ff41c98be2ae0f537c1c9970197be212c5ed56fd93224dfc25384a503be0ca403956f9a67e2542b7bc8970fea43444bd96ef8e2653d47b256ebadd606c400b56ebab5e06c40b1554783b2551ab73c21906b5028e3a387490b1e028a362c5a109c516e636288870b715b8681f8380ad771fec07955798e0a10ec49e49a183c226444d049f78cea27daa96c3b525a554ae4c68e269803300492991c32a5949fe1d4801ca2930ea419783811aa606dc94950c1865e5d147e0c8e71f6b1e0c0424ec9836e041a612d0210109200e33c88028d071a0c6cb4c01aa5630048518c249d4f203c6904c25aa5630946e6c6751a9b20246a64c2598323004a958c212d7630941d4832f101238bc77989732dc1309e0809432984b3084b5d8c011f6a54ac041867914f2137c4078bcf009215542a881cd0bae170c9b19721119230b409a8d2111c21dfc951914920261adc60dc6e9271930066008fb517d254ac6128809184e25cc9b18f251ab2306c33e8fc11839309eb7389551f6a2fa460096e7131a30641c6898b184240c4616952b101230941198dcd0cf22d1c26f926b2e4215447648c2709ca43047264dcd9f6a2fa460096e7131a30641c6898b184240c46168c25046654ac60d83352af21fac5e78ec9008a073433190c124fe373406d8ea706d95b9ea958809184a3ed45f48c011ab229e460e8c1b066a3f067308bce9f6b0efc7e0952b102230945a38c1b1f6a25546ed8c1d12e626344c58c2d20622c546104fb59f6a54aa7e0d52b1022309471183b326e25d84ace86750cc6306c4aa804b1842307427896c5185a1bd4b7088e301a213643d48859184e3f1c57c8f0911963f0472656e18cea30843318c1d185a1bd46128c1b09e21924a9596dd184e21643bd87a90c0e239ab6ecfc715f226a4784862d16463932b6dd02d29c249d4b6ac77d01095b4e35d8ab6ad8b25cc59f56bfa342187a55bc6eb156e4c9a467d001119e41f2b5dc9672d753a961048ea4aa57) (q (ReplayFast.packedGroup 6 0x49dc8eb815729d20fca516c5a30b2a52445e28a2ca3af0cc41af927700e6475ca2982a717a22fac80694fb01ca5282a48c4db09c230bcafd8c36a7df17d4b12943d27dd507e2fa975f205224f4b8b842b2c4a4fbe2b7885d0d9e1accaeb815e9c930e2c1e093f717a10dfe197837e9bef392461f8df711d230f26fbc7790ef630ec4708d3d06b237dc1df83c107525f14331861f0f2e241c4aa93ef1e4a31029f7cc390752300c61783bf17d61fac1e0887d214a340c57d940925ea198cbe24e49832201846c28e49101230f269ec8e31a7a50fa6a4cd4924373e44212921a9a934d146a492339b92036421386210f4e13648be4d49a4663b7c9b787af06a624b2591ce71164635229b7c77f2da948ce9a28edf0c41486e3728f911b92089490d835b11c650fc90ec4d90f5d486e7c882250dca372430b921aa25b007c198912d1f22247c11293ef06b6486e3d7967b2da944b64358a46a1034cfc2364e75ad4a4b2a109c243042519a62f98669225a190c38d8e35a5ee5a64271861e931f55ac73a41ab8cea3534a9c81aa92eb01cc976876d0b3618620d5c9750cea242c1df936f1c06263c90d8e35246606ac929889f113a22e499f80110eea06b4840921ca46b30fc60a8c8d17fa14ec7c74417861a105a71ac9750cea48cca5f8719113e227445c80110eea06b471a523392ea562c90d89750cea242c1df8e03131e5cf40d592332a72494cb4452338f66494c90ec8ed2e09486e33a881526dd47964a5967f267d47361c5890a9a9f07640084d3188ca119ca0e41ab92ea19d448583bf17ea380c6068d3117b6263c6a787cb18fe312473081ab18b142064ba95d52d39416634783d89c0331346f58e012f5e351c74d8e5f0fbe1ff43318fcb205f23b47f1cc7f2b563124643908118e53f2e3fe898d075e3374be3921b134a174c3984ef798c6323c3ef8ef11bde08a406d91d09ccf2274236d595129d06ae33a8f2526c654e44c589251b5e1c64b4193730a2a5a6423681ab207222e43ba490f931619d44874deb915a31364768c0c966f21f453a48ad8cfa0ed46a3890d2e2a205ca48416d922223a4be48deb02da313448888e92f9222b49b1902e915b244447497c9166e572445690591dee0e3c733898b2e1e073448c8b372b92256c8f28a53246522b60b68c4d122223a4be48815115a192471748ad82da313448888e92f92205433c8e2f122223a4be4816d189a4d8c8178e6713165c3c0878b372b9207347e588ad0dde549c37486792ea922b60b68c4d122223a4be486792e1e2cdcae49363205e256c45689170e9122b659b95c912b605b4626891111d25f2440a88ad1546363c717975e9f97244447497c902da31349b18e6713165c3c59b95c9205e48d436090591ee7205433c8e2e9ccf244447497c902da313433c8e669e731c0407186289b330ef4b194d6b88763f8a5d6c5011f95212e38b91cc8eaf1c6c7b9416d922205b4a3847238b424a5217ac7bf05ea1eea142c3a723a905b614292350cc6298c28e8285246a24443e7952702da35ac39185f3115a1adc35d8ea124c65c3ca3691a1283e44b2391d233115a147468994df122205b482c87cf2a4e0a1491a8b372b9247946cc884b16ee2eccbc1902f124a30043918f8f080254f47868757213924964b995d51a122eb20b6c92502d93cd603785ed0b4246ea492c2850cc648d20b6c9110f9e549c14292350a3a2cdcae488ad065e0ea47018a6312aa25cc4c594df124a0134689902f2e1e3ce437786bb2e02073432c816c8f9f0a1491a8b372b92212448880570bf640bc331895b1e6a5c3c3e795f324c6187ca6f89250d6e4ca4060921d25a60ea448596532e02073432c80450246277c5278aa71da61d2460086e91ed64e049b984c301094b4e3318e2ea43b22b414292350a3a57cc6898b371222015c81790b991da5e0a3e7c849050a48d44568f351222015c8178b372b92256c3e790b91dee580c49d50b98cc621247478e2e9e6b362474796a28f9f2be43e789df050a48d445686630a3a2cdcae489112e1e08f4a6f89251e6a53648d097010cb242e279ac911166e0a1491a866315f21f3c11e892529be5c3c4ef85fb2b92187c06096532e02073432c8e308f9f0a1491a95f3166e244402b902f1dee41647848f0d23ca0a1491a86630bf6537c492823325ae3cd41b64285966e57248f2891109e20a1482c87cf2a4e015c8178ef7243a2be478492d729be588cb8786c1294e5c04afd92d2a43b2cdcae4891100ae40bc4ad88491db624f4b87921d2d4619d474789068f9f2444142905923ca1f3ca6f8e611bd75c046b5c8ed25a51f3e3e7970f12220a1482c91e509e25b24b808f9b13522be46b58b372b923bdc4ad8b0e8f9f2444142905923ca13c459b95c90c96259c3e78029151226a46818af925ae2c64a6f8d6bac2240ba142d1e50a3a2cdcae489111bd60ea46ff970f12ce5274a9396d3039a5c046b58285009952764888dff2e1e1f3c59b95c912ce0ea41978deb23ca13c402b902f2dba48ce4768c808f9f1bd437587cea43b24444b9898b2bf240ba6f5c64b0ca65c3cb80898b21052cde48888e92f920eec59b8c4d0cf248ca59bc91111d25f24ab892350a3a4afcb808653122223a4be483bb166e244c4568deb151226a46818af9243a178c81796031271487648888e92f92) (ReplayFast.packedGroup 6 0x43d49e688610f525b042ca8f912c35585e4758bbea84b50945d355ff91da5ddaafcc4d10c3d554e06b8b8ea8f30144029807500ee01e4027928591d65dda23fc47f0a59461e64d94cb230d482e3bd920aa0570cbc942428da87e0a3272cc3b9205538a615583f6847f1dec42c823f1a4136ae03992ed1cb103fe6438dcd01fd265eaa980ff81fe298c07f858b0cf219f402580ff1c520f144c6832b1b56587c185899690232044b6d4e29a4a6326c07f88171c5237eca3c4e2981fe19e433e83bf18fa19247148c531ea22f9462081cd191e5b4cb178c70ab4f387c43795a6abb3132c31155c990b2529aacac84910a21eac3bd8c90ab1756bc32354e982ce4e72a6dc101017d529e3bd972aa8f725e444f969c997b2e0c5a08cbca8db25344a58457267d116622c8b1a99c31dec6705283901a4a0a799c84305263ccc1eb5341af4658e2804c3c52011491627896dca45b2f1c0d58baea24f015c5b750418bfe43b2269c4d32081400633c80589bf70eccb6d4ceb82be0fda532d41906ba0184b954a358c2e184469e4a0d8a1a491486586b294071fd40794737a87e239a2d6cf5314be06e408244f9865e51da20cc1670cc2502c8ad861f1712012404280730a02106211fc7f901e507be9a2921b146906769a284df243605de310936f01b237246fd892e82eb05d49a0900082eb33ac493405d8a1a06440c6922d0aee02fa012c7f311fa2b844d58ad51b1e2b746f480451cde05d42df805d00b605dc49d893d033a1cdc8b88ad519a22b746f480450fe6017402d8319197626e43a1807d04de393c1398a0314f6299450681ef0f7216b4012823f099a4fdc27c41778fe623f456e8de9008a11142198443224e0c645018e4f04e607bc475802482eb05d40bb8122a5cb032c30f4f9980361e24a534f3f81a2239a77bc437161d372e49c8dcb127538deb0b888908723e626e5d65b29dd2bce5d0808f1ca914de29b813283cb203c6e540ff83ca58ac407867909be2d1c07f926b1c3e155457985eb22d9381627285509677033c30e4893867e239a2a6c32f2f2650fa01dc5f325ca00ea247c66d1a2910662ce854c83cb2ffc629841928da2f94a3d83bb29b638dc59d8c8f29d207945338d331c0a08a46a98ef12292114c08393ca83cb2ffc6299553083251b4a3d94db1c6e2f9459d8c8f29d20cbc63e83bb278a0d7c63184f1008a192c296852b0bae132c929898d1e7e5ebc64d8ef71c024f442298fed1126123c0f2837f00e6184c2b485a6a9b72f9462991c3191e1fac85194e8a8f751b45f2955318fa314c20c8c630c962ffc62081cd24a6326ca72962b2386323c3f596d329d231c41d485f501fe202470f80af1b0a08943cf936f2bb13cfe79f8d4729d2323aa36c8ad06693dde26c96649ea3494ca72467181ae34f220cc04d0ce21062093c12723411066331841924a63ddca3d4b8d839a0e6409044198be6198cb1584190c3e2e249b788092ed110667a88419171a51b47504f51a38658aa5c6d62b09c2136420c8bff17ca305c1c985f30cc6554c30b925329b6326c483898d238603fc647851523422e3403996d70b9e3d4220cd62b0be6198c321937303724bdc30f84e11d420414b4c80b717fe2f9460b83932aa6494ca6d84191936241c647898d2dae03fc93b963d171938d62f9866326e6190c0dc8e34aaa7494c33a8d4d28f5549e065861ca9d3318c3298c63182e0394278823323a148160ec9204a9b30cc480d94d9170a0acc8319591040d537e0d98016a9b30cc43c492f5010a0d6a673c331170a0acc67391d2a97f0cdca7554a7908221142e68578a9430fc422e845b0021527603885a52ed9524607180df1979500623194f0a4ab500492a5453811e022c18f97b2a80319e4a0084df02ce07d4722541f876a4ea2991c7792379475e47187850f06021440e47238be6198c75087230c3d093647085ff0faa1f5c288824c93e727cc51c43718dd60dc28e2c66326de187c3cf835aa36f036c09e80be9f3b3e746ba92b6a3371e0c3c28084a317194ca6150af954e2be48575167a3162c7a857c6ef0cb2258418a8dcf1b0242ba007c0e3001d41461e0867d264658ca724d36f0f2e187a67dd0c126691aa619b92b90bea3dac8a28cfb02be366c35991e30022459c35440418f1a23bc82887e10082323a6e7d579137248bc8cd4d3d96ba08946f8861f06ae1364a1f4b5d86b234f41ae4a7391d223ac61f8d49186d083e37586f5041d22f637e870113790dde52f85090aa60ddc45e87da945b19e451692d1180528b633c8c3900ae31042fa835f14e62be47868f09145a30c490c8e41201a2fac119950b18020cc44738815121a4bd45ae84e51c9a30eca49803a94e7494c02b8c41283e2554a878dcf2aa61c448e24a2d80ae31044d48a2d2d4630d437a8e4914e62f443278eec945b26a402b8c41145a1b1c3688c35187e1bd472484df2bc1392661c8c2f20ba48645e84a2d935230e402b8c410bea46dc5e88a2d0dd21bd461a8e49185e13c47cd4e499316554a516c9a923ae3c24786835f0bea015c6208bd101ca417461784db0cf21344039861d287e02145168219183239249fb918106aa49cc806822905b63a3c144505d89e2194c82e51d78bea015c62080d90da618744db86490cfa19e461a8bd12d3e30ba516c33106be17d402b8c41145a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x7541358b9311d22f0cb5b8223171e2a6c072936f01b23c146e481d1176d329608c8b9704d62e4c04b809b194a263c47488eb1e9e2f0c5d98b8f268a088c06b8a9a994b09ac5c988e911d64d4c5e18bb304462a6c9b78f809537486c31084e109b247248be4a0b80f201dc03a8053009e01449428d45175e282c54d8bb704d62e4c3bc91e11ad213945d3864d131e3a8cac34a9b9b8e282e6ec8baf15362f1c4aa826b1726282c40c85ef1e364cfc65291af0656227400881d92a8e01843b94dd992d2258c7498b9e9b8f2d3c5cf8d45175e371c5e388e911d62f0c5d9896d0339371e08c8b9703aa23bc03c807700ea014c0278051086e58845258d8f259639e45d58bbb047e4a126a2c8e91a8a2f0a6d1c9792e7e3e0c44e90809a8b09ac5c988eb0db619cc5d98d1b93024402667d36f0c412dd6409822306aa238c6e3943e969f09ac5c988e911d62f0c5d9841f102650d411184df15d34dbc3d64a9b92aa09ac5c9895d12be255c5d78b9f178646bc6a288711b49282eb3d8b9e8f731ee41b349ed82a601ca4f5c86b2c7906be4b1895d17862f1c4358a0a823304641358b9311d654441118bb2823309ac5c988eb1766212c0ea8b8f012e025408c826b172623ac5d994e10182048c4f08db9074a01e403b807500a6013c04d8051174606bc6578b390fce14bc47484cb26de346c5e1498f8dd61bd468e484b874a204cb6d41af971e09ac5c9807900ee01d4029804f00a206bc9e193bb036e4a4c083958329c24a120d7cba3023207541358b93012a01e403b807500a6025c027805116721f9c9c38a7113ca048c47580c129c22eca08cc32f04d62e4c1d281d5012a025c32481af171e196c32e8655175e2e8c5d393530eae212c0089093274a0914232842b27a2368c5e38b9f01b6257cb108a4f13be04640608eaf16ea0d649818356835f0cbc1358b93035e2e9c3268baf0dbf440c4f641af8c9209ac5c983a5131e55ac5d785ff284a195c0d78ba283ab07545cf8391172e0e2c1358b9311d62ecc229c80d2db507561358b9303aa58f44bd841f199e2ba20eac26b17260e2c36f81d5171e0e5c5cb963d065652dc20f89871bb212b42298a9a83ab07545cb88e91786035ca5b41d5978e1b7c5d789eb04d62e4c078838b06be3adc9bf963d0656261c6ec84ad298e076c0ea85f1169e38849104eb7978e1b7c5d789eb06be09ac5c9832b071623a45e1841f130e21c425284ad2c96531c0ea859d24422d3a72cc26b17261f7c3f687e717662edc70f932293d709ac5c9807900ee01d4029804f00a23ebc94246df84d62e4c36f8b97072e0e445c78b9f0656396420f963c8dbf439c5c7839d173e09ac5c9963d13220cac688841f043e3adc36f81df1c4227aa873c26b17260cbc87391039b6208540b350e784d62e4c19789ed81ae36c410f939c84d709ac5df89ed07362e7c4748e939aa22f0a739cb8f11d623a45d996b7178527b61358bbf2c7a596c4f6807500ee014403c804f00a644bc59c826b177e1fa44ae8e731bd22b7447588fd17661924326865726a6486c8814e7393da09ac5df895d00ea01dc0288079009e014c8978b390fd2026404a827321ce08cc1048b971a222e7c7399689082a292c5cd8d8f086623ac1808d6317662eacae48bba9ce701d403b805100f2013c029912f1672026404a826b177e1fa41398233172e0cbc873820913da257404b835506b60e9c0608b8f0cb639cc47e4d11865e107ca3b49ed978e27b4a018bc293db09acb1944ab874612ac704933f03c250b203fc32f00fd09a63bd885904d227b4688883e84d75b541358b9f1baa5b22135c25d08ea09ac1c58399071a2e3cb838b9684d748b403a807700a201e40278053225e2ce412e826b2dd258841fd840108562e6c1988e93172e10dc5e38925035625cc4a7894d1fe24ef2749c3311d763bc40fa8255011e0c0ca50426ba45a01d403b805100f2013c029912f1672026404a8a4f1496284c6c792550fbe1fac3f28ba3176619e47928bc71d2638bc1048b97046609aa749c07500ee014403c804f00a644bc59c825d212a2cf4aa98e93172d554e1d480aea4ab284c4ef807500ee014403c804f00a644bc59c8099012a025c8738273041208a41198b97065e0ea46a9835901b6030408c9552a25f44bcb4f912f24aa50fc47588e917662f0cb0bc4d903dd44beb17962b178644bc92a833117360cbc5cb962f2c562f0c9298bbf2dae2554b0b8099012e10b42448a4f1ca659fc47e570189a21862b17d62f2c664da45e156d7a4aa09743ef87f30a9a2e8ab0bd2552c2e2efc1c5801cac2f0e541978b96a4ab0144029807500ee01e402792552eee585c028805300ea01dc03c804f24aa5ddc47696d4a4ab49548e18bbea7bf25544af895d12ae2e7c5d78bc30db621ac9ef52558ef223a45e1934511cd200e3fc880324aa22cc88e56d5a4a62f0ab64c05100a601d403b8079009e57fa916c96712b648b2b52d253177d58be929962ead3f5c745df568987f6107cb748b9eacf72594b3d8bc2acff01e403b807500a6013c0288b05250959ee4b4965ba6ce2ebab15d62b2c65594e26d8622a84b195c32d864d174650945c7563d91d22f0ab19c8e9177d58be5e1962b80f201dc03a8053009e01448e195fe9feb3fd4b75562590b24f363c0888f108143d690d8a4690c3) (ReplayFast.packedGroup 6 0x3fc11f8b6f006e00d401c86ff0c5e2a246818e4d16fe21dc5c187e70fc22d9c5bb877b10b23be243bd253170e23b411f8b6f006a00e437f862f1512340c01b8e4d16fe03fc5bb877b10b23a9c5b397110fd62d5a07fc23f16de00dc01a803901fe2e0c2b18f1d0c5d158e37f86eb132e06ac5b940ffacd6194432a8b6716a609ac32481d50f1a137c07f828f835e4b6a11fc28f1706158c5b9864d2cd60a3c5c1856316e6193402b8b8b007200d437a862d11d62ddc01b8a891a0639345bf87e7047e2d9a40dc8e9170d158e2b186cb170d1b864f886268ac70a3c294c8e917050a3e0ea8a0500ae2e2c0ea803700722dcc37a828f15122a344d48d0314762a9c57c8e4d16fe494c5c3852912b22d4c4cd864f0856158c5ad97af16c6452c0e68c010e921adc354456380ae2e2c01b803523024fbc60045298cfa507c5ad8d2b1db62d8a147c05717162dcc37a8035007218ba0eac1d517060a3c210cb7724a60f164768b86851f07544048b8283ab1f7c01b8035007247440ea826b91d62dda10bc0d708421b7c02383bd03ae50fc19787a1026d0756328880b16cd06be3bf877d25c903fe47086250f6619245bb91cb0f521eb40b3864916ee00dc01c8217009206bc5c18b2f10b2020c1c58b7f159a28dc6818e4d1e4a03fa0d7c6490c9a2dccb348e1e82332554af494751a862294688409b8a1a055405f4099865e09249e183a5277640fcb4b8356812f0acc1558159029e15b4039409581160234a5092ba80f3494c6364077a30a318203accc1172a24e2029ca770ac501464a7894b08c62274aad404f84d62e4c04c8bbf0232013c5d1881b121d013e43b8bab01322efc0ea81192d46132c4db80c10cea1b840d78bc3078a2e9c03a807700a201e40278053167209ac5c98095012e026c27886530a5229c44f2811b01ca2e5c71195fe823302645df81d510ee2eac0d78bc31a3a17d437083c5174e0a3c03a807700a201e40278053167209ac5c9809701362ebc4c7864f2b0e5d6408c8aa715462eec5358d8f15a621ecb0f8b9f0d8210cc5cb8b9b26e20cdc5d19387133e1f8cbbb48778dc206bc5e183c5174e0a3c03a807700a201e4027805303aa2ce404c8bbf04d62e4c04b809b10ee2ebc4c78f4f0d76193c5cb8ab726e22e8a487c099121e2efa43bc099177e21dc487c26b23fe2e4a43bc099177e09ac40b8b928dc32e3c04c8bbf04d62e4c2f1c3c9102e4ea21e2c26b172602645df83bf01322efc1358b930637205c6ed428f81322efcb6a8099177e09ac5c9922d173e0f1440b828f175e25642f18bc6851f02645df826b172648b45cf8817078a243a0eac26b172602642c58bbe835f0264b524119812e026c4c78ffb13350266028805300ea01dc03c804f250a27ac370831b173e06bc1358b93101a0a3c1148119172e075404c809712c62f1c43b842b0912293c7868f8d1b462e6a4b1c6e106362e7c1358b93101a04645cb807900ee01d4029804f00a2351452591bd2646363c3bd8b391cf22cf243bc97929ea5a72370c1af04d62e4c40689910656360cb1e847f90d6369487f431b92aa06bc1358b93101a0a3c08c8b9f12be25945e38bc310d61b84a7a8b4b2abe086c12d41af975e06bc18d8b9f08fe2f1c4748bc310d6486c66f447f851e08a408c8b9703aa35149668a4e86370c6c4c3963c86370c6cb1e43c391c217fc0fa87aa863709ac5c9880d10d648a4558826b17260cac5a796de835f09ac5c9880d12aa25a44ae8963173e2f1c5e181af065621acb558da519c90a3e5db828f12aa09ac5c994791bb22ebc18d8bc712be4f7c5cf832b1b050c6e14794791bb22ebc43b963c824b049430e428f84d62e4c147880100f201dc03a8053009e0144942828f08fe2e9c6528baf06362e3c335826b172603d42888e2b07861de44d0832b132258e4803911e8637282c5d1865d1c560a3c23f8ba7194a2ebc08c8b9703aa025404b809b26a6197c5d98add15aa2b7c6dc8d8f1cde048c09080c101b636bc3218dc70c822f1c27285110e36110429480111736132c18d8622976707541358b9313861f7c3f6808726462eca715c47f174e32945d78a0b174607545cf8e2b171e19749a9865f1ce6270c65a8e589ce7075404a809715be2b8473789ab0242351406d8daf178d38ae147847f194a2ebc5d3866b02322e5c9a98e2b086e10b45e38b9b0e325ecca064e2b8cd604645cb81d50132025c2448a4f14963c346c78dc701b60da26e3cdaf0c8238ac5e3428f994a2ebc5058ba3051e19747394d698bd200423dcc6d923290a3e03a807700a201e40278053167232945d78119172e2edc3dc8bc71b462e6c6b4842b085a0a3c5cf4d69994a2ebc3dc8bc714162e8c3f381d511fa2b844d59621173e0a3c88d91748f73282c5d187e7013602540ea88fd15ba36e42968ae113562b546688d8f02322e5c6a28b9f051e10ac3dc893a9a8b04645cb81d50132025c21b8488851f282c6528baf04d62e4c4d0832b00960edc1474bb780ea01dc0288079009e014c1358b93101a4a1223fca0b1746075403c807700ea014c02780510c4a194423f8b390fce49b4b20447f976e282c5d186510c4a075404a809b1a8a00543ef847f11f9005647080149a8b2edc470826b172613949b04bb780f201dc03a8053009e01449428a0b174632945d78119172e)) (q (ReplayFast.packedGroup 6 0x2f0e5fe895917e52efe072839306d9013e0278cbc90ab013c42a4033809e41da012c033009e009245ec033009e22f25ddc033009e5242051c033009e028a5dbc033009e373a5d9c04f006642ba293c033009e149a5d7c04f00664d1a2dec04f006616f2063c04f018d052e019804f02952eae019804f1f092e9e019804f28090526027803302912e8e019804f1b89065e019804f032d2e7e02791a6863300cc18c4b9b8066013cb13470b809e00cc385426f809e00cc1374b21809e2c825cbc033009e33525c9c033009e48ba09fc04f006604fa445c033009e222a203c04f080d2e3e019922289e7013c2794b8b809e00cc84341cf8066073a5c3c04f00664272004c033001126560198994970700cc0278cba937b00cc02789bc9373013c01989b88e8700cc0278742936b00cc02789b480fb00cc027807c80bf013c02f49b3809e26ca4d8c04f136126be02789ae96ff00cc0278e8496f7013c6804a2d841e28b25bbc8ed17b5083e61a820f18612dd678595fa96e730bc3608bd296df20245b5ce1f1b092d9e3f58a3e96c710243554b5f8c924a245b64b5baf5a42f45fa4b57978a165c7cc4b53913e40e25a7c8db24420cb25a5c1fb03ea006c1c28381036e4af4bcc93e50ffe144a59ec1b32d092ce61198bfc88cf0e142338380965f0e147648380959b2b3430c4ad3a5da45fa566cf3509c52ac637f94c28f6707ec0fa8a051ea21ecc5698acd15625f32569d25314092b367a88c8d15631ff46d04a7791da59da4f5c1b527791ece1998a051ea207ec3d981f5043a08545cc925326c601348288a7113d63d02538cd531de2119e233810694d7302c60189671417494c60a4a0592aa4da48f549ebabc2259cadb427da87e0cbc3ee95a3142e0a0c13e835c93a720642a549b7908e172c65549a18466323201cc97b1a1200e24c7d6eb0c8526263378f290a122b8c32187852cb925961dc867b01ae18ac4b28df926fe136c30f88e11a5e518a4b8c67b12cb18ac96e4529a87e239433d852890371ffc2a6462ba87e2394294c0d72bf109ae0f09210833b43743ba4033833a2e0c019881a81ff089451a87ae80732a840084037a87e58fa019c03316c603fc5bd826b006e00e488e89871d2e1fd46d281d5adbe24bc1948f90807321ac135403784d600cc5b189890db634ec13580ff16f600cc5b18e971b4900d606c8e20806706745c1881b007206745c1896516b60e4407f8b7b006e00cc01a88eb16ee1de47808ff704122d9c3f98e0e807314a45c38b5700722d4c0ce8b8312ca2d6c1c880ff16f600dc019803511d60dac5bb8a39160a4d141118e6f023e030454d4039833a2e0c40d81d51716015c5b7862b033a2e0c4b28b5b072200dc01a80391e3250445b98b6b202e50820eac0d712ca2d6c0ce8b83006e00d421b92c114723c344f88af912e22dcc9658b6f0a522e1ca0889fb16d619240ea4529833a14a24b8c19d01ae0ef431586771e3234f4a38462b833a2e0c4b28b5b072203fc5bd8035007223849a981670bea090c5b78acd147227c4315862f0ca21bfc5b38de5171525964b2819d170623ac5bb88e9268a2e1a4b2c19d170603fc5bd88eb1eba2dda4b1c337082a0a12135c19d04d62e0a1d5c3ab195d243e2848807196632fa255c9712b6503d640385090cde03d21e2c97d0955075601a80390c5a268c37a912717150676929819d078a2dda0cec0ff23862dea0bbc94d1296526c94b40ff82ee075407f8b6b006e00d46ac8ddf0fbe0e2cb098ac114760dac1d48b5a82ef075407f8b6b006600e45c188e911d64d4c5c38b7724360674a0a8b6716a61f9c32e9613157e16fc29584cb02ed21867048f4d252d1f8639595fc89bb1024198974b1bce4a5a134c3b12ad507560ea8b8304d2261c40d42898f5a1ec4471877f0efa387c067835a825b088c1db832b101a49d41488289084250d4ad08b752d4e012c09689d288430edc406822306560a4493a937f083a21b469287b10efa506426e80cb009509a60ea8b8308422e1c4758b7704d21f7c3f387e916ce369c5ab426996c607545c1826916b60e4401b80350072158e75987be84d310845c3896d08422e1c2b18b7710d609a487a8b5e84d307545c58b830fc22d5c3f4856316ee0cbc07f8b6b08422e1c5b1895500720f34219975b16fe1dec4cf88610bfe22dc10e82688fc310845c387e1130a2dca3f0c0ff16d6158c5bb8421170e088cad0890f16a610545af83fb29c203040ea87e116c62e0c01980350cb6047c4ef8a4f1dce25b45c5490fa9c20e94ab585ff019621de3be8dc08fc32d8c5c1838b073a0e6c5a98b572ad65384065877d1f01158e0ea88eb170510860ea8528847f4dbc30f41d5884207549298b8683ab07544b98b8a83ab07544c58b7283ab03fc5b581d516de17ec90c866316a608fc4808f74847f03fc5b58663006e00d401c8ddb1c5e0e2c1dd8b5b16c610dc1b68a371e1a340c5278e4d1da62dfc69f8c0083ab03fc5b58037006a198c4048ddb1c5e0e2c1dd8b5b16c610dc73a40ff90ee2e2c3f089730fc221dc5c580ff03aa2ddc3f1896283ab08fc5b7803500721f842b1862f151a28ec43b8b8b01fe07544878b570fd6258e9b18b66921f24241c5976115991f865c1881b01fe1f845bb87e916ae1f9c5b38877171607544b6886b124e44141108f9090ef) (ReplayFast.packedGroup 6 0x26ac47e87490e9a1214244868f07fa031c1ef8a2b14fa0a6410887f30bb903fe04d868911d603fc9b38cdf0dad03fe475892d083e291c47784932a7603fa512c67b0c45124e04d849311d624b420f8c37084e0fec4938955148e308c59a855719be321c8a589f515ee1a3c4ff8a0107ae0a4c5bf8c81108a299447088e30f0e021405f8a2528512c1e0e6839d1cae270a532c78910892896a1f80850c3a02fc324919d007a45cc512449391d624b420f83fb124e255452388ef027a27d407fccdf28c1026e4758557013603fc24980570bea1b44af386ad124e1acc1fd86e912aa04f45328c87148e107c4facc23186e54ec1ec89f522952996368892e940710cc79e492fac361384497449381fe026c475855718ce124c497d3452436188406c936f1b0a1ebc112835300e624bc46685a68927026c07f88eb18ce486c76f40ff813623ac07f8493231d250690d934524651d763d38620892721ac2fa85570da21acc09e86ad0dd244ec02b88eb166a321ca4f892110e621c471f8e21130a216c74088cb01263d0c61b856102ae31cc6408649184654ec8a58af915ee3c344d48e5313fe0f7c149882705320a6c2498c0d08d60e4471c930904520c3cb96801118b24ba42d4856701d212cc68e44938c920cbc1ad835707160e9447e88a516b649842998ece81ff23ac4aa949f231d026e47588e911de155c6428c6f00ae17d404d849301fe487c70f8561196a13643d38481a87e34b207fc8e911de124c4758c850aae03fc04d848110b2324c424805728ca1d7449d8af915ee2bfc4d48e53158626ac415829311d223bcae38be311d6321424085f520fe314432e873b10b2324c02b94651c3e21bc43680d90ac232d48ec84d90f4e161c615943f06b248fc95b8299052e0d6ca7c838b13720fec61f8cd714520844241475d90b2324c2ab875c8927155c07f809b090223a44758c8510b2324c477805728ca51bc249875d904e387c43680d90ac213643d3943f08e60d6c61583fb03060f5c35889ff0dd2260a249c8ef00ae5194a3788e918f612044758c8510b2324c42485f512762be457b8aff1ca62b0c4d5882b0526387c437886d01b215848ec861d09be13643d38c2b0c923144a1f835906b653e41c583fb187e335c7738bfd1af62f8a240c8e911d632143698e1e86f3238c9b79192813703fc2fa805711d223ac64288ef0136124c36393290902513c1128e2b2e5603cc3be877f0f621ad4ad783788927026c2fa86ac813703fc47488eb190a23bc37484811282280c1118bfd01361d7406c936f09251d76477805728ca17d447488eb190a1874912864909be138426c8c5100e650fc82f921f187e24f41cd9022813708742fa834306a20d3430e922509be138426c807302aa026c0c9863502561d743434a038bea529c715972b1b9e03cc471877d0efe4dbcad687b10d660d6c69681550851250607f86e9090223bc02b94650bea23a44758c8500da089424994a71c56238c9b78dcf29961acc1ad8c2b128204f41fd8f3c890323bc02b946511d223ac64286c7265231eca378225127a38acb958af9191a03cc9b78e53220a2994628838b0cae1f9c47e40ff91de015ca3288e911d632142158e731cb203fc24095372a820e8c82f8a030d9e4ca4112947e940717d424995452109124e5018d84890317d46e78493160e1decabe8481002103fe21585f501fe1ab4994822511764dbcb9540ff885654dcaa083a30bea1ab497c9329210a03fa739c331065e550272cc05711d223ac64288ef28ca387c03780d90ac213643d3943f08e653e4a9b458798c2197c63d40278b0e009a506c15f141938ae3bc972a93031df43bf80ca810326040404b17866e2c5c0084df990da1ec26f3c5c511b1373e6e78de70d4250ac0af85f5106e51c26f3cdf90bea373c350862126de51c2350d3290d9e1a842088de69bf30cc4a754de7afb64fd40424de5a4ee564a3e6c7df0f9a2d6a6e7c33128e217d46bfc77d11cd01762fa808b02ba017400d8d7f06625c9c0dd86b5098e239a6bfc05d0bea5c642bb878722764ca4155951f05c647c258bc45d2e4d01760ae8057067e35fc02e960523820aac2268411012901766bf833f0bea06ec0dc8b1700ba44ea6bfc5f5067e02346bf81bb02ba0fe4a78820511cd124e2fa84931b9e37946ec405d82ba0fcc8e0856f1f9201740394de59bca216466c95d705564ca26f2c01b0926373c0ae808b06625c9a249c15d011617d441b84932652581489d81bb0a9218846ec856b0aee01cc15b818d23e1376641b966529e115262fa84d92cca50aa249c15d0bea152426c833f2cca124c8e0454982ba57ac2fa81bb101215226e7c15d08ba11340dd8e831b9e58122a4c08d2d8e15243be8d7e9b9f1b3cbed822524f23cbc30b936f2d761eb26e3c77d0efe33aa5e3c385070608a45e34dc58a1a057c3594da7a87a49dc155815f1a0936864298851135d360e63c8c5f2a861bac02b8c6c8c03317c5a08be116da2eec30049e7839607144f389ae9a8b30dc3608c729a7731949898c329a572024568405380be014a68ec009137934462468c569a03439462d4ce586a60d3c1484cd596e6310a5e3c42b178d33061628318997f26e44d74cbd994a2ff265dcc4911da3142659cbf511da2ff2657ce61189132966308c511cc22f8a5e3d5490f79))) (q (q (ReplayFast.packedGroup 6 0x30fc11290d108e60d6c6468c2b07f64c44a9e842d15d628cc78685b3062627fc52783d9032e1212759c8e926a6161c30f4ea781b253e2751c6510cba3184a058be2815323a44758053190a02a4742c6731ce902a647488eb00a632140548e7590160f3a249cbe30cb62a3a1e7c4df0a4e187c9b792da8153014c4748c7b079e124c4758c8509be026c34486490cc219ec6309667015239d44258e852b323a8c3ef85270a7e1882751c04909be2a3c56a8adf09f63d54a10874d09ca3a4e2eb92a09d0b23a419788eb190a0e8c82f8e1e9ceb23a45f18c6111d6321460a8d17072e039454689f113ca28ec56f836b11fa1f7c293862101824dbc08f87ad04ce18161118bfc8a4f23840b3821d0f5902a604d868900a623a4330966718c219ec3248c7b079e124c4758c850aae1adc2d286130c0a0184373816b030a149ca1a902b20b602a2293c8e917c631ec4758c85187e56641b88a8b182a2a9c19789a906b650844d1821d0343139406d8e2a815323a40298be318c223ac642809b286a2ff48158c151a2e03945428a8d135227c450089e514762a9c56f869506d20bcc1b5874711fa068413385ab023e2e0c0549164879f124c47488eb00a6321426f88ef01361a2447a853f1ce6188430f86b70b4a018433086730cf651d48f596670dce2164a1a818519262ff469b855f0aba30ac815814791d22f8c6308b45182a345c0728a85151a27fc5008a3b0d2a0da41b58145028e0f3c11585269ce7137c4708167043a202c3d6453f81b2387a249c8e911d6014c64284df11de026c34484930a7e38fc68e8e5781b24dbcb3c80729c7f23849ad81669a3b14fc4aa84df0c42187c33086730cf651d48f586e71df24dfc0c288e30efa1dfc1ab80bf074640dc928810a8a7f255466f911d09be01c477c88e10efa1dfc9b784190c42187c36c859d0cf651d48f580491016153c8198e76892723a402988eb190a44746468cdf17fa1fa426f809b0aae34740378071092608740b3841918c238fc06b936f010a2f8c6908bb10caa139429f8a8f1b7e2b5463d84fb284138fe474807111d6321466f84df0d12124c10e841918c2059c88e8c8d17fa1fa4310861f0d6e1b64324867b18f6599c5478ad715aa280427d86952842268c68b813d1c7d124e47488eb0926321268ec8e911d6014c64284df0136155c68e8e570f5e3966471936f06b5395e47488eb190a44746468cdf17fa1fa426f8689044a08740398167083203645c48c610c421924339867b030a31ecb338a8f15aa13eca1089a31a2e38fe27280db065e38ae5d880be9a3b23a402988eb190a137c93b937f10163be488288e126de4c0c3104cdf8446204c8824ccd8ef65b043d7405380a632762ab892f9282486c4974b358866443a565c69107b1257e5ff830117d1215e6d99113224a0042249c80b22090c5e3bd883e846b16dc2d98f5681cf13842d3405390ae035c47580e70db631cc6a88c3712d20c5c64e809b0d1241ec62c8f91057e1b8c8e486b7166a500c64384931902257c611823515062be457b85850b5626a45008627228212cc029485791d6039c36d8c731aa230dc4b4831701361a2483d8c590dc6472435b8bdb10ae0dc45528aa3181a28046c7832f2806321c8f98301184525760dc8e7e8c575864320431791d6039c36d8c730dc647247c886b701361a242ab9403190e1b5c4ae8d51186e124c640895f1846452c57c8afd1e1a394c7aa88570cca0c5ca08832f0c562fd47638c48862f035c6118f2b1596330ca60835b2cee0b4c18b8c7e90af215c6394acb8be611bc23592bd1d16040c67786410c8e239c33092a892bf23ac639895d0662257c9478fea892723ac61b8c7312ba0afc04d855d0ab2124c198895f2bc60bdc8f99579050a2804bbb8bdb1eb62a946c0495f91d631cc57b8afd14023d5434a813d2fb6035c42bcbdb1eb63c4a249c09b0ab223ac61b8b3511d2308c4af914b07fe2bdc4d7805f14022b0c565869516fe215c07fc145172620aa073cd5111d6337c6068ccd01ce50545ed8c37073a03fc59a809b11d223bc710885b20a6500c0b58c8118e63d6caf48c870ab207342498437079a41242428489080f0b1c2034cdf999a23ac073941517b617cc31280ff2806321c710885b20a603646408c731eb63abc31084930cc21e6c7b54ccd81fe333404d868911d624ac4b693670dad33364758ccc81cf026c34488eb01ce4d9c83d40e79aa2039c07f809b0aae10544958955066223ac62c868910e621c4710896d10b63a049b388c311924edc06c8c8719023274397847319be2f6c6a28c0d074a22945548eab03f652842ea91f509ca31fc9308a4499bf23aca6089f5050a3aac47087d724c24cca073d36911de039c4b69460945714a4a6040e791d603fc073885b190108d6611893d204e54eca5b8c0c81cf24c44758c2318b203fc59a809b11de157c2ae8559199a38846a8936702d657a461b953b12be31cc64e830107fa124c7288af915ee26bc5ed8f0d13fe42cc0738c0d028a2e5c1c8950b046a26e24fac0d72c9218841ad94c1240e0b8400d822681cf26bc5c583df05320a6c4dc80e71329257e4758c23186e257c8a58af7140227fca9d8b35013627d41eb868f16fd124e4ae809b0ab215744758c23166a30dca9d839d039a0c0457c8af715fa2bfc72989ff1eaa) (ReplayFast.packedGroup 6 0x952056c02511de014c8f588f511d202a46288c7b0cae23ac642809b0d12155c05681250efe087419994f900de13a6038904c824b30548f5947512aa31440b3812518c2599c27481470c421b9c74b8c8d025a2ce4a5244e998c230548f5947512aa3144037806d200a2ff4026819709b250fca7c94670f4e2f8cb7b8e611919065e036806f0c42187c0c5868728ce0ee48f7943f0f4204c2092c167182a3144092806f200a2ff40cb86210c3e44640c2818b17c601142748bb10a1618dc319861b154206f49f844e9a00a2ff40b38c15287e02fca7c80db0c6a467431b82091c1e2a849cb89a0832f01bc26c943f29f21e7c5cc4125824a051e27084d926fe01cca1f977a824b387c0b386210dce3a5c2ce8c8d2a5e2d9473b8bb10c8e4674a8e8010815b23a40298c15004a23bc8f5947511ea02a462888eb190a155c06b80d926de2f8c70f84d72dee2ff464680451cc208cc9a98733010a2ec426c84e50f5e4b5c1048740804b014c47480a918a223ac64288ef004a23cc47a84e917fa065c60a814709c2136445e89cb0182035c06c860f0c2a02145f1807303da01140568c61024a487c9bf89d8815b23a40298be3182a0394056811e93b323bc47488eb190a0874a3283291c3e52d417290d119260a9c6468e1b1855272e45e84d9287e138460a8bfd18a245fc63089cb29f24dfc10487a50f3e4b745f180451cc203946468e0f045242324e5c8bd22fe487c88d8da3299a5c1444b8cc6917b1364a1f84e1182a2ff462886170c224bb48c9822508e653e4615921f187e434464697052a7a1c64768414789d223d447989550e7623a44758053190a155c4e5814711f63aca0a3c09b00a623a44758c8525da089486a8c930aba157c60a8bfd015231442ab81470182035c45e8be2815b277405689da828f189447788e911d63214976860d044a435464986d90d6e2ff430f912908e619dc3a88c2b0796051ca7c86ff287e519473b8bb08c1b239430691931c7d272e474805309d22ff447a88f30e7602a44758c850aae272c53e81671c7e149c10e88e510da1fd447d8c8d08e653e44ec4a7d80a61cec4e588e9182a02a462895bf0c422f8c06088bd808a039408f923713ba276c11580ad99a213ec056419791de014c19788e9004a13a45fe88f3015223ac6428557117a29f41d1905f00e613840cb4a7d91de23a4029802512aa487c8f2889f113a29f268bc8fb0c4122f6197895518a201c4036822510de5444a3f90d117c6487c6468045117a132c68b97391ab6367c46d94d50c2e18548dd4d9f98a2175c2f4852f14ce13ec520903912a21ba4aac4a4188ca29026adcbe310f622e46ad847b8cbe11ea6adcc5118c25804537cb6714de44f268bc86f065e4dbc3cb91e51e9a53547fe8a7da67e4b8a45ec8fb1c7e188430f875123ca227497144e991d223ac0298c8509d2114e1d2845289d3014c47488eb190a088c47980a90136155c60a828325da13a4a1f86df17c60a242708073051a036461f835b22fe11cc1fd8c611856356cb86842d14661a4488744e991d223ac2748c8485070a0c274c4d905110a0e036822312aa50fc36f804b101a387c19390d104360a2c9c588d6804b1cec02988e9015231444758c85004a088c53e84e109b20a34a1f8c3f0dbe2f8c025865d073a23f456b8ad513fe334427d88bd26a6161c65a8dbf0506538423994d5242608a4406828a85070afc02988e9051a30fca1f88eb190a088c5a2809b26de02140f684e9182a345c141923b28aa0a4c1548c2b192610b42af8559172e0f7a141c2832e71345e93c954b242608a4b2a48bd80a623a41468c3f17c60e74054804b11d632141118d5b01820364042807303da02b4274d5a1074a0904b2a40ad8c4a014c47480a918a22f8c32e8b450136305468b80e50d220bcc27480ad001222f26adc22329c211cc60a8ead185529f602988e90aae23ac64282890049272e47493530b0e1862144c223101a23ec3d885270512018431040258e76014c47480a918a223ac6428b450136155c5fe80251d4623ec75989cb10de21649768c930c4618842af855d0cee059c2938be3151e07b43fa839f15ba32346818f05285e2eea4e5c73b1d6623a47518bfd11d6321471f86210c3e4bb43b187610cee089454787af21a22b744718c8d1a0653546ad8b66832f21b436c819691f703649b78e1f0f5e08949768073032f17b42d3402591d2014c5fe80a918a223ac64284cb09b2065c01280c101ae03643078615010a59d45f18a8f1c3e087406d8add21a236e4646913d1b3e5802012c19711de014c47488eb190a1364a1f84e1099602a40268bfd0e7631445a2809b11f62f8c5478045073e2b7456a8adf15c237a46dc84fb1cde26ac869913d0b0a16ac2ef8a7b14fa2a044e58eb708e653e46158c3f1d8e0afc43789b121a200940e38c8d28ca048479396009d8f2d14569807318c205ac79c805f137210bc1654eb791d223ac64284d909c22ff46288209044a0874b3e8e4f15a601cc05282eb18c205ac0629217137123ee47488eb190a19dc47d8225043a53a247dc8e917fa5444239835b29f2305499b8c2b07f630fc66b842d15aa2b8466889ab1d5248f4242419780a623a44758c8509b250fc2708bfd0e7602a4628864911f6194432e935317c64a2433880d72b4e0e9c1dc92ed182a)) (q (ReplayFast.packedGroup 6 0x149c30f8b8903334dbc5b541338fbe0f3a08ec7df004a325c0998c8d03320d9408e8bfd0fd60f3c628411d8fbe32340cc959d1c460472056c907131602b21b2c025192e04cc64681990cf219f4628804b0fd62ff40cdc4532d99066664287e30fca31447208bfc8267009464b8133190a066433c8c510fe2162c5fe41998fbe38bc48683c1077654e40564133804a470c64b411da0123534056cf2500c502a61219314814f01b467f82d91a49026e33c83ce80a7088c93783bf1d1218545ae402591d223ac04d8053190a02a462880250fbe23c447c88f70fe61f9c5fe8c8d0446114c74b90d110de21647448c151c3e021c64984d901b230fc2af855d0ab250fc6bd847306b62f8c0258c2b07f610b40538483090a0c44acc828b15a608a41218c6124260294b868a330d2227fc59040a7982a30fc615842d168a293c5268f0d13fe484c1eb83d9052e07c45cb402580a623a44758c85033203649b7819b17fa009470f81d0804b23a4029819b17fa0664060802518f604cc5f180a7182a02a46288657015a0e5c47e8adf1cde23ac6428c8d023a03841b2411d97c60474096959886cb23a402980a7182a04cc5f18397015231440128c7b0cae02b447e8add1a062b5466884e9033223ac6428b450aae03741b281a30b6e1eea274cfe52dc90d964748053014e30540998be301ba06640548c51004a31ec32b80ad072e23f456a8d8f15ba340c4758c85168a026c2ab807d159e068c3df87bb06ca2dec6da855f1119068e27281a283370664060805311d202a4628802518f6195c05680a7182a04cc5f1839711fa2b7c7378ad519a22b746818db91bd223ac6428b450136155c0228e710a5a048c07080dd039a066c64692d719ea139417681a397622eac0f68084833703844748c7b18a2195c1cb88fd15aa363c4758c8511de066c27483651b6a51920cdc8e918a2011412e8657072e23f456a8cd115ba37a4b3e82731fae33020ccc09b00a623a40128c7b02662f8c0538c150152314432b80ad072e23f456a84fb261e4d4c56f8f551cde33446c78add1b7237a45a288eb11de066c2928d81215a18145fe80450346323429681990b6659f41398fd7058a32fa0ccccd1286244540cc80e10d1e27022d9c229190a13a4a32893910f61c4a296c5b30b5614b2302c8e911d6321411183b7187e36dc35b862109c21364239943f18560d6c21683fb160d068e02988e9015231440128c7b0cae02b40538c1502662f8c1cb88fd15aa334456e8db91bd223bc12e8045046633d41e592f32cfa0dac13981a305da11d466045258336014c474809b004a31ec0998be3014e30540548c510cae02b41cb88fd15aa13ec9878c6126a62b844d58adf1eaa39bc6688add1a0623ac64288ef0d121ba434580230c0a32342928bfd04664b5c7b4836a8a4b012c5f18c7b18a2088c1db8c3f2b32004c40685250f7e1eec114887b05160c44244842b12a518163bc91530c0a2ff41db8b612425181660a825d079613a41b3842b273113a611484b08337014c474809b004a31ec0998be3014e30540548c510cae02b41cb88fd15aa13ec9878c6126a62b7c7aa8e6f15ba37a44758c850d122d7410482232cfa2ff411482331c9e32340cd80230963225c389419b96ba088c5fe8be318f62d143448d81215a066c61f84e9062a0b9e4e689b283372d74111819b0c42138426c81470f4a4dfc01b419b8ef23a5c3fa86e727da417a099c8e900a6029c60a88eb190a035c099838b072a18145ae4133804a026c344805311d202a4077966718c2035c0568c5118f6195c4758c850aae23f456b8ad5140213ec4d194210266036c2728a7317620ee4a1f905f2736051c0b380bf0c4204f49fd413380a623a40548c51004a31ec32b80ad11fa2b5427d8d8f01361a2407780a7182a23ac64288ef259623cca3240ef81ae23a44758c850be64464332941509c2136469e86e7287e0ef4a6b818b009a0874b2e8132814f014c474809b01520094056819b187e0d7c6288c7b0cae23ac6428b4508a62ff41cd88fd15ba2b5456f8ae11bd236e427d8e6f1eaa26ac45e88f30c4a17cc47a8be32b3201145c681230182029c077913d0a5e16cc29285850dd24a5c2748d8105ce27244e689b31372445416540ef899612c4013862114b21adc4e8943101dd23d62f980d7074e199469e48f398a231ec32b868918c2599caac9421112e139466348bd80a623a40548c51004a31ec32b80ad0136066c61f88ef11d632142298bfd073623f456f8f551cde2b5427d8d8f0d125194011957905ee0c046da8939185610ac2db89b9139213a41d3832f214e4de474b955889d331ec5f19599008a360483841cf874a5b6a0cdc8ef065e23a46288c7b0cae23ac642868908ea0e8c82f874109c213a4a70902b27362d742048167041230ac31086b71d2e0494a32802303362f8c249967d15aa08a46c78381085636d20cdcc51191a29b4087940b18c2556498f8ab7162a2a14444819b140245040e74741a2da51fa274c8e918a201c447480d717c623ac642936f01820cbc1d1905f1c3e413426b820916462ff2056c02511d223ac0298c8511de2554a3a91eb015a0cbc1d1807f20be387c09280d726de337458e8d850fea095410e84e9292d049619783a320be387c03f94e120564e6c0a3937f02ce188474b859d2a5e) (q (ReplayFast.packedGroup 6 0x4cc93f8d12826723b43ef8e2f0cf23124a0f8bdb0cea192477989550752376c092c8ed18e60cbc1d4858b1cbe584463f8c37190e13c40e69443162a5b74b69842b2a7632049f78c6681031f7c04081cf026602043ef802517f6049462787eb19160dbe7ae826582ce17cc1278014824b1f7c1e7867b0092049406c936f1c3e3482092c025026604743ef83cf0cf62f843398c790cc2360c62f864909be149c040832f0c421adc0e48225043a4ca463681a1223a1ea468e8c8b0ef61df464882610e921d1c0e685d7187a153c1d1812509ca5b74a324261954e2a944d48a010c5246dc34a41a18d6e009463c832f0aae01842d2902b0dce30f487d8185039a1d2455389a90c4e068431441c989be149c310910500c20d6a040c7df010207740e4822f8cf60f3a0eec0d7077a088c5ae41c9804a04cc627811d01021f7c5fd87eb19161de40e4821d02ce07743d484d90e6d08aebb696df299e17c20eec0810fbe00940998c4f17f604743f58c8b0ef25ce406b81c9043a059c9ce8e9700e601343d3885906ca1584648864918da157c2ae81dd18520cc459341dda816360c62f80d70c42062c2b0906d18da31e46278c1303ba11042169465187a25ec0cb41dd81ae2d040ee8a391e1a27c47aa8b870c4e245429141dd81d60e2c132813101b60dba075c36706d208ac11780e901d6013a0e4cc4f17f61fac6458e970fbe1de4b9c807302d6013406b8c1316823914868847316ba1364424885918520e2c1dc943f192230f492494d7085a10040c18189039231e487d81dd25121924332812b18be360c05f855b06ce08a41308b512475156e200842d146628e414089ff13e23d54a59856722c242ac35d814a83bb2d042fa85f3002a31b48368d830452396c5c341c99d2e01cc3bc8677273a0774946816703725e8cbd34081804a04cc60987df17c202045fd81c9189e1fac6458e970ef25ce403980d90ab639145ae84d922f60f2a2adc21d02ce156c26c943f164d156e0b38e970ef25ce403980d906ca188436e81850d0e4fb457191db04cf18dc05f41c9872600945a087df0aae137c1e786610ce6149c3248c5f18f2360c0728eed151a279451d8cf706d60bcc119822b04ce322c88a8121023e1de47de8e45116a0724060821d0c42029499480c518da27244dc855b132902063ef82231366137c1e7867319be1eb4471936f0102464c98b932929ae1b9a4d9c133044600945f08c130fbe155c02589b30ef23a24582899909c2136461e943f1376317c4d097391a4a11cc1ad9301030630a41fd842d2e1a3ab43748a330d6227fc5658c6c938302a40b349bb9d121364a1f85f3164d26ce0128133189e04741118c130fbe155c64596cb07160edc61e891b134211cc614842d10aa317c47c90fb05062b4a47cc0251826313c64596cb07160edc61e8223123626842398c29085a215462f85b518f2071c35b917e90ab13c44dd41c7804a5b2c1db8c3d0446246c4d0847318521004609842d07162d0447688f920ca121418881c7051608a41b38a33050227fca5983d72b2a3c8c412885491f330a41db8c3d0716304c5278a4d1e1a0a045308ea92966317c06d88490cbe50cc26b45b5804a30f448d89a108e630a42008c13085a23b439d81cd0cb223e485f8a4f149a2944786828113fe3d547c68ea929660f5c3a4823901c2565416188250b6a01f456449a181b24dbc692491b89c237e247ccc3d20da246c02b95c928ca57945298c90826704cc029d59d00a60efc720881123cd14960e690350e9216142d5865913622e6a099c7df1ae204cc33a8679023a1494446896717e6470c2d94525826604740128525132e23c602b867912e6223433e86630cea19e43ef91c31de623e45f98bcb17de2fc44788be691f31a2c2d988f70fd62f4c77288f1180923de5ee8c69181e23c635d8370911b30bc4788bea8a4b04cc33e86630cea19e4324811d0aae14944468c2f11e31fac8e18c38911b192433c86750cc619f429287df23861a2c2d986f5111a56344d48af92cbe5d7c43d8859062d22368e183a9065e49d493e81a70c0916ce2d98c468d17310c3f58c5a8c0b0ea419791c324fa036c37a862913522be44cd914b08563004778825506060fe2292cbeb17e62fb45e58bef2386073437a86c117ee2f9c27896d307520cbc5f896dd0bea5b3cb9241339a9a04cc8e18525188e2fcc2d9c7eb18e9149608e81330a4a1364a1f87df121a0f0471791c31e4a265c483898d09c20e2c4aa85b311c21dec9b7879f0c3a11cc1ad86b7180240c41fd85b71e1a1a2ca9280db2342563c58a8d008b6f290c5278aed07ae570c412891c8b671f7c4838955131a3c94717890d078250fc2d991c3132e0e2c5b780d90b6e1874a6b86d3030a087405f80db0d162be430291211b5231a2302c7df121a0e2c71783c10d162be448389550c0a28e473788bd111a594458c8bea911b1fac1198c450a5a30ba302c7df1c5e24341c591530c091a2e4ef8f0d0d16223445ecbcd180a300c85d8be6911b0dac98497708d1744841b48c0e8c0b3004a9295892d5a1fac60745b796de03648e1899702ce454410e923b212a11cc1ad82932ebe300481883fb2ad916ce8e1899726164e845b780d929ae11cc30e8c0122a2000c7d08af91e1a26a4a928ab51d7e4392296d2cb1e1e38e2292c7df06cb) (ReplayFast.packedGroup 6 0x28e46c18c4f13fe37a44f883d9001a45845cb419791ce17cc2fb855700661584846417b828e239c2f985f702ce00cc10a81f504321f5c3ec908d1f2205ec31180d701b20d4c024807320de167c2aa417b82ce08647c885570a7205ec2d3961a82f7059c10c88711f2205ea0a3c8e70be617dc0b380330c16051c0fa87d7211a136c0bdd1c91d01051e30780250bea31b40b381ed0be6155c019892f19062d04904835b00d60d6461e83fb239230a41c585830b46136c13293151382304c11481fd17f610b47c68a65146628dc64889ff059e157c5cb83d8806700945a08c9728e21de43658849006630f40a388e702ce17d42f985270c1e087493a8c6d09be13841ad84730716099498a83fb1852304c114842d1f1a28cc4ff8a0107b20f5c348868f16fe21646484147804a30f43bc855711ca0cc4a1f8c291762136428784e52d8e1eb462f8343069634f431086490d6e4bb46c190fb0c4e3f6ca594033a8e21de43658849004a325c5a0855708ea26644b088e5066250fc197854d27da30a45d884d9189e013462f84e52d8e1eb45a68343069634f431086490d6e051c2d28c791b0605ec3738627021e076c0b58197150a26a4098895505022a9c3d0891d0e9242ac0ca84030065258647381670a4e183c10e84e129f11b2e3d587a9043a13640b38736828f4bb436e96c70c2e051a2d5c38d004a313c62f8c791b06361c76d85ab15f23c344d486ca922b13849bf48319f22248cb7347f1a6be25546098c99125a291c20f9029187a579457c838d1e1a26a491f86cba2c203aa0bdc8b5219903fe1308f12810303fc64e80808297548ca7940ff8102009492980ff026f500c64c413381ae0ef433d80472c924c9409b40ff8102494c012813318be320c5a087df0aae24c40bd8c3d02962fec3f287f11916313c2a6856123921b2c35b86d10dca3e4436d8c6d057e31e4af48d8301fe20c4614914b15ee2bf457f8a011eaa26ac8a0891517c2035c33d835b0c3e08640b349158d1a1492418c02518da47242ab8831027a43f434a816714022bdc76d899b182610ac7b58fb5117520c69fa97db02ce02143c7c783116903fe09980250102494c36586db1b0605ec49895e918f23e4415f814b0dca38843688c6d0d6e155c6418bfb0fe2313c2b091c90fbe1f94645854d187a317c3c78b410c2e2c9455493cd1922156407f8c2925025f6c215813d24d2266a07fd14b15ee280456191410d2a2dfc07f89ae8d9702042ab802524a6052c6418bfb0fe2313c2b091c90fca322c3ef892d0a9a21cc71080d906b6089c75587851d021f5a2b0c6e310e2136cb0e414b804a0204929817b026615841fd8415239230a42c186cb02964d9c040414b804a2f8461e84331262317c5a08c792bd2360c5b681cd13363e7457c8af715fa26a44ff8f550c4e0f643a484b30d1e05cc0a546cb8d961f3e47291028d97035c61e84330dc624c462f8f1916be188463c95e91b0613544cd943f15f22bdc6d889a913fe085431486a1a36e0f622b0c0250102494c0bd8c3d0266320c3ef856101ae0ef420394c106ba313c47188e5287e4d9c10f87e31f22322c6f085679d0212dc3ea4561804a317c04087df17c2148c6278ee10fc6322c04c8c130d82355463c86ff0d9631b2291c0250aae148c3398c790d82304c19783a52a960d5c7c880d90c2a3884b0e80728a47148c87f8c790d82304c2adc32f074a552c7c8892c8a4721cc7108f9101b218740b382152699101e06b8a2a82f735440404133804a02049298c83280651840998c4f0fe21f8c5fd8c8b02f64da21bbc38f086607344b0830115f22bfc78689ab091212147eb80c7170505ee0409411009600945f08c4f280617cc5a089110fbe155c4aa8985130e31e41b89015187a07341bb8c132bca0e3c58c8af915fa2bfc7868f551356111c1b387490df21634244848505d605ec5c180c7080d0dde9e193bb0132040c1d297731d3d04ce0409253004a500ca308c830fbe19840998bfb0fca322c7a9850914be06e4889883124ba475c02493691aa20ddc1e54133810200943ef813319164d9c01285f30aae31e41b8817126d10dc663c86e90dde3b6463641718be619841b880d91c4205c48d4961a82e30094a088be1130e30f40e68955280617cc5a086b70da23e444918c6d057e087cad08c132bca0e3c8788b190a5a280457e8aff04721a547aa89ab0a4a05c424243718c3a187c7c8892309a2087c8be41338cc217cc7a9850914be06e4418969711c6187430f93691f22248c10f8b24823b351460640818fbe0474476808128e204cc606803b077e36346ed93a90cea2b445ed8e5f2c223514643403b91da51c429183c117b60eec61b838b17ea04cc60687df007e31fc68982330cf20d849b18c73190e3d446a284371c72397462c8f0d2c06293c01d904e807f23b41e08bdb077630dc9358bf5181a0014a9c8c7312ce0dc462c8d590cc62b8c4b98c87007e3d4c2848a5f0b5a1ba40dc906927e64cec39a8ea10d42300201fc8ed07760f045ed80052a7230dc639896706e231646ac8973190e17cc1c58663086e43c414081cd189219642ad803f18ce1b5c4f1403f800a30dc01f87cf1ece52cc611455b8f0a0214391437198e630dc6a28371132e015c63345238fbe243433c801d1a2504cea3887df075238bc6ed867915a2))))) (q (q (q (ReplayFast.packedGroup 6 0x31e44d189a915f254a40358381074630f4180813681ff03fc9e193bb036e22d207fc0250a721e842ab892f11460cbc006968b01fe01ac1c48381116a022c7bc82b912c223840b3820706a20d3410c8623125a064c9bd496191ce5a5c30e48b5820e4a4c16bc167010a1872035c0250a721e842ab892f11460cbc006968b01fe01ac1ba81b723ae041cb40406b865e0034b4587a1070a01ac16b40ff865e069c9dd8389070a03fc1d18c3c91471b44ad648318c4a009429c8be10aae1e84497800d01b60394609832f2d164eec1c48385074630f4035883105ae06cc07f949513f50b5e45188e102ce081c1a6821905ad228e47387850f0605a604280be81ff06cc59e816502d2059c03780fe9063009429c832f0aae1e84497800d082a341422e87d11061100e3c084029063483c9b48fa90dc61b94418816302ce03fa3e8c5f50da2591c7b58cef0f0a1e0c506406b8aae1e84497800d15520c1415c841500d60af416bcf911f510af620a82d7054e41bc04287831ed50ae64978aa9065e1f441ad80d9057201cc16b906f19de239c3c282bc857301c43718ddd05711f4655d88cf0f0240723d0c5390d435414006467184523e32303c4e10c46169471f456781ae19c49cd81668a731ff40064527932e2b44600852711da2f8c628944f0ca6593a293cbdb17ea3034624944323150d76a0b88e6801b00341ae85270a7224341e083bb24de38bc01f80ac8a7300341ae8527003a19f433186750cf219241dd83a9077e00fc1a380570681149e8e1800c8a07181c293434591ce50fc1a28ca88807228c4234373811e022cbe1435da4a60032170cd4517b5090e49682e51f21051e8b980be806717cc2fa8bd11866520c618400d806635440a38025001a1e143c1808511c623842ab8033125e30f407581f304860b8407fcbe118be02148e4835b044e229498e8a5b2bce255435b86db18da31e46c18b6d01fd0d2e130874885c3238437186210c3a136c0bd42438aae00cc497800d03e600940a38c5f0f0a1e0c04288e127b202649e193bb043e472421580db034e3e4498b92eb0c4218749af8c6d09b619244aa86871ca225bc64c41f38f061e1447183a722f24e0c8eb40eb804a30f462f878119221e143c1808511c623842ab892f1826090c78c8d8303e630a420a925f00d653041c58bfb044e2aa445288bb07ee33ac496842b027a03aa0f9c02511c23c646c18c1318be1e0464887850f0602144718557125e10b40f9813d05c23dc41ad94c107162fec452892d2bce03ae35b8c6d0abe157434a89f301d50b860128c13085a238478c8c7918be0fec1ec89ff15ee3d8409b41f3885a00944708f191b06317c3c08c910f0a1e0c04288e30aae24bc5a080bf01b607cc1fd91c90dc64bac5af8c6d0c522a144d489ff20b22e1a0f9c0db004a1e0464887850f06021447188e119062d047b8835b29820e2c0958bfb044e3aa430e89fb03e60afc51986b718da28042af8559172e1a52121c025187a1e043c28783010a238c47082e1017e042c0db94f1048630a2192d36716d90b860128c3d0f0a1e0c0428243185210540a9806b1ee20f2c10f8f9100e64c5c4964243804a2f846098c5f1d5a28e44f893671b062db47764147801a1e143c1808511c623842ab8033125e00945dc8c791aa230f40a386210c3a19943308be109c61e6c0e6806f26be24b4523895507f630a41218c13085a0e3c2428a4f149a3c344ff86a11d51090e3c1878511c6238408080bf0486059487495ec828f1e143c1808511c6238437186d10dca3e448e48f7106b60b4c10f81470796040405f824302ca4a04a5083730a225772121c7850f06040447188e1036606d41c487d10c8d051e3c1878511c24464b2e90eb252900360198025001a2394a1f8243028e0d2c1708c5f27da087c7c8832485c300cc6a88625004a00cc00688e5065e090c9b38d83028e0d2c609943f095e0cc46148557187a10b419286d11f2231b416982e1043e21145fd854d25e232441c6948f09ca15743138eff01d50c968e485670c41090ea1f88e50aae1b8c26a86210c3213fc45a80d70a1e05ee9b38686828f0034a1f8033028e1f5c3ec887b09ca140c2879367004a317c1978c1318f2523c0bd81979aa230f20bdcb03026d051e01991c9004a0034197943f11ca155c497817b06ba051c62f95a30a1e4fb427f83bd09a24f1c3088e80828f0034019802526ce08a40cb8c3d07720edc0a341978c4a360c63c838b065e304c1988c29287e3e3451c8f0d13e22be47b08c9900ae31b49878be10a520ef4a478efb25e105ee012800d065e304c1988c29287e155c019892f0182035c5f0819718be4d9c63c817b168630f20cbc8e50a1e13fc2688615278d05ee06c8073001a0d1406b943f11ca00cc0128557028e021c192961b0522185c45a804a828f2f841978c13066230a45fd854d27da285c7708c5f1b064934a618c98801b00cc473816702f600348e4835b269a41bc03982d7040e090c1278d51249100360bd8147004a239c2f98c5f0bea31b40b38557006624bc64185830dc6065c114824303fa093c5fd94ed182630a4006862301ae2f84072839306d628e44f8930f26ce31e2006c02518262fec2f98c5f0bea31b40b381ed16820204324860924120d6c1ac8c3d07f60e2c1e58f8d085a19dc33d8a33146e) (ReplayFast.packedGroup 6 0xe4c23a94d70dce16942ce87af26de50641ad849d093e236c43d8f111582286451d827306d63f5c16280e106310ae6022823307260204707827101c203745088a0f1a66334496b8f1109d2209c4e38baa850317cc5c480d926fe00946488557125e0034645808106b645ec4718bb10f5e1eb427286331162231c461894b09523264a3a842b2eb5081e2f982b8838f00940758c5f28162f8460986b70aae24bc61e838f038e1b642d28c7923d6081c64882810446489a140c02518262f8461e838f18be155c4978c97001a322c0408bfb079608cc02282bd11c64dbca0c835704120fec1388a11141e0a04699891d10423c4215ec5f3004a003464585571732454ca1f8c2928ae2ec2103c02500d631b40068c8b0aae1dec41f87af04462fec11988910a5a32620e3c0eb004a071c648877b0be6155c8a988591999071e0128c3d01d6502c5f085f31826155c0e38bfb0796081c15cc65f11f6187a103c045004a00346458233103e0e3c35b8557125e325c0358c6d1682020463c86e700da03640c2819116ba4e6cb7682091852383c20080dd174d071e0758557125e01ac11181c70dce535c4718ad8838f03ac0bdc557051103ae35b80250aae24bc64b806b001a322c26584df09c21364308860b0c2e28d4627943f071603aca6b847322f601cc3738c29187a1cdc3bf879702f6304c0798c5f286659745f0804b07960a0c0e3417b804a1dec648877f189e155c49783a729c22f845fd8119184e317a08cc02500d631b40068c8b010213c4329913d148a299ca3289791a663b748f240f389e210b442a953d17c207745fd40eb8c161364a1f879f11cd01ae012800d1916155c02b85f501e632640358c9728e203ac36386d3265231e4112817b02321ad470f82250102009488287b11b0a086c62784d90c2256bc53a943318bd05ee02b8c9910fa572464841198dd201aca3880eb26520894012805719321b1ca2e86cf0da600340798c8b0102155c49c8af91e121eec2728bb1287e04641e78613039104662ab947101021ba401280571932517449c8af91e121eec2728bb1044a31e464b8c4f14ea317cb9689a11c3e0c748bd89932dbd03ae0359471004a015c64c800d01e617d464580810aae1acc356813d0dd203ac61495ad2ac2192431084df09b2313ca1f8119192221f484b8c5f0cbe3eeca2e879f1f8e0d6c6968af707f62cd461e41198ef62164b5c40eb8bea1ab48e38dcf0ef65a42035c5f50aae1b440358a47238e3882035c025293e25542ab85f50da21ab437486b3027a015c64c8c2900d624b41fd841f187a280c8a5406b90b6009464e949f124221242fa86d10aae558431084cb0d5a228c3ad8c2912aa320c374805719320034645808119223d1c43e8fc704522be457b8ab315861e4c415820905260d6ca1f832f09a2304c2208d511d02232c96f846b061e5cb2006c00d0ffa01ac006855702f617cc10380eb287e2ec427f94710c2213548e48fa881d705ec2f98fad004a01ac3308c4f0cbe31e400680eb17c22d043248081164e239ca3887830f92466c6a88c3d039a0c9417989df14260af408082b927760e241c28afd15fe2fec215838b1eaa26ac0229403024604648af858d05970b2c1739070864b00942f9855706e204da179caf90be6239c8cd8b271f5a0ae415ec8012b010ae62f988e70f921e0c59394711f5a04049dd83890856500c64c8119127907ce10a93d882f71a84075806b02f61ffc00640eb80d6003433e9505001a009403586490cfa199433d86771b06155c49780eb1002313c62f8bfb28064da46a88fa911861fc42128415074e0cbca888b4b044d03ae06b80250d6e1b8c7c891c9041a2feca018d51193257a461e80eb182603fe197828481d710dc2d5406b801a00942ab85390f4224bc03580d713f631b407f8c1303e63b8c944861f18f21b8c7c891c90a6a03ac471820d17f6500c9b48d51116e326461e87dd071a08a4296420d877a503a075c7a100d607cc94486e32392003429c8557125e03fc96e88e7258e03aa0f9c00d0a721e842ab892f00d603fc01280d713f623940b385f70be6440c9ab8f910c461ffc5fd8c5f189e481ca01936720e6523c3f840ff81ae07cc1d3832f050a52dc47391c9084e440c371862309b601349b387b480d714e4006802500d6317c2f982070c8603fc19793db11cd03fe0068539004a01ac62f85f3040e155c3d0892f01fe4f1a103c7c706b903fe3d0800d0aae24bc29c802500d6317c2d68f5314be201c0dc92f71cfe2d646a883ca80d714e43d08625064a20c43d08539001a00940358331082a03fc3e88c6d1f52105419886250d6e1b8c7c886db18f2360c4d18a8514021a5409e83f7057a5f6a07fc7a100d610541988625004a14e45f08c1301fe1adc37186d11f221b6c6368c791b064c3c5428a010d2a04f49fa97db02ce3f0207fc7a100d610547d4800c80d720c431280250a722f842ab87a11852228c0358c1301fe081c61e970d26ce360a103ce1d25b2081a07fc025182631b4614862517c21b6c6c1970d187a03fc5fd95b30956081e4aa863a81ff1adc31280250db6360c63c930f150a280434a814522822a3451d970d187a3e4415f8b410726530c1798c99175e0834648406b804a14e42ab87a1114631b461488310c4a0034197968b01fe1b8c7c886db2392)) (q (ReplayFast.packedGroup 6 0x51c40cb8025001a322c013947118264d9c63c823300d631b41c6852d026d009e0718027004a00346458029182603acadf8be11d0a313c0798bfb1cc2317c8bf865f0d464dbc39b40f381d6009400680270052304c0718e85189e322c11181890c422d748bf84e107160edc62f8473187a03cc6144189801a009c012802901c63a1407595bf00962f842ab892f192e03640c48c5f0cbe36fc141880d11f106269b780d904460094adf8be118263a146278c8b010213c407286531f364744546822914760624270807309b20214146943f24760a9c16a8a6106a906262ab8d1681d7009400680291826038c7428c4f191602042ab88e111ca059c2f98c5f09e203ac5fd81dd17c23b840728f9b23a22a241148d03247628fc43d81890c1e0a220c4cc13191613c40ee8be11f362a3451d821d16ba0d6cabf838b14c20f8442a82ad2bca05ee99f895281d7322c2f98c5f09e2059c10e88e51826398496b8be11582035c33b856714760d6c30383b924ee2982071c0250052304c013800d1916038c111821d17f6059c11980eb189e137c8ad82810c4103ae01280291826038c1118bfb001a322c013821d02ce08cc0758be1072608245a080810aae0ae40228c911c1e09c43bd80e101ba283c6998cd125ae3c44274887b03461d7441f40eb81020094b249289189e19243328c5f1b065292071c0250052304c013800d1916038c26f84e109b2313ca1f80eb01ae2d74a7c8473071630f461480f318be04662f9915881d7038c26c943f004a137c62784e10052304c2ab892f001a322c5f080eb18be39845fd880d023103ae07184d9287e009426f8c4f09c2155c4978029001a322c0758119804a31e464b89a116ba53e41c591eb0b6903ae07184d9287e1e5c5cc40e38052009c0068119004a304c6458e3f0a7e00942f98d8318be020431186491ce6313c34394a503ba08cc5fd4029804e00942ab892f00d6003401480e32a2203ac0bd85f30312188c7398686831314fc71f417b804a00340358557125e009c01480e301d6046611f862081d754445f08c9720da31e41978c6d1916137c27084d9189e4054a3f8c3d23d6073455b8c5f0be6370c39995cd26de04040e7861d06b611cc05f818302ca022ca548b0c81c708740b380eb043a059c01380e30c4100a60138557005208740b38d1701d71e7c6e040299d0a114c0128c4f00520cbc013800d191602042ab8bfb01d6435c3d787ad192223ec70f88c51162230c311835b22fe06243b991e50c92317c37494bb193103ae0128c4f2a222f840228029065e155c497806b18da00346458081099613846e085f30c1e317c770835b08e613c408c852b07f630a46488a6914ce27fc69984fb147e33a443d86912c86211a014c0252a222f840138557125e23843bd936f19221884a70917f09962fec08c8c5e804f155c497878d004a01ac636800d19160204075817b065e00a4a8894d717c2068439d92ed0c1a4354648855f0aba15640e38c4f03924dbc1bc861f29c25354324865f0ec61d845fd8c5f11b6011408c84f110f6009c8e78a5d14fe177a0e3c02502f600a4006806b0aae24bc0758e85034354445f0832f29ae1adc6368c79040e1b9c2d28e3f0f5e1ec43be877f26de506472494e106b60e8c3248c3d23d651cc0e681a10832317c6c1834a834319243bf877d0d0e040405f813d07c60e2412a808f255248ac37493aa805305ec0758557125e00341128223043a4bb40b3802901c6187c0d083a71b821df48bc95668343088c10e8225065e0d7c3438dc10efa1e743cc8101017e49f40c283a300e61674a4e899303164aa4520922b1ede0e244a1925a8317023c44e944881c7059c9b78dc08053089401480d926de34bc0394029844a4bb40128223043a03ac20c8d8318be147463c816717f605ec19786b70aae24bc64b806b18da003464580810c3e192433d823517c201240d08d1d005208b411880e3134626a455387470e9216140e1811193724322071c025001a322c040823500d631b45a0855701c6037c5dd84f30abe3d5c648887b062d00a601281670c3e19ec5f08649041201ac636800d191602042ab818b01b6071c01484e51762098405f8749027a044c088869504e2286454b41c782ce02042ab8a851512280468186950f7e04f42728e2a831700940358c6d001a322c04089a323a226a42728aa71d261d1a0bdc0eb004a01ac636800d1916304c0bd8c4f03162fec11981c7044a0874976841902ce31e462f82810c3e19ec5f0839329050a060128c5f0102155c06b808517c22db45d880e509ca47420e3c1c7047f03649b781c99c3e1eba0e3c557038e1ebc3d6806106b62394a1f8e170c3d071e471880b0391062e4098cdf04461eb40308e5882f7009460980eb0aae24bc0358c6d001a322c28e818b0c4a071c5fd81dd044605ec34382810dce169471f823f0f5d0a060c8934d1711081e03886a6838f13c473092d717c22afc06b89f1264e31e433b92ed0c1a187a0c5c025182603ac2ab800d19162d040408c5f28162f840e3812d17f60e4c119804503161dec86b82091c1e09c407080dd141e34cc66892d71e2213a443d8bab108e0a4c4e2418b8aae00340758207004a502c5f08bfb008a24bc0358c6d19162d040408c910aba0ae410482bd11c61ebc2d286e703160a0215ec2090466) (ReplayFast.packedGroup 6 0x4a4a12fc1070402097a142c4df0aa215542e192a323964b6a140d3d32341026e407809a80eb3a8493180c12c324682019c03302e2009c03a8e5f1baa32ca03ac033034605c4013800d00ea098613088091b9a026c025819b17962ff45fb8beb17de2fcc5f689670d82073432789972da6015c5f8426186be2b4465996232c22265c1a388ed05c101d60198171004e198c03a8a63196501d601386630066068c0068dcd101204546ed89971ea20e2c33185f306be3f0c1a28bcb17ee2fac5f988e30ef6471421b81cd17f20fec529403386be068c0b88027001a097403a826111da0a0461b900d187237344048233186a026c01997c50cc6376c1b283450f3e238c9b791c51bee3a82140ce9b2ae23754b468bdb195e2b42130cbe3187e323474d8c511cc255c4630407584c2068c1af8ff302e2009c006808100ea0a049b18105ad1a08cc1af8ff308ea09740828ac114763e3c1b58c01124a2b447a080e516ed04164b9968d04660d7c12e8f110f7e21ec2728d19129a06ec08297871e8104162f986631c6a2494321807128e6041497b8e7f1dd10a06b468233132e580c29d8e3880eb0034013817103460d7c12e847504c23fcc6e68809013601d42f986631ab2376c0568f2506ca0d144aa899709c21e7c8d088e326de471421b847301b63a841fd8c0106d21adc78685b680eb009c006817103460d7c12e84751012026c6e682611fe602047a080750efa1dfc14089971ea210dc1428e391cba3c34b148af913365a6c62d428586be08cc9868bdd0d82316a140c47504ba0a04aea8283113a5004aad428392e6346445f85c527910a064b9805706be3fcc23a825d180225fc216955b2406022c51b88bf1a0621ec788802901225f3447b4075804e003412e84751012026c6e685570d962dbc43680d9050201d408a897327fa140c5d8873685030cc4239821d2d0101d60138997086e11d47a8825d02e200341af81a31e8209847f98c01240610045198a371e1a27fc6818af907ae11a4413807484c3009c130877b10b22024365426183460d7c7f9847504ba05c4013800d0102155cb46823304c228cc51b89ff1a063c443df887b09ca0a0442f885d1fda03641418285035625cc6b29363129a25fc71a94b8850b0a0c600847506be265c21b828511c650fc42384ff052613441eb8e3508023d02142c2831802406c14283fb00c24df41eb8293108e2384977861d0cf2149a142cee906b607ec554884685070cc469192771dd10a0623a835f107e210c47187870f120a4c554808506b62d641fd8281132e10dc1eb8c010562536423983e106c6240c4828fdc85030fec42189731e6625341f08c0084c308cc67a8e3908563d8c4cb423f86620accb4041a38346009a11aca41128a251c2ea41c78cfa0f042b341a38bc60f0433e8d9713160154b8a804d20a105c6929802681d7193cac6406b988a1bac6234029ab36315a013c02500d631b40068c8b0aae009ca38802928064d9c9b48d51193231e461e86ef01d615848e4840717c2148c0b88c5e81d700940358c6d004e51c4a018c9926ce31e43778d51187a4da44aa802903460fec20a8923124230a407584332296504457b8afd17c240544ff8f55039a0f6434787488347009ca38802526d225546a89367280600a40068c8b0346035ca0894c125be0cbcaf241a3810200940358c6d004e51c4a018c9926ce31e4377936912aa00346458c4f14da354461e802917c240540d182351826071c9564235874a54a41ab8f91040f03640e4ce211259071e7848f0d004a30f40e68c990dde2d040408c132bca4b2c1c784e915fa2bfc2238f5513562e0c2c68d81090a122416389b0834730f40e68c6d0dde2d04198832f185240a46098af915fa0e3c7868f55088e16341bb418981ae3e44491820c826f0ffc0a19135090903ce0b386208053009ca389403004a04dc61e8c99004e51c40798415185210cc8e480290be60034645855726ce1584af492de81e7009464c8137187a009ca38802901c617cc0b381ed11ca2fec641806b18da0034645892b125a255471b936710b631e464881a30abe157407940e3906a059a014c02728e23544014802517f606240e3802728e2072449688e301c6388406c86210c3a19843cd41c9804a326461e88e3004e51c40358c6d001a2d042ab83fb082a30a4219936718f20dc41808af915ee3c344ff8a010f460f641eb813d0d1e2dfc64891450f0e0214a6d80e2838f009ca0194708313009ca389403004a009ca3886db18f23e4415f86e323921adc61e802911c62fec0358c6d001a322c5a080810aae3264af483710312068c5f08049039a0e6481a87490bae16143248b6d202a065c60981c71922157c43e957b1e8e2be457b822d1e1228043dd869509ca04f45cb91572fb630a20e3c8e3228a1e1c04281012ac602fc3208505036a1cd20d1c28523aa304c1c58197846614b2014cdc1005106265528aa31402363c8f9914b185104de0138d5128e1038e0128c3d193201ac6368c5f0dfe009c6419471001a322c040936726d22d7caf482351c6e038c11680eb1242216c4fa8c910abe03ce43e860081d7009ca389367004a32640068c8b0aae586c5238561185210cc96f40e3804a01ac63686ff004e51c40068c8b0102155ca528f47189e32442b0885b2c3500a60128bfb004e))) (q (q (ReplayFast.packedGroup 6 0x315c03588092bbd01ae37485392f9a259c48894e500ae255476a8d951de62fccb788a6b1cc201ac04d95de8a732444bbc94e4884714d44aa8dd10a6a14e44cb895918ae1c243838933126a244483989550dd21f7c3fe88151622205c4048c75188e2f0c2118e2709e22afc5608bd90b7e28ec3298ba304622efc5ca8e012c2a01c49bb45398a6a374c29c85350a77244469545398a6a015c02986eb12223754aef453591d2360a295c8eb1891148e623842318e9141e2858fb28a070304aec44ff8dc63e44368934b21fa4fd20d7c4df1df223840d742a98dc63e4436882a91f3113ce470861c89d30ec48bc8384880f23bc5b680d70c92327c203864d09e613a431144f391de2db406b864909e6187c07188e9290d13ce203864d193e13a626f84dd91d631ca203c8ef16da327c324935301ae187c26f84068957011c1de91171b3112764ea89bc88d3141cae7440791d631621e4c3bb12ee06ac69b974b09ba27ac5854379ad5242fa1b6d4990bd217b4902801086870ebc58084491fea4f82019d26300663a82090c3c9275101e62f9866324c62e24373405380a6319c92988ed18dd014e03c8053131a30ca029c07900a625cc4cb4053838e01e44c591c317ae31a423a83791262202463281cd00a62fc41cc8c6f02423024a778d3b18aa17cc3318ddb06da238ca1f834324190db60298bf104660e642038f0d1e120db406d899f0c8631ac2728e4c880f01e44aa8af91ac613a2090cc6917e224c447783a91c5e0cbc6ed927524fa19247728c5520e6036c02284f1024235dc4ed407991de01e42558c69093a2f5c23484071baa31bc4048909077e2fc45038c551a7639841b08c4489d3267c63544ab893a2f5c2348407132e37546198d6d1af23154360867518c912764048d9488d3275c60444079012101c6ac8c54880f3754619925318de101c24e81ab18ca11a45eb8e4b05ce302224ecc012baa399c4a544699012119e33e8f24880f101c3bc87f7268235ca203c6e918d20b9c4048d5910123c946048a79188a101cb088bf0880f315432482330fd652921e7c45f129a174cb7d9319037206d4845437991de01e21bbc33124010d96047808b063d08ee4de8a09047507563bc8ff703a90d8e3bc903b0f550d761c98cf486972804542419f833e2eba1a2cda513390ce673d8f5314be1ffc44c8fb8864b414c87f41d590d6261c74b87f51b4a11fc0ea431989e22912178c41f05e10c5e0e68399171a4ebc09142e792e6275a163c8ed1cda30dc6338967039a2ada15ccdd515a108d66028bd31886311c7258c2e83474a4c0424171991a31d45ee8bf7267630e208dd28f1de103ae36f8334810303acac6864b17a500cea2891a0804f35844de402597a22f645e68bdd032e2f5a006c081001a009c0b881a300660ae4012968d080a0ea4197811b17c631441638c7b0cb208d42f98ddf2ae257cc473895512e630fc6598ec5266a559c4cb80450732324c06080db05ce047a11acc5117c631ec32c83a92d1a2b4411a8997289e52941148ef11aa64524057842b27962c5412fc9551f1108d66288be318f6196402b96c5046a097c1148a7102cd0b1e0128171006610146ff8026823705c40128033080a009c00682b9034602044768c4911da2f6c19783a92d1a0b1c4cb8dff18e619644ac830f15a217ccab895f31d8a239c99a8c3719663204ab380c1039a011406d811b05cf27844ed8d0305cd0c3e4ac86f5162a2da4a5242c797b60cbc1d4968d00ae06acb62897318e6377c32c8ad120f6097ca5281670452119a012c1a30572012c0198171004e00340408025179a30546078c052d9a0b1c0b38dcd1baa302c8068c0314d619640e6830f00ae045460486632da6301a187cdcd1baa29ac6018c0b1012265c1878c070cc6376c1b2834509c21e7c471877b26de4714608847307f640c4529430f962a29d4b69842b206221f460493ef18210b9e6c795f0858f00cc012800d03460ae40138c05181e2f3404087330bea17cc6048c0709e2194c1738c11148a265c40482c685cf0ae40198025180a068c5e680270e6617cc6038653001a303c278877f00965b345f380810aae216441f8e3f10f6132c53740af86722cba012c027015e0092170d7851bdd02be1d98810804b009c40480250752087405742c78a060452012c0270752009c4088024846b32346288c612cce5292012c16710ee00340b380d11e7e49f4ac180250f3e5342012c1a3001a009c15c82c701a249f40d3958301b6059c79f877b0a2e0b8433a864902e2020401285570c421adc3ca80af06fe44a47798191265201cc4aa859d046a265c839830f06320b9c18b8c8c863343e462b909718e90c5e012800d0572009c0d182c705c2059c79f877b01a249f406d95830c421adc89493290f2a3bcc4aa855702e2145c0d380af06fe0644039859d046a265c18783fb0c920b9c6448c5b18d2268c5248a8510424e8a187c64918865a545248ee485cf49f40d386750c920b9a11ac977046a4c0c1c082f387f20c0cb9342e79de62554bd78973132e41cc173969b1afa5482173c4f10c0a5b7461d42e182ce243443b8e491e7d0b1e0b386630752388c162c877057b0344080927c8573009c019817105723dcc60a42b9804e19e401988ed01364b44606425f865e0ea447393352ace097c144c085249e) (ReplayFast.packedGroup 6 0x8f45fe83990b6232340028c850fca566464d86f50c4a1d2435b92d118a258040228d7713b6299c0918503227916c62ef927f182904462d881108bfb1d0c54045df8ffa0d7c6b895390ffa01dc08280ad0cc60d1a296cfad01090f1e6ce909080ef178c03b428f8f36239a03bc28f191a04140f2908312aa0ed40028c9b24320cbc06b951116b207d474a8d531de2318403b80db08564cbc57c89a90c5e5834b00428faa5a07969828083902a0cd2002cdcd078e0794630808318a2041464d8c7b289e5394325852d068e0a3c2fa8005191a58042ef8337133e324ca6596dd2dc60ecc57c8bfd0fd6460a2efc08303ca00146469601020a0f1c296834718c2314463d864b29ca202464d95371c32036c0e783a9065e49d493e4005851e0f1c2969599020a07941a38c610106314463d864b29ca513c61f8c9b0ef252fc600914b15fa3d540028748851f0f1c296959903ca31840418c5118f6192c08294e5289e326c02985df156e1d241478c8c8bbf041402983c70a5a56640f2834717c631840418c5118f6192c4048c3f1936073c1d4832f24ea00145fe927d0732011406d91668a5b2024296941f182914b608283c7187e326c21b8105078e539463d81e518c2020c6288c9b23862c5464643c783ca020c2968c8d1012428c72f898d182a2ff448483c7194914b63fb8d70851f2a9c55189a91b1e3f7c69c91e883cb2024bb288091ace20240f2880925a5079633180ac81070414296866d1e42203c6c4828f0106566478a937518f607944aa8c9b100617cc26f91012926595c87186b72996404c2eb8c1a851f14b4407866d1e4202b42f984df051d14b640186790a5a203c68a9375050914b66468105193630542ef86852d5e5d248aa8bfd187e0e2c119836118f614b463785f91c3e06ba2efce9b020a4e541a345b7a9c249f2082c1050cf216dc79245c78606289a2dbc815020912560fa825488cf238419780571d760d640c69473134e10a493988a705aa13144224105ac2216dc4b98467020a5de46b997d10c3612547ff4105820a25cc64689092f5e0f1c65e8c1488cf2ff42db81ab18f631440828c610c96015cb3385c7191a55643f58a891a06119c7a096fb050621ec51f45c78356225cbbc8365050516de0d58c7b18a20414630864b00ae599c4b987df102e1ff45fe8c8d2ab25804a528a8d1eae08a411989e510f630544d28c3f0752354c06d85ad0ece2f8a2d6c045171904164b995710b56041443d889d113e004494b894f25c6118c6008f8b0fbe205c91a4105aae216ac61f897303563464684894d252e290417f8c152dfe1f7c40b880917fa3c7c08245ab92e61ff444b8dd70b0a3464684872d0c6643ca2c2c9731ae5151e04584632e4d14fe3be85fd22a514ee3be84b90f510cce19992b4813709846ea85ab132e015c04d453984c21ba482a9073132e17d42d588592b921dec29c929f0e6d14d62a3862284c301ac211897320e504860c196ea80d714ec01f806b1222205c090825d0a7609845ca406b8a6a300429d8b9500ae083c4cb84330802244403586e90b0a0e3401f8543289a48641198f8f1cba28cc78689ff149e3e9409e853f10fa570a29fc6e911da5814a21885f241514ee29d85ad0a7e49fc2dac5f52e1516b629d8585041e015c4cb8535180210cc03586e924fe150ca26941f10fa358c57c8f0911da510c1d4832f168e49d4b22927d249e1fac5b392932eb645aca178b2918ae029437d8baa8a77205c02b899711da37eca21453580ae265c21186e900ba17d429a853b1ed616b445b941f0b6a16dc76b97810402173435a815f0efa16aa2dbc6e9084614d42d6853b116e507c2da805d222617d47b583a92acd16d62fa805d034e4a4c35a85cd1f4d16b62fa853b1ed6108c02e85ad0b6a23fc48088c31d1e1ff430f9567115a59ca2dac53b075214eca0f85ad0bea3dac48685b5040202ba2dac5f50dd216d474186b52c0a165c30997da8b6b0cdc0d3815f0f0649f22d6c5f51ed60cdc02e8057132e1ba440b83b302424dc4bc0804b0b5a069c1c183e307da371c2d545ad8bea1ad4b0285c10b8d00fe3fe858b007e007229dc057132e17d402e88ed288620dc0e3833122a6042c3be936f2e8914d602e86e926ee225403896311b4d108e37484230a7614fc6b290730b5a300448386790a6916b629d853f0dd235944cb8423041e24441e68ef3172a16b443d888f1d82513457c8f0d120e3e3c33e82608b5b16b47c485848b5b1ba429d853f1aca2e541078401132e108c03585ad289a2bac18888d710b216aa2d6c3cd0f0244245be8ba92c4a16ae47694428a77108c107806b0dd23e242c285ab172a16b4839805118025a0c48489070b6a16dc01f853a8b6f30042008aeb06224d8cb7f45b5972a083c839858511de01ac43d88970a7608cc7c78a371a0623b43de88f120f516b62d58b951f121614211820f00d6015c4cb84371212241c01f944d1ac62be478490a50cf21facb22403fa38600fa2d5c4231de514ee63a853b18b516165f9853b17dd1566006869c8a7f31dc62e853b8dea1bac4cb805700a514e62fa8f4b133d108e21189970a721bd429d449d808a1a3424e83168a732024adb453580ba17d49bb9143112a217c15596311e96210c67591992de5108e02b8809013723b483d406b922214d4211820f12ce)) (q (ReplayFast.packedGroup 6 0x319c32687b511fa2b5456f8ae11b1e39bc4d58d6b1d0e452c4cd90730e7a5054242848917ae0ff41ff82ef0b7a272451488b120e11ed60298c6d11d6319c4a087fd0fbe1ed45f88223237a4dbc54d48b180a631b4302966f18891f260298c6d11621f22462d36f0f3e553a45fc661229d22d6470921b09c2333a2dbc77f0ef226048bc83a70b6d22c6a018c70815710b456b8ad515c227fc66889ab1d520f5c1ec848509060b0405589e6915b035ca6048a78f0a2f02451c77d24391186448896d08c2253243bc89119f919364018c6500a631b432b84070c9a181462240cf8cf6033a267c7890f0e20f42e585c92b163412013c027099d00e64bd8039252e227c925403992f6494401c42f18f72261c0298c6d11d60bc4633486b87460cbc1c0484780a631b43fe87c8906b036c70344ff8dca13fa418cfc51f9206d4415c183002d151e0da854681e749dc27087af043a0d4c07948278cee0e9c2b3481d8cba38c2409c159112920461ad83570666088c0b3959e819f059cb8080ce900f059cb8082d69007014c63693670f911ff60298c6d11d64d1463347f7866e5284090c12107f11fc618681bb0ba600421a2c9911fde0d123f7d091088e03745bd47d18bde202c46a409785620aac04b80110ad24b244f646038896180a3e4c8e918dd1ee63b18c6e88af26442f485ed00224dfc5508457064655923dac05318da1fcc3f487ef188a31a42a68c668f5b0cac1db84a48f43054c399479d91d6319a3ccc1671bda0b5a3b3c1e10cee1ee47a2937f2c6e25c402644ab809a3c0a078c0f10cf612ac09941e99026088c336902d03d11d8e02988e918d91d86647805718d11d7619e964c8e7f17fc3234733a4620fd22a6c54d09be3a222a6c7f90ef21ccc2a688e68e671fe4399473786fa40fa399c4df02ce087472240cf82ce186430e84db019e01ca383c779133207749b5458ba68a2a6c30a936f0f5d10163f38a3e84074d5499f40b79732254c42083e90be6210441f969304062e9426c80b70c8d0a06a1f8b848107282c626858b181e10145f38083179a494c60a8707182e154460287eb0502301c27886531b9a302c5ca8d7714ce44f42659721166e3042140c8090b16020c20287070aa20d4414091a11cfe036c019861709c2376c1c58663120e255460b8c0f179a0eec6018733044a464c1ad847324160fec8188c1114a607346c48c0a8e67300c35b8083080a162c3838551180a305c5e692ed2652302ca3481cd0cb222f4895874886a3376c2f986630c3e0d4457445518092203c33c84df050a15442f9850128364dbc8a747078e0e4d8c6024707a4a630540d58c0b00ae302435d858b181e20244b98d59180e2e549938a850df7280437ac00d0d25162e929803f182910162c58e4124a6020c0258817077e5b2c2024083a60a178c04146df865e33ba0d7c67b035d1b2e27081ee8d53537470446a7abb6342a230c46308c2004444e885b1a16172c42183e112511a867ac88971ae65ccc2e78a408d2325549b4468f8fea434444b96ee886b295c8444239847210d41b34685873e4362336c9812831176e2ed873f018e121231dc6eb151518be40584df0ce617bc9768d1b1f2d18b606989811a49183e56f8f5515aa363cb50460d874617b42f493d12df9181e19596348c0b1984a2043b59bd619f41da8f7480eb0cdc02e85f522862254354901b0da601d499446019aea3f7a2a4c6750d8e5a8c2fa85490d4620dc0af45b19cc231fa206d78f1b5909663c28783019620720ebc0110e2e3af207bc1d701ee04e212bc25704b25644185906286870ebc224834307060e0420696eb1f92366c12a45038aae2f12236c04924d64bea07ec97312fe03f4aad43cf92e60da67c18d09252e11b211ed3e9252d047e4b983cf21c1041661a94e5229502b64c68d5680ef494c002406386d228c408f402382b20fca002c005004601dc33c8e9b102a02b2002c02300ee314411e86632ae202b440b8c51047a55c45fe8023182a16c4646823300ee2f8c1c98c51047a00cc3318005020a326c61f80631c721b6451b86691a063c5a11ec023182a16c4646807717c6318411e8e6117f908f60118077020a397c40b80ad0cea0d1a011c0231bfe31ea011c07717c6008c324865925a2314203acfed0556057c4218d9b0aea0042011c73b0b6232340828077000a008c4aa94e5167e351cbd78e9b075e198c3ef9601289e01d45448d030f7e08a40578d53023745249e540758c4e3182011c73b0b62323403b8be3000a32142818c610cc6351c61f9599047a2ff43f2839900ea314401180450452046c55f8ac11cde2864091827101820ea410494d08237198c082823d17fa16c46468005190a1f942f98c9b0f7a3b14a6540758cc64b42011c50318c2198c0828d47047a2ff461f807717c6314402280750dd2008c9b98d2901b62e344f08d0309ca16c46468005190a2ff43f281050b6a461a03ac07717c6140c63086631a8e30fc39d8105047a2ff41cc95990b62326c08d8af915fa277c7aa8fcd00e9177e06d862d1512340cb8187be8a0716c464685030cf2041464d86252c02180411485de8c03354c778842b1721177e2d88c8d000a3214281867918a21f8c0828c9b0dea5292281c10519361bd431285b1191a140c5518d7725a25802281c07717c6351c61f873b020a) (q (ReplayFast.packedGroup 6 0x49dc2cf859317890a46059914305220af44094291816601d41d74247916e2432110c0b300ea01ac2f991430442091c148815306850a462f98663171201b4037878709a2136425c84b71c6a55f4321863f0bf203549ce906b01f2174c39a4247844217cc8a180b300ea091c039807905220ebe15e8343867e20e444942bd8662406a148c0b120361e1c2b695d2848f01d42f986630442104415583f107ea238c19f951f19b212fc4c742218be6198c059807510664df41fa8fed00da47b404940b3866202ca0c3c5a50e9d05e641f8cb70ada2e2403940b380ea418c80d80b305ae494c33c86750cc6192403a9063203602cc12382912d021e040b3899f02f208840028cc5023d02ce03a829107e6418cb40878102ce267c80d817904420ac415581911f224bb403980050b4202cc0c382bd017e01e430f91730c9219e408f807519890af603a906302ce406c61240b380ea418c0bc82ab05220fcc0c8807302ce406c035808d184a059c05980be852305e403a90632d021e0441e81672036088415882ab02a602c40ac8073002201e415e92ed0b42167430f867905210af603a90632d021e040b3901b016205e4155815300e601e41588159002220f411084f30c4219d433c859b0523145c2ea97290e5d088615882ab00ba4ddc99480110b96478c6e283ef257105e603a906302f20cc480d80b107f105e611081790b4a165c421417980ea08848f68178844301d483181670c3a188433c8f771df905e603a88bb00e501d60bc806b00ea0fb41f5901b0522059c0af80b102a606cc1108fed10860af42bc8e550b2e188215ec4770b9634620bcc07507d60a4480d80b107c605e2148d143052217d403a94df07d64f12148c07507da450c2fa83eb20361e240d9806b044232ac4db8d6508ed0186159806116ad08fe4b581748167059c03c810b0cfa4b5412340798cc6457203ac331203601d4204817923a602cc612407580ea014c03380050662406c215806b00f223840b385f3047e474c93b841319ce21ec9ea8221011a06b423189972a262be457b8f0914023fb45ab8bc501e6155c2ca8593052214e434986bb007e146c2918679102a152a148c6750edd01e6198901b00d6450c8a98d3f184a02fc0db807904420a4415583e11dd10a466828843262e49da110c8a9248501e641e8d0524ee165c2ca862080eb01ac02b85f500ba450c03a8471060a341493b856f25d501d62fa8603296215d436793290d6a102c15587f107ee238c2b8406b80f201d41d4960d00d60cdc03c85f511ce08846ed8ddf2f76498c994829109861f1c9c082bc852301e402e901926e6116cb84422180f20cdc2fa88e7052201ac110877f0ef21df4ab38f752b060d0c3088a0c868701e419b85f511ce1dfc3be815f0c421b3cbed9328852319d4b5197bb1219088603c806b0bea33ec03c9253000a015c0358d13205d01ae03c9253000a015c4cb805d066e4dc41d99781068610ac2248817283e24346ed89090096192433a806b12aa0ebc9c1950d154615a435b93292a420c9c14888ed04420ed4624456986864dc41d98079102e376c4848955121a19d419b805d2f02507c02583af0bea239c76b820124a619248f1815f0efa04921dacc7f248a3202092c0050d7e2b440928cba875f0df40d391b92c0d0d0ebc683b300f2494c00283370bea239c02e835f0f220e0cb93815f098640641da81a6858f5c9cb75806d0306499208fd5df0d7e2b44b4682c7197501e608f807885c307f40908fd280f301e403b424782ce19f4a9340ad8f121d7203cc079075e02b403c927f066e0d7c72f8e01131a0d0a03cc0791bfe265c93f8053048e56dc3778053132e2444a87826115ee57d449c426194021aec37a424780f20ea4b068261048e217493b93b684c30cdc80d927f1bfe23843c48c251d8a1c8ca80872f0a2e49dc130803d2f0222542b485e50ba9098619b8def07c602fa123c3372d02239c11f82472bee1fdc6f74079866e01e43bd9681043a425203cc9111bfe265ca87927f00a6202403c82e118ee311c63a8e2f0c92198c1308c5725623f1a03cc80909be2d1c33c9375050a438c2f5807885c3114c40492d305c1161632c85ac85c3265c02986ef0d762024a0f89111bfe543c93f8337075238bc93a864902ce49f406d8289034e0d5c20992771c3e1384310859d0b0a24e449e887b0856236417082fb2e4d161657c8afd13523d544d19520823f117c2c2811e8c03180458747fd9fd201ca3e4cc0118511ee64cb8c988f6b257c5f5479d9faa211442092bb0b9a52823b1c621153613843d3961a8e7b418c1988fab10b203cc41f80971c5919364d8929c8c1f216426b43fd90b21dec4208ef9107e4664a1342f18f122852029c2f1183e014c63687b9082a44b43ce42f180a631b41788c3307fa0e441cd839d18122fc45eb860f065e36c2307c05318da088c3ce43fd8ec631bc0298c6d100631941fe86570cb631145eb88472c92486c3ce447d88662e3c23e89b105820f5a2dec3a7065e4724859934e87fb0ff43b18c6f05e230cc0298c6d100631944b487c9086624c459688eb0f6a319c47e921b15aa2b7c570860f1b1e3d544d58e872296266c71d90730c0a50546228bd7039a004c24485db05de2e0a1fec76318de0bc4619805318da200c63289690f9210cc49886b711d6) (ReplayFast.packedGroup 6 0x516cae180eb90fa3972048d2532d1a494c04881ab1bbe25cc0758997005200140e188ed2a75070e4cb804d006629540148c01000a070c2da824791da30dc6398bf517b61b5c99d41c38052300401995b711da30dc5fa8bdb29563202075c1ab1bbe25cc4cb92530066344c00280eb010506ae6899253000a189401983a9010601844cb80eb804a42e2048d253000a189401989551ea25f346ef80610752020a019c029035603ac4aa80912a723734b1183610cea30e45f58c2f12160e2c1e083a9010640c467a97c5146e00cc68186d925ae1394334412789e21802075c029180201dc0d589970cea54e46e6898b2c46241c485838b1bfe0f04041903101d603f47868af91f421ba42a188ed232d03f60148c010106480c84890df2b1d03ae4c58ddf2c463734983953900ee24441af80fd0db20cd433484e52d1a24440148c0111da32cc65d953d186d00961af8025066a4032012cf51132e0d7c19a92530052516c1af80330d6e03ac5e580250d7e1b4c3bd8b6e81d700a4600844101d630d46178beb0cb21fac119835d008a397451b8a391112221c6f48f5504e209cc9558cc081d7494c002835f0052300485f8bf30b66311c9868ab52bbe011451b867f212903861af8c3117aa0e3c0148c011862100462b85391dce42647d0406180c203ac07040fd8cc617cc30e9263024e00ca075c66324a60454792881719650386030961117dd018603086e9035603843318d2926e6036c272823304ba25cc08a91cd1a26158a070c09b00ed01ae0d580291aca25cc44880fd20ce0ff44a685f30cc64a5c18282ff1dfa448c5c48fec80c301dc0d5806118ae198c0d58911022a577a030c06100d609741af80e12ae20cd45e840e18052300402b80531f1e0984519406b805230041bc8663022a55c4af0406184ba00a4600835f066a2f541bc806080cf070c070843f028a0dac78689be80c330c448882b8807701148b7402980d6091c198803b0052427c075403bac46091a014c02905222f44123867500ce30e401d8c31050606ac4cb806b00c2020c5f58233057a014c37f8e612eba30bc3f28765186d0af612382910cea0cc42fa86c72d46152447384bd13160d8456642918016091a141c2470016091c4aa802900ce01ac01d87cb2c461a0cbe242478052019c035803b0106091c4aa8283186230e47a88f8926c60cd45f58c2f1cc22f42123c2470507494c002803b00ce01841e48dd51ae21f7c40a902e848f00ec9298005013600a4033806100d6020c6188c39048e015c5168997243230bca518bd115f226a482e4247805230d40338c39007630c492980050136014c123805d185d091e9298005005230d40338c3900c230ec9b18997044321f405941c783ee1ca2014c02908ea02447a8806700d600ec0419253000a259cbe68c5726c6584419a8c4717e639845ec4091835601dc4ad899680a309845424029a4a60014476803b00ce01ac47780290f72015c0d5805118fe316c63a811524a619f447b800480a323bc01487b90356015c02984750076494c9b18973000a108c0288c5918e6312402ec261150a4c9a028c47511de00a43dc936300ce045433e804b033625cc40495d5007606ac028936300c20a0c9de8949066206442a38ff111761dfc10e8413209900a603b809100c205b403381c7005239042a8402980d60184048816d00ce11d404181c700965b34198803b1b9a0644110805d08ea01ac0418437048e2be47848067012201840b68dcd2bde071c01d80530052042e47b8c5a80533c240338dcd00d60184af781c7135224c401d808302164c9cb4d802884433354623410b9e1226a43f580752bdd024623a806b010610dc1108246805311d4033806b0076020c19881c7032211b4b668551012200a43608b73147e2f7202ec5f500ba239c41b810b0efa5d12123c93100ce01ac01d806112765d7cad58dcd013508860358083086e24c4033803b00c22be47868221021e0e3c7a4959718b65a6c2ac422180d6020c21b893100ce018411085592b5621f40e38bdc844332040e38bde832303649b78b6e80f31a2c5f7403b80ce018403580792be6494c1e78005132e0644ab8816900764cca0c8d253000a0f3c4cb895b00f255c461b8169a4a623b400240798cc601e42f984d917121df45b740798be620dc110833f0cc617cc03081692b06187403c806d0322555a03cc5f302d2560c03c823f9d9601ca0b4c221067e17cc0b442218cc617cc0338221016256bc45f96be844317cc41b417586e6094a059c6ef04c2423a033c067000a01ac01f407597964c3c5f7406180d601d4059887b04420a442fa884702ce3f147e48183027a0af4030817520ea08fc6648955132e45445e28dcb0aae44fc57b4061857a08840028539052217d4423807502ce3f247e28183027a20c415980b310f60ddc030894f132e597c57b8a011fda140c34d406180ea0a440b38fc51f92060c7f6895500ea0a440b38fc508220acc1bb82bd0442001429c85f5108e3f240c18017011a04f403085f711ca23840358bc501e6155c34d8a93140226a455282470c9219e433e8609120623fc2898ca706b23aac3ec958d204a5482123c0750522059c7e485f5178a3f140c18017011a395403080b30c460d3c12342bd80ea0a440b38fc90bea3f140c180170352018441886750ede)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x528401492150c8100a639a865f25e9009619b82012bee0e2200ec4152259002e0028c5f233e3bb2002c025077600749298dd52d1a0094ab892531baa2b44030802500aa19246b887df0016494c002957101360eec00e80330a3a4afc4c68f891baa00a40418273015e08a4a52402980660094ab8800b24a6147495f898d1f123754014835f0a4d018601283bb003a00cc28e92bf131a3e246b88dd52ae2002c7e5808300c205a45ed85b117e9018601280330a3a4afcab8800b1ae226347c48fcb01060eec00e8060807f36045c54033804a3a6c0198c432ae20092019c025006600fc0058c46807f3a6c0124033804a3a6c9298cbb004a428c012952b004a3a6c041807717da00cc5e980e5072601e402989a3151a28ec1b58233007e312a03cc0291802015c9298997000a25641e340779cbe0092030c06118b501ae37d8a4c80b32e5c34d40338c9603f2012c0eb006657cc0124033804a0384025803f00660164035925314c619240cd812480d7097c0124059804a097c03b803f004a038402596cd12222b440148c01012200fc041806b00b20094070804b2d9a00cc11a84f100f230ec61b96110fc6265c818975a80f3244472586be80eb015c029406b98722f747258c5a804b038401f809124a60014012806b00ae01e408a8075021630e203ac033012200fc0709253000a009403c808300d6015c02986bb0136018403a8a930de904564b397c480f300fc070802524a60014035805712e600cc1738e030c92047a035d253000a00cc01f80e1004a026c02c8091005230044cb8f5100d656f408a8171065e2be457f8f091356570c08d8e2f0c9205b4689888d00f25b742788bd31e0e2fb20b6c03f00b203849298005004a265c0198f5100d600a404d95bd15f23c2457f89ab2b86046c600817110fa06ac3de88ed04523f8c6a98ef122920644aa981a7257a0dfc398930328e615ec358411b8fbe2024a3e40fd8c9e2f4a070ce4101c200fc2a840e1807e0384929968c81c303f4070805281fb016401f80330052015c92989971ea23904002960d02da0e2c1d48083206203f4a2d95c310fa1562070cf731c821a2401f925301fa070c08d4069afb230da02cc0e1007e01640758e4100d2494c07ec00526c601aa03ac083012200a46008f0d1352340403a930f1f1e2f42035c03301363d4407e406980b219e472080eb007e00cc0148c010be601ac070806924a6070c00289971ea2046c95c902105ae3094994861f10be53540f28af91e1a29dcb4641e5902a00a460090291f461ba443d91a326e5046e0148033132e00141238c0081c33dcc02c406b8cf2203ca494069a87e01a4280895d1435016692980eb007e00cc01480e100b23d44b08806b07520b9c76282730f66119a02cc0e101d600fc01480592c2201ac1d482e71d8a09cc08d81f508cd016607080591f120792070c059007e377c1df802480b30014075803f12aa25cc08a80590636009202cc973132e255400280eb00660164070828301050166002895512e6265c01f8033013603ac02581e50336045402c864904b22be44d4869f050700144aa8973007e00cc075804b03ca066c08a80590c92049212cc03f005230048a59029127a30e46188c2f186e10ac27887e30bbe37ba0f2c0050066026c01f899700523004075809102e203f42da805303560c043da8c3117a230bc3f5864f061d06ae002809100a600fc4cb8029180200cc04d8171022a06ac324890d1012091a0d5caff13562bf47aa8af913521aeca8d93272ad22f4c7838c2e81fb265c0149031201a03f208ac997005200fc019838b077e0ea40129031013603f6b6c80fc81d7178c0f2925301d504164718258807f00fc00e4091812200cc08a810f24a604140d580250aa2577a0d5c1ab007f494c00283a9007d070e9b185ab004904160199253000a06ac048810f0052315c04d81c315f204149b18c470752194cb304105806600a46008105132d070e0198c57005206ac048810f1e1a0ea424641ab806606ac019801d18ea070c4cb828318ae3d4461a80291802494c4048005121a026c324914b2c1a2be462389a919d10a0e08a929b091e00920e1c1c312e6377a0e1d7d10066315c08a8bf3012231d40e18b47188e3984173808284e70cbc5ac828924f9046e6a98a71023504561df831b0122043c08a83bf2002070c025819a838700cc0d5d2532bbd04569298033022a2014048810f0052001404d96c51e4a1924b3041158066315c048810f005230044cb9253000a026c0828af91e1a49fc2464091812200cc2f18bd881d7507c33e80330052414406b9511009a0dfc9818534812300cc5ec867d078241444868815009900960268033005230049298005012220240128c392f9a31d43318ddb022a0e2c4cb92d30106516c85f8a5517b9009604888090cc638bc01980eb03562fcc0148c010122198c08a8997086620246ac89551bb60e2c041930d004a43dc72e40eb8122198c08a8997101235644aa8ddb071600a40198beb0752020c8188025046603ac61d41ab812220246ed83c1005230040489253000a198c08a8997086610044048d5912aa376c1c5803306a2468406d81ab179607347698a53149e2fe44ef80251c5e22f20d5d253012220240148c010cc604544cb84331ab225546ed838b00660ea404180250466) (ReplayFast.packedGroup 6 0x2f4a1385e90ef620fc02b85ed098a15e44a896f90eb20a940bc4047808e02f4158889110b20bc43bd883f0106118c008857302ce224a041c047017a224442c82f10ef620fc04b8e2d24ee165c39e4047816e2244023897b1295011e3bd889110b220fc02b80bd01de2e843d78e550192202c8cc880d0fbe02e405b8083008e101c02994271a1625545478ad509f623a447940ef8ef6224442c883f00ae02f4064880b233202e4023880d0106101c18291fb2a5e21dc4748340819321643bd80c881731dec4488859107e02f402b80b9101603263d58af3228d02e63bd889110b220fc05e9199025e1dec4488859107e466405b8047017a203402680b9150e25ec4d2952f152a464424b88db17420ad424c87af021a04e430a813081732034448877b10b220fc02380c92332020c05e942712da23a4b82951123f62e8205bc0470ef6224442c883f017a015c2e583651caa5742023c0830ef6224442c883f017a015c0bb896d016e011c07740b791221dec05e80b912a602dc1f48b98816f224405c89532dea21643bd80bd17421eac867880b016d02e642c88910ef605dc4b689550072020c41f80bd00ae1cb494b872b056205841818e431caa1c4c05c880b228d02e60029015233223643ef880d151e2b5466888e9191a37049884083800a1dec4488859107e02f402b8c7901062f8405c803902ee281461e896d039a325c83680fd020e236440587f5101a40545fd810b0dd21cb494b872b0e920ac47218aa718523704a25410b912202e442c877b02ee20fc07e810711b2202c3fa80b6820f1dec01c80bd05f60b44307832c81fb015c2c985c1119a042a05cc77b1122216441f80570172164c2e091990af2202c29d40b98ef6224442c883f01fa3be40834083810602e2023c80b00ae00e402385930b82042e29d8578808f19bc46c82fb05a20cb402385530aaa141472a40b98ef6224442c883f233203f405c8107800a313c63c855718be360c0648c8b1d7e0d2c07540fd817a2164448896d1aa2509a075c00500ae014c6c18c9720da1a4a064ccc70fea103205cc0050ef6224442c883f233202f414980b9007205dc6098c3d12da325c0649297056205841818c2911b21c4c216840107ae2034521944b17f503263bd889110b220fc4a980c92dea1f2423182f1002217fc2b985c92cba191a064c0051122254c953803900ae0f3417494712b62216457240bd90b2338205cd0b71ef6251c661408390b206ba016c02d00f70014a38402d80f60cdc22f8389005a3f4c5da83031fce0adc038806d05a20cdc22f8389017a4a9437b88e10efa3764008889d1bce4e42016c33708be01ec1c4802d03fa0c0c1f39726805b0cdc22f83f9030601ec1c480571c3e02e40648083017a4a5c00d8e0703ea03f401687b1011a0f0c32386410a661452041c00506d2020c03d81831c3e368c19b845f07060e2402b808f0116092c18582fd04a2058c2ff8581069a03ac46695cd24ee169c47481a081d723643d8859b01d617c4298864281d7166c2a085f08193368c19b845f0712032405e830b06ca4e42064c33708be0fe41c480570efe07d407e81b5005a1eaa05ec255112e331c3fa93910b9e4ffc99640b9866e117c1d2838280f7117c19b805700f604841f8407b80f6117c19b805701720c1c9c8973f06ca040431c877d1ed502e6b9382b700da5baa03dc45f066e015c05c82ad00f502e6a1d80fc80f7368c05c939100f6040ca0e407b866e117c02b82e100f6020c05c939121c202f406d88e9000a015c0298c5f1b0631e40288628817b00143248b6d291e04a42a688b7050902e619b805708be0b8403d81b9252e02f2041c45f066e015c04180eb272202e407e82ad03fa4a5c1c4807b017b0e9c08340b988be0cdc05c838905e60cdc22f80b907120e0c0758b132722020c02b80c906060fc40c1849f02c602f40588da3000a325c19b90c717fa117c1c48251191a1fa404786e906ca042c45f85148217001463d8c3f192e3cc47b58be31b6e231475840c9866e117c05c80eb2722020c00885cf0b8a042c1f88183198e387c064410b81d64e4404180110b8a173c19b845f01723f9c66380c88173117c19b8057058e03ac9c8808308be0cdc02b808f0fee0c0c151807b0172555cad796eb00de06142be810b252604ac351410b8c7a2ec205cc05708be023c3fb830300f60a8c0758b1327220e9c1a780b91b82042c3be810106c9042e3ad8df081d7020c22f833701d6042c08a92392e4d045602b96eb00da060c7c98bb48217117c19b93ad071103ae041845f066e015c07580fd87e220ac1fc40eb81060c1ca0e408388be015c046808b010606e40d887f727224b8c58b81c7040a22cc45b87aa8107117c19b838901064e449ff81b503fa0fe2041c33708be0e2404194f1040207d40fe83f9036a053c0168d248107225c19b801b08be0e24045808304a9008e19f802281c3210404b883e81930e0c1c48255254a09fc46c409b819202fa048cc7b2b324a2a041c00500ee325a03cd0390fc2227c008407788a6518a030d26100da01c45f28c4119360184b0d86b70db636dc63e40619c42326a02ac0050be6187c1ab835b097a07ec10f965d02020f2a019c00514e630f2014c24906761de4b7040258be63dac19b8025017e057c0ac801108b60e0c1c482510606)) (q (ReplayFast.packedGroup 6 0xa140928121109e21340948849028a139c0e584cd085610ec0fe874315020f446be80a287a304ac324857d0be60f447b593dd02d115f63dc81070c9617749c643d1866e0f42266c12b0f721bbc14284cc89cf21240a286ef024a04a44d88b830876133649f84b58df62bda0a2c6b7148d044602c87c9025615ec3dc86ef0242213c426800510420514088869b02561bbc1428a011305044641087b9110a220c09586ef050a0494094842b087607f45c98337135e1af40e5869714022a9457b80a30e961924088851d02ee05a41e8c5f3196203ec6568f6a828b0484410857b0f1a08d402c87c9027a05142158d1e828b04ac3dc86ef050a212449e8af71402287c5234059825615ec3dc8125099a00342bd87b9024a10cc09586ef050a04a4090884d109e139c49f8af9158628044ff878d046a2124417869305320a6c35b86bd00b21a6c49689b1095e05141e88b83096a16a48e4810d0a921582273ca010dde220c442882109ce1af44d88b83028a1a6a273c883110a208434b8145028632fa266caf7060112d6426884f13620f5c1ec882505320a6c0a28b971706133427384b48af71e34a0182348aeb19847574511880e11964138258831722ac66385cf0b864e640c5437b909215d42bd8455148211941bd440d948222ac11e8511290a5cdc39f437b86f625b42068d5f065915ee2ba896d1ae515d62ba8d73148222ac6f185cf198e01ea2bac575128a15ec5208455109201ec66385c3031707443fa9739031502663c28783065e0e9c8bc9383013115d619785790aea15ee3bc807a8af308f48d8895325222ccc00845758aea093c19796808aef0fb45f14575865e239caaa92468407080c4a745458a123b34820453d8df62a921c6c431028a0f6219dc87f1a95085e19d8e1f035d04162a2811f071a04ba04cc779020900a63ff832f01320e141c09331042e06dc3bc87832d2e00449e5835708b614f4014887128e502663c2824f2dc100a61d291f7005214f497f807310f2109c04c43099d2a0c2466145718be64f1a23dc77b0e790b869fc847a839f058417040b392b202ca0e0c7fb039d003e0e0800e81eb43b407a40e185e203821e7d345079d0dee4b686a0842f0dd41bd40f1842e03c22b7d34515350eee3be83ba8adb1a2439c456b8d121b9a2b4c6890e6900663448018802f1a2400b41638d12058a2b1c6890afd1546344857c8a971a242bc45498d1216020b2c68902c9151e344872e80a71acc02945438d5a014a2a0c6af00a514eeabb805282bf057c029415582aa014a29cc6cf00a514d6369805282a30544029415782ae014a0aec15d00a5149e35280528a271b44029450d8ad6014a283c6d500a5140e392805289ff1c5402944e98e22014a262c70f00a512fe366805289731b2402944a38d8e014a24fc57500a5124e3908052891f15dc029448d8ade014a238c50d00a511b62fd805288d317d4029446786262eca13ec8e304f90d8e00d836288c343bc28b42e185c2548222fc08f0c61108e0b4918883f3015c0fc41c383864182173c2e71d3910364b686a6839f073c38343f988aa1aa2007c701001d065e1c6819687ef25a458343ef8926045207ac0f513110fb6b3e811487d70eb483c43e9acea045204dc5ff01350f9e3398daa87c3203437b43cfa4361d8a1e6c7f30d090dee1bd873687970e7c40e43c981a213a210bc681042d02563558094800300045dd43c38b3a52721e0c0712fb50efeb9a94c8877750fc2db43b58c4a18121d9c3b90ecd0ec63c38506875f1ffc23443a98ef249621c7c97b1c110dfe3c193e286f3182c51a437192f621821b0c33116c50d762f99436852b25e414a4351866e52821a7c97d2a8d0d0e3308bac86830e8c719433d8ef2475a19dc67b2cd109a61d88268866b546408a431b8be622fa0f4c3bd03d10c3e37191a8860b0cf427f404180821ee2181c4a302cd0bf63bf923a85e725b468741d18ef20742174d48702290b9e65c87c885c34ecc08342c79eb603220d6c1ad208d0ae606d862884d303ec13485ff05710af63588052857309249c1838711c6034428793e30fe2191a148c6b500a50946471878504a21e0c14842b58efa1dfc08042b191b22354191811a855b5974671429182020e22144c0d9012d026eb2e809a800b00148854285800a2812141c005102109fe0028d8284e700141b8414d800a053212fc0052b01013e002804e84b30014770424b800a2c12123c005209108d600297c8840b00143d14201800a5a1a0fec0052bc907960028de083870014a2241b1800a45ea0d5c00528e9068600294f683370014a304191800a49220bcc00528b905de002948e814300140504171800a487a0b6c005220d05a6002901482c300145b64139800a0f2a097c00517f504ae0028c78825300145a04125800a30f2090c0051921047e0028c12823700144c94115800a325a086c005189d042e0028686820f001462f40fd800a2f82077c005191503260028c82817b1e0495440b9800a2db4078948e816f059c04282d70d8a187a04bc61d0c4219849034047800a011ca38885b12da11844488d93125241f48e4894d0b2e4b82041c5570d2d015e002936b1826490461e40479122011c4bc946d008e25e43bd889110b220fc05e8057284e17a472a80832dea004423195b08107011c4bc889110b2) (ReplayFast.packedGroup 6 0x1de400e83e102e61e820b6cfaf027f153474b87f5014604fc20590d102da113422591131eca57749cf8f95093623520b6c7f501460cfc3bc87a921a215340b694cd1fc22ef20b6c08f11323d943eb413f881643443fa877908920dcc1b181c707ea05640a991132f8601cc66385c3014d02ee00f817900060164064812b02422124077800502da11a409f81072dc62be478695cb1f5e02ec07e812f03aa0cc4283811e83ab08cc676413f81de2124096812f027e16240864175a6de0c6a0b9c77f1f0d04fe23487eb027e2ae46818ac315f6358c215800d105e0a4c1bb413f9d723c44114811f08920cdc09f8f6a82db03bc0bc8115044204aa051c77d09b21ea200fc00300b203240518987003d04fe15a83888147000c02c80c9014604843e48911000601640958129109205b409f805f80be2bdcabd416d92aa4d7a02fc6ef001a21f45008ac30dea450441785910586017a051c1d501dd00763bc87fb2ead000e02c812109660b340ba80ef02560494142859f15fa3d5457b8a0113fe2be44d48f0d01fa04540648849003a0d7c0b680030f9206bc08680a3125a4d2c27081730a9e041a0b9c5f32161028e0868513060a4c9c0b381070cca3dac07d94328007045400186b70dea144a001c1250866045414280c9025604a4424892d07f60f641eb81af05320b0c08680a30c92192c0bb86a3000604640688d0d0195028e293858f0bb2017c0b980a28a4f583c54184bd8b22017a00ec1250192047c00e87c91f1e0774097401d822a00740644175859a03f4259811500b205d406441ef821a04ac094810702ee45848568b9682eb15343bc81dd01ae1b2cb0b81ef243615bc08c85bd043a1e940ba908c859b12cc08a828500b2032409581211092043c00e921b0f9212f416680ef1d2e586a166c0c90b2a049421981cd14a6358c1ff8afd059a3d5496742cd8252149c166805e8a4f049421980c90252165402f8ee7058644ca259c91700b2032442484b30a4e03f22cfcd631f8e10dc0b64527835e043449889110236049409581dd0a4e04bc07780050fd629d408388f5023e07f40828f7e896724c4488811b0242016406488490b26149c0028595123212ca2cac10f024a015c1cc852d88a604ba259c9311222046c29380ef024a04ac0e6828514a610cc0fe84b30f9203649b78d851df21f7c0868a75020e17cc7b545278a9a074429344b3824a04ac0e6810f1262244408d828503fa12cc3a48aa5154628046c786f51f8e11a47ae80ee896724c40fe8453024a10cc3e48337025609fc3779151063614b4b2b8dc3029a1df415a84b3017d164e087816902c2162618d8581a6de3be22bfc9df062d149e8688e970fea149a2bec4691ed5106611184d7118a1ec2164c15f017d067e2f9866109be456c7778b8924361064038856a82df1fac0228399039a1d245538aa5155a277c7848a011356048c2c2942f0d2a1a4c164816f033d15ee36585bc8a9f5b8c6ba8ebe8a5b138423987a50a4f089411542a781ae2e64462911880bf017c9eb40bb8a7214d4039822501760a9c239851b91460212243c7df0fea121a1bcc3a308a6417c1bc87410b3a3a5c71f8eef058a3704250ce3f08a601241d1877d26de1e548158d3d0942042c2a785d10a350b167ae82c48a0f0e8c82f874109c2188430c936f1df2370c08544bd8c9205a48bb81608967057c2938d7e89273414ac981c6890f4294077423b8116071c04a40079706288c4178589000e12cc7618e4d0fca08ea09fc987027d03d63ff80f4809f0a6c02741a18a06124c008413f9252249c2838da48013002409f40598f1a08d46a88058828b06d40b240598f1a08d4090857b0f722124092828500b211a4289892d07f605143e48433037603bc6b18af713fe121c31083d100a604f40d044878f7204943e48433050a04840778d6315fe26ac57b89ff000a0fec234812b0a42139c30c84bd0a821ba42e584870cca198431a80fd021a3b9c3f1838b00ae0d245e344878dd219243dc8433024203bc6b18aff135604ac0838365028222bc086867b01fa073477384872eb20e6418885d7025e206446c44bd8f920fec09e83d883771ee409287c90866144c49683fb08d20a1409584cd031a148427386190376150409e90db063e041c25e899a863f191c287852c83771f241fd8285024a1ee409586e90b9606ec889831f0022199431980fd0afa40a402b95508afb466c89c41bb8f7204943e48433050a04ac28181b90376041c4cd8aff1356035c1fd812501fa3b9c1c5805706920e0a290c5432a9a014a273d0cb1e76540c2a044cd8f720494289892d07f611a4142862107a2144c2348053027a09cc3e48433127a12f657b89ff03410f462ca961a828b144c5234141824203bc0028b752dc504461b2854080b30a143c682350af604ac4248059022205043dc86ef024a10e449f8af71402051437a41c58be63dac3218101097a2de44e98048828b05143e4414182221e3411a80590f9204ac2bd87b9050a21240a0814502421bbc49c8af7140215743494141822201643e4812b0af61ee43778285024a1e3411a8121109e2134094884907a203bc7e38af915ee2bf47848a011eaa051405181c5271a133432685dd14f626e40a08694838b072c0e28cbe899b1f8c29087ba87a31e3411a80590f9204ac2bd87b90dde))) (q (q (ReplayFast.packedGroup 6 0x202c3fa80ef101a013407b845110d503de090810d000626440048849267e5cd43dc810701ee00442f484e90ba6464418c92ed0c92400c12c40f789fe0c643248259075a03da0d7c0091092000c4c881b3035e06c400883230c1a237a0d9c5e90ba623520d8c12101de2644046808b0e3e13fc38d8df30f72041c94187d1025e04343f5831907d609620d7c77916364d040dc84f68317062c0d793d08317062c00881af8bd246cc3a0418b9322076470540659092103c004823500ca000a0b7c3230616236a0a8c7f516350316191830711b5019622489910746102458484a5044a087419182b706ed018e168831d257500de37485408013047c0018121025221240b7810d02b200dc09291df022a00243bc8e970fea43440e880a31b0a5ce410e812f020a50fc042816b02ce02945698283273a2e7c083825924ee03f44e680e50f920114062842d00c5002609080ef1092000c08f8159006e477c08a885110a604940b7810d025205443e48401085a062c40684d703ba088c051817326de03f4025805700ca0294004822905160c9c5698855020d00262168f8d146628dc4ff8d0307b20f5c41182990f8613bc27580088317047c21680ef025e041410287eb046628cc68389ff29fd05460778125021a047c0a7812f020a1fac1198da301de047c3dc81fd000a341a0a7c80d0831019621681ed046e0a6c04283d716ba290c1c58f0d1f1900de0ac80031092264401b814f00ca01bc03885ed0db236fc3b685a70d4611a42e5854880cb053c4248159006e05bc001811f00ca0ecc07e406580ca041c2f98e570c3d019628f80650219053e4248159006e147c0b7810d023e000c32f8677020e03f4032c0ef1cc2053a01bc15902de000c090884909c211fc08a885310a201949bf861509c2136408681b10cee03f432f81070c22185432484e1023e04a43d281af06560ca40978073072601140b581df032626c44fc80370f72062c73080ee806f05ac3d2811f01ca11d439d8037163606540a881d322cd06be072864913223ff446b88df1e761d643b584a9095a0804301830d07161ee43e4801127ee06cc51c8b71057901960ac84e1000605bc42481af00ca1ee40f0899106520c8c9768073267e077c3b841e1932227dc1a78201002251ec25489510ebe54ba032c4e103ee03bc26c8991021a047c0908931000a00dc10d812f0fd608cc8528ac11a0628ec57d82550f2e099c146807305ca019430b81b080cb264413681d903c203f41c980650f920a8c1b680111172576c3b6428d83be1b74136c4a90ee210ac746426793220ca446892ed209a077c3bb425589c213643d588e10efe095419492ed167601ca12ac99111ae5c7c186830709520b94a56421b9322181c406832b2506012cb8f830b051500de49884e113221e943cf803706564a0c1f0971f061a3f6201bc79f0f4a082449880ef09c213644c8811f024204bc3f58233214a2b0450c803711ae5c7c18684a903be361201bc311065209b4039838b006d07de26c87790fea43440fb86dd1b0907de58d81d9011626443b8877721ba5c6c460832b273e3d943ed41af922a05620c5c7f508b10566001884902b105be001884900d605668ef823480d73a1400140599a5e5ce49c2400380d6016400187b902b203bc0648849135a0034096812f02de3be4086803901d701d4095810701d60d2c993416f935a01d409581f70072047c08380eb15263c344d481d5264e086a01ec97b11c61df43bf803907f23d3412a803c80d7056407780030f7201d402c80c90256212409282852806045435d806b020e09fc095800d0dea2a4c4d49327021a06bc07e8161039a04da035c0030f7201d409580590192500c08a86bb02420a14092815901de21242f9800d013603f403581cd0b261f240168369106e14fc198915303160214462831b0442053430f92770b3a165c09b86e912a64a641f182670ba904de349914d0e91026ea0584d9013501ae006862502561aec14281250252212407e859300d616541af8453025e067c086816f008a1bc43768137085e26f44dc89d51b420c5c0a189dd14021a6209bc1cd123204dc2428da1149e27442bf406b824a03f40e686bb0252047c2168057217e293c03581371e1a1bc43768da1047226e204dd43f0be61994a0592890b4215aca6b8185043a026a110c35706b6088c09c418b913e22744a28dd9002105b62068578807b00f41c4415980b2032400187b910920dec05dc1d10ef21fd486884b1112e1ea410e940704a6331c0c597a111b214c4854401f844a434200ed1db2f22040c1a0400380b2032409581211092000c00f811502f200743e480bb01de00141108ef902da04343ef880d02b204bc08395c51b86047a110c0ef025a05e409781f7023e110411995c51cba1fac1c9821b821a06bc07e41f791c623841dd83790a0d05b605180ef1df20434096812f0fd650fc6c2905f071605b41d1811e82db11047bf415981de29d43f5814f825a04ba05dce970fea028c14690d1043a1fd405180bb0fea1de40b380a31eda476a05dc16701a22c9a00ec01f000601640648931109202ec3bc854d1d2e1fd4868840b014605b46d98603215200740a7822102b2215a0a7d0d10fea086c0fb97a700e6053c1fa4221a3b608840acc08b02b2071c1fa4221a2260ac49e0401d8fea) (ReplayFast.packedGroup 6 0x504407880d71a920ab415880c9023e04ac13f8107021a2c6457b89ff0f920b348ea820d11c650fc7c8892b0c4224b446188b3096e216c3ea8140859b0fec8e48fa50dc604f431084d5287e0d6410a80be8587105492f42998f9e504407880d7111e233c3c08cf103120a62158c39111d63032156ce11024904160828ca302490a8e12780ae819b1424333889b0ffe17bcad180cd179209342a982ad00910a76268878e853345a4310428d893e150a133c5970ac508dea1f935d010908d62468844813b0ccc1ab8167013a50fa100c0530a8606d47af40e181c233120f1c15703c241140af41e1891e1e1c41f41ad93d21e04178883f093e123c24686030022102c01141738dd2150a0acc7791b65035624f84e90a8501ae6df80d515a501960ab8052803f021465a82fd054236fa004c7790fba5cdc76791392349000e004800300ca007c03581e102b205cc047c1ad040101b64bc808d011e17a444e967111b623540f1880d00da0cb2100d0b51d0a197c8bf87570d4618fc93d85150bd21dba0d6c7171d0a197c8bf86190d4638f4b2b93f282e72124001800900ca007c035815902e606b43dc89791e9a4cfa0d6c10701de3a1408686e91aba04540908125000a256c7e38af91e122d9c296417380d6048442480030012019400f81e102b2357408a885301de04940b9895512f21ee40028453025e06b43e483370f92041c742810d09e21facbad823704ce10ac32482590c32187435184e101aa4ce406541ad820e03bc7438af91e122d9c100417380d6048442480030012019400f81e102b2357408a8853035a05cc3e4823504aa1ee2136c399008a1fac2788b6724ce2afc5608f090e021bf42df8a1917460a641768313046227ba11ac10701de0494498800512b63a1c57c8f092da204bc5b3810d0bde202c3e882350ee65db46f983bb00da078a0b9c1ad020e357409080ef005a1ee40b880051d0a0434278826d051a47a457c8f0902e628fa146c5430cee54fc30c426d820e0434278833704b205cc133c7bb2eb6291455c842b15860fc48da8542835b041c6ae80ef035a1f2401687b902e2001413384f1021a17bc3e887730eda37cc34093be84cf1f240838125024208dc0b9c7df020e3a14051810d0fd604bc0b982670dfe47a457e86e10c92549c12c426782be150211bc7c90f765d6c55c8d03087210ec5618afb165647a45c185430a8228742ab8183105e0a740f6815f0a1a5ac445141ad820e357409080ef024a1cec74284532b7e043409780fd04b213c43f58595008a08dc03a81ad12a221ec5b38f57157e2b0438086fd0b7e2864137829905da0be20d6ca41035a17a4b384255929e34c48f24237824a1ee40b884332eb508d626b85ef10165ce4bb641e1803e000c4248d5d046a2124032801f000600240c581e100d61ee400288e101de5ad43d5880b101a043409785f308d2086e08391e91e162d9a100ce85021907864aa892702e1062e4bc911b1e9a2904b4e40a7a22600ac89280110bd2520446c406b9092000c004806b046a1fd43bc8e850146099479f406b800621248ef401f80061b6c001801f0bd201940048849046a01ac04788990ef21fd439388d9014e0cb2035c18b00ca05c411a87b9003e023c0468009000603bc002806b094607842f99657077d01ae035823483ef0e9c9bc41e1821a041c8f486ff15f226a42328ce88317000c00f85e9011e0194004884900ea25e4179933f113a08d4b7c88db11aa1f443fa880d169e01c416c82e11146145c2b185d4803f019400480031092007c3aa87510ea6128c36d86d925da08d42a88e85021a062c0fb81e1235a4cfa0f0c1070dd215b40b881e083ef1fd4b6190d083c31ee409080ef000a37cc7e388d515f21f7c8c1418b8dd2048438c97350e3617cc3dc8171063a062c46d88df01de0014183830b0fbe3f1c57c8f090f7613945d8864305fa04020e9c01b0f06143c2ff84c8836719142608514834712543d7418b8ef2062a00fc0650012000c42484a30db64bb411a8e85003e17cc32f864101ce1d5c15a815103171fd442b41518a2a089445140f794822d4a00fce8501ee209c083810d04b205443dc81710dfe24e457c89a9258a007c077415192f229044a740f790f603dc00287b914824ec207bc51f299a331a073c5f32221019600180650db608d400486dd0db21d02032c0f70006002442481b300ca11449e88491093217a487f9499046a1734073818a80cb000c42491df000606cc0ec899101ee495c424823502a2019432f8e990eda1a8c2f4851480cb019400181b303b2264400481a300220c8c1d184a4834701944248003046a06cc0ec815101ee26446658009011e0e8c27c87ad2056125410e81a3070d019600180f71322074c3b6865f00c9074e4248003046a06cc0ec8151132203dc92b85e90ed6019435185151d3106ce07b8003132200244248771068a197c11a806513221dcc2f493d10bda12a4191818a836312e425f807280cb041c07b8003132200240908849052a1ee4032841f0c1a0ecc9bf841b046a18bc12c86d908423a5c270810d0ee604bc0778e3f03b21fac3108319035f52542a040658006102c36c806481ef000c4c8884901ee350c11a40f78006362c0018009052a04540d787df0fea03bc3dc86e9024203dc11489131e8d03de00481af0fbe)) (q (ReplayFast.packedGroup 6 0x3a606b812b023e291cb0d892d02321f2407883fb020e09fc7b083c715f22bdc57e8aff01d23c344d489ff1eaa26ac1b38fa507ae121424181f103960b040f7829e819f500c0fe87b901724d9c095885b023e049404980fd019e03b2099c85b0552233c4918f91066246340c8803104bd03b608f86c1020e17cc523961b125a1f241fd8ee7149a292c4ff8d8f07b24b2c09e848d00a502e605c82d880ab198402a8a5e81734d9c08f8125025602e4067c6b70a264b2c37784b480ab466c02a40b9824a047c09580b9020e3b6c57c8ab30d8203f406b80031a9203249b280ed10e6388446189211166060429496490cf604cc06789cf11c2188c097820903ea132c3c987d70fca03ba0c0c107019204340a0810f02ce00540fa934c821f035c3109207096e4042076c121024a047c09580b9020e3b6c57b89ff15f226a478686c101fa035c13f84371262352406481290126291cb0d892d0f92160c07883fb1c7204340bb8fa507ae05048b081f1052e2e5c0dd40b981da04946a48093015e17cc095811f086e048405c893d2596358c139854101de2e7452f9169063e1882076c11f024a10dc374893d025624c46a480c901264d9405c81070a8e0d94360846901fa035cb248621021a45a40a08053036a004407688c30f365e8a076ca47099902e657f89ab000604842f980af01fa073424283fb125a3ea47408e210512568c16840af8be6504a049d4030126043c21a80ed0dc602e41c581a7015e0c3c02581f30f32060443a82230b1507ce1978215050d01be17c806f065e07cc31084d502022e0405f950702c9091644a932a846f0cbc1a982870562021426385a7119a234c67241a78126043c21a80ed00de02e47108cf2815f0e2c05c8093021e10d49b380ed015e212c0c0c127073a00ca093c8eb17b5045e2198e50815f1b8c08580af0f31043e07686e326ce02e4197838b2a22035c07f810f05f2085431084d522f202fc0f3813104f60f22087c0ed01261b2c019839b11d62fd2078c4db144903b604980b9065e0e2c8e480ff06ae0d5406c8073043e10d2049c09301434d9c1424093817204940c0832f071603c406d80a12a2203fc16f8093014b3aac1c240938142035c05c80ff2a220b7c7c88119020e109c8e48963021e04940c080f101b60cbc1af838b04ba04cc17c82150742188451e84d513a2029405f80ed032a059403a80928143049405c832f071603f41cc812f058602848e4811380e603641ab40a1871602e409280fd073204bc17c82c31f220cbc089835705fa188430e84150b461f24050807526b2069c085411380de044c07e8e21017204941cc855b025d044e05c812501fa0e6409782c31f22060407880db065e0e2c73281130c2a36ec3cc41138172049407e8399025e0b0c7c8838b05f2186420a818101e2036c9dd80ef0226045c1978127210a0e1449382450482021480d84c3098e048429085a70bae1da409593b50f7229049c985e103c9049e1c580b9024a03f41cc812f065e0be447340a1824a0e6409780b9030203243dc8433024e041c0508236824f1ee408680b9024a060407880db073204bc9dd80ef022e049c04941818af603f41cc812f29c2088cb68936f01b2412c8e440f1824a02e40c080f1025e0e6407e951101ae03fc33d82df23923e44b2940f1871602e4092818128061ee41618f9102660cbc17c82fd01b20f9c039830f020e02bc0b0808501e214342b042fd86ae55cc3104181a806060217cc5f302ce1f3c057c241015d0606064812501720cbc1c58181020e17cc05088e7046e04bc19e9567073203ec07e42378a2617cc05c832f071650440258237082a472417c862103e645a426a81010a860e1412281a085f30cbc1a98521050e0bce2868084846f02e4197838b040e0d5a050c5f301720434092832f0716069c06c80d701fa012c1cc812f05863e44050841519e6403c1aa8ddd046e46fc176c23b02c50b0e2129528814304943dc87c9086602e40d380d701fa0e6409780d9065e0e2c16183551bba54a411b82150242000c03987990cbe04ac37782ed01420e0495e841706fe0b460028558814308a416880a085db0cbc9dd838501de08a4168c7e31e8d0b0e09280b9034e035c07e8399025e17cc3dc832f071647241a982b10c32197c09586ef050e021416193bb070a03bc11487e31e8e406c09042c3825e1ee4197810305860e049d28229014200443f18f4707620482161c37d2a1211ba143c241050e1e42158c32f0c2a13543cc8b8104820a1e1c28287036e0bfc23741a78be60cbc1c594d106ae0b7c20a91c9084e3e4408c861d0c4203f426a8399025e07cc5c081012952059405f41818f72049405c838b0c4a024c078936702ed03c6312832f1492394421584330f9210544b18e2d25020d5c1aa81a703022aa401893bb1bba0012049c625024a0e2c07880d701fa0e64097936701ae11a4289810b03ca45a429080532c76024c52340f188d2144c05c832f07160d5c30e8621082a47248b485a30a86249c3ad84cc81730e2c02b8d4901ae0414a0880f10f9e3c6416180b9041a3e4431091690d220ac4092811f020e1f24176842d28061ee41688e512872014a158cd4905610bb602b81050f9e036c78c828505a20b66a0187b8841b109410642b1856200ca168c38b00ae0b0c08287cf1e32) (q (ReplayFast.packedGroup 6 0xac8cd803f00aa0194a2f405598fa311c61a962900aa24ea01fc613065e038c3728513060a00c4042835509863a6432193ff06ea058c716402b8102024c01a86db02d2009c90d8f912a522d6c47e8adf1cde008415f80e30a261adc7b5945f03762b7c7aa8ad51b1e05a46da86ef1a6a00acae08bd1183242b401f41bb98fa00ac61a4181812605a40138b5b11fa2b5427d8add1a0643040dd88eb030106268cd88e681e323ac0344081806a486c371808101e2184427184b70ae103c604080350db6486c3718f910a26009c049818903de0714a1f81d301e107161ad82190389074e0e98551011a172c56d41efa4361b8c7c8830503dd06260498027006a1b6c289921b01023e44309818901e2084e025919b0ae2143ca1f8085043206444008212831300d404980270db6144c90d81692a2e012c7c886b70662018c01881890486020cb2c8ad50f9a363c26e81a72ebe089e6208db717c9069e377945e810300d436d86e503d6486c3718f910a261adc01380930a8e02040d3861709c6006c08484b703de11ac00c81bd2226087c0e190110fbe049c6db8032838b07141ad421f98fa031c61a41ef866211cc0e2c21f04bd069e0498027006a1adc36d85132436020408580e30c3e03040c481a6810305a40418add15aa2b7c68184fb1eaa06ec0e18081039d070e37586ef18c506eeb148522834f23ac0e141898662466c07188e68303312462c932718fd00d689b9403006904660b1878a80cb1bbcade402b95be39bc56a8d8f005656f449e842b2b824f0c02a402b95aa363cabc8adf1cde2b746dc81690dd21bbc3e9870318ee2f646108e8710f658a4442802b17e6108c7b48ba280ab10cc6108be9179e07341e5403580ca0cbc49680350be60a3c02a4035925a250403280ff26ce00d408c41738b32158a032d36700c9053606b86771e320604311414191fa048e56a8d8f021f517c04bcdb5161e315a032cd49004e517c04b8d49125a24ac71080d90232230c013806502ce4d343e781f516b64c54076c8eb2665019604b8d49125a24ac71080d9023222cc461887302ee009c04981e5021e45a490384dd0106006c0328ad51b1e03b40b995bc8233042c0a64097864a025a063c16909ba40c46da86ef15f22bdc57e824713be3c345008f55004223ac37a8bdb189230340348c230d721be47c68447090a122406382eb170503c60b4808315aa363c0cd80eda06236d4b149408812f009ca0a8d4902d217cc049892b125a0154710887110e6230c459916909c6006cad184dd28be0194818808315aa363cade8db502e5020e13188fc80cb5bb4032813d0dde5d7c57b8a01001a1a6a02ac5f3006a1882013c093024a020c01388cf00aa0fec20a8923014a025ca0191c9119e248c05780fd061e041c20a87c907f61ee40649367025503262199551133502be06b80f0812f500c9b387c90f7210cc197812b012e041c13f817713362be457f89a913563b9c07e9511074e02bc0b3862903ea44c2057c10d0dbe2c54077409782561ee419785f3015e406c612862101fa45a477382732c5901569b39403010603fc07e81250256073402a80270f72216c49682a90d6e144c37283030dde00940b080ec804b0cbc330901b184a558c0808505004a02fc0a2864080ab020c01381250126043407f80fd26ce500c42d812b02d21ee449681cd0d6e144c7c886ef2a521d240978aa7154601144ef8d8f02460c0449e80c10f9210ac45d4027812e1b6c095812501063e4421280ff01fa073409085130d6e500c3dc86ef0232147402a810702c23e743a48137154e2a8c2af855d1352363c7ef957b05ee009a02ac09301060cbc04b86b70db6144c7c884252436032407f9529025e04ac09280fd039a500c3dc86ef02320afc0a087c90312015419c41898f7210cc37781cd0242000c09480ef000a55ec71b8a530d3a2bf41ff8f550a490506041832f012e1adc36d85131f22109490d80ff0256049407e81cd28061ee437781190cc2038c7b5830500aa1e2c0028501271a175c0e24119825605a4076c53d0e9102968e4934510ea138445a8dfc812f4d9c04180972a22035c4b183a701fe15ec08c82df2392041c078810d02ee03243e4812b01060cbc092940310e21ee40a084cd022e036c9dd80a4812f03f409581250126500c3dc80ed012e0fec20a91c90f920c3c2198ee72d7a041a04bc0ed1a92032428e94030f7204ac09280fd039a0484041832f025224b44398e2110e205ac06c835b06ae0e9409782271552006c04b810704fe05840d387c91efa3a044648188834f452c57c8afb15fa26a41678f550b1a1d34379864c83130d44682928102ae10ac2b1854719f2180204bc5f3012d03b609094030f7204ac09280fd039a024c07683fb082a47243e4887108663b9c5298a4b01de363c18081ba81db3524076810b125a388406c814d829a18740c0c4bb240d03b66a48083065e17cc49688731c420364144835b06ae006c6de40e986ae085409c40cf891a148205cd01b184a0d6a041c0b9119e207c6a4811f024a024c9b3940310b604ac3dc81fd019e035c07486b70a263e44372892303124b2c37782bf025e2be457b8afd1e1a26a44ff8a011eaa4cf404187c9040a1e0444792fd107e0a4c16983df0322206c8b4940b03dd020e19882ab078254c409e80832655) (ReplayFast.packedGroup 6 0x498404a965d017e05140b28645035214da04ac40711fa2b546c78cd1012e49c2012d4030126009c03486db243600c4060832f01c633bc7c8952901e22b7c7aa8ad51b1e2b5c50088cf123e0aa437285130d6e004c012809501f21bfc021869310f6155c42182d301710306a01803100d2486c28986db0d6e009c099903111d631cc643810f1b6901a689b8030807f5e742014031a806004c013803101ae03fc33d852926ce22b44e78d49155200fc35b85131f22038c10c861f09a20184034965d14be066c93080ec80d3517c087809680c310ac9409030807f00c40098529139e035c9b38d49115a2aa433d80ff004e024ca0a964909e6201c203846903ea517ca7d8e811f52025c3eb8af924c23baa018c01300624d9c6a4803f0a263e4407180610cc2187c268943f06b6071410c81011436190405f8505036a15a2030c03f1f22144c35b93671a92009c030952901f2058400688eb18e6510c034813680c302dc013403f8062004c013803f0c4a15d2021d1e912721bbc62b403f802600c49b3803f1a92009c049892d03923a047d4887300860cbc1ad8357074a229475581fb0fae03c426e945f11d62b540e1946b1ff1010e021861d0c421344299943f06b60d5c09c821504f21f6c748404391ca059c074934c807f004c01893671a92009c0498469125624b40e4861d0c42230c45984d10a6650fc1ad803502ae055410a81f50fb603c4a2f88eb15aa3204a9d948d18fd00d602990cb0a8100c604980270086004c6a480d9006a0c3c03980312a52081c08480f115be39bc56a8d8f065e144c33085f301822444473803f00ca31f46208be500c2073432d86e90c5500c600980431a9200d410386b70a26009c018819b02120194087caf7140223ac37a86ef18e504268cd83388063545c06c830f00e6198419883050062052c0c88085103214041a185e700223fc474c40f1a4c223f447582c680cb0194a9a8c7680870c9401ac013004e024c9b381610086352410386b70a263e4430b86132a52012407c803501e223f43ef88eb0066155463994431846175c54140f182c22b5456f8d8f09f63d5403180950ffe38147ef4035804e4d9c0098d49040e1adc28980431f2254a407c81610dc6038c3098093060a021407888fd0fbe00d493040f195ae2b5456f8a011b1e3d54078809481f331f46208c8717ca2ffc0e18f3681e3025c37f842b0d2a04f4716409598ae070c0e74063ab7a025cad2820e80874d9c0b080d9004e024c02188fd0fbe02dc6e4936f1b09010e9b38161004e2b5456f8d8f19a23d5410386b70a26010c68890310386025c08c4043a6ce081c01385132a2e184c30b80e30dc63e4435b80c100260cc4182803100c6052c0428191103200d412d88e70516130c02189d30bae025205bc8eb03362f6c08e8c58812b058456a8adf1b1e39bc7aa81f9012a31dc63e8c351cf231d204ac1c30e8d00d681e829d0bce1542015c4690a42139c30c4013a80600d47c8802b2436038c37186e50a261b6c01380930026035c07f820d16b6013400c809528161994271810f01f2477204ad03102ee050200cc3311fd60aac1e0809508ee058c2a58244802700ac01a8f9110d20aa407186e50a2603c400c8013065e0d6c5c2901b05a6040405f80b7017b05140b28647011a02f205bc32f012a0d442678244802700d401580f100321b6c372816924363e4428986b7004e024c0f781c5206250fc087808b032a137405b808315aa2b7c5708d8f19a239bc7aa89ab1b6a00846298c41190e2f9460b8c8f185a1fb46db801304721bb42ed8b82816f50fc447850f04f900667c888690552486c07186e30db6042c30f80b7252a45a400c951f2d825452078c02b006a3e4443482a901c602143c38dc1006a00ac0788f9110d20aa404284af0c261b6c0b4921b0a261adc01380930266084c818808315aa2b7c6c78cd11cde3d540108109034e36d408cd7430e9104268188c7d17b2302c610815b18ea38ec3f740f19f221b9436d886905520214087808d0f0e185c0b4881f2436038c28986b7004e024c07881c300320cbc67780830a322b5c2648a010aae1a4a00cc6db0a26151c7c886e5021e07ac90d8133021211ac00c81bc821f1e1c44a904325fa15cc152801081e305a463e8c47186a315c5ec8c730fda4c8437f8f9d15aa13ec962888a8057500c015408188c6058a015c03524361b8c3728f910a261b6c35b8027012600ac06b80ff041a2d6c040940b09c603c426e810f055a2d54295410fa0622b546c78db5033503c6198847305da0f02040cb5b02ee23f456b8ad51402363c0409031021d02061e088bb027a10ac04b8c7d03861a52015c0351f22486c07186e30a261b6c35b8027012605a4040835f2a522d6c47e8adf1eaa00ac94a84dd01e218ec7b581ba81e303c426e402b812600d436d8169004e486c7c880812a522d6c47e8ad51b1e0cbc1af80e30dca144c35b802b0c3e0d6c08582190c4a06ec7b583c10476060408c41bb95c226ac56f8e6f15aa363c5ad816909ba1ed40dd8c5318822f946168db70de21bb424e41bb95ae280437786f483030cbc1ad82191ed60f0445d823b0f0656bc215845b2782191c37480551b6a089a02ac93d18f900ae0138093006a1b6c0b4921b1f220204a948b5b11fa2b7c7378ad51b1e038c28980c10302))))) (q (q (q (ReplayFast.packedGroup 6 0x363c2208745127902ae4208b7d11ae0bec19640a593221ffc05085ef221a4bb2050c7ff0ce609acab7804922260ebc7d880978646004204ac88f035900660ab8fed0031024e73187ff01ea444c12640838fd60c62003cd51000d01be509827080d30ee40ed80d30275019626c815480c70c2424a8e9480c311b40d0828d0a8205740084025804a23940b6405b8e3a4cfc52093a480ab0cbc1d280888087223c389404183fa24ea01bc4e9115d00d60ae84ff0a8100ce23684c50c7d00c60aa854080470acc011402f946621ec4ff936c805704f401b40278b92152a012c16d047a103406889530a1e4fac3234021891a014c00cc1e302ba2252009c469031a060c01a8620800f0284a018033002647243718027000e505405780d7014a109420a83fb012600840bb8019065e0e9c0178ad515c2363c27d89ab00560094020842b0062070c1c180db155e010a020c177012e12146298c6318fa06fc99389a3191e036c8fb90c28057024c013801323921b8c0528007015e50540108177003200bc56a84fb1b1e0e9c19784150056048c215803103860104021cc6322963072020c9a301b60e0a018cc7d08663082017c32f0106025404c96808057001c00c83a72a22008400991c90dc6009ca0a80af01ae109c20a84690c4221c41e880350a86079c86d83651d1604c41c3827b0099006600991c90dc6001c0578027282a00840bb80a5084a1054049903100320094091808311fa0a645ad402590ce1b8c234848d0a86014c1b281b5112a4e2200cc013082a40c48e486e3000e02bc0139415004205dc06b80a5012600640cd809715f22bdc4d48e5313fe23f45ad88eb077a1f3c6398c59181a308c4d180db0599006600991c90dc6001c0578027282a00840bb80d7014a160c213841507f6024c23480190c4221c41e8803509aa166c1008543036a1ba4a5793bd004a020c47e87df16b62364aee82771af500968188ad51b1e01548148b49182e02ac6164021802647243718007015e02940a68d5c800f500c9b380132392001c18786e3014a10541fd8027012600cc475819b17b631cc62c80c91845001e0198013004a00ac003803101264d9c0b4802723921b8c05285f300822b7c737802115c226ac56a8d8f15ba340c6dc8ad713fe394c025841507f600bc215804317ca30b46298c9518fa0e34013801323921b8c0528c870fda105461685f30c4a21c4197835f26d2239c02d8c8f067612744af83a5046e01ba02dc35f278601843da8621008a127426585d90a5d010e21580652b8254cc21993c318422f3c17384670f6900c62f9832f084e10548a2901b184a239c08080bd017d00be56a8ae11b1e26ac24280690061001e0198013082a47242128025065e00ac0218093004e1b8c052936702d217cc0208ae113562b7c7aa8e6f15aa363c56e8d0315ae2b0c312835f0b060fec488802f0856018c0038c8717ca30b46298c9518fa1d843f681cd086210bc19d848b137226d424e8a2915322a74108870d00b61b0c6db400782d210ec21c84332b8254eca998c21179e0b9c3f681cd1c4a01f451095b92b523ae400381f11a4d018e8e4832f0be6239c43886e300c2094431081a107a2150a021c5f311ce21c4371848d0f12406c2a181010a06068412294c52ab9010619788e7010623f47d6878316b604049dc402f95ae2b5456f8ae113fe363c73789ab0042120c242802f00634f9c5f2402f927a24ec71d802f05de1c2c0e681cb08fa2f3a015d36702d2009400991c90dc602942c1841507f6009c049810b0f3207b400c809515aa363c27d8063103e00ac6178c4117a230d460c8c31041e025c2218aaf1c264584000402b95aa13ec6c78ad7140205a402080310172010c219802b0b763f7c60e406395aa13ec6c780b7188230d4618809700c62abc2158834816f2b5427d8d8f03da05a40208031016e02e66168c5318c631f421786eb28422abc8b084ed000102de215804300c610cc49b8e070572307204ac08311fa093c3ef931480832b545708d8f135600c404b93e70909006637184690032033c30e403197aa2f3ca698be4805710ec21c8433170630745118b1f01be0522012d4030026472437180a5004e4d9c015802526ce004c20a903123921b8c05283fb004e024c018809518fa314c6208c8717ca01041fb40699b6a1372018d36702d2009400991c910ce105481886e3014a109c1fd8027012611a424685210402150c02986210c3a1ba40da813d0b36042c44a824525860684821829304be4e3c3c087df01062b5c57089ff13560f5401880332aea5c8c24240258026472437180a5004e4d9c012802b861e02da012d3670026105481891c90dc602941fd8027012600ac10f8069004a0256063803280d305a447e812715aa363c6da8c5307ee3102015c093004e004c20a91c90dc602949b380b70be621c42358583084e10941fd802b1f5a0aec030862107a200d426a82010a8614ec12f81a122260c8466d406186920622015c26302d2020c56f8e6f00422b844d58ad51b1e2b5c4ff903109ba00ac018cc5318820fdc5f2402b9276539c09a8483090a072c23e402598a61fb4643401988d200ac30e4013a80600940098529115a00c406b83cf06b62aa433d80ff119e009c049806100d21b6c2898f910dca1b8c071891f0432187c00c84d1279a) (ReplayFast.packedGroup 6 0x1ba44e3882d0dea450410584bc8207033c32b80d10fce01d403f83710452040a08cc0c70cae1f9c03a80a501da08cc0c3810381821baca5240a580fe38541b8822901b603040b291d0806f033c068807512ca037c03d812d0172012401b80ed0306522c060403786e200da02dc97900b6095203cc979014a01e207bc5f30cbe3a6465a8e1f153d03ae04d807480bf062c33b89790e32502c74c96831c7900c64bc85f30e32197c6d78e99006256140db850b2d3203dc0cd40318e32197c81c8f2d0c7d004647480c9028a046407180b701a2043c03d801100be031c01880ed01d602e409d813d032e54f478686250be605c42728af920521ba431f40eb80f6051447480d10022043c05b80c90232017c06380310fce1edc0ee813101be47e4a04403188a600c405c405f81a203e43c6880b1d0a137c0679147026203d402f855880631fa4064810f0062270c06a882701bd00c63f4811901c602dc56e8ad51bd236e46818d8f0b720724075914b06022c3c2f988f50dd205c431f80df09ca1974081401191d203440a2807b006200443ef87e70fd2031c05c8e8502ea07a40a5401191d200c407680c9028a046405b80d1021e01ec008813101ea502470d855915f202e44248e5303ba337c0fa4011806223a4064814502320344087807b10b21dec3db8ef90276031c09e8f0d14762be4570801101a900c647480c9028a046407180b701a2043c03d845301721fa4018813101ea3a1cbad8af91ca623f43248e75018e05940d780d48063034422980b90fd221643bd81f11df2030406381650a222c5466b84f5019e2b7456a88271b72340c6c780df05ea075c5d14011898a11b4312873b281240a471d887b11120784420883f0e16123424f819500220abc15281b1006201ca0fac0c71386037a0ecc0cf0dde24e457c8e5303ea23f20a2c8e900f604b405c80d1028a007c74283b300ca030406380df1cc203b20a2c8e900f604b405c81d9019202dc0688127019e1bbc0a280ed15563c3c813414591d203240ec80cf0dde049c068807b025a02e43f481f9028a00dc47e8ef5024507d60a2818702f1076647480b703b201ea0f8c46d2d9d0766068812d01721fa40648469012e03b45558e1b147603d457088590ef63be406380d52042078a06ac1271662033a04bc1fd03ea07ea032c991065e0e8c306905f1c3e1d0427086d91c7e3bbc31085a726de02142b287af27a20d4c25384a503b2025a01bc32f0746417c3a084e11c3e016477c85eb0941006e4c884a301aa019470f81e300363bbc10e877f287e13848268d2d26fe0ca417282a1006e17a400884ff22c500de4c89191006e1db20f1c469094601940518e1f03e218849b781e283e3138426c87a503e1078e25184690f5e188472b80850bda14348d54065894611a40ef841d01b2064c310833300c9028e70f8d850146238c3bf936f05ae18843cf8d2c81ab128c234877b20420354140851903c507f630683a3065e11a482f84a31c3e1d042708eef0b4e0bcc31040598746202c19783bb00b107ee1d1832f08d2417c70f874109c214e4310858103c905d60ba835c803f17cc32f8cb51b7e01c43a0841b044a264470f832911460b94a1f965929f2007c9b78e572e6a349430b8df51a9e4d420cfc3b50b4a067a0fcc12d0be60cbc1d1905f0e82387c2708eef058907d60c385f3065e0e8c82f8e1f0e8214e428341f1a87e0214a7c4187877219942b3416f932217cc32f8cb50eae05bc9e884510e2e37d473489750db20864a3f416f8c1a0e8c2f9865f196a21acb7e8071030e25d40b79734835f197c2f9862509463abc2628757035d07be29c91a880c7018ca8841ed82ce5a3a075c44501d5079e1d581e7095507ae3bc857c83cf1fe42a241e3891e2ec20edc3370be6267a01ac03501aa00420ebc709088a24f20e9c2412cd9073e10193411295063e23097b11481060e40586610636137c1da818f0aaa17ac0c141cba52e4e6203cc0790cbe02320e2c9570389072608c8b0f01810716064811b12ae030406f8fcf01d906ce2f786670a12243c9d341039746011411891710f810236046871b0eae040c0d941c383b226442f7871b0cce1dd20dfc5f3011d06f606880c7018204c420241bb911e02aa0dac3370be63dac41b877d056a021416441ad8a6a01ca0d5c12701a204cc7e380f4834f14d429c8072833b5e7c3fe419b9ad2075a075c7051279001e00380ea8137001c04d4189800e15da0c1c0070ad50606003934882f3001c19a402d800e00b2048c007012101de003807682e3001c2c3416d800e23ca0b4c00707dd0596003960082bb001c1f6415b800e0fa20a6c0072b31052e00383468293001cb314145800e0ba20a0c007291104f600397048277001c9884137800e186a09ac00719a504ce003944e8263001ca654127800e06aa091c0072ab1047600394fc8237001caa04119800e54da08ac00702f1043e00381708213001c90940f9800e2d1207ac007192503c6003811a81db001c60a40e9800e0452071c007187d037e0038be281a3001c64640cf800e31ea064c0071935031e0038c508183001c63040bd800e10a205cc00717f902de0038c2a804314e442e8020814b29042f482e08067197c019407b800e01ea050c6730ffe17bc05080a525da0b8c16e88dd222607640ce40af99a2)) (q (ReplayFast.packedGroup 6 0xacc8e9878924ee217411a4029ab960006000838b0052012c21a805700f6088ca7096d1026a063405e82db03a6146a025c0010052040c033403d80fe1154197905f0e82387c74b84e1007a068a014c001011200a4474807680530224014800100f623a405c804b078a03ac2038059018e1fcc075832f157a38541c780a506ca4ef4068931b198d0226000807b038204b202dc5f30cbe36fa018c19f03dd00a6014803101120002018c029000200c4474804b81720e54076403180620ea403d402980620004048838b0096019c1978801005209249e193bb257a40fc0db90f301324aba025c091065e00c4000838b009610d485383091d2a4af4745824f0bfe03ec6b7805a809700a49e193bb00964af420b4091865e00c4000838b20be01ec74b874080ef02e41cf80de806300040188077011323a4071839101d901de018800100ee019e474806381c60e6c05c4033907e2104055848d093e391ca134031800223a401880df073e0e5c05c807701d900c64748001006203b41ca8067017100c61d988e912ca01dc06380cf0cae018c07f813326fe01ec006886d024607ec2708e3f150a07945008a1e804b11b426289910cbe128c01995b51bea38f430c401188d2035c5ae8225034e024404e841d0145003e1db808880030044000800f12aa225c0128031050a01ec3bc87f5039d00c603d84b100da093c05b40258a9a01ea008c00f11d2000408780c9024e00940608011018e194403d803100be0ecc0e24031801e043c093806500f50046007810f024e25540088000804b003c093810f000201ec021816900be024c018400f91d2009408c80af00ea000403d8779112e12c43fa8229001e02dc0848a3913e205b406dc979039d02de25883a900da5bdc10e81ff1c3e21b4753400f912e331c3fa80c1018e194403a877900aa003c89280b919ae2b5427d816d12f2063c0bd4025800223a4057807b016e0094063877909621fd41148db301b6040405c8cd715aa3344084806d026e13f40e54101912e1fd4ad1943f114e402a06dc897198e1fd41258657203e36bc06740b7800201ec3bc9057015d002606480090182144437f88fd15aa363c27d94471279002602a80b9018e032405b93cf00122be47298cd701aa079c1254009885624ec6da887b0012033a05bc3a3065e13dc4358cc301b608a40ad8ea50311012e1d28249277609a41bf804b03e60402057c8e9019202dc000807b0fea0464063804302760554076811b015e23a407180b7000205a406081c90ca2045c0728af901be394c0ee8cd7017105a674b87f50be6056459394bd0aa22ec4a1f40af818e0ea405c804d0fe61fd401b8e97015e01cc56a806911f905561b78000827b09946e0413b80f6046400080430fea00dc3bc8e9708d201cc06c85350c421364009c0a100260cca08cc07b0a9a000207cc885127502be6c78db5161e033c060817126a605bc05780ec81ef21241bd81d1017625e434740cd81e239f411540a1a87e055405f8a91057a5e8c7dc81b92f85027e1dc86770acd0246310861d0f4a1364240408788d216bc72b81ad0c4101b61d487f50ef225ec258800f00d900761d487f50ef217fca5e801c80db094c045845f08ae39aa034c64900d2092a02fce9726fe1fd401b807301b20ccc0b383a90ef2078c29a8621013a187426c83b9287e055408580bf1b6618dc00e40438fea00dcb128ba90085016e6618e95049e027c0659506806f1de4b9c402984920e9401440318ffe070c0d980cd2e6900460508087235d003e44b89a48003004447480d1016e00dc048805b01721fa402f807b1d0a000409d813d146e340c018400181be031c022865d01a21fa439d80e3008e03d403a807901820594136887b110221fc0008a6704de003c5468f38800301d406080d102ca0cbc06f80c70cba1fa40238d3309f61efc09187c5045208b437480db00020e242578a410a2e17a42ea826702e601b202fc8e900b60044048803700f6085c413805f0279016e04888e9006e038c06880110206037c03d880d00b603b40c08e85018e03dc42a80c081ef25e438c968301ed0246474803701c6004402380f5016e034407c8075050a033c08c80b90fd2065406f814d02f205a456e8ad515be2b846f48d0319a213ec7378f55135650bc7c7807b0122031c022833b264e161424e81a5086242b46c082ca812305e40a680df019e0a1428e880b02ea03043758f390de617f4048419591d2046405c80cf006e0a14068801100ea01ec0c180c70cae335c56a84fb264e03ac060418380f60516405822e823323a40678037050a038c06880110206037c0a6817900f6088c4068119018e012c3f389c315aa2b8466889ab08a6060465081088233203406f80e3016e01d442580ed02ea4d0c060410383ba01ea01bc8e901a2004401b829501da0ecc06f8067017201ec74280c71cc2037600f80c080cf04b403d403788ea23a40688011008e03d405b8075019e00dc06387e70cae01ec3c6812d0172046406f8045020603b41198067028a28dc1b380dd087a28445348182828b011432b87e71bd236e46818271079a4bcca178cc080cf1bc403340dd8cae39849a980c1046601143f3836706d610f421f80db01ba05143df8abf158216fc50c8183a5e609c466083cc828b2b0c500800d01f213945d586470536) (q (ReplayFast.packedGroup 6 0x4943dc87c9086600bc090800305a100be00480010f72009409287c908661004087807b01de1dec42c87b703e204bc08f8105040a08cc0178e5c804b000403d812d025e1ee40778097004a061c08f812b024e03f4119800d00521f240258121000600144148ac51e121ef4018c4870fd605d40864029800201ec096812f072603bc11984750f7211041b38e5d146e3c340028887111237a457c877b10b247f477c807d021a28bc3f5803a80430004094400981d2000603d88e900420024000854d0112031c3f980b8804301ec004800111d203443f480890171005e06c81988013002403d8001004200a40168017012500a61988b2702ce087403388632c122192010c8e900020024010802d01da005c068807b0052022405c8035027208cc93b841109c221b4777803f01820da44aa8030807f01ec00080170042022401a927709c223a40688009005a03b405c82330052012406f865501ca39848e880c709ca202cb9840318052037c03d80010a7e016c018808502ba08245ae4035800201ec004802d005204e40488075066208840c880d9043a00d42498081016100d603a833107e20fcc15b80b10116058a010c0470011005e004897b008e000422783771a6e01d403d8029004205fc0d48fb71c3e005c0b18457018a0adc04288ba8043102419884a928b20ca47e881c706b60364826400980f600840048093001201ec01080011f5e10242a6802906621fd474b800f006e01cc04a80d9027e0ccc1ad87a702ce187c31086dd02150026004810f11d2008401f80f5005201ec02a8077049623f456a8d8f000207ac06480e300fe2edc4e48adf1cde2b746f4854d018e037c05c804506621fd474b803724ee01cc0b580d920e20d6c0a6820900b609d40608479161d00264748029004201ec02a8077000207ac2a680c900120e8c22481151d2e5bf2010c099021e23a407180d1019201ec0148001011200840768139006a03440008089017203b411980290ef6216412b8ef92e760624104851b16b90086010802911d2037c04c80e3073a043c06880c900f6018407a8131013a3a1406389c30cba0c6456e8ad50182340c6c787bb1272139437480e6813b23a4064802902f2033c47e8d912af5018601088e900f6026408780e301a2032401480df0ef621640308ef90182059428893210dfe4282010c00100f60224474809901c60344064809d01da008401ac0f5023a3c2c73c402180520004010803502950276000807b0132043c47480e3019200a406f804b036a03049908add15aa340c6c781bd1d0a06aa04cc8e901a2032401480df00f600047d780b9013204540328e85003e03b40638e6101810266474802900f600047d78077017203440648099013a03b411980a3026205040ec86ff01b9028e06880011f5e02e40768233081200a4198877b10b2095c77c973b0312082428d835a813b0264474802900f600047d7807708120324224928700ca40ac70f81d926de21ec0708130813301ec0198000812b10243fa80371d2e01cc06c83330662402a049c02900020cc43fa80891d2e00dc09c92770225009e3bc87f50f6e216401a80f10375003e198800f0ef258943fa8859111e171c8a38095107e1f6c7cf8cb7004d01860ed8000803321643bd90c50f6e006401a809300c20684148859724ed016e2f9865f196a016a048c071044a49e2044c223101a053c48d960a80c717cc32f8cb51a7a146c112805a806711a401988c526de018c310407f887203e201ac03508220cc400c8e29006900fe000833107ca1e040148b850566093c151803f015a0d341a840218be60cc4010801924ee564c6828061055606b2011c40906c21134011406b80d6026a033c3310f0222841788b8480c714e429a823e80670cc423488e6805300040148da311d20004198807b00fe00a4023802d0066018c06884b10fea514c05d8f6510da18b42394063805201d447480330182033c375840700020cc403d807f0172011c01680ed0fd208cca528145018d00ce0008331054e01ea014c029000201ec019805300c600cc47480c900f600a408780d10306031c03380c102ca194430088270291019e019800100d601ea031c059006723a40648001066201ec03f802900c602e408780cf00661bbc03380d10ef21fd401b8183018e03343f980d510da2b540fb8d8f029224f2033c0cf0fd2051404d80c70182035477a932680670004198807b00fe00a4033809100661de43fa8037019900ce000833100f601fc01488e900c602e403380c70fe6035456a8d8f15ba340c048808901e203240878149023a24ec3bd887b0065024e23680f106621dec00c90c500661e740d0883b0521014e02987790fea5ce419880d71d2e49dc14140538fea1de419883a703ee3efc4368053014d01ae33580d7281617cc03584e11d95024642c8e1f0826055c0698333237d012e02584711a7d02260fb83bb01fe14e4079407f877a088c3369422806b06c401a406781e207a4198806710b21dec025801909a600cc23880cb028e2252033c0f100ce202c0f4833100fe23843be877f1302057c1e080bf2dda45ccb2e92772f560f0c088407f901634bcb9c927700e6055c06983332dd9019e1dd8d2f03ed016625184692b7d00d61988019009600d2029c45d016900d62388053006a12346f2404b8032) (ReplayFast.packedGroup 5 0x2a82008c039000b00240008019002201ec3dc80ef011204bc00f810f00360014059812b1d0a043410d8009000201ec3dc801100360014059812b003e006404483310be6016c038841110de089423981911cae185c047401b8002007c087801900f6022409780110f7203bc3bd88591df204343f58023020e1bfc278801b004a21eca7140258002041c3bd88591df25e7c17892ed03da11ec12c842b0c01006e00087b90dfe1dec42c8ef9021a043c095801b264e21ec84d4023800203bc00c807b011204bc42c801f024a00443dc806b03b6047c12b81392e76018c0cb812a803f0024000801900f6022409780110f7203bcae5802302420014059812b1d0a007c086803b020d008e000801100f61ee4077877b10b23be40128001003201ec044812f2b9603f43bd88591df2043402280ef0fd600443dc801f03b604ac093811f0dde08cc1c9802910f6225449c802315f2228c50992b280530cc441f80e12332180c24b905f0339006600087c900f61ee40778033003204940878e8715f23c34784802f005600a4083402f80021ee4219802e80530004092801100f61ee43bd88590f6e3be409782050062197c01a808d1129006600480010066004403d87b901de04b400c8029025e041c09080b302563a1404f810d00770964041403380021f24008807b0f7203bc002877b10b21edc77c812f021a00a4092810f086600cc08384f1161e180457c817704b23c344138204806700043dc80050052049403d87b7025e21643bd887b0f920044018805b044a228ca1f80350066064201ac07b10b2016c11288a3287e43543bd81bf0c2e0d6c019c2d5108100c600480010256026c377933b01f900a6000807b0ef6216477c80110f7203bc00c8025820e0094000877b10b23be408687b7025e027c03280fd1cc2047a012c0010012041c37f810d00ba04aa00cc0010f9201ec0fc801f030e047c0958127005203f2008c07b006600043dc87c900220494219810f0032041c03d80ef004a3a1c57c8f09005600be09080030ab100ae000877b10b21edc77c812f16ce0432012c009000211a43dc87c90022049421984010032041c03d80ef10f600143bd88590f6e210441f8ef9025e0a4c246810d010e1fac27884cb0036016425180fd04b244f45348a6713fe35dc01583da803703c41fe401180021ee4012800500f604b409787c9003203bc04b811f088208cc0088e5d022a3a1400d401180020e2c1c9801101f9009603d88590ef611a4810828109b2123c2d792e6803300043dc807b08da00940178019000a048408780ef011204bc0da8041023e2be47848031214900be0008025021e)))) (q (q (ReplayFast.packedGroup 4 0x4dfc199815900390016000811f00e61534026806928ce572c0c3943f25e21f2408384e508821802001c00100f600340838003000e04940778e85021a006408f800501fa015c7308855025e10b400d40058002006408f80ef001a041c001807b1d0a04342788007024a00146d181dd0f9254f4097401b81121f2200cc00303160012006c07b000a000c4bc83690e32001c742805b0cbe01e44378e992d060542001c0010012001c092800500ea03bc09582850d7601ec001810704fe09845428aa5264e04340a2800104fe04ac07e81611e25000e0008009000a01ec03a812b0d76001c1428125008e000c07785f3013603f42ca800d023e00443e483310112454c097813926de08cc1ac8357063608241fd810d123a1fac022806f15d9004600496b3296500360008009000e049409581cd00f6165400280750d760a1407780470242000c01684530f9204bca59840115de2b9c5788ac71a8227f44d58e0d1d6a1a3457a838d062a0084000800d0abe2ebc0a1817d07ba030c027400d8d320f4c4164007800203bc03d812d025e001c0028295023e00440838001013e3a1407e8e610219001e00080050022006403d812d025e03bc00d811f0012000413f810700ea04ac35d800d0dea001c549810d1e1a05140ea80fc80370e8c01e401986ca) (ReplayFast.packedGroup 3 0x22407e80110f91004e0008009000a04ac09287b9000e047c00992cb0dde098457b4013800601ec74b87f5006e01cc00b854d0ef211a429a862109b2004c007c005000601ec0138042801b15341b74007800601ec3bc87f50a9a04f2002c001000601ec74b87f5006e01cc00b854d0752017c9bf812f009a0ccc815806902ce01b408f87b9000a027c02d92ed03be03f4083862103262ac426c81530f910016000800300f615343fa80171d2e4dfc199806d0f7240ac08f8167006e01cc1d4804d00d204bc02f8779024e001407e8007020e042c0728ab10c3a39443e481850856003c3994007800601ec3fa80171d2e)) (q (ReplayFast.packedGroup 2 0xc3fa803700124bb402d80051d2e01cc00b854d0ef201d42348059000e003c31084d9014249d405481388013000c03d87f50a9a004c03a8897198e139400680090be656ec593400980020024095810704fe05dc0288626801b0024000800300f61fd40028125050a004c03a80f7001a047c09586bb03ba) (q (ReplayFast.packedGroup 1 0xc3fa80370012016c083800d000a04942a6810d002e1ee408786ff000e047c77b8af91e1a26a400580fd03ba4e740298105002a19c43e4400d80f6) (ReplayFast.packedGroup 0 0x1807b0ef21fd40048001112e036a000c00100f6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2453518 : (runProg 6 (evenMask 217) (s2453518,get4 s2453518 0) p2453518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1600 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h90 h106 h120 h123 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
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
  have good : Claims4 f s2453518 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2680 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z834 65),Z3483,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1485,Z4063,Z1485,Z1485⟩,(R u121 Z2107 121)⟩,⟨⟨(R u71 Z302 71),Z2819,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z984,Z3696,Z984,Z984⟩,⟨Z1608,Z4148,Z1608,Z1608⟩,Z2267⟩,⟨⟨Z516,Z3096,Z516,Z516⟩,⟨(R u71 Z1146 71),Z3895,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1774,Z2395⟩,⟨⟨(R u70 Z664 70),Z3302,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1370 u123 123),Z3970,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R Z1904 u69 69),(R u121 Z2525 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2703,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,Z3524,Z884,Z884⟩,⟨Z1522,Z4082,Z1522,Z1522⟩,(R (R u106 Z2168 106) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2843,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1031,Z3757,Z1031,Z1031⟩,Z1628,Z2306⟩,⟨⟨Z552,Z3199,Z552,Z552⟩,⟨(R u120 Z1196 120),Z3913,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1804,Z2419⟩,⟨⟨(R u7 Z700 7),Z3324,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1399 u26 26),Z3990,(R Z1399 u26 26),(R Z1399 u26 26)⟩,(R u70 Z1949 70),Z2579⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2748 u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z926,Z3591,Z926,Z926⟩,⟨Z1547,Z4101,Z1547,Z1547⟩,(R Z2219 u123 123)⟩,⟨⟨Z421,(R u120 Z2895 120),Z421,Z421⟩,⟨(R u6 Z1060 6),Z3792,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1681 65),Z2345⟩,⟨⟨Z584,(R (R Z3237 u59 59) u61 61),Z584,Z584⟩,⟨(R u90 Z1296 90),Z3933,(R u90 Z1296 90),(R u90 Z1296 90)⟩,Z1836,Z2445⟩,⟨⟨Z745,Z3388,Z745,Z745⟩,⟨(R u90 Z1417 90),Z4010,(R u90 Z1417 90),(R u90 Z1417 90)⟩,(R u71 Z1988 71),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2784,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z958,Z3645,Z958,Z958⟩,⟨Z1575,Z4130,Z1575,Z1575⟩,(R u106 Z2251 106)⟩,⟨⟨Z480,(R u121 Z2942 121),Z480,Z480⟩,⟨(R u70 Z1102 70),Z3864,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u106 Z1736 106),Z2371⟩,⟨⟨(R Z627 u69 69),Z3274,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1328,Z3952,Z1328,Z1328⟩,(R Z1874 u5 5),Z2472⟩,⟨⟨Z784,Z3436,Z784,Z784⟩,⟨Z1456,Z4029,Z1456,Z1456⟩,Z2038,Z2649⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2684 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3501,Z845,Z845⟩,⟨(R u90 Z1508 90),Z4068,(R u90 Z1508 90),(R u90 Z1508 90)⟩,(R u106 Z2147 106)⟩,⟨⟨(R u71 Z310 71),Z2824,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z999,Z3721,Z999,Z999⟩,⟨Z1612,Z4153,Z1612,Z1612⟩,Z2276⟩,⟨⟨Z524,(R (R Z3100 u122 122) u123 123),Z524,Z524⟩,⟨(R u71 Z1153 71),Z3899,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1780,Z2401⟩,⟨⟨(R u70 Z673 70),Z3306,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1374 u123 123),Z3976,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u6 Z1915 6),(R u121 Z2532 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2721 u49 49) u61 61),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z3545,Z898,Z898⟩,⟨Z1531,Z4087,Z1531,Z1531⟩,(R (R Z2193 u41 41) u59 59)⟩,⟨⟨(R u1 Z373 1),Z2847,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1037,Z3762,Z1037,Z1037⟩,Z1637,Z2317⟩,⟨⟨Z561,(R (R Z3206 u122 122) u125 125),Z561,Z561⟩,⟨(R u120 Z1204 120),Z3919,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1821,Z2424⟩,⟨⟨(R u71 Z714 71),Z3337,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u90 Z1405 90),Z3996,(R u90 Z1405 90),(R u90 Z1405 90)⟩,Z1958,(R Z2588 u122 122)⟩⟩,⟨⟨⟨Z188,Z2753,Z188,Z188⟩,⟨Z933,Z3613,Z933,Z933⟩,⟨Z1561,Z4106,Z1561,Z1561⟩,Z2223⟩,⟨⟨Z448,(R u120 Z2899 120),Z448,Z448⟩,⟨(R u6 Z1073 6),Z3816,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1687,Z2357⟩,⟨⟨(R Z601 u5 5),Z3257,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u90 Z1301 90),Z3937,(R u90 Z1301 90),(R u90 Z1301 90)⟩,Z1842,Z2458⟩,⟨⟨Z752,Z3412,Z752,Z752⟩,⟨Z1421,Z4014,Z1421,Z1421⟩,(R u71 Z1997 71),Z2624⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2788,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z970,Z3653,Z970,Z970⟩,⟨Z1581,Z4134,Z1581,Z1581⟩,Z2255⟩,⟨⟨Z490,(R u58 (R u57 Z2947 57) 58),Z490,Z490⟩,⟨(R u7 Z1113 7),Z3874,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1748,Z2382⟩,⟨⟨(R Z632 u69 69),Z3283,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R Z1345 u25 25) u59 59),Z3956,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1881,Z2478⟩,⟨⟨Z790,Z3443,Z790,Z790⟩,⟨Z1465,Z4034,Z1465,Z1465⟩,(R u120 Z2045 120),Z2656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2688,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z870 u26 26),Z3509,(R Z870 u26 26),(R Z870 u26 26)⟩,⟨(R u90 Z1512 90),Z4072,(R u90 Z1512 90),(R u90 Z1512 90)⟩,(R u106 Z2154 106)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u120 Z2834 120),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1003,Z3735,Z1003,Z1003⟩,⟨Z1616,Z4159,Z1616,Z1616⟩,Z2291⟩,⟨⟨Z532,Z3158,Z532,Z532⟩,⟨Z1163,Z3903,Z1163,Z1163⟩,Z1789,Z2410⟩,⟨⟨(R u70 Z679 70),(R u120 Z3310 120),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1382,Z3980,Z1382,Z1382⟩,(R u6 Z1925 6),(R u58 Z2561 58)⟩⟩,⟨⟨⟨Z88,Z2729,Z88,Z88⟩,⟨Z905,Z3572,Z905,Z905⟩,⟨Z1537,Z4092,Z1537,Z1537⟩,Z2197⟩,⟨⟨(R u65 Z399 65),(R u120 Z2886 120),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1045,Z3776,Z1045,Z1045⟩,(R u1 Z1647 1),(R Z2326 u125 125)⟩,⟨⟨Z574,Z3211,Z574,Z574⟩,⟨(R u121 (R u90 Z1249 90) 121),Z3923,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,Z1826,Z2430⟩,⟨⟨(R u71 Z723 71),Z3373,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1409,Z4000,Z1409,Z1409⟩,(R u7 Z1968 7),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2761,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z942,Z3618,Z942,Z942⟩,⟨Z1565,Z4111,Z1565,Z1565⟩,Z2231⟩,⟨⟨(R u106 (R u90 Z457 90) 106),(R u120 Z2904 120),(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,⟨(R u70 Z1086 70),Z3830,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u106 Z1721 106),(R u106 Z2361 106)⟩,⟨⟨Z610,(R Z3262 u123 123),Z610,Z610⟩,⟨(R u90 Z1309 90),Z3942,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1849,Z2462⟩,⟨⟨Z761,Z3422,Z761,Z761⟩,⟨Z1436,Z4019,Z1436,Z1436⟩,(R u71 Z2003 71),Z2636⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z2793 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z975,Z3660,Z975,Z975⟩,⟨Z1585,Z4139,Z1585,Z1585⟩,Z2259⟩,⟨⟨Z501,(R u58 Z3063 58),Z501,Z501⟩,⟨(R u7 Z1122 7),Z3879,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1754,Z2386⟩,⟨⟨(R u6 Z641 6),Z3294,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1349,Z3962,Z1349,Z1349⟩,Z1889,Z2484⟩,⟨⟨(R u1 Z804 1),Z3460,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1476 u125 125),Z4039,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2059,Z2663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2692 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z876 90),Z3515,(R u90 Z876 90),(R u90 Z876 90)⟩,⟨Z1517,Z4077,Z1517,Z1517⟩,(R (R u106 Z2164 106) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u120 Z2838 120),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1019,Z3742,Z1019,Z1019⟩,⟨Z1621,Z4166,Z1621,Z1621⟩,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z548,(R u58 Z3176 58),Z548,Z548⟩,⟨(R Z1187 u56 56),Z3909,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1797,Z2414⟩,⟨⟨(R u7 Z691 7),Z3319,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1392,Z3986,Z1392,Z1392⟩,(R u70 Z1941 70),Z2571⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2739,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z916,Z3578,Z916,Z916⟩,⟨Z1543,Z4096,Z1543,Z1543⟩,Z2209⟩,⟨⟨(R u65 Z409 65),(R u120 Z2891 120),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1054 u69 69),Z3786,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1673 65),Z2331⟩,⟨⟨Z578,(R (R Z3232 u59 59) u61 61),Z578,Z578⟩,⟨(R u121 Z1257 121),Z3927,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1830,Z2434⟩,⟨⟨(R u71 Z730 71),Z3382,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u90 Z1413 90),Z4004,(R u90 Z1413 90),(R u90 Z1413 90)⟩,(R u7 Z1976 7),Z2613⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u120 Z2780 120),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z949,Z3632,Z949,Z949⟩,⟨Z1570,Z4125,Z1570,Z1570⟩,Z2241⟩,⟨⟨(R u106 (R u90 Z466 90) 106),(R u120 Z2908 120),(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,⟨(R u70 Z1095 70),Z3860,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u106 Z1727 106),(R u106 Z2366 106)⟩,⟨⟨Z618,Z3267,Z618,Z618⟩,⟨(R (R u90 Z1319 90) u122 122),Z3946,(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,Z1860,Z2466⟩,⟨⟨Z775,Z3430,Z775,Z775⟩,⟨(R (R Z1451 u25 25) u61 61),Z4024,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2016,(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2804,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z979,Z3680,Z979,Z979⟩,⟨Z1595,Z4144,Z1595,Z1595⟩,(R u106 Z2263 106)⟩,⟨⟨Z507,(R u58 Z3067 58),Z507,Z507⟩,⟨Z1132,Z3883,Z1132,Z1132⟩,Z1769,Z2390⟩,⟨⟨(R u6 Z651 6),(R u120 Z3298 120),(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1359,Z3966,Z1359,Z1359⟩,(R Z1900 u69 69),(R u121 Z2516 121)⟩,⟨⟨(R u65 Z826 65),Z3470,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1480 u125 125),Z4043,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u121 (R u106 Z2100 106) 121),Z2676⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2681,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z835 65),Z3489,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1490,Z4064,Z1490,Z1490⟩,(R u121 Z2109 121)⟩,⟨⟨(R u71 Z303 71),Z2820,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z986,Z3716,Z986,Z986⟩,⟨Z1609,Z4150,Z1609,Z1609⟩,Z2268⟩,⟨⟨Z519,Z3097,Z519,Z519⟩,⟨(R u71 Z1148 71),Z3896,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1775,Z2396⟩,⟨⟨(R u70 Z667 70),Z3303,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1371 u123 123),Z3973,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1905,(R u121 Z2528 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2704,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u90 Z886 90),Z3531,(R u90 Z886 90),(R u90 Z886 90)⟩,⟨Z1523,Z4083,Z1523,Z1523⟩,(R (R u106 Z2169 106) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2844,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1032,Z3758,Z1032,Z1032⟩,Z1634,Z2307⟩,⟨⟨Z553,Z3200,Z553,Z553⟩,⟨(R u120 Z1198 120),Z3914,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1805,Z2420⟩,⟨⟨(R u7 Z703 7),Z3328,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u90 Z1402 90),Z3991,(R u90 Z1402 90),(R u90 Z1402 90)⟩,(R u70 Z1950 70),Z2580⟩⟩,⟨⟨⟨Z141,(R Z2750 u125 125),Z141,Z141⟩,⟨Z928,Z3593,Z928,Z928⟩,⟨Z1549,Z4103,Z1549,Z1549⟩,(R Z2220 u123 123)⟩,⟨⟨Z422,(R u120 Z2896 120),Z422,Z422⟩,⟨(R u6 Z1067 6),Z3803,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1682 65),(R Z2354 u42 42)⟩,⟨⟨Z590,Z3245,Z590,Z590⟩,⟨(R u90 Z1297 90),Z3934,(R u90 Z1297 90),(R u90 Z1297 90)⟩,Z1837,Z2451⟩,⟨⟨Z746,Z3390,Z746,Z746⟩,⟨Z1418,Z4011,Z1418,Z1418⟩,(R u71 Z1991 71),(R (R Z2620 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2785,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z959,Z3647,Z959,Z959⟩,⟨Z1576,Z4131,Z1576,Z1576⟩,(R u106 Z2252 106)⟩,⟨⟨Z481,(R u121 Z2943 121),Z481,Z481⟩,⟨(R u70 Z1103 70),Z3866,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1742,(R u106 Z2372 106)⟩,⟨⟨(R Z628 u69 69),Z3276,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1330,Z3953,Z1330,Z1330⟩,(R Z1875 u5 5),Z2473⟩,⟨⟨Z786,Z3437,Z786,Z786⟩,⟨Z1457,Z4030,Z1457,Z1457⟩,Z2039,Z2650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2685 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z846,Z3503,Z846,Z846⟩,⟨Z1509,Z4069,Z1509,Z1509⟩,(R u106 Z2148 106)⟩,⟨⟨(R u71 Z311 71),(R Z2829 u56 56),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z3722,Z1000,Z1000⟩,⟨Z1613,Z4155,Z1613,Z1613⟩,Z2278⟩,⟨⟨Z525,(R (R Z3101 u122 122) u123 123),Z525,Z525⟩,⟨(R u71 Z1155 71),Z3900,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1783,Z2404⟩,⟨⟨(R u70 Z674 70),(R u120 Z3307 120),(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1375,Z3977,Z1375,Z1375⟩,(R u6 Z1918 6),Z2537⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z2722 u49 49) u61 61),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z900,Z3546,Z900,Z900⟩,⟨Z1534,Z4088,Z1534,Z1534⟩,(R (R Z2194 u41 41) u59 59)⟩,⟨⟨(R u1 Z379 1),Z2849,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1039,Z3763,Z1039,Z1039⟩,Z1638,Z2320⟩,⟨⟨Z563,(R (R Z3207 u122 122) u125 125),Z563,Z563⟩,⟨(R u120 Z1207 120),Z3920,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1823,Z2425⟩,⟨⟨(R u71 Z717 71),Z3339,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1406,Z3997,Z1406,Z1406⟩,(R u7 Z1962 7),(R Z2589 u122 122)⟩⟩,⟨⟨⟨Z189,Z2758,Z189,Z189⟩,⟨Z935,Z3614,Z935,Z935⟩,⟨Z1562,Z4107,Z1562,Z1562⟩,Z2228⟩,⟨⟨(R u90 Z450 90),(R u120 Z2900 120),(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u6 Z1074 6),Z3817,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1693,Z2358⟩,⟨⟨(R Z602 u5 5),(R (R Z3258 u123 123) u125 125),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u90 Z1303 90),Z3938,(R u90 Z1303 90),(R u90 Z1303 90)⟩,Z1846,Z2459⟩,⟨⟨Z755,Z3413,Z755,Z755⟩,⟨Z1426,Z4015,Z1426,Z1426⟩,(R u71 Z1999 71),Z2626⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z2790 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z972,Z3654,Z972,Z972⟩,⟨Z1582,Z4135,Z1582,Z1582⟩,Z2256⟩,⟨⟨Z493,(R u58 (R u57 Z2948 57) 58),Z493,Z493⟩,⟨(R u7 Z1116 7),Z3875,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1749,Z2383⟩,⟨⟨Z633,Z3291,Z633,Z633⟩,⟨(R (R Z1346 u25 25) u59 59),Z3959,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z1883,Z2479⟩,⟨⟨Z791,Z3445,Z791,Z791⟩,⟨Z1466,Z4035,Z1466,Z1466⟩,(R u120 Z2049 120),Z2657⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,Z3510,Z872,Z872⟩,⟨(R u90 Z1513 90),Z4074,(R u90 Z1513 90),(R u90 Z1513 90)⟩,(R u106 Z2156 106)⟩,⟨⟨Z315,(R u120 Z2835 120),Z315,Z315⟩,⟨Z1004,Z3737,Z1004,Z1004⟩,⟨Z1617,Z4160,Z1617,Z1617⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z533,(R u58 Z3169 58),Z533,Z533⟩,⟨Z1168,Z3904,Z1168,Z1168⟩,Z1794,Z2411⟩,⟨⟨Z682,Z3313,Z682,Z682⟩,⟨Z1383,Z3981,Z1383,Z1383⟩,(R u70 Z1935 70),(R Z2564 u49 49)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2730,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,Z3574,Z907,Z907⟩,⟨Z1538,Z4093,Z1538,Z1538⟩,Z2201⟩,⟨⟨(R u65 Z403 65),(R u120 Z2887 120),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1048,Z3778,Z1048,Z1048⟩,(R u1 Z1653 1),(R Z2327 u125 125)⟩,⟨⟨Z575,Z3219,Z575,Z575⟩,⟨(R u121 (R u90 Z1251 90) 121),Z3924,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,Z1827,Z2431⟩,⟨⟨(R u71 Z726 71),Z3375,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1410,Z4001,Z1410,Z1410⟩,(R u7 Z1971 7),Z2594⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2762,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z945,Z3619,Z945,Z945⟩,⟨Z1566,Z4112,Z1566,Z1566⟩,Z2232⟩,⟨⟨(R u90 Z459 90),(R u120 Z2905 120),(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u70 Z1089 70),Z3854,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1722,(R u106 Z2362 106)⟩,⟨⟨Z612,(R (R Z3263 u123 123) u125 125),Z612,Z612⟩,⟨(R u90 Z1312 90),Z3943,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1850,Z2463⟩,⟨⟨Z763,Z3424,Z763,Z763⟩,⟨Z1442,Z4020,Z1442,Z1442⟩,(R u71 Z2004 71),Z2639⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 Z2794 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z976,Z3661,Z976,Z976⟩,⟨Z1586,Z4140,Z1586,Z1586⟩,(R u106 Z2260 106)⟩,⟨⟨Z503,(R u58 Z3064 58),Z503,Z503⟩,⟨(R u7 Z1127 7),Z3880,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1760,Z2387⟩,⟨⟨(R u6 Z642 6),(R u120 Z3295 120),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1353,Z3963,Z1353,Z1353⟩,Z1890,Z2485⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3463,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R Z1477 u125 125),Z4040,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u121 (R u106 Z2093 106) 121),Z2667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2693,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,Z3517,Z878,Z878⟩,⟨(R u90 Z1518 90),Z4078,(R u90 Z1518 90),(R u90 Z1518 90)⟩,(R u106 Z2165 106)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u120 Z2839 120),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1022,Z3749,Z1022,Z1022⟩,⟨Z1622,Z4167,Z1622,Z1622⟩,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z549,(R u58 Z3177 58),Z549,Z549⟩,⟨Z1191,Z3910,Z1191,Z1191⟩,Z1798,Z2415⟩,⟨⟨(R u7 Z694 7),Z3320,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1393,Z3987,Z1393,Z1393⟩,(R u70 Z1944 70),Z2573⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2742,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,Z3579,Z919,Z919⟩,⟨Z1544,Z4097,Z1544,Z1544⟩,Z2211⟩,⟨⟨(R u65 Z411 65),(R u120 Z2892 120),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1055 u69 69),Z3787,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1675 65),Z2332⟩,⟨⟨Z579,(R (R Z3233 u59 59) u61 61),Z579,Z579⟩,⟨(R u121 Z1258 121),Z3928,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1831,Z2435⟩,⟨⟨(R u71 Z732 71),Z3384,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u90 Z1414 90),Z4005,(R u90 Z1414 90),(R u90 Z1414 90)⟩,(R u7 Z1977 7),(R (R Z2615 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2781 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z950,Z3633,Z950,Z950⟩,⟨Z1571,Z4126,Z1571,Z1571⟩,Z2242⟩,⟨⟨Z474,(R u120 Z2909 120),Z474,Z474⟩,⟨(R u70 Z1097 70),Z3861,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u106 Z1730 106),(R u106 Z2367 106)⟩,⟨⟨Z619,Z3268,Z619,Z619⟩,⟨(R (R u90 Z1320 90) u122 122),Z3949,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,Z1863,Z2467⟩,⟨⟨Z777,Z3432,Z777,Z777⟩,⟨(R Z1452 u61 61),Z4025,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2022,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2806,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z980,Z3689,Z980,Z980⟩,⟨Z1600,Z4145,Z1600,Z1600⟩,(R u106 Z2264 106)⟩,⟨⟨Z510,(R u58 Z3068 58),Z510,Z510⟩,⟨(R u71 Z1139 71),Z3884,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1770,Z2392⟩,⟨⟨(R u6 Z653 6),(R u120 Z3299 120),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1360,Z3967,Z1360,Z1360⟩,(R Z1901 u69 69),(R u121 Z2519 121)⟩,⟨⟨(R u65 Z828 65),Z3472,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1481,Z4045,Z1481,Z1481⟩,(R u121 Z2102 121),Z2677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2682,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z837 65),Z3498,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1496,Z4065,Z1496,Z1496⟩,(R u106 Z2144 106)⟩,⟨⟨(R u71 Z308 71),Z2821,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z993,Z3718,Z993,Z993⟩,⟨Z1610,Z4151,Z1610,Z1610⟩,Z2269⟩,⟨⟨Z521,Z3098,Z521,Z521⟩,⟨(R u71 Z1150 71),Z3897,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1777,Z2398⟩,⟨⟨(R u70 Z668 70),(R u120 Z3304 120),(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1372 u123 123),Z3974,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u6 Z1909 6),(R u121 Z2529 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2710,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u90 Z889 90),Z3539,(R u90 Z889 90),(R u90 Z889 90)⟩,⟨(R u90 Z1525 90),Z4084,(R u90 Z1525 90),(R u90 Z1525 90)⟩,Z2170⟩,⟨⟨Z368,Z2845,Z368,Z368⟩,⟨Z1034,Z3759,Z1034,Z1034⟩,Z1635,Z2309⟩,⟨⟨Z554,Z3204,Z554,Z554⟩,⟨Z1200,Z3915,Z1200,Z1200⟩,Z1806,Z2421⟩,⟨⟨(R u7 Z704 7),Z3333,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u90 Z1403 90),Z3992,(R u90 Z1403 90),(R u90 Z1403 90)⟩,(R u70 Z1951 70),Z2583⟩⟩,⟨⟨⟨Z161,(R Z2751 u125 125),Z161,Z161⟩,⟨Z929,Z3596,Z929,Z929⟩,⟨Z1550,Z4104,Z1550,Z1550⟩,(R Z2221 u123 123)⟩,⟨⟨(R (R Z446 u26 26) u42 42),(R u120 Z2897 120),(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,⟨(R u6 Z1069 6),Z3805,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1684 65),(R Z2355 u42 42)⟩,⟨⟨Z596,Z3246,Z596,Z596⟩,⟨(R u90 Z1298 90),Z3935,(R u90 Z1298 90),(R u90 Z1298 90)⟩,Z1839,Z2455⟩,⟨⟨Z749,Z3403,Z749,Z749⟩,⟨Z1419,Z4012,Z1419,Z1419⟩,(R u71 Z1993 71),Z2621⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2786,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z960,Z3651,Z960,Z960⟩,⟨Z1578,Z4132,Z1578,Z1578⟩,(R u106 Z2253 106)⟩,⟨⟨Z484,(R u121 Z2944 121),Z484,Z484⟩,⟨Z1105,Z3868,Z1105,Z1105⟩,Z1746,(R u106 Z2374 106)⟩,⟨⟨(R Z630 u69 69),Z3277,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1339,Z3954,Z1339,Z1339⟩,Z1879,Z2475⟩,⟨⟨Z787,Z3439,Z787,Z787⟩,⟨Z1460,Z4031,Z1460,Z1460⟩,(R u120 Z2040 120),Z2651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2686 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z849,Z3505,Z849,Z849⟩,⟨Z1510,Z4070,Z1510,Z1510⟩,(R u106 Z2150 106)⟩,⟨⟨(R u71 Z312 71),(R Z2830 u56 56),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z3724,Z1001,Z1001⟩,⟨Z1614,Z4156,Z1614,Z1614⟩,Z2280⟩,⟨⟨Z526,(R (R Z3102 u122 122) u123 123),Z526,Z526⟩,⟨(R u71 Z1156 71),Z3901,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1784,Z2408⟩,⟨⟨(R u70 Z676 70),(R u120 Z3308 120),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1380,Z3978,Z1380,Z1380⟩,(R u6 Z1920 6),Z2541⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z2725 u49 49) u61 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,Z3548,Z902,Z902⟩,⟨Z1535,Z4089,Z1535,Z1535⟩,(R Z2195 u59 59)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z2850,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1041,Z3764,Z1041,Z1041⟩,Z1639,(R Z2323 u125 125)⟩,⟨⟨Z564,(R (R Z3209 u122 122) u125 125),Z564,Z564⟩,⟨Z1210,Z3921,Z1210,Z1210⟩,Z1824,Z2427⟩,⟨⟨(R u71 Z720 71),Z3341,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1407,Z3998,Z1407,Z1407⟩,(R u7 Z1965 7),(R Z2591 u122 122)⟩⟩,⟨⟨⟨Z190,Z2759,Z190,Z190⟩,⟨Z937,Z3615,Z937,Z937⟩,⟨Z1563,Z4108,Z1563,Z1563⟩,Z2229⟩,⟨⟨(R u106 Z451 106),(R u120 Z2902 120),(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u6 Z1077 6),Z3823,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1696,Z2359⟩,⟨⟨Z607,(R (R Z3259 u123 123) u125 125),Z607,Z607⟩,⟨(R u90 Z1306 90),Z3940,(R u90 Z1306 90),(R u90 Z1306 90)⟩,Z1847,Z2460⟩,⟨⟨Z758,Z3415,Z758,Z758⟩,⟨Z1428,Z4017,Z1428,Z1428⟩,(R u71 Z2000 71),Z2630⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2791 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z973,Z3656,Z973,Z973⟩,⟨Z1583,Z4137,Z1583,Z1583⟩,Z2257⟩,⟨⟨Z495,(R u58 (R u57 Z2951 57) 58),Z495,Z495⟩,⟨(R u7 Z1118 7),Z3876,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1751,Z2384⟩,⟨⟨(R u6 Z635 6),(R u120 Z3292 120),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1347 u59 59),Z3960,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1884,Z2482⟩,⟨⟨Z792,Z3446,Z792,Z792⟩,⟨Z1468,Z4036,Z1468,Z1468⟩,(R u120 Z2051 120),Z2661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2690 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z873 90),Z3512,(R u90 Z873 90),(R u90 Z873 90)⟩,⟨(R u90 Z1514 90),Z4075,(R u90 Z1514 90),(R u90 Z1514 90)⟩,(R u106 Z2158 106)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u120 Z2836 120),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1009,Z3739,Z1009,Z1009⟩,⟨Z1618,Z4161,Z1618,Z1618⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z534,(R u58 Z3171 58),Z534,Z534⟩,⟨Z1174,Z3905,Z1174,Z1174⟩,Z1795,Z2412⟩,⟨⟨Z686,Z3317,Z686,Z686⟩,⟨Z1384,Z3982,Z1384,Z1384⟩,(R u70 Z1938 70),Z2568⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2733,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,Z3575,Z909,Z909⟩,⟨Z1539,Z4094,Z1539,Z1539⟩,Z2203⟩,⟨⟨(R u65 Z405 65),(R u120 Z2888 120),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1051 u69 69),Z3782,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1661 u41 41) u49 49),(R Z2328 u125 125)⟩,⟨⟨Z576,Z3221,Z576,Z576⟩,⟨(R u121 (R u90 Z1252 90) 121),Z3925,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,Z1828,Z2432⟩,⟨⟨(R u71 Z727 71),Z3376,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1411,Z4002,Z1411,Z1411⟩,(R u7 Z1973 7),Z2600⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z2776 u56 56),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z947,Z3620,Z947,Z947⟩,⟨Z1567,Z4123,Z1567,Z1567⟩,Z2233⟩,⟨⟨(R u106 Z460 106),(R u120 Z2906 120),(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u70 Z1091 70),Z3858,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u106 Z1724 106),Z2363⟩,⟨⟨Z613,Z3264,Z613,Z613⟩,⟨(R (R u90 Z1317 90) u122 122),Z3944,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,Z1851,Z2464⟩,⟨⟨Z771,Z3425,Z771,Z771⟩,⟨(R Z1449 u25 25),Z4022,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2005,(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2796,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z977,Z3663,Z977,Z977⟩,⟨Z1587,Z4141,Z1587,Z1587⟩,(R u106 Z2261 106)⟩,⟨⟨Z504,(R u58 Z3065 58),Z504,Z504⟩,⟨(R u7 Z1129 7),Z3881,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1763,Z2388⟩,⟨⟨(R u6 Z647 6),Z3296,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1354,Z3964,Z1354,Z1354⟩,Z1892,Z2486⟩,⟨⟨(R u65 Z821 65),Z3467,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1478 u125 125),Z4041,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 (R u106 Z2096 106) 121),(R u120 Z2674 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2697,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u90 Z880 90),Z3519,(R u90 Z880 90),(R u90 Z880 90)⟩,⟨(R u90 Z1519 90),Z4080,(R u90 Z1519 90),(R u90 Z1519 90)⟩,(R (R u106 Z2166 106) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u120 Z2840 120),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1025 u5 5),Z3754,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1624,Z2303⟩,⟨⟨Z550,(R Z3182 u61 61),Z550,Z550⟩,⟨(R u120 Z1193 120),Z3911,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1799,Z2416⟩,⟨⟨(R u7 Z695 7),Z3321,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1394,Z3988,Z1394,Z1394⟩,(R u70 Z1946 70),Z2574⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2745,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,Z3581,Z921,Z921⟩,⟨Z1545,Z4099,Z1545,Z1545⟩,Z2214⟩,⟨⟨(R u65 Z412 65),(R u120 Z2893 120),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1056 u69 69),Z3789,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1676 65),Z2333⟩,⟨⟨Z580,(R (R Z3234 u59 59) u61 61),Z580,Z580⟩,⟨(R u121 Z1260 121),Z3929,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1832,Z2439⟩,⟨⟨Z735,Z3385,Z735,Z735⟩,⟨(R u90 Z1415 90),Z4006,(R u90 Z1415 90),(R u90 Z1415 90)⟩,(R u7 Z1978 7),(R (R Z2616 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2782 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z3635,Z951,Z951⟩,⟨Z1572,Z4127,Z1572,Z1572⟩,Z2243⟩,⟨⟨Z477,(R u120 Z2910 120),Z477,Z477⟩,⟨(R u70 Z1099 70),Z3862,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1731,(R u106 Z2368 106)⟩,⟨⟨Z622,Z3270,Z622,Z622⟩,⟨(R (R u90 Z1321 90) u122 122),Z3950,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,Z1866,Z2468⟩,⟨⟨Z778,Z3433,Z778,Z778⟩,⟨(R (R Z1453 u25 25) u61 61),Z4026,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R Z2034 u56 56),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2817,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z981,Z3690,Z981,Z981⟩,⟨Z1601,Z4146,Z1601,Z1601⟩,(R u106 Z2265 106)⟩,⟨⟨Z512,(R Z3077 u59 59),Z512,Z512⟩,⟨(R u71 Z1142 71),Z3885,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1772,Z2393⟩,⟨⟨Z656,Z3300,Z656,Z656⟩,⟨Z1365,Z3968,Z1365,Z1365⟩,(R Z1902 u69 69),(R u121 Z2522 121)⟩,⟨⟨(R u65 Z830 65),Z3477,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1483,Z4046,Z1483,Z1483⟩,(R u121 Z2104 121),(R u120 Z2678 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2683,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z840,Z3500,Z840,Z840⟩,⟨(R Z1506 u26 26),Z4067,(R Z1506 u26 26),(R Z1506 u26 26)⟩,(R u106 Z2145 106)⟩,⟨⟨(R u71 Z309 71),Z2823,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z998,Z3719,Z998,Z998⟩,⟨Z1611,Z4152,Z1611,Z1611⟩,Z2274⟩,⟨⟨Z522,(R (R Z3099 u122 122) u123 123),Z522,Z522⟩,⟨(R u71 Z1152 71),Z3898,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1778,Z2399⟩,⟨⟨(R u70 Z670 70),(R u120 Z3305 120),(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1373 u123 123),Z3975,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1912 6),(R u121 Z2531 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2716,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z894,Z3543,Z894,Z894⟩,⟨(R u90 Z1526 90),Z4085,(R u90 Z1526 90),(R u90 Z1526 90)⟩,(R (R Z2191 u41 41) u59 59)⟩,⟨⟨(R u1 Z370 1),Z2846,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1035,Z3760,Z1035,Z1035⟩,Z1636,Z2311⟩,⟨⟨Z556,(R (R Z3205 u122 122) u125 125),Z556,Z556⟩,⟨(R u120 Z1202 120),Z3916,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1820,Z2422⟩,⟨⟨Z709,Z3335,Z709,Z709⟩,⟨(R u90 Z1404 90),Z3995,(R u90 Z1404 90),(R u90 Z1404 90)⟩,Z1952,Z2586⟩⟩,⟨⟨⟨Z187,(R Z2752 u125 125),Z187,Z187⟩,⟨Z931,Z3602,Z931,Z931⟩,⟨Z1553,Z4105,Z1553,Z1553⟩,(R Z2222 u123 123)⟩,⟨⟨(R (R Z447 u26 26) u42 42),(R u120 Z2898 120),(R (R Z447 u26 26) u42 42),(R (R Z447 u26 26) u42 42)⟩,⟨(R u6 Z1071 6),Z3806,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1685 65),(R u106 Z2356 106)⟩,⟨⟨Z599,Z3247,Z599,Z599⟩,⟨(R u90 Z1300 90),Z3936,(R u90 Z1300 90),(R u90 Z1300 90)⟩,Z1841,Z2456⟩,⟨⟨Z751,Z3405,Z751,Z751⟩,⟨Z1420,Z4013,Z1420,Z1420⟩,(R u71 Z1994 71),Z2623⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2787,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z961,Z3652,Z961,Z961⟩,⟨Z1579,Z4133,Z1579,Z1579⟩,Z2254⟩,⟨⟨Z487,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z487,Z487⟩,⟨Z1110,Z3873,Z1110,Z1110⟩,Z1747,Z2379⟩,⟨⟨(R Z631 u69 69),Z3280,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1344 u25 25) u59 59),Z3955,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1880,Z2477⟩,⟨⟨Z789,Z3441,Z789,Z789⟩,⟨Z1462,Z4033,Z1462,Z1462⟩,(R u120 Z2043 120),Z2655⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2687,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3508,Z858,Z858⟩,⟨Z1511,Z4071,Z1511,Z1511⟩,(R u106 Z2152 106)⟩,⟨⟨(R u71 Z313 71),(R u120 Z2833 120),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,Z3733,Z1002,Z1002⟩,⟨Z1615,Z4157,Z1615,Z1615⟩,Z2285⟩,⟨⟨Z527,(R Z3104 u122 122),Z527,Z527⟩,⟨Z1158,Z3902,Z1158,Z1158⟩,Z1786,Z2409⟩,⟨⟨(R u70 Z677 70),Z3309,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1381,Z3979,Z1381,Z1381⟩,(R u6 Z1921 6),(R u58 Z2552 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z2726 u49 49) u61 61),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z903,Z3550,Z903,Z903⟩,⟨Z1536,Z4090,Z1536,Z1536⟩,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨(R u65 Z396 65),Z2858,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1043,Z3775,Z1043,Z1043⟩,Z1640,(R Z2325 u125 125)⟩,⟨⟨Z566,(R Z3210 u122 122),Z566,Z566⟩,⟨(R u121 (R u90 Z1246 90) 121),Z3922,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,Z1825,Z2429⟩,⟨⟨(R u71 Z721 71),Z3372,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1408,Z3999,Z1408,Z1408⟩,(R u7 Z1967 7),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2760,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z939,Z3616,Z939,Z939⟩,⟨Z1564,Z4110,Z1564,Z1564⟩,Z2230⟩,⟨⟨(R u106 Z454 106),(R u120 Z2903 120),(R u106 Z454 106),(R u106 Z454 106)⟩,⟨Z1079,Z3824,Z1079,Z1079⟩,(R Z1718 u42 42),(R u106 Z2360 106)⟩,⟨⟨Z609,(R (R Z3260 u123 123) u125 125),Z609,Z609⟩,⟨(R u90 Z1307 90),Z3941,(R u90 Z1307 90),(R u90 Z1307 90)⟩,Z1848,Z2461⟩,⟨⟨Z760,Z3417,Z760,Z760⟩,⟨Z1431,Z4018,Z1431,Z1431⟩,(R u71 Z2002 71),Z2633⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z2792 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z974,Z3658,Z974,Z974⟩,⟨Z1584,Z4138,Z1584,Z1584⟩,Z2258⟩,⟨⟨Z500,Z3052,Z500,Z500⟩,⟨(R u7 Z1120 7),Z3877,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1752,Z2385⟩,⟨⟨(R u6 Z638 6),Z3293,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1348 u25 25) u59 59),Z3961,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z1886,Z2483⟩,⟨⟨(R u1 Z795 1),Z3458,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1471,Z4038,Z1471,Z1471⟩,(R u120 Z2054 120),Z2662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2691 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z3514,Z875,Z875⟩,⟨Z1516,Z4076,Z1516,Z1516⟩,(R u106 Z2161 106)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u120 Z2837 120),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1013,Z3741,Z1013,Z1013⟩,⟨Z1620,Z4165,Z1620,Z1620⟩,(R Z2300 u61 61)⟩,⟨⟨Z537,(R u58 Z3175 58),Z537,Z537⟩,⟨(R Z1186 u56 56),Z3906,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1796,Z2413⟩,⟨⟨(R u7 Z688 7),Z3318,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1385,Z3985,Z1385,Z1385⟩,(R u70 Z1940 70),Z2570⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2738,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z913,Z3577,Z913,Z913⟩,⟨Z1541,Z4095,Z1541,Z1541⟩,Z2205⟩,⟨⟨(R u65 Z408 65),(R u120 Z2890 120),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1053 u69 69),Z3784,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1670 65),Z2329⟩,⟨⟨Z577,Z3231,Z577,Z577⟩,⟨(R u121 Z1255 121),Z3926,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1829,Z2433⟩,⟨⟨(R u71 Z729 71),Z3380,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u90 Z1412 90),Z4003,(R u90 Z1412 90),(R u90 Z1412 90)⟩,(R u7 Z1974 7),Z2601⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z2779 u56 56),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z948,Z3625,Z948,Z948⟩,⟨Z1569,Z4124,Z1569,Z1569⟩,Z2240⟩,⟨⟨(R u106 (R u90 Z463 90) 106),(R u120 Z2907 120),(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,⟨(R u70 Z1093 70),Z3859,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1725,Z2365⟩,⟨⟨Z616,Z3265,Z616,Z616⟩,⟨(R (R u90 Z1318 90) u122 122),Z3945,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,Z1852,Z2465⟩,⟨⟨Z772,Z3427,Z772,Z772⟩,⟨(R (R Z1450 u25 25) u61 61),Z4023,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2011,(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2797,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z978,Z3670,Z978,Z978⟩,⟨Z1593,Z4142,Z1593,Z1593⟩,(R u106 Z2262 106)⟩,⟨⟨Z506,(R u58 Z3066 58),Z506,Z506⟩,⟨(R u7 Z1130 7),Z3882,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1768,Z2389⟩,⟨⟨(R u6 Z650 6),Z3297,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1356,Z3965,Z1356,Z1356⟩,Z1895,Z2487⟩,⟨⟨(R u65 Z824 65),Z3469,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1479 u125 125),Z4042,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u121 (R u106 Z2098 106) 121),Z2675⟩⟩⟩,⟨⟨⟨⟨Z35,Z2700,Z35,Z35⟩,⟨(R u90 Z882 90),Z3522,(R u90 Z882 90),(R u90 Z882 90)⟩,⟨(R u90 Z1520 90),Z4081,(R u90 Z1520 90),(R u90 Z1520 90)⟩,(R (R u106 Z2167 106) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u120 Z2841 120),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1027 u5 5),Z3756,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1626,Z2304⟩,⟨⟨Z551,Z3198,Z551,Z551⟩,⟨Z1194,Z3912,Z1194,Z1194⟩,Z1800,Z2418⟩,⟨⟨(R u7 Z697 7),Z3322,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1395,Z3989,Z1395,Z1395⟩,(R u70 Z1947 70),Z2577⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2747 u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z924,Z3589,Z924,Z924⟩,⟨Z1546,Z4100,Z1546,Z1546⟩,(R Z2217 u123 123)⟩,⟨⟨Z417,(R u120 Z2894 120),Z417,Z417⟩,⟨Z1057,Z3791,Z1057,Z1057⟩,(R u65 Z1679 65),Z2343⟩,⟨⟨Z583,(R Z3236 u59 59),Z583,Z583⟩,⟨(R u121 Z1261 121),Z3930,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1833,Z2444⟩,⟨⟨Z739,Z3386,Z739,Z739⟩,⟨(R u90 Z1416 90),Z4009,(R u90 Z1416 90),(R u90 Z1416 90)⟩,Z1979,(R (R Z2618 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2783 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z3642,Z957,Z957⟩,⟨Z1573,Z4129,Z1573,Z1573⟩,(R u106 Z2250 106)⟩,⟨⟨Z478,(R u120 Z2911 120),Z478,Z478⟩,⟨(R u70 Z1100 70),Z3863,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u106 Z1733 106),Z2369⟩,⟨⟨Z625,Z3271,Z625,Z625⟩,⟨Z1322,Z3951,Z1322,Z1322⟩,Z1869,Z2470⟩,⟨⟨Z781,Z3434,Z781,Z781⟩,⟨(R (R Z1454 u25 25) u61 61),Z4027,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R Z2035 u56 56),Z2647⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2818,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z982,Z3691,Z982,Z982⟩,⟨Z1607,Z4147,Z1607,Z1607⟩,Z2266⟩,⟨⟨Z513,Z3095,Z513,Z513⟩,⟨(R u71 Z1144 71),Z3886,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1773,Z2394⟩,⟨⟨(R u70 Z661 70),(R u120 Z3301 120),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1369,Z3969,Z1369,Z1369⟩,(R Z1903 u69 69),(R u121 Z2523 121)⟩,⟨⟨(R u65 Z832 65),Z3479,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1484,Z4047,Z1484,Z1484⟩,(R u121 Z2106 121),(R u120 Z2679 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2453518 ok2453518)
