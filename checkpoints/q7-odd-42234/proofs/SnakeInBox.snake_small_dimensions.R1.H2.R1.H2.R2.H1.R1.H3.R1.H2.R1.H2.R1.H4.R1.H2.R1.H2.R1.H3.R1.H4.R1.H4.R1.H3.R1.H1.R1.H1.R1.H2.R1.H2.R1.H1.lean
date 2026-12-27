import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2469208 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14093889002892771967038) (lf 286725) (lf 286725)) (node (lf 100617059360931) (lf 14630469637) (lf 100617059360931) (lf 100617059360931)) (lf 9371806279240076607646) (lf 1843297)) (node (node (lf 1433735) (lf 3227913) (lf 1433735) (lf 1433735)) (node (lf 11879686315) (lf 14630469649) (lf 11879686315) (lf 11879686315)) (lf 44535120437257) (lf 62129454243913)) (node (node (lf 828750302635262088) (lf 3522875) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11363464596172608782356) (lf 1491016) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040845519) (lf 68727060930605)) (node (node (lf 35736342732825) (lf 3391851) (lf 35736342732825) (lf 35736342732825)) (node (lf 1548349) (lf 131956428636256) (lf 1548349) (lf 1548349)) (lf 122060556427466) (lf 111225898279994892218925104))) (node (node (node (lf 1089541) (lf 70927023743073) (lf 1089541) (lf 1089541)) (node (lf 89464347826474012186542088) (lf 17046683653) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197744817) (lf 1013431976714698912)) (node (node (lf 1543675923) (lf 3227925) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 17046839422) (lf 3154468903) (lf 3154468903)) (lf 129207314784459) (lf 136904835916005)) (node (node (lf 120409073868947) (lf 3227975) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953542185) (lf 125356808634426) (lf 35737953542185) (lf 35737953542185)) (lf 6107619411) (lf 132507057823917)) (node (node (lf 1335331) (lf 3391859) (lf 1335331) (lf 1335331)) (node (lf 106115557187765) (lf 136355146301546) (lf 106115557187765) (lf 106115557187765)) (lf 139103322218715) (lf 8892402629997261095088))) (node (node (node (lf 1368199) (lf 141304359002305) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 14362001415) (lf 1400875) (lf 1400875)) (lf 13356277955) (lf 59930430972003)) (node (node (lf 12147925139) (lf 3178789) (lf 12147925139) (lf 12147925139)) (node (lf 8781505959783715651750) (lf 139648178307096) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315628109) (lf 61030211084331)) (node (node (lf 10805813403) (lf 3277139) (lf 10805813403) (lf 10805813403)) (node (lf 106115288719513) (lf 138551351017536) (lf 106115288719513) (lf 106115288719513)) (lf 12617996332616565440534) (lf 61030076833871)) (node (node (lf 55528894275619) (lf 3416479) (lf 55528894275619) (lf 55528894275619)) (lf 7084401006900703232156) (lf 53332690034775) (lf 1892535))) (node (node (node (lf 1417373) (lf 9482770506747171700928) (lf 1417373) (lf 1417373)) (node (lf 129205167022243) (lf 16912539772) (lf 129205167022243) (lf 129205167022243)) (lf 43435608825923) (lf 1892455)) (node (node (lf 6715326495144419672198) (lf 3522861) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030849705) (lf 12215287860) (lf 132503030849705) (lf 132503030849705)) (lf 6376005711) (lf 129758144315562)) (node (node (lf 6375596059) (lf 3514795) (lf 6375596059) (lf 6375596059)) (node (lf 9150449853405433495704) (lf 128657222615126) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 52233044189267) (lf 131407411994799)) (node (node (lf 6641602578041397330052) (lf 1089553) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405471) (lf 140202833862875) (lf 1711438235534327868)))) (node (node (node (node (lf 548871) (lf 141304358887647) (lf 548871) (lf 548871)) (node (lf 8486322021408760414342) (lf 15301640197) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 96718788228421268288241712) (lf 6510338081)) (node (node (lf 1695919) (lf 3244301) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 15301640209) (lf 11879686309) (lf 11879686309)) (lf 50032947060803) (lf 57731273269289)) (node (node (lf 50031738740763) (lf 3350935) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916265447573) (lf 15302312036) (lf 103916265447573) (lf 103916265447573)) (lf 62127843434569) (lf 110016824868412175078228012)) (node (node (lf 87046200935750735069642768) (lf 3195245) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 33539064504349) (lf 126459138850916) (lf 33539064504349) (lf 33539064504349)) (lf 122060489179290) (lf 132507192074449))) (node (node (node (lf 565253) (lf 70926889590881) (lf 565253) (lf 565253)) (node (lf 128104984289447) (lf 10200743943) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933595545760) (lf 1153045214430625952)) (node (node (lf 5570256915) (lf 3277079) (lf 5570256915) (lf 5570256915)) (node (lf 7449468967) (lf 102264782405656) (lf 7449468967) (lf 7449468967)) (lf 981897982156300482) (lf 136904835915945)) (node (node (lf 981886983818403986) (lf 3162443) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 66524279119913) (lf 136351925076026) (lf 66524279119913) (lf 66524279119913)) (lf 6107586579) (lf 139104127590573)) (node (node (lf 6644080675) (lf 3252619) (lf 6644080675) (lf 6644080675)) (node (lf 103916399665325) (lf 138554572243056) (lf 103916399665325) (lf 103916399665325)) (lf 14832853149) (lf 811091))) (node (node (node (lf 684626317392527492) (lf 141304358772929) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10994520702001000833058) (lf 15033491552) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1613893) (lf 13134568226422340206628)) (node (node (lf 12147990677) (lf 3227943) (lf 12147990677) (lf 12147990677)) (node (lf 35737416605737) (lf 105564391079976) (lf 35737416605737) (lf 35737416605737)) (lf 14832738507) (lf 13355938164705535475786)) (node (node (lf 10805813397) (lf 3211609) (lf 10805813397) (lf 10805813397)) (node (lf 106115288703129) (lf 15033172040) (lf 106115288703129) (lf 106115288703129)) (lf 8120967255) (lf 69826438291535)) (node (node (lf 55528894341157) (lf 3539325) (lf 55528894341157) (lf 55528894341157)) (lf 9298010295745849426076) (lf 69825498701911) (lf 8121032761))) (node (node (node (lf 253969) (lf 3162371) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 10201735192) (lf 1417261) (lf 1417261)) (lf 56630687883331) (lf 13208337187768711561254)) (node (node (lf 2214797333) (lf 3326257) (lf 2214797333) (lf 2214797333)) (node (lf 132504104607917) (lf 117659824472116) (lf 132504104607917) (lf 132504104607917)) (lf 7449731147) (lf 68727060930667)) (node (node (lf 10805829787) (lf 3342691) (lf 10805829787) (lf 10805829787)) (node (lf 33539064487979) (lf 139652339056726) (lf 33539064487979) (lf 33539064487979)) (lf 51133398278171) (lf 9372026984762366017710)) (node (node (lf 8412526040113757855876) (lf 12080021509) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200686117047) (lf 140202833862863) (lf 141304224522429)))) (node (node (node (node (lf 9518817198302440767492) (lf 2105473) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26940786663461) (lf 15704342533) (lf 26940786663461) (lf 26940786663461)) (lf 106115691421881) (lf 123710025212113)) (node (node (lf 270353) (lf 3162383) (lf 270353) (lf 270353)) (node (lf 15906218149) (lf 15704342545) (lf 15906218149) (lf 15906218149)) (lf 58829979607107) (lf 66527500738633)) (node (node (lf 102815008792731) (lf 3522881) (lf 102815008792731) (lf 102815008792731)) (node (lf 101167217803412) (lf 16644489336) (lf 101167217803412) (lf 101167217803412)) (lf 62128917192777) (lf 132507057873069)) (node (node (lf 123708011454623) (lf 3309935) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738221977645) (lf 138553766936676) (lf 35738221977645) (lf 35738221977645)) (lf 53332555816989) (lf 132507057856721))) (node (node (node (lf 1613957) (lf 70926889394241) (lf 1613957) (lf 1613957)) (node (lf 128105521225897) (lf 12080701492) (lf 128105521225897) (lf 128105521225897)) (lf 1597507) (lf 6778806307)) (node (node (lf 84672462880915) (lf 3277083) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819243183) (lf 119856968712216) (lf 12819243183) (lf 12819243183)) (lf 5167996997) (lf 136905372803241)) (node (node (lf 4093878299) (lf 3457357) (lf 4093878299) (lf 4093878299)) (node (lf 66524816023577) (lf 117660629778496) (lf 66524816023577) (lf 66524816023577)) (lf 14765555860) (lf 1957999)) (node (node (lf 3422904355) (lf 3449251) (lf 3422904355) (lf 3422904355)) (node (lf 139100906021021) (lf 139654889193596) (lf 139100906021021) (lf 139100906021021)) (lf 16980386013) (lf 2089209))) (node (node (node (lf 630801) (lf 141304224686305) (lf 630801) (lf 630801)) (node (lf 102816082665643) (lf 15436144742) (lf 102816082665643) (lf 102816082665643)) (lf 11953940559313576148996) (lf 130307766132933)) (node (node (lf 10256524826167014998022) (lf 3408169) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 91880723694654925561987088) (lf 123156577386536) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15906513101) (lf 13355938164155175485482)) (node (node (lf 14832345237) (lf 3440987) (lf 14832345237) (lf 14832345237)) (node (lf 136901614280857) (lf 16107044936) (lf 136901614280857) (lf 136901614280857)) (lf 8120885273) (lf 140203907735787)) (node (node (lf 99517145063587) (lf 3441023) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956091) (lf 52232909938719) (lf 16712016057))) (node (node (node (lf 647175) (lf 3227907) (lf 647175) (lf 647175)) (node (lf 7315234859) (lf 1490961) (lf 7315234859) (lf 7315234859)) (lf 118211393151171) (lf 15638257831)) (node (node (lf 84122774184073) (lf 3473717) (lf 84122774184073) (lf 84122774184073)) (node (lf 8855301943827497320592) (lf 126455917625396) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14027448523) (lf 59930565189709)) (node (node (lf 12819095707) (lf 3457381) (lf 12819095707) (lf 12819095707)) (node (lf 105016045559963) (lf 128657491050586) (lf 105016045559963) (lf 105016045559963)) (lf 12765570287955625000986) (lf 62129856946281)) (node (node (lf 56628003266595) (lf 12482723845) (lf 56628003266595) (lf 56628003266595)) (lf 105015911309471) (lf 122610245099679) (lf 139104060407996)))) (node (node (node (node (lf 1335443) (lf 70927023841345) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 16643981317) (lf 57727649128485) (lf 57727649128485)) (lf 106115691389105) (lf 141302345490593)) (node (node (lf 1319057) (lf 3293455) (lf 1319057) (lf 1319057)) (node (lf 3288719403) (lf 16643981329) (lf 3288719403) (lf 3288719403)) (lf 120410416455883) (lf 66528037642281)) (node (node (lf 120409073885339) (lf 3227973) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642742935) (lf 12482838586) (lf 105015642742935) (lf 105015642742935)) (lf 132506252353741) (lf 139104127639757)) (node (node (lf 123708011454617) (lf 3441009) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723839311901) (lf 136354877866086) (lf 68723839311901) (lf 68723839311901)) (lf 68725987057693) (lf 141303419314353))) (node (node (node (lf 319495) (lf 70926084087873) (lf 319495) (lf 319495)) (node (lf 8560081976655523119240) (lf 12885426183) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033746499) (lf 7181459523)) (node (node (lf 10182728842672787832836) (lf 3277089) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16040452267) (lf 128653061865496) (lf 16040452267) (lf 16040452267)) (lf 6241787981) (lf 1117024664621465768)) (node (node (lf 6241394717) (lf 3211601) (lf 6241394717) (lf 6241394717)) (node (lf 101717107974313) (lf 126456722931776) (lf 101717107974313) (lf 101717107974313)) (lf 14765555860) (lf 62129856897071)) (node (node (lf 11476983971) (lf 3187075) (lf 11476983971) (lf 11476983971)) (lf 139101174472877) (lf 16980353229) (lf 2089191))) (node (node (node (lf 9887797121271134814212) (lf 141303956250817) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167038635) (lf 16107233392) (lf 129205167038635) (lf 129205167038635)) (lf 15369543875) (lf 129757943210148)) (node (node (lf 100615985504407) (lf 3195179) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318524526761) (lf 131952670539816) (lf 97318524526761) (lf 97318524526761)) (lf 8707854109071898132676) (lf 130857723322570)) (node (node (lf 2214846491) (lf 3342685) (lf 2214846491) (lf 2214846491)) (node (lf 136901614182553) (lf 119861129461846) (lf 136901614182553) (lf 136901614182553)) (lf 8120770585) (lf 132507192058031)) (node (node (lf 99517413531813) (lf 57349) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705567) (lf 69825364418591) (lf 70926889492573))) (node (node (node (lf 9961593105864873607174) (lf 3482023) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009381) (lf 589841) (lf 4094009381) (lf 4094009381)) (lf 44535120453701) (lf 66527500755045)) (node (node (lf 720660063086346376) (lf 3359035) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1482805) (lf 138550545711156) (lf 1482805) (lf 1482805)) (lf 13893198023) (lf 68727060930661)) (node (node (lf 14966841503) (lf 3424615) (lf 14966841503) (lf 14966841503)) (node (lf 104466222637210) (lf 139652607492186) (lf 104466222637210) (lf 104466222637210)) (lf 122610379350219) (lf 62129722499121)) (node (node (lf 100616656707747) (lf 589829) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588751548590) (lf 9371954918371161194654) (lf 69826438225983))))) (node (node (node (node (node (lf 548869) (lf 1720444884026638398) (lf 548869) (lf 548869)) (node (lf 127005338427555) (lf 14630821978) (lf 127005338427555) (lf 127005338427555)) (lf 1581121) (lf 6510338141)) (node (node (lf 1695879) (lf 3293449) (lf 1695879) (lf 1695879)) (node (lf 11611234469) (lf 14630920282) (lf 11611234469) (lf 11611234469)) (lf 7047028745) (lf 62129454243881)) (node (node (lf 1269787) (lf 3277117) (lf 1269787) (lf 1269787)) (node (lf 11363446580124630417428) (lf 14362787926) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8781650092566125297862) (lf 68726792429645)) (node (node (lf 53330676293661) (lf 3441003) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738222026805) (lf 136354475212896) (lf 35738222026805) (lf 35738222026805)) (lf 999920078253801626) (lf 141303419363565))) (node (node (node (lf 73733) (lf 70927023743041) (lf 73733) (lf 73733)) (node (lf 89464347826477860678582280) (lf 17046741118) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197728433) (lf 1153045214564941984)) (node (node (lf 1812111379) (lf 3277077) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 92369177608216) (lf 4228243499) (lf 4228243499)) (lf 129206509461699) (lf 128108608659625)) (node (node (lf 837756402579759250) (lf 3342663) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953542169) (lf 126456320278586) (lf 35737953542169) (lf 35737953542169)) (lf 5839151171) (lf 139104396091597)) (node (node (lf 2617548835) (lf 3424627) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187757) (lf 138554169589866) (lf 106115557187757) (lf 106115557187757)) (lf 123709890977949) (lf 9445818464107209818288))) (node (node (node (lf 1630343) (lf 141304358969585) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 14362402902) (lf 58827831877675) (lf 58827831877675)) (lf 13624713411) (lf 59930162520101)) (node (node (lf 99516339658901) (lf 3227941) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 98967321215016) (lf 1450033) (lf 1450033)) (lf 100344827939109294114947140) (lf 59930565173291)) (node (node (lf 10537361557) (lf 3359063) (lf 10537361557) (lf 10537361557)) (node (lf 136902151184567) (lf 139650862661696) (lf 136902151184567) (lf 136902151184567)) (lf 14967038103) (lf 61030076833839)) (node (node (lf 29140078370853) (lf 3441021) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697964) (lf 53332690034767) (lf 1761463))) (node (node (node (lf 1679517) (lf 9482770506747171569856) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 17046683655) (lf 837765199746654370) (lf 837765199746654370)) (lf 56629748359235) (lf 61029808365607)) (node (node (lf 7895918115861830975622) (lf 3178801) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607919) (lf 102266661453876) (lf 132504104607919) (lf 132504104607919)) (lf 7449747535) (lf 130857655943338)) (node (node (lf 4228112407) (lf 3195235) (lf 4228112407) (lf 4228112407)) (node (lf 1531963) (lf 131955757547606) (lf 1531963) (lf 1531963)) (lf 52233044189259) (lf 140203773485263)) (node (node (lf 8412490009117514285188) (lf 10201636888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117051) (lf 123710025195679) (lf 1711436585126035516)))) (node (node (node (node (lf 286739) (lf 17114718399) (lf 286739) (lf 286739)) (node (lf 8486322024707362447494) (lf 15301910628) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 96718788228421268288241696) (lf 6510321745)) (node (node (lf 927837191354318982) (lf 3260685) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12685025453) (lf 15302008932) (lf 12685025453) (lf 12685025453)) (lf 58829979623499) (lf 66528037642341)) (node (node (lf 50031738707987) (lf 3375425) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996881045) (lf 15436529766) (lf 103915996881045) (lf 103915996881045)) (lf 62128917192783) (lf 132507057873125)) (node (node (lf 106113677910173) (lf 3309933) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570860085) (lf 128658162139236) (lf 68723570860085) (lf 68723570860085)) (lf 1810525) (lf 132507192074417))) (node (node (node (lf 1122437) (lf 70926889590849) (lf 1122437) (lf 1122437)) (node (lf 128104447402121) (lf 10201653272) (lf 128104447402121) (lf 128104447402121)) (lf 9445602264933595480224) (lf 6913040483)) (node (node (lf 10134659219) (lf 3162395) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 105563317338136) (lf 7449600047) (lf 7449600047)) (lf 1053955576194228418) (lf 136905372803301)) (node (node (lf 1286173) (lf 3195211) (lf 1286173) (lf 1286173)) (node (lf 66524279119897) (lf 138550948364346) (lf 66524279119897) (lf 66524279119897)) (lf 12470404365078690807826) (lf 8855504637150434525356)) (node (node (lf 2886000675) (lf 3375481) (lf 2886000675) (lf 2886000675)) (node (lf 103916399665309) (lf 139654083887216) (lf 103916399665309) (lf 103916399665309)) (lf 139103053766861) (lf 811059))) (node (node (node (lf 756683911430455428) (lf 141304224751857) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10994736874783114616866) (lf 15301640199) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55530236715075) (lf 13134550210374361710628)) (node (node (lf 6641530511650192507012) (lf 3309863) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695672361) (lf 11274879016) (lf 62125695672361) (lf 62125695672361)) (lf 15906480331) (lf 13355938164705535475754)) (node (node (lf 12684894365) (lf 3342681) (lf 12684894365) (lf 12684894365)) (node (lf 136902151184565) (lf 15301640264) (lf 136902151184565) (lf 136902151184565)) (lf 6510272537) (lf 69826438291503)) (node (node (lf 88253503491431971867082756) (lf 3359103) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298023808193998979228) (lf 69825498701903) (lf 1693423836756508728))) (node (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (node (lf 3288703019) (lf 11274616849) (lf 3288703019) (lf 3288703019)) (lf 56630687948871) (lf 13208364209916567142438)) (node (node (lf 1677893641) (lf 3375413) (lf 1677893641) (lf 1677893641)) (node (lf 132504104607913) (lf 119858847760436) (lf 132504104607913) (lf 132504104607913)) (lf 6375989319) (lf 62129722712141)) (node (node (lf 10805829783) (lf 3375461) (lf 10805829783) (lf 10805829783)) (node (lf 11584834534455804051498) (lf 123159932829786) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 52232909905995) (lf 9372026984762097385646)) (node (node (lf 1368103) (lf 12080685108) (lf 1368103) (lf 1368103)) (lf 140200686117039) (lf 140202833862815) (lf 140754468831452)))) (node (node (node (node (lf 1204359) (lf 70927023841401) (lf 1204359) (lf 1204359)) (node (lf 31338833174565) (lf 15704563818) (lf 31338833174565) (lf 31338833174565)) (lf 106115691421873) (lf 141302345490653)) (node (node (lf 401425) (lf 3211535) (lf 401425) (lf 401425)) (node (lf 15906349229) (lf 15704662122) (lf 15906349229) (lf 15906349229)) (lf 12175256455500821782594) (lf 66527500738601)) (node (node (lf 120407194837147) (lf 3547567) (lf 120407194837147) (lf 120407194837147)) (node (lf 103366241058964) (lf 16912924796) (lf 103366241058964) (lf 103366241058964)) (lf 101553310987325458780586000) (lf 139104127639781)) (node (node (lf 106113677893785) (lf 3342703) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738221977629) (lf 139653278580836) (lf 35738221977629) (lf 35738221977629)) (lf 68725718605901) (lf 141303419347153))) (node (node (node (lf 1105927) (lf 70926621089889) (lf 1105927) (lf 1105927)) (node (lf 128105521160329) (lf 1490951) (lf 128105521160329) (lf 128105521160329)) (lf 4765294659) (lf 7181492323)) (node (node (lf 1220629) (lf 3522847) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 123155503644696) (lf 16040468655) (lf 16040468655)) (lf 6241755211) (lf 1117024664621465828)) (node (node (lf 6241361947) (lf 3359055) (lf 6241361947) (lf 6241361947)) (node (lf 66524279021593) (lf 119859653066816) (lf 66524279021593) (lf 66524279021593)) (lf 1802388) (lf 62129856929895)) (node (node (lf 6644129827) (lf 3473785) (lf 6644129827) (lf 6644129827)) (lf 106115557138605) (lf 15101304989) (lf 2040039))) (node (node (node (lf 368645) (lf 141304224686273) (lf 368645) (lf 368645)) (node (lf 129204361732267) (lf 15704342535) (lf 129204361732267) (lf 129204361732267)) (lf 11953940561512599404548) (lf 128108474179749)) (node (node (lf 87421443301523) (lf 3424553) (lf 87421443301523) (lf 87421443301523)) (node (lf 91882494582086001678942224) (lf 125355600674856) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14832738501) (lf 131407546245323)) (node (node (lf 14832607389) (lf 3490139) (lf 14832607389) (lf 14832607389)) (node (lf 106115288604825) (lf 16643981384) (lf 106115288604825) (lf 106115288604825)) (lf 8120967241) (lf 132507192090831)) (node (node (lf 125905424130211) (lf 3473791) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956079) (lf 69825364451407) (lf 141303956185273))) (node (node (node (lf 385055) (lf 3293443) (lf 385055) (lf 385055)) (node (lf 3288703013) (lf 1491089) (lf 3288703013) (lf 3288703013)) (lf 963883583311200390) (lf 1071984270166769830)) (node (node (lf 88520954929289) (lf 3522869) (lf 88520954929289) (lf 88520954929289)) (node (lf 3959857203) (lf 128654940913716) (lf 3959857203) (lf 3959857203)) (lf 14027448519) (lf 59930565189677)) (node (node (lf 14966579355) (lf 3539301) (lf 14966579355) (lf 14966579355)) (node (lf 103916399583387) (lf 131956025983066) (lf 103916399583387) (lf 103916399583387)) (lf 12765570287955624935450) (lf 70926084202605)) (node (node (lf 10846892702916925472774) (lf 12483338298) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 140200551866551) (lf 140202699612367) (lf 1153060608667254972)))) (node (node (node (node (lf 1597587) (lf 70927023808625) (lf 1597587) (lf 1597587)) (node (lf 57728185999397) (lf 16644087928) (lf 57728185999397) (lf 57728185999397)) (lf 106115691389089) (lf 141302345474257)) (node (node (lf 1450129) (lf 3326223) (lf 1450129) (lf 1450129)) (node (lf 3288719399) (lf 16644186232) (lf 3288719399) (lf 3288719399)) (lf 129206509478091) (lf 62129453998121)) (node (node (lf 102815008776339) (lf 3342661) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819292327) (lf 117660227125306) (lf 12819292327) (lf 12819292327)) (lf 1008921229322190992) (lf 139104127639725)) (node (node (lf 7084274890716363292816) (lf 3457393) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723570810925) (lf 138553901154406) (lf 68723570810925) (lf 68723570810925)) (lf 12839366271999406604316) (lf 132506789224625))) (node (node (node (lf 581639) (lf 141304359002361) (lf 581639) (lf 581639)) (node (lf 8560118005452542083208) (lf 12886007872) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5570617411) (lf 7181459491)) (node (node (lf 86321931657363) (lf 3293473) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226791) (lf 131951596797976) (lf 12819226791) (lf 12819226791)) (lf 7315529805) (lf 1117024664621449384)) (node (node (lf 4093878293) (lf 3342673) (lf 4093878293) (lf 4093878293)) (node (lf 101717107974297) (lf 128655746220096) (lf 101717107974297) (lf 101717107974297)) (lf 1761367) (lf 69826572574799)) (node (node (lf 93469629776035) (lf 3219847) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472861) (lf 16980353181) (lf 2089175))) (node (node (node (lf 1286289) (lf 141303956119745) (lf 1286289) (lf 1286289)) (node (lf 102816082649251) (lf 16643981319) (lf 102816082649251) (lf 102816082649251)) (lf 15369609413) (lf 1062977070777794724)) (node (node (lf 118208171548823) (lf 3244331) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751783085) (lf 136350717116456) (lf 106114751783085) (lf 106114751783085)) (lf 1695823) (lf 130857723322538)) (node (node (lf 4228128799) (lf 3318163) (lf 4228128799) (lf 4228128799)) (node (lf 9150449853405433594024) (lf 123159664394326) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 1549291054145536024) (lf 140203907735759)) (node (node (lf 125905692598437) (lf 1105925) (lf 125905692598437) (lf 125905692598437)) (lf 11732417495893935505438) (lf 105784551419033653416149022) (lf 68726792364093))) (node (node (node (lf 1302673) (lf 3547567) (lf 1302673) (lf 1302673)) (node (lf 7315234853) (lf 1187912) (lf 7315234853) (lf 7315234853)) (lf 4899528773) (lf 57731273498697)) (node (node (lf 828750302635278484) (lf 3391803) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33538661834789) (lf 139650057355316) (lf 33538661834789) (lf 33538661834789)) (lf 14966972619) (lf 62129722662989)) (node (node (lf 1318945) (lf 3457383) (lf 1318945) (lf 1318945)) (node (lf 855787295844155546) (lf 125359358771296) (lf 855787295844155546) (lf 855787295844155546)) (lf 122610379350171) (lf 111225898279995991999184976)) (node (node (lf 127004935774371) (lf 1089608) (lf 127004935774371) (lf 127004935774371)) (lf 9371810785588751548574) (lf 9371954918371161129118) (lf 1720445434923434078))))) (node (node (node (node (node (lf 155655) (lf 17249067247) (lf 155655) (lf 155655)) (node (lf 127005875298467) (lf 15033171973) (lf 127005875298467) (lf 127005875298467)) (lf 35738356260913) (lf 53332690051153)) (node (node (lf 1433759) (lf 3178765) (lf 1433759) (lf 1433759)) (node (lf 12684992683) (lf 15033171985) (lf 12684992683) (lf 12684992683)) (lf 99135754491495030974873608) (lf 66527500755017)) (node (node (lf 32437673631771) (lf 3211583) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363464594523139899412) (lf 14631223386) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1712209) (lf 68726792429613)) (node (node (lf 53330676293657) (lf 3457387) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723839311931) (lf 138553498501216) (lf 68723839311931) (lf 68723839311931)) (lf 122060556427418) (lf 132507192107217))) (node (node (node (lf 172037) (lf 70927023611969) (lf 172037) (lf 172037)) (node (lf 89464347826477860678565896) (lf 139271) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7121298999747529801888) (lf 9445746397716005126304)) (node (node (lf 5570207763) (lf 3293461) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 98966247473176) (lf 7449468971) (lf 7449468971)) (lf 129207314800843) (lf 136905372803303)) (node (node (lf 981871590655615122) (lf 3375433) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524816023605) (lf 128655343566906) (lf 66524816023605) (lf 66524816023605)) (lf 5839151123) (lf 139104396091565)) (node (node (lf 2885984291) (lf 3473779) (lf 2885984291) (lf 2885984291)) (node (lf 106115557187741) (lf 139653681234026) (lf 106115557187741) (lf 106115557187741)) (lf 14832853197) (lf 9445818464106941382832))) (node (node (node (lf 40134926082057) (lf 141304358904033) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831894059) (lf 14630469639) (lf 58827831894059) (lf 58827831894059)) (lf 13624729795) (lf 59930430971941)) (node (node (lf 10537345173) (lf 3309861) (lf 10537345173) (lf 10537345173)) (node (lf 35737416622121) (lf 12215189544) (lf 35737416622121) (lf 35737416622121)) (lf 14027432139) (lf 61030076801067)) (node (node (lf 12684861595) (lf 3408215) (lf 12684861595) (lf 12684861595)) (node (lf 101717107875993) (lf 14362001480) (lf 101717107875993) (lf 101717107875993)) (lf 122060220711062) (lf 69826438324303)) (node (node (lf 55528357437477) (lf 3473789) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697948) (lf 69825498701915) (lf 1144050660230742198))) (node (node (node (lf 1679533) (lf 9482770506746634698944) (lf 1679533) (lf 1679533)) (node (lf 1053937981860438178) (lf 17046757502) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630151028807) (lf 13208364209916567371846)) (node (node (lf 7896026205551422750854) (lf 3211569) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106114751766697) (lf 105565196386356) (lf 106114751766697) (lf 106114751766697)) (lf 5302214727) (lf 1941613)) (node (node (lf 6375858207) (lf 3260771) (lf 6375858207) (lf 6375858207)) (node (lf 34638710399019) (lf 136353804124246) (lf 34638710399019) (lf 34638710399019)) (lf 52233044189211) (lf 140203773485231)) (node (node (lf 8412526037914533249156) (lf 11274616837) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691372719) (lf 123710025162959) (lf 141304224653533)))) (node (node (node (node (lf 548883) (lf 17114587327) (lf 548883) (lf 548883)) (node (lf 8486322024707295297670) (lf 15435874309) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 96718788228421268019740704) (lf 6510321697)) (node (node (lf 1187857) (lf 3293453) (lf 1187857) (lf 1187857)) (node (lf 15906250925) (lf 15435874321) (lf 15906250925) (lf 15906250925)) (lf 50033081278531) (lf 62129454227529)) (node (node (lf 10404224882845128286226) (lf 3408193) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103366442524836) (lf 15704965226) (lf 103366442524836) (lf 103366442524836)) (lf 62127843418185) (lf 139104396091627)) (node (node (lf 106113677910169) (lf 3342701) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570860077) (lf 131956697071716) (lf 68723570860077) (lf 68723570860077)) (lf 53332555817037) (lf 141303419363537))) (node (node (node (lf 1220741) (lf 70926889525345) (lf 1220741) (lf 1220741)) (node (lf 128104984289445) (lf 11274616839) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933327044768) (lf 7181475939)) (node (node (lf 10403094675) (lf 3195163) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 10201137176) (lf 11879702699) (lf 11879702699)) (lf 1679437) (lf 132506789388457)) (node (node (lf 2214830107) (lf 3293515) (lf 2214830107) (lf 2214830107)) (node (lf 35737953443865) (lf 139650460008506) (lf 35737953443865) (lf 35737953443865)) (lf 14832672917) (lf 9298240007368015970476)) (node (node (lf 3422871587) (lf 3408249) (lf 3422871587) (lf 3422871587)) (node (lf 139100906021045) (lf 138555109113976) (lf 139100906021045) (lf 139100906021045)) (lf 139103053766813) (lf 679987))) (node (node (node (lf 237585) (lf 141304224751841) (lf 237585) (lf 237585)) (node (lf 10994736881380318609451) (lf 15301927012) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55530505183301) (lf 13134568224772871192612)) (node (node (lf 1237015) (lf 3326247) (lf 1237015) (lf 1237015)) (node (lf 62126769446957) (lf 117659019165736) (lf 62126769446957) (lf 62126769446957)) (lf 14027432133) (lf 13355938164705535279146)) (node (node (lf 14832378013) (lf 3359067) (lf 14832378013) (lf 14832378013)) (node (lf 101716973658265) (lf 15435874376) (lf 101716973658265) (lf 101716973658265)) (lf 8120885321) (lf 110620845065368920025317422)) (node (node (lf 88255274378863047984037892) (lf 3383707) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1564735) (lf 69825498701855) (lf 17249018089))) (node (node (node (lf 647185) (lf 3195139) (lf 647185) (lf 647185)) (node (lf 3020251173) (lf 11275477032) (lf 3020251173) (lf 3020251173)) (lf 98530627489893313900199942) (lf 13208364209366475784230)) (node (node (lf 3825410069) (lf 3391797) (lf 3825410069) (lf 3825410069)) (node (lf 7084346957107568115856) (lf 123157382692916) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7449862223) (lf 62129722712109)) (node (node (lf 14966595743) (lf 3391845) (lf 14966595743) (lf 14966595743)) (node (lf 11584834534455804051482) (lf 125358956118106) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 52232909905947) (lf 9372022478413690945710)) (node (node (lf 56627600613411) (lf 1490949) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117023) (lf 122610245099727) (lf 140754468831420)))) (node (node (node (node (lf 1335431) (lf 70927023841393) (lf 1335431) (lf 1335431)) (node (lf 31339370061863) (lf 16107044869) (lf 31339370061863) (lf 31339370061863)) (lf 106115691421857) (lf 123710025212065)) (node (node (lf 663569) (lf 3244303) (lf 663569) (lf 663569)) (node (lf 8707709976289488486564) (lf 16107044881) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12175328513094859710530) (lf 57731139051561)) (node (node (lf 102814874558611) (lf 3178821) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163456660) (lf 17047142526) (lf 846777897163456660) (lf 846777897163456660)) (lf 101553901283135817486237712) (lf 130307900350669)) (node (node (lf 123705863938201) (lf 3375473) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723839311925) (lf 128658296356966) (lf 68723839311925) (lf 68723839311925)) (lf 68725718605853) (lf 132507057660081))) (node (node (node (lf 73735) (lf 70926621089857) (lf 73735) (lf 73735)) (node (lf 6789194545579406164104) (lf 1491079) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033730115) (lf 6913024067)) (node (node (lf 29138736029715) (lf 3178785) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745452199) (lf 125354526933016) (lf 11745452199) (lf 11745452199)) (lf 7315497035) (lf 1080992019110461608)) (node (node (lf 2214830101) (lf 3457359) (lf 2214830101) (lf 2214830101)) (node (lf 11511308769138242289688) (lf 123158187999296) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 1605780) (lf 69826572574827)) (node (node (lf 87650737709102135901454371) (lf 3506553) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557138589) (lf 139103322218701) (lf 2040023))) (node (node (node (lf 630789) (lf 141304224555201) (lf 630789) (lf 630789)) (node (lf 102815948431523) (lf 15704580202) (lf 102815948431523) (lf 102815948431523)) (lf 13758931139) (lf 130307497435301)) (node (node (lf 100615582834835) (lf 3457321) (lf 100615582834835) (lf 100615582834835)) (node (lf 91882494649641645491191824) (lf 126455112319016) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 15906480325) (lf 130307900137643)) (node (node (lf 8117414157133615939732) (lf 3178845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136902151184553) (lf 16912449608) (lf 136902151184553) (lf 136902151184553)) (lf 6510157849) (lf 132507192090799)) (node (node (lf 125905692565667) (lf 3506559) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956063) (lf 69825364451359) (lf 140754200363192))) (node (node (node (lf 647199) (lf 3350935) (lf 647199) (lf 647199)) (node (lf 4094042157) (lf 12885426193) (lf 4094042157) (lf 4094042157)) (lf 1035941177349128326) (lf 1908841)) (node (node (lf 101715631349909) (lf 3211577) (lf 101715631349909) (lf 101715631349909)) (node (lf 3557187619) (lf 131953475846196) (lf 3557187619) (lf 3557187619)) (lf 14966989007) (lf 68726792478797)) (node (node (lf 12819095703) (lf 3359079) (lf 12819095703) (lf 12819095703)) (node (lf 105015911211163) (lf 136354072559706) (lf 105015911211163) (lf 105015911211163)) (lf 12765561280206010400794) (lf 62129856946225)) (node (node (lf 10847144907794593103878) (lf 12885426181) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 140200551866543) (lf 140202699612319) (lf 2089087)))) (node (node (node (node (lf 1597603) (lf 70927023808609) (lf 1597603) (lf 1597603)) (node (lf 89462576903014139050622984) (lf 16912449541) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197744825) (lf 123709890896033)) (node (node (lf 1712273) (lf 3178773) (lf 1712273) (lf 1712273)) (node (lf 4228259887) (lf 16912449553) (lf 4228259887) (lf 4228259887)) (lf 120410282221763) (lf 66527500509225)) (node (node (lf 120407194820755) (lf 3162439) (lf 120407194820755) (lf 120407194820755)) (node (lf 855785096552431766) (lf 119859250413626) (lf 855785096552431766) (lf 855785096552431766)) (lf 1080978823360118928) (lf 139104396091621)) (node (node (lf 8264866511433774596240) (lf 3482023) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570810909) (lf 139653412798566) (lf 68723570810909) (lf 68723570810909)) (lf 15101305051) (lf 9445818464107210014928))) (node (node (node (lf 1122439) (lf 141304359002353) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123400) (lf 589831) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644359235) (lf 106993846205060452603936802)) (node (node (lf 10268876947) (lf 3359011) (lf 10268876947) (lf 10268876947)) (node (lf 16040452263) (lf 136349643374616) (lf 16040452263) (lf 16040452263)) (lf 6241755205) (lf 1925227)) (node (node (lf 6241361941) (lf 3162451) (lf 6241361941) (lf 6241361941)) (node (lf 136901614297269) (lf 131954281152576) (lf 136901614297269) (lf 136901614297269)) (lf 6376054855) (lf 69826572574767)) (node (node (lf 1351717) (lf 3375485) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 9298167940976811278492) (lf 2089143))) (node (node (node (lf 1417361) (lf 141303419248833) (lf 1417361) (lf 1417361)) (node (lf 129204361715875) (lf 16644104312) (lf 129204361715875) (lf 129204361715875)) (lf 1026932878448541828) (lf 127558718357668)) (node (node (lf 118209782161559) (lf 3260715) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030849709) (lf 138549740404776) (lf 132503030849709) (lf 132503030849709)) (lf 5436465227) (lf 1071986469458493610)) (node (node (lf 6375612447) (lf 3342687) (lf 6375612447) (lf 6375612447)) (node (lf 9150449853405433594008) (lf 125358687682646) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1549304248956157976) (lf 140203907735727)) (node (node (lf 125906229469349) (lf 1089543) (lf 125906229469349) (lf 125906229469349)) (lf 106115691405495) (lf 123710025195735) (lf 1711438235534458972))) (node (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (node (lf 7315365933) (lf 14362001425) (lf 7315365933) (lf 7315365933)) (lf 5436416071) (lf 57731273498665)) (node (node (lf 828746454143238280) (lf 3440955) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33538930286629) (lf 12483739706) (lf 33538930286629) (lf 33538930286629)) (lf 16040714443) (lf 62129722662957)) (node (node (lf 35736342749209) (lf 3539303) (lf 35736342749209) (lf 35736342749209)) (node (lf 103366643761306) (lf 126458870415456) (lf 103366643761306) (lf 103366643761306)) (lf 121510733373595) (lf 111225898279995991999184944)) (node (node (lf 100617059377319) (lf 14362001413) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588751483038) (lf 9371954918370892693662) (lf 1720445434923434046))))) (node (node (node (node (node (lf 286727) (lf 17249067231) (lf 286727) (lf 286727)) (node (lf 6715398561535624495238) (lf 15033475168) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738222010417) (lf 6510338129)) (node (node (lf 1695903) (lf 3195149) (lf 1695903) (lf 1695903)) (node (lf 15906218155) (lf 15033573472) (lf 15906218155) (lf 15906218155)) (lf 1663051) (lf 66527500754985)) (node (node (lf 50031738724379) (lf 3277119) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608667668) (lf 15033876576) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 53331750412365) (lf 110016382146554406048989228)) (node (node (lf 87045020344130017658339344) (lf 3178861) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 33539064504365) (lf 139653010145376) (lf 33539064504365) (lf 33539064504365)) (lf 120960977551514) (lf 141303419363561))) (node (node (node (lf 303109) (lf 70926889590897) (lf 303109) (lf 303109)) (node (lf 128104447402149) (lf 1105937) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595545776) (lf 1153045214564843680)) (node (node (lf 1812127763) (lf 3211543) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 12215058456) (lf 4228243495) (lf 4228243495)) (lf 129207314768067) (lf 132506789404841)) (node (node (lf 981886983952629915) (lf 3424585) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 31339638497305) (lf 131953878499386) (lf 31339638497305) (lf 31339638497305)) (lf 6107586627) (lf 139104127590605)) (node (node (lf 3422855203) (lf 3506547) (lf 3422855203) (lf 3422855203)) (node (lf 139101174472891) (lf 136355548954736) (lf 139101174472891) (lf 139101174472891)) (lf 16980353243) (lf 9445818463007429755056))) (node (node (node (lf 79791760533807327459983364) (lf 141304358904001) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831861283) (lf 15033171975) (lf 58827831861283) (lf 58827831861283)) (lf 111063963566275) (lf 13134568226422340206660)) (node (node (lf 12147957909) (lf 3211559) (lf 12147957909) (lf 12147957909)) (node (lf 62125695688745) (lf 102265856147496) (lf 62125695688745) (lf 62125695688745)) (lf 13758980293) (lf 58830516477995)) (node (node (lf 14832345243) (lf 3424599) (lf 14832345243) (lf 14832345243)) (node (lf 106115288703145) (lf 14630469704) (lf 106115288703145) (lf 106115288703145)) (lf 6510272585) (lf 69826438324271)) (node (node (lf 55528894308389) (lf 3506557) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401632412) (lf 53332690034719) (lf 2039929))) (node (node (node (lf 918828892453732484) (lf 9482770504547611443392) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944579064422562) (lf 10200743953) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687899719) (lf 13208364209916567371814)) (node (node (lf 1253401) (lf 3309873) (lf 1253401) (lf 1253401)) (node (lf 132503030833321) (lf 12080185396) (lf 132503030833321) (lf 132503030833321)) (lf 6375989323) (lf 62129722712165)) (node (node (lf 86441664369572614550798358) (lf 3309923) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 34638710399003) (lf 138552827412566) (lf 34638710399003) (lf 34638710399003)) (lf 51133398278219) (lf 9372026984762366017742)) (node (node (lf 8412526040113556504708) (lf 11275378728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691372703) (lf 123710025162911) (lf 141304224653501)))) (node (node (node (node (lf 548899) (lf 1153061708313116862) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 15436128358) (lf 1384489) (lf 1384489)) (lf 96718788228420168508112928) (lf 106390194929471084095471648)) (node (node (lf 139273) (lf 3326221) (lf 139273) (lf 139273)) (node (lf 12684992677) (lf 15436226662) (lf 12684992677) (lf 12684992677)) (lf 58829979639883) (lf 62129454227497)) (node (node (lf 10404368998033204142098) (lf 3440961) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103366442524820) (lf 16107618416) (lf 103366442524820) (lf 103366442524820)) (lf 62128917192781) (lf 132507057873101)) (node (node (lf 123705863954585) (lf 3285391) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570860061) (lf 136354743648356) (lf 68723570860061) (lf 68723570860061)) (lf 68725987057755) (lf 141303419347177))) (node (node (node (lf 1351813) (lf 70926889525313) (lf 1351813) (lf 1351813)) (node (lf 128105521160357) (lf 11275395112) (lf 128105521160357) (lf 128105521160357)) (lf 9445602263833815416992) (lf 6778806339)) (node (node (lf 10403111059) (lf 3244315) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 117657945423896) (lf 11879702695) (lf 11879702695)) (lf 5436448843) (lf 136904835899561)) (node (node (lf 1946378261) (lf 3342667) (lf 1946378261) (lf 1946378261)) (node (lf 66524816023593) (lf 12885491776) (lf 66524816023593) (lf 66524816023593)) (lf 1802436) (lf 9298240007367613317292)) (node (node (lf 6644097059) (lf 3424633) (lf 6644097059) (lf 6644097059)) (node (lf 139100906021037) (lf 139654620758136) (lf 139100906021037) (lf 139100906021037)) (lf 15101305037) (lf 203416228479026))) (node (node (node (lf 368657) (lf 141304224751809) (lf 368657) (lf 368657)) (node (lf 96218878664867) (lf 15435874311) (lf 96218878664867) (lf 96218878664867)) (lf 11953832472922519257092) (lf 13134568226422339960868)) (node (node (lf 47830836387863) (lf 3375401) (lf 47830836387863) (lf 47830836387863)) (node (lf 62126769446953) (lf 119858042454056) (lf 62126769446953) (lf 62126769446953)) (lf 14832771277) (lf 13355929156955920744490)) (node (node (lf 12684861589) (lf 3391835) (lf 12684861589) (lf 12684861589)) (node (lf 136901614280873) (lf 15704342600) (lf 136901614280873) (lf 136901614280873)) (lf 5839069209) (lf 132507192090855)) (node (node (lf 95119098552483) (lf 3408255) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244511) (lf 69825364451415) (lf 17249018041))) (node (node (node (lf 253959) (lf 3219847) (lf 253959) (lf 253959)) (node (lf 4094009387) (lf 12080783412) (lf 4094009387) (lf 4094009387)) (lf 98531217785703672605851654) (lf 16040927463)) (node (node (lf 88520954929301) (lf 3424565) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855234388183685070992) (lf 125356405981236) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 100949364644900102929465414) (lf 68726792478821)) (node (node (lf 10671579287) (lf 3424613) (lf 10671579287) (lf 10671579287)) (node (lf 11584825526706189451290) (lf 126458467762266) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 12765570287955625001034) (lf 1974385)) (node (node (lf 56628003282983) (lf 1491077) (lf 56628003282983) (lf 56628003282983)) (lf 105015911309487) (lf 140202699612375) (lf 140754468700348)))) (node (node (node (node (lf 1597575) (lf 70927023841377) (lf 1597575) (lf 1597575)) (node (lf 31339370061861) (lf 16107217008) (lf 31339370061861) (lf 31339370061861)) (lf 141300197744829) (lf 123710025113761)) (node (node (lf 1187977) (lf 3260687) (lf 1187977) (lf 1187977)) (node (lf 1433647) (lf 16107315312) (lf 1433647) (lf 1433647)) (lf 113813212455107) (lf 66528037642313)) (node (node (lf 120407060603027) (lf 3195205) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819308727) (lf 105565599039546) (lf 12819308727) (lf 12819308727)) (lf 132506252353743) (lf 130307900350637)) (node (node (lf 123708011454621) (lf 3408241) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311917) (lf 131956831289446) (lf 68723839311917) (lf 68723839311917)) (lf 68725987057741) (lf 141303419314385))) (node (node (node (lf 188423) (lf 70926620958785) (lf 188423) (lf 188423)) (node (lf 8560118009301034123428) (lf 12483354682) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570601027) (lf 6913024035)) (node (node (lf 29139004497941) (lf 3211553) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226795) (lf 126454038577176) (lf 12819226795) (lf 12819226795)) (lf 5436448837) (lf 1117020816129425576)) (node (node (lf 4093911069) (lf 3178833) (lf 4093911069) (lf 4093911069)) (node (lf 106115288719541) (lf 125357211287616) (lf 106115288719541) (lf 106115288719541)) (lf 14765555860) (lf 69826572574823)) (node (node (lf 11476967587) (lf 3539321) (lf 11476967587) (lf 11476967587)) (lf 139101174472885) (lf 139103322218653) (lf 2039991))) (node (node (node (lf 368669) (lf 141303956250849) (lf 368669) (lf 368669)) (node (lf 129204227498147) (lf 16107044871) (lf 129204227498147) (lf 129204227498147)) (lf 125907840311491) (lf 129757943210180)) (node (node (lf 118207768879251) (lf 3162411) (lf 118207768879251) (lf 118207768879251)) (node (lf 91882494649641645356941328) (lf 128654135607336) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 15906611405) (lf 131407411765419)) (node (node (lf 1302559) (lf 3277149) (lf 1302559) (lf 1302559)) (node (lf 136902151184537) (lf 17046683720) (lf 136902151184537) (lf 136902151184537)) (lf 8120967193) (lf 132507192058063)) (node (node (lf 125906229436579) (lf 3539327) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705583) (lf 69825364418639) (lf 2072701))) (node (node (node (lf 647215) (lf 3449251) (lf 647215) (lf 647215)) (node (lf 7315267629) (lf 12886089792) (lf 7315267629) (lf 7315267629)) (lf 1035945575395639430) (lf 62129454243941)) (node (node (lf 6789122479188201341064) (lf 3277113) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187603) (lf 136351522422836) (lf 3557187603) (lf 3557187603)) (lf 16040730831) (lf 68726792478765)) (node (node (lf 14966579351) (lf 3408231) (lf 14966579351) (lf 14966579351)) (node (lf 104466222637226) (lf 138553095848026) (lf 104466222637226) (lf 104466222637226)) (lf 12765570287405265141786) (lf 62129722695761)) (node (node (lf 96218610196643) (lf 12885991488) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866527) (lf 9371954918371161194702) (lf 70927023595583)))) (node (node (node (node (lf 873787397950718084) (lf 70927023808577) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582308) (lf 16912523388) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691323553) (lf 1153045214564942032)) (node (node (lf 1204243) (lf 3195157) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 17046683665) (lf 7449485359) (lf 7449485359)) (lf 129206375243971) (lf 132506789404901)) (node (node (lf 120409073901723) (lf 3211591) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 123157785346106) (lf 1515577) (lf 1515577)) (lf 1080987069898653840) (lf 132507057823949)) (node (node (lf 8265006124671624773776) (lf 3359091) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 95507501207548606221221916) (lf 131957099724906) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 123709890977997) (lf 9445818464107210014896))) (node (node (node (lf 1237127) (lf 141304359002337) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034107016) (lf 1105992) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644392003) (lf 1876069)) (node (node (lf 10537312403) (lf 3457315) (lf 10537312403) (lf 10537312403)) (node (lf 16040583343) (lf 138548666662936) (lf 16040583343) (lf 16040583343)) (lf 7315497029) (lf 61030211084387)) (node (node (lf 6241624093) (lf 3227987) (lf 6241624093) (lf 6241624093)) (node (lf 106115288719529) (lf 136352327729216) (lf 106115288719529) (lf 106115288719529)) (lf 52232641470535) (lf 69826438324327)) (node (node (lf 29139809902627) (lf 3391869) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 1826911) (lf 1892567))) (node (node (node (lf 1679505) (lf 9482770506747171700960) (lf 1679505) (lf 1679505)) (node (lf 129205167055019) (lf 16912449543) (lf 129205167055019) (lf 129205167055019)) (lf 1630279) (lf 129757741613220)) (node (node (lf 118209782145171) (lf 3309867) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751783081) (lf 139649252048936) (lf 106114751783081) (lf 106114751783081)) (lf 5436465223) (lf 1071986469458493610)) (node (node (lf 4228112411) (lf 3490145) (lf 4228112411) (lf 4228112411)) (node (lf 9150418326558640242840) (lf 126458199326806) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 1794139) (lf 131407411994831)) (node (node (lf 125906229502117) (lf 139269) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405487) (lf 123710025195727) (lf 1711438235534458940))) (node (node (node (lf 1302663) (lf 3211529) (lf 1302663) (lf 1302663)) (node (lf 90673421238059478307651620) (lf 14362484822) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 44535120453641) (lf 66528037642343)) (node (node (lf 828750302635278472) (lf 3506491) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11363464596172608782372) (lf 12886392896) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040714439) (lf 68727060930637)) (node (node (lf 53330676293663) (lf 3359083) (lf 53330676293663) (lf 53330676293663)) (node (lf 104466155389082) (lf 128657893703776) (lf 104466155389082) (lf 104466155389082)) (lf 122610245001371) (lf 111225898279995991730552880)) (node (node (lf 127005338443943) (lf 14362386518) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588483047582) (lf 9371950412022486253726) (lf 1720445434923302974))))))
set_option maxRecDepth 524288 in
private def p2469208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29fc53987b71ab935ee1ca87e09af3312c3e54d67813a026c6b34d7793a61dfc4cdc99d133535d624082249ae70f443fe4d718dce35be31686489adb1a8c32b4895912a01e26b5c69f0cad35a639887a29acf1c743d1495f92c2257a6b2c6e90fb9346e00d81211a35304660886ca9ac706f43244d618dca19626afc38b0fc1356e67b8a7f1ab6357654d854d14f5356e3d88d5a97cf00445f388b49ab733dc03e807b0bfa16742ff49af97961be44d74d59984e26f26abc77b1397272c6aac9cd1329354e3b586d89aa3334c3f04d4f8fba353666987fa9a9726bc3e54d498e66351e31986649a531b943f6445f88be34a26a2c0b31a7d350e06083129a830d6c06383609a7f112429a4d3d838e309269dc2110ef934e6350876a9a6f1b943234d3593a234ce4d889789a6303741a080fe9a5f071c1834d2d928626aa695c2cf0ef934a639886649a4f1cd43fd4cb18c5a1b9c39a882119621922692cca50c91348e1a18a729a430e043f84d1f980a192268ec5a10fdd346e255858898bb0f4462e491193ae102c43dc87b1221346639f86649a2f17243fd4bd197a225ba68ac5110ef5344e23386689a231cfc3334d0f8b1614da686c0c70625342e22686469a13148c4354d078dde1f8a682c6e51861340e42887f29a031bbc3ef4cff90961faa67ec62d0dce1a2c323486d937621b25f8cbf100f133ee36886cb096a124a67cc0b7060133de3e18a7297db0c94179838305fd22164428058935f2f4c4d7486b90d62fb2494c39510561f82400c82307a220021e2c9b912510f0e1e28061078531a64298cf518a61c8c6344cf58fde1fb42dd8c8c99e718ac3168b990e9e2e82650c5191941314e1dd8c5299e31344266865699d733ac677c5b50e4e1faa675cc6b19d533b60cb85b70c4533ae3f587ed0b6e314a674cc070951337e66f8ce915961a3c5a54ce98d361a345694cdf99be2e32671cce10e4e1ca46714ce78cea00bc01889fb0d2a19745054ce599c21c943918ce397f6019c1dd87ee99c31fac3f683b917f5337e5a8869515b133760b5817508552fee2d68bfa92ff1f8c4de887d90fa25fc4cf86c90ad61eba66dc3b7061d33362df87fe91db33344764cb98bca187a479c8f319721f2a66cc28f00cd335e43e89cb100533563ee8cd3989226f2668cc9d1431333e43e89cb192533364e088d0928f26c44a34943939a250a665c2cf04493326613896a998f283461f8a08920f01e41ed8897131e241a662c1dd0d5a1962661c725077a1fb2660c4670cc932fe0ee86ad0e161962271c4e109c532f6296831299770d1c63c4c5b868e316a65cc87b136d32de1d0830c996b0d1c17584249137257443ac07910ea226a659c38b06d932c665287fa995f110423a4cad8e921fea655c3ad0fe132a61d387ee994f1c7c03348d39362234a652cc4912d5328e64d87e0987f00a40138c3e99431c7c3d34c9f87ba0de2646c723191932763db89ec99372f444774c998e6e325e3158664992b18ac3344c938b921ffa630c027004a3182648c2bb0115138e27187fa991f2704476496d938225b2646c72500cd322e39f866c90ef21dc4d74c8991c622ae4dc88aa990f26bc4d8890e990b1ffc27687fc990701e40878893115b26ec4564c8198961ffa63fc3b70fdd31f639d87fa98f721f44e587fe98f30bac2164c778616197a63ac5170f4531ce22d806691ab0e143f0487990f22352638c7af11d627344cf4c6f8bba1612636c4550a5d31ae394806698d316e43f54c678fc231964d689bf938226fa631cc4911d53186179830298bf207462ec5c50ffd30f661e88d498b70bac2174c5987060daa62bc59d0b09315643d88f298a70ee40334c51935a27044768302989f25c44784c4d8ffa312e4d58c49939a272a623c6f91411311661389aa9887163c3f04c4188ca199261fc62b0c9530f64ce89b2919326a44644c3b86d623e643e88f8987321043f54c378e261fb261ac7c313f930ce4d889d0924326a44904c3190a21faa617c7c313d9300e60188ec985b11ac31987410cc923764c788dc98570bcc1c582fe9853204c3e54c27939a25d2612c62b0c91308e060853298430ecc0334c078992301a60fc2990491307649489b91229306e32e865909aa1c840334c0d89fe303260cc62d0dce1b2a60bc8130ff9305631686ef0d91304e31686ef18161b24608c9bd181f27344bf4c0d857e022a605c39510321f7a604c4cb050e019a603c4cb0fd530164b68c03938226b24bdc99d12f52f5e5eb801098030dd42c44bff86f205e42c24bfd824216124b8c87912e12fee2d5806697f30fd41bf4bf787622f7a5fac6db0dc60a4c265806697e71d9436d4bf1912621be02c886f110d2fbe399866697db21a40084beb894e1b825f4c01100b221a44dc888497cf26e44344be58d1619225f1c929137224da5f0c28706ed2f7e38d871900cd2f762f9858097b71be45ecc3950fbd2f5e03c886d1376224a5eac89300f12f4e3ee8bd190ee270a5e7c4430db12f3633f87ca97971a2c3e54bc9818e14d25e3c67f0d0a2d425e2caf10cfe2bd25e1c32515fd2f0657f8bbf865e2b125decbbb16b6154c5a24bbb8a9215345a44bb9960215345814bb7976e2e3c5cc8677174d2ede5db8b890cfe2e325dbc6790d162e5a5dacb5d0a922dea5d9c02d015a050c091807b00cd) (ReplayFast.packedGroup 6 0x7160e28c24937320546ac49b18cfa313a4d4c85519d5269e4178bda934b205c68b49a38cee326200fca17003d26864ff89a6933f27dc4d2499d93de268a4c7ca1f13412626503899e92d3286c4ce49679446263a4b2ca131311258e4fd896892c327ac4b3495b93c625924a9ca0f12c5253e50589609213279c4ad409b93e6254a01ec9e1129d00ae015803c80672774019402180422422045c2ad0135012e015804a809300ac0244023811e00d40114017802e022a00ac0150115004e009808a803f296400f49a79486007a4d2ca3b003d268e51a801e9343298400f499f9492007a4ceca5d003d263e532801e9313295400f4969947e007a4b3ca31003d2596515801e92c7294400f4961949a007a4adca2f003d254e51b801e929f289c00f40818102007a03fc07f003d010e021801e8083010400f403d807a007a019c033003d24264ed801e8107020c00f403f807e007a02cc90900b123a648488e8919b2424466407992b601e2008c95b002124b64ad892c9177256c45d488392b6220a452c95b114922fe4c788be9117263c4454873931e21ca44cc9a9113121c64d48870918726a446148a193522282440c9a9110118f64dd863c929b26ec4c4492b937624aa46cc9bb11b1227e4dd889e916726e445948d79372235a49ac9b1126925064e089a0927f27044a748fb938223ea499c9cd1265225e4e68896911f27344474913939a253213fc91304fd059e48981669203244c480493d92c2254a277c99d09dd130e4ce84c2836b26740da47af934e1eba49ac9a30f5d24ce4cf87ae926326943d7463d92c618f2470c9690c7922fe4b2863c917b259c31e452b928214aa459c93d0a55226649f852a89df24d42774897926613ba261c931098509fe470827e836b22fc0da488f917a06d20b3c8b302cd01e644c80789117225c03c4059911e0162444c88900b121ce4458058802321cc008487190e200426acc6771ab133263158cc889ff010c27f49af904e26ba672c85319c921a601388689b5318ac6d44d3d905a36aa645c633191533b633b8dc4981b010c60645138cfa34f216bc85519d90b5604982d485a7024c169418781260b5a048c091030d062604881888173009405c42d181260b420e5c0270395073601381cc81a300dc06841f3807207ca0fac03903e911b601d846c88df00ec237444f8052113a229c02908a511460148450808f025428940238046011a28ac0950a290bc61a58cb68137026c1784dcf868e373a657c043195d11ce021847288ef010c23b4475808611d2025c03d0095147e04e851e8a37027428d451d813a1472065c02d01950bbe04d82ee85db026c176419b8132066a024c03d0091307e1358c1e833b02640ce40e1807e0382071c03f01c5082e020820a840f010410340e5807e03920f4c02f03d1067e04c819e84130104104420d8082083222ec03108b9079e01781e683c700bc0f141e5805e07920f0c02f03c1355604c8d549b33131c6cc48698c5618d431b8011039a21a44dc88c085e30a041784e1d830a0c8c2054c4d8e6e313270dc4a50b0131366268bcc9c3312943704e1790b21ac43ea4e15833218a2709c9cb0ff9064e0c9842e9c23140427a87a49c1f1e7c27b87a688f311e43bd4e0d894a1d7c36c4985933a2612705c1db047d382636a85869be30bfc477c9b111dd26060ed8658912727044c04141828210a2443cdf50e8a01e444989bb110e37c437b86f500b1381e12882c09c0b1c5436c84c70cad380e0b983789c0314643124dff8e1e1c440334dfd97be1fb26fdc25906ed224644880789bf3126c36c4df7850e09926a3c4671a8d37d62cc8df3873a1f826f8c7df0fba0e741cd859700b137be2e687fe9bdb02dc1ce83009bd704f4180488d80b2256c4464de98dd21f7a6abc8150a22355c68b486d90da00426f3c58b0b0124664d489189bcb097c1bb49179376245a6f1c1b906ed378613283769bbf272c3be4ddd8b1e1f726edccd30fbd376614183769baf1cfc3fd4dd584c20dda6e9c3a1085135560b48141033925d66aa89749ba3128c2234dcf83ba32da6e6c77d0fbe372e4df89969b930dfc1bb814517e9329e3908ca6923b26e448e4dc78c92193c317844e9b8b18ac39b86669b871a3c6954dc18ffa36fe1e88afe9b7b018c030872a9b77169c3f783fb8b0a16041498145180e019a1fcc3fb010a0fe26dcc5d90ffd36de40d87ca92f325e44d88db593a21ff26d9cad117022e1c58f82cf07a2102227fc47309e613fc3d04c0d87e230326d8c5bb0b72019a6d7c5b50b6e019a6d6c06300ca0f026d5c5110e661a04374877a9b5319e43e58c450cd1369e592838516753696018865c9b4720c46bd49a193421eba6d0c1d30cb132460208c909b3f00b401885349b3b0bcc57e4c4f838e313c69e4d9b8c5618b45ca489193722242627cc4f05fd366622184aa9993199466486469b2f00b40a78c8c9b2b00b40188536915301e40688897131e22a26c9c2f305fd364637787dc97a70b3c3c0496f8c8e2f4c4b74d8f8cee191a6c6c9b112dd362e6c589d29ab31be464c8d590fb9249e4d889269b1725ec3324d8986a610926c3cc4b0ff536166bc87fe9a47026c04c83cd1a4610b2619c7af0ff630cc4d14d839a6a1fea67bccf714fd360646a8d7f98ca1f2a6aeccf71ab935f639887fc9abb)) (q (ReplayFast.packedGroup 6 0x3b52507cec91d12283c4e888771da639043438ebc941f19843ff87fb141e0f44398873f0e3a359c3ce879f1da20ba46d28eb89d133b2474489d110ee3b4c33a8ed58f961f0c7284ed38f862c42744c7ff0ff60f4439f8e890aa63afa768c9f719d22cea767c1bd0cb13b365f68ecb84321022764c7bf17323b1e2a98b4c9d8b33c428d4eb99b6233c475c4ec395b63ac45d34ec1859e102275fca8f165d3af63e583291c813aee7428b3e9d73314c3f94eb78a5e1fcc22d8c529d6b0e1c0e182fe9d67089411181a303e93aae3da8cce99d31c4c6748db10fd53a86294852702122f5a674c7290fda0a3c142865f0db61b8422c84fd19d112be49a856f0ae230cc31a84af09ba041c24a8e81878a22126d9c025004e0c0a507c7ff0ff60f445078d270e7e2e5a667cccf177636cc73a4e7390f6275a6d9cdb31cbb2e1c5b4854716ad36ce73985c106c60bcc7408ad116d62d6c2908e5d166a0f441c183210ffe27444eb88ef10f6364c6d981bd1d4139765438a071ce22dfc6198e5c9d03170474085470a962d1c17985211d563ab41e88383192627444e789d711de24d447d887b06d60db40d9810702163abc75987d5063e1024180829904d602e445188dd0c66092a759c6ab16a22b2c758c2cf06421022757c7b30f6e2c2a756c7b715fd3aae5478c331d561f541ab87b3156d3aae3508b4c9d530d5c3ea4ea786020db470e840b025a028c0ac8ea5821e02e445088ae986718cc39f8c329d47273c3fd4a8f969e27ec53d8e70941f283c39b8b9f167a2a5c50b8e70941f283c5478b391ce22e52750c71d1d3f1aac32c4e9d975e2e1c2a48b6897772eec74dcbbd16c92eee74c8bbb17053a662a48e978a8e2d4a74ac0c50a713a4e3e08b98999f333c745cbb51ccf39a45c74ccf9cce333c725cb85175a15245b34ccf8b82333c5b289ff16d22b344fe8a7f14fa290457483290d26392c0e38c6305e626b44d58b3112da323c6248e7105fe1ffc3fd8b6107120e1c1ec83d70c5a1d14741c64917aa1bc44374ccf946217041798e83199e3a2c5bc8a01148a2a045018acf15062dd40e38c6306521a4c7258b33135a26ac738896d191e31245b8864905fe3a463ff87fb0e8a1bc437983891d1f0f641eb8bf09d170bcc290893313563a2c5d78e4b15bd3a2e745854915b53a363e08ad49d170bcc2908941139e1ffc1e889331356392c744cb3f1536286c7428d271d0f31a45d34e4b8652392a667ce830b82333c2a48bae999f18b47438a6d13ce2b6c56b8e711ca62b2472583d1199e26aa743cc631d0e152459f4e878c5a1524742ca1b153639c45d04e8385e617045c38a07150e2b445b58b8318c614841948b351c9639c44d68b7f0c5a2502733c5c11cce3a063db8b029ccf396c7338e758f6e2c4a733ce671ce71edc5704e678a420bcc74085471cea2b7c7338941139e1edc7394e7596ae0bcc63187b71ce6274449a862b1cea1ecc59c4e759aba1ecc6cf8e749ce71ffc3fd8e730e7e1ecc5854e8185e62e1c5038a8715a2318c59a8e7116fe18b44a089cf0ff61cfc72e4e7f8f6e0fe273ec10b17d139ee6938ad89cf322844444e7794462a845d28e71168539ce6df8e73161939d67388d9a9ce727bc5398e719cd616ec2dc8e6f97be314c3f64e6d85e6250272ace55021939ae3f587ef07762f7a237c63708dd22a61eb88a89cd31edc5844e678c5639963d98ad49cc71edc5624e619282273a72fc7b7160d39763d98b7c9cb71edc5824e598c56250272bc8b70121318e1e889db18c61ffa72ac8ad17a9394e729832f064a2b0a729cac906522b92728cac506522b824edc38313b517062e08e5116d6173c5ad4e518b8a17245ac45c1970e2da42e08b789c9f2e0c2c78b749c9b09846e44e4b8f962ed43498ad10a922b32285c50f0a162fc2724c0c9076a0c3a723cac506662a9a722c52d0886161a721cb0d0dde2c22720cad11c7f154c5654e3d866601141124e3b97261a4c56f4e3982da067271bcca700ce116c32f4e3585720af40dd4e3384c237fc36d4e319bfe1b624e6c08909f61b8c4e682629a2318cc6884e2f95fa36fc3ff4e259c4a38b65d286ef172538ae5878d27161938a639986c89c4f05cc0914e25974a37145c94e2380fa01ec2fe4e219b36387e37786469b8b18b43234a6594ca2e7c3778b8c9b4b00bc6d24dab8a021dac2fcc0850bf917de2fc80870bed3566041807f0bf933ae3c3878f0db132660bb80e2989f28ec5edcbdb0aa615645594bdb9692155c5564a3b97062af42aa8b52946b28ec51a4b1d8d1e1a645c74097812e012a532c6e90df22e2a530ca1b1536019a52ec0c50a65296622c84a70a6e1b644e685870e2a2eca52acadb16522bdc5178b8e94a32dec2ab8ab494932c245138ae0947728ec5ad8551156526ee4dd8a490fb9293629a81510a5d284e6ad85a5142529263ef838b15da163c5754a4385de0a3451fc2810db528ee2a48557155d28de4c48549134127ce00c89f2946b2e0c5b2854b157928c65768ae90a922bda517c38b0df2289c64d87de8e5f1b644e6872e938306dc4e04a2b8d321f2a513c1c71855287e33b8ad4942715e42d489cd00cd27ce06089e386220c3c14781e293bb129c250857908ba14ba4ddc9bb0fb9276e1798321038e0bfa4e6c6d9050e1b8a4e0c28303c126ee58f858f1639) (q (ReplayFast.packedGroup 6 0x2a9a78bc7b71a531ed458145c384960dba02dc3630b86016c5378d3f15f10fee2d387eb0fde34a41fd4f1595ea1cdc5784f138fde1fb43948bfa9e2318c4317886c80b7170c1b1805b170a2a1c69f4f0f96fa3c3639f8b7e9e172e0439a8b7e9e1306e413148a987b222a2783c7b716293c163e18b149e071f0c5664f019c762d7277fcef516213bf658885c91de93bee3df8b989df30a7c154821e9def21dc47e46098c12102a77ac7c316c93bce1c087ee9de31edc7154eef82061612776c73716713bae3da8b629dd31edc7174ee796761cd459e434386ae0d0c5534ee58f6e36fa771c7b3172d3b563be877b058e142a765c7b714653a9e5ef817f84ae1b6a02fc38302fe102a02dc5c300b6017c6714e83802e004c0204dbb860204bc1b64d458f862d9a671cb1d175922b645688d904960dbc051810e99631c2c5364b1d8aa62d52511c73f14452a8638b865e94db1a7c32c4a238f822e6a37dc7cb0d0e15245cd87bf16cd017e1b1805f14462a8456f8baf0b4e0ca43f787eb07f60e0414988f31726338c3898d450781143e37d850f0ef504b631687471d0501f617983d1070604b202fc5a71b2a29b402f832906422a6c59f8e8507f6338c67285bf171e2e9c0e38b1d1961017e53685a70fde1fac14983811b2a0d8c7538a930b7e36ec2c2858100be01f454d8bb311e614dc54587131b312a4e53685a70fde0e043f58d9506c63b2c76a88f31dc6338c389871d1526349c54b4ee38b4e36545458e7119ca2e2c6938b8c91e7071c34988f31b253b562d38d9515363a146728d27174d3b2e2d387ef0fd60a4c1e08ebb829e14ca75ac1c70c9d3a9e2d387ef07020bcc73dcea513a129b62d387ef07021fac6ca82f306c629b456d83fb1cf627447528e531a530eec6298c0709aa161c69485369cf7169c6ca8a6d07f616fc3ff83d1159239c46728e7b15ad3a964778e9186023a1e059853280b7170c02d8e749cdf275c43d89cf11f6274447782f307a20e0c753405b86c6016c5508d3e9c470a94641412d86020db42048e1d0816028c09682c50172228444a43fb8fde0fec3f54d8581463a922d6ce6b0b5616b4737405b85e60d8c69f87b500b535160a2814f0b0e14dc691c4fb1b31016e2d387ef0fd60a4c1c0836300b629fc71183c10b0a348c0818c9315d60db269fc5a70fde1fac1498d951b76333c0a78067180e161c694c0ad1c4d333e2d3853297cf1f0c5834aeb9202275a567c329140f0bcc75a49eb97ce0242378c0dd01f5170e66785c30de22e145038a8715a22dec57681c705e61ed45c183290d261f2c4d68c8f13b62cd47388b7f0c5a3512378c5c3199e34fc3788ac315de27ac5378af915d617145678af31ce22b943da8af70d2622ca567c5c515861ed457b86931daa1a4c4598ae514de27ac4d58c491a4e31a457a4a778c7225044f3c52910e122ce1e8832f1b091bc669f85c3199e0bcc37889e711660ca453b8b911516282c5b68b8b0b8a39c459b83d107061ffc4e889d711de21dc43d82ff1d961f2a53bc3290d261f2c4d68c8f13b629dc2e28a0315062ddc5b88e71166529de0e3832905e61a4c3e589ad191e0bfc4d58c490ffe0d9c53b8b77191e0c0c059893f0a6635142c587a90ae129de0e38329191e0bfc1c08693159d27de4fb8a7716761fb43f785bb17bd2b3e6478303016625b429a84491a52193a459c8b31dc63a4463187b51d75279e3788d3f0b86333c56e8ad314da279c5678ad70b8a39c456483d10ffe274443b87b515b6394c74387ca9acf092c46e88a28de334fc2e18ccf0de22b4c5678d670f6a2b6c743c6791d0d359e6b387b515b5359e6b38e878f7e2b526b3c5c51acd1bc669f85c3199e1bc45bb8b910b8a3a1c3498e909d0f287454e8a5f1d0e3a463da8bac9d0f071c31683290f9626b44d5896d191e31243248e911b251bc63788e871dc717143da8b749db7144439a877a9d0f1bc476d87b5171e2c746318e869dc32a345278bf09db71bc445981c71962318c3da8e8794362a6c7438b3e9d57396c5ba48b38f6a2e3a378c2f30a760ca475585c516da2804540862d038e1a4c3e589ad12da323c4a086490c960bfc18180a50de21bcc21b838911662212755ceab0d261a1c3df8b889d570ca417987cb135a26ac62487ff1a4e0f44755862d038e3512755cd9f15162e346348b369cef1a745a54e3b8f862c2269fc5c3199e2bec5d88d3f0f6a2eba6a2c96d191e192c6a283029a7f0bcc5c98adf038e38ec19487cb135a25b464789db060639dc059862d141f34fc32545c3999e3aac50785c3170e291c5c28a05150a281c5438ad116d62e0c5768ce90652174c2ea8b7f0f7e3b6c5be4eb98cb23ae459a4edf8f7e2df22e1ca0f199e170c2e28edc96df1efc5b74edd8f862c122e1ca0f1d56333c5118baf1442298c54f8aa115be2ec45bc8afb19d20ca42e185c7174a1efc5ce8edb8d0e1f2c4d681b5136518e631c8ed98a4e25020dac97b05e618cc4a085290a4e3b5c3338743112a21c412381bf03693b5e0f781ed17ad283e7558a0f1da32ebc764cb871d7b154c5ab4eb9837a2fb2507ceab199e283c5c28a07150e2b445c18aed19d20ca45bf87bf16fa1a1c39f8e899b0e1f2a507ceab199e283c6d2c7c31625283e5078ac313d629bc57b8ce915e61efc57886871acf1cfc3fd89d110ee) (ReplayFast.packedGroup 6 0xd0c7a54f4187a20bcc1c587d71e82163c6af89c311de0c040598f491e9a039c6274f4d967e2c4455e83411e9714cc29a84d30b7a025c0a681009e9315247a3c5531e8b2d143e18b009e872c243e08b889e832dd458285490f862d6279fc6750cb13cf62c785c51abe334c3ff4f3b962a1edc5d74f399abe3cde2c58532843b087479acb871d7a2ebc799cb570f6a151c5b44f318c5619f43254f2f82be3c7a45ec0a3014a0dbc4a082a3117908762af805b043a2b447988c8306523c767978b0699072a145028a4705e60e2c7998b831876270c4de88ef11f23124180836d0ffa1ffc642812f01463c740b08c829e672a1450282f30716237461d89bd11f231241b681610ffd30ee179838b1abe1f7c2c584c118763a944aa88fd02660db2798cb071e620ca47974f31960e0f6446e8f2f8f6e2e0a4aac59b10e6255a476c1c3140e09dc476822491bb2374261c9c310ee130a46ec38b11e62a1450282f31abe1f7c2c58ea511fa003409e8301117f31544db84c398521a745a4400d89820bcc1c5859b12aa25644ab88ab00b2281c13886f711d631541b789b7021e30a4005800d01521a1c45f8932843b157c02d821d098623747228f299cc62b6a722cf031ca1388e00a890891bb279453582f30716221c46e87ff13a2273c47789bf11f6364c1808d5f06da0dac13681a50146165c444888d10e6230c46f88b1039a043c6808073049523764438a2d14d60bcc1c585cd0b963cbc4e189bd11de23e4624830106da0dac3fe80a31c45130e179838b09860ca419386c50ffe27444e788ef11f60db41b589bf0482040c179838b1abe162c74c87b70a6614bc3d987b51c8a2a9c05980bd0b0a161c182899d09f606f42fe81bb010a082a457c0a30171226600a89688d8b172478b8efc8987157c179838b110e130c61a89c3137a23bc47c8c491b66364c503830106da0dac64987fd0ffe06fc05182a50b9a043c45788b11142237405c824b0d8a24d444c80091e663caa61ac2f30716357c2c58c351cf61ffa61ac5c9186a27b4799888714663ca261ac5c9186a3cc4799c7b514f93cc62e488871e5236ee3e18a40910f0bcc1c58dba8987157c179838b0986270c4de88ef11f231246d98d93140e0c041b6836b19261ff43ff81bf01460a942e6810f115e22c445088dd0172092c36289351132002479585571531130e2af82f30716357c3ef85971876221c79787ff13a2273c73788ef11f636cc180836d10e602cc05188a30172155c2614f2f8c06357a6ddcdf5138626f447788f91b753cb66fa8c9b1bd93cae2e585cd05e60e2c79489c3137a23bc47c8c4906020db41b587fd016a388a794c5cb0b9a0bcc1c58d5f0fbe165c61d886f111a2f544c58f290ffa27444e788ef11f63c7c1b64f2985e60e2c3a382a50e7a0dac38388fd11de289a61dc2f3187539e673c80b89e4f0bcc1c589ad135626fc64788fb1892357c6fa836d0ffe165c2e68f1e843b08745628e3f1e4b1edc56d4f038a923c0a10ecc2f04393c86250845c843b016c790821c9e473a1c1824f2186523a6274dc73f17313a665888e978f863a5c5b24e5783860c1252cca9b14362e3c2998a59018a02f429786db12d2116c12b8066843b0874617c7b71e2e28ee2a38b0091c31edc53848cd8b923c5a45ec6c3049522de6af858b0a0f0e2c228c2f31d21087610e89c310ee114454c8a7118521a1c3e08a8c88a30e2c179821d138623bc18080b31b2606f4513887707a2157c2618c2908a21a640958877185219d428386c78f862ef2283ca7313de2c2460d8b0e89872c4459f809716a6313c2a3834116ca037407e4451938621dc61485490d0e114452087bf149d11461c589c311de364c0df8a2705e60c045038db3138e257c4de8c4911f227141eb83d908a2165c3018f1f10de22143fd836f17aa235c3a2824a88a3155c1e883d707b2114443788b717aa02442e584e30c1d11462ab83d107ae0f64179838b08a21fec26185070e8a183c4568e568987222c5ea88a3115a02e405280a3126a1b141b744518aa6155c1eb83d905e60e2c2e58607111621d45ea88a3123622b405c86f5001a02940518451126a0dbc36384c2843b0bcc1c58d5f0b16221c752821c910f2a64441c55314f1087610e80e70aae28ea10ece99043922062a48a5a8cc7364c5038641837e2fa210ece9b185e08743e18a3289071164297421d93a223f46af859707161f7c6fa83d707b2157c17984830c061fec443821d06de09c4437888d17aa237c4c5873b04961c1c0d98c71144d08763fd83d107ae0f64179838b1e3e23c44758879126619040e1870504ee3c84087800b001a198c65688bd11c2220c46681f50439198e03c8895117a2204331821c9e4322bc45888811192222c656821d035e07d2320c86f111a21cc46388e517aa262c4588cad0e76043c16a87070016071c32081f5043d3c7e1798a07060221cc05188b1021d120e4e888fd1abe165c1c587df1bea0f5c1ec82f30c061fec443848306de09c4446887311be092c295c00b001e14aa241c3d707b202a408788af116222044648899111621cc0078cad0386281c13b81f511e221e410ec21f043a120c0114f1d85e60e2c39e874b054a2e045be836b0d4a23f448088ef1392364c51387df037a35845bd4c3b940e09c461d88ea9e3725ec4984f198f6e)))) (q (q (ReplayFast.packedGroup 6 0x21ec53f8555165d1636193884b109e3b9417987ff0ffa32142e285cd148a2a045998b73070629fc7b5873d121e222c47788b119f20c0405a810e80bb01f473a858d0abe01f402d884f00ba1ff437dcb6f1d59017602d807d109e157c1b187310f6e01745b78afe80bb169c6ca87ff0b7e16042c285330a5e131c2218f75018a02f45d9812300ba021c03f8ea71b3117de17983871cad163602d807d1cea213c77244c38e6e1f0459c44af8bee160203ec07d04233a645c1407d80fa3d2456883290422130c45f42118652157c64183d911b902466328d5e80fb016c04889d111de21dc03e8b8515a22e0c19487cb0cea1a4c34c8b7b17021c744298eb880fb3b7404889d313360bcc02d88b90df62b6c5d68b75163a39045cc8b1100fa0c8459f8853174e12bc341873705961dfc2888b5280fb2c4454c8a5b175a275c43d89cf11f6274469988ef05e6281c2578853167e0f441c1805f00fa0db41b584091b260c0403b8107021606fc10c8211017234446b344af9532296c50c8bad13a6266c4e7893f11f6219c5d384030d061cdc4ea8c33128216442578ba10c5618dc31a858b0b1a2e3c442888d1eb221ac4c587090702042c76a83d906d927562908ef4895f27544af89cf127e27444a085910ae212bc31b8635021604244f5860e91071a7c38e86588b2316444414e3f90de22145ea886b0e7612342774e1d974218b45c74a7f87a20e0c70e46fb8122274443b8a7f0df62b7253fce3f0122274443b89d710f623bc02d83290f9615243438a7f0d320ca47b98f6518c30e0c76648b98122274443b88b915ba2eb437dc3290df522e6048805b117231845884e4196a6151c3df8b6498c3016c04888b91d2d2dbe1908e6e963b3b4c0738a34917339044e888770abe0ca473787cb0aa61a647b3409180b602445c28b8311722c745688b850abe2ef429d8b6e8a1b1434375877a963b2f9c2e04a7b9eea14ca45ccf5b00b5220e0838570910315c425985768123016c76e87ff0ff60f440488bad1d262c42048c091163904b63a2812c81233b743fd87ff07a2016c0488f4b158917de0b9858681233b7402d809111021dbc43388830bee14ec7a3488386521a643e589ad191e1fec39b8d2705e6169c6ca85530a5e14cc059830106060e040e387f11e86135453d488180b63b747b840919dba1ffc02d8f6d0aae3dbc19488810d321f2c4d689b5191e24fc4af8acf110631843fd87370e76349c39887ff07a20f5c1ec8f41111622e42a4809114ff1efc4ffc7c31615024653f8b6116b227fc048812b0b22041c5ef8573090e1b62048c50b10de02442c6860e910328cc3e1888094f729ec5a78c531eb13dd60a180ad01953dce598885316c53db619482f306c63db47b84881910229027b8c7ff1edf15247b24f6d8d321f2c4d68c8f00f53b7676e8efc9ed70bcc1c18e1d06da23ec4864f6995fe214c5874f67965e214c5a84edd8b923b746d28b669dbb17242e2805b16de2b343e18ac496df16fc1948edd0f961a1c34c8f651ece2dbc2e04f6785e60d8c2d3807b1b2a16142c0852f0a6623ac08184c7028623e41b68bb3070201743f88c8d1ebd3d961e88f649dbb16fc1798363135a323c03d8edd0b8101ee2d38d950a5e14cc2c285810166050c05681230886131c180808700f60e042558bdf0fe13d967af885316621f0c6df4deb85e637aa096c1c70d2604b27b1caff1ec31f0c5984f5f961e3d763e18b629eb71ffc3fd83d1166a214c5c08737160e1f045be4f598e261fc26f5c3891bd53d5e260886e9eab2f547a9c8d904953d463e18a7c9e9f06fc1814cf985e60e2467c4f4b9592214c56c8e8d8e6e3a32749cb3f10a62e9c39b8e9294df0dbc12086da80b7016c5768f2714dd09c61c687df04e20daa7a0c3d907ae2f52793c7b515d23c962a38ae69e071c140e24eab87a21222537c05b11532b843e18a308d8b1f0c5704663898a146a244c38508df0614205434394de004c00b801512c1016e02d8f34843b12242b7405b8cc60d0c10e805b065211bc78e8f3d1d5511be1a183291e3a30bc1a18329064e016c10e86c507ae0f641798b751c9e286452d8a991622357c4e189bd128e244c62487fb0f862d942908547126a15bc2b884e9087e042c5ea8895115221b4490846f0a810d0e1a18663958a3c947818ad086870874179805b07160d0c5b586631e4e23ac62a88f9189227241b687ff0aca357a793c663117e0bcc1c5830101663ce44de8c491dbf1ffc3da85c0917f2dac179838b17063b7c6af88b711d623e445f4edf938626f443b8c4918521ffc3438edf0b81361e4d689ab11f622fe624836d0aca1ffa331cb070f6e130e5c188bf1706130c1c58d93037e06f41798301140e2e0c4798b7b16d60f5c1ec8a85140a291c1b189bb1abe1b94260859510de22345ea88df1316174c7938a010cc618e438386990e76361c6144f27935a3cfc6144a0191f622f21a1c21d00b60d0c79e8a0115023c9c7a08b751e7a3d2c4de8c4919263d363da8b589e973cf461a4f41985215243438b6f16b10d0e7a0834318aa27244e3cd5f0b1e396a1a1cf4107ae0f64179838b1b66364c5038301037e396c2c785c51abe270c4de89c7122631244af8343016a03a4765860f012a138c5ea8eaf10da149c25743439abe26f462480b30fae0d8c78c87b71c5e) (q (ReplayFast.packedGroup 6 0x34cc01787b7161a1cd45808b0b0d36351a017c85b1aba00ba261c7fb1a4e1cdc5ca40e997523bac42d8a17152e27645cf82f306c6130c6198ee280f70bcc454860100f62b745358a2d15b62b645478ac91ca60f441c180e90ffe34943fe8c850e621cd456b88bb15a61c4c36d8acb04821a5c1b58ef70f9522ee1c182f3179626b464788fb17da0dac1b681c1039205847aa40e987060bcc4e889cf13ae23bc43b88fb10f62fb41808bcb06d60db420581a504da04bc0ac80e9039a062445d88c4951f01ec4548adb1596025c5628a8f159a3d0c643c55915452a3e56d854d159527ee74687fa93b339ac2db8f3c813333f46528d2680f7026476e8c871dba0bcc03d42a593b23b5204cc097054a22a464d8f2711522a3c2df809914362a6c4fd4a8b92e224c24fdc5b113f60b5c311861f1e9214bc0cc80cb099a006c22e4099865228ac4d58c49013233dc54587350ffa3c041948a2b135a224c479836518312a2e67b83290b622a2a75bc09501261dfa67bcf4b0b7e33dc4fd4d2587ae31ae39e87fc93f73adc16b83fb8e4e31aa04cc9fb0b7e173c04c854d07f52a0e0cc834108510fee2e7836307f62d1a4fdc54d13f502762a68b468133026404e8a830b421892547c8a9151e2d4c34d8d250d362a6c50d8ecd17421cd469389d313362a6c50d85b11e923adc37287270e521dec53085051e6705243144eb78b623ada692cb8f038e3ccc693862d0dce3492799c8a91d0a2a3e04b8a8f1e663d4e6ad8f4b1ce100be7668713005e00c432f4f33865228ac4d58c491a4e2d3c5b08e2b1e86156455c4a8f865228ac4d58c491a4e15345474d5b9ab63cca7a5c02d006216c429c4d5b813202746ad86289e9316c42994c9b974e2d4404b8b0f19362d8c7a18f478ab22aea7a1c1991a61326e5a8854d174d321e5d48b4119360f446438ed498c33b7459e83d111661ffc4e889d711de318279ece6b1bfa0ee46d74f33813202743134f2b8b621fba779c22504420a6c16a42cb8c66250213fc38703860b2c12186ed04fd3b3661b83bb13513ae637386469517282c77988f294172e2c5058a8b1ce1130e50b8a970a420fec5b942a585e622a479588611dba01ee26182a500f6296c54c8b3f07a23ae203dca2b135a26ac4db8c4910f601ec76a87fd165e1cdc59c854d1d993cb63e18afe80f70f446df807b1ec10a9676e82f3174e295c50a8a95167a2d441e883830d3a1f2c4d689ab191e23ec6248a0717da0c041b6836b190a1ff40df8161014604bc152807911162f5443688df1162092c31c810e89873b741b18f2d1e5e2cfc51589ab18921fec2618e2e9e5f0f4476a8e730ffd3cb65d38b3d16a21a744594f2b812e2154793cbad16aa156455f81991dd22d9c6988b129dd315345aa4edf8b3a160431084a50942147276ec32906422cfa03dcc8f07a216fc17983630b9e01ec5994eb99d720e0c4ecc90f121a242c47788fb1892281c6c9836d13b20daa76ac3831d813b363df8b3098c321ec6304ec38356092a75ccb3f07063b0a630cba718c22cf264dcbad17520ca451548a9993622a47938aec9d570cb47554d778e7a0b1c6bb4eb18b320e3c3f0438d871a3a9e38087de9a7733b437c8d3b18493a663e08e509d2f0b5413b8e93871a1f7a6bbcd770ff939be2c58d209caf18dc0f686669c8314bc71fc4431b2b131c22e48a9993622a26c5cd6715d936167ba85369acf154c573446f87a211ba64dc0091e69320e7998b86986b02cc29b4bb38f822c525b7c1c71d0e0c0a58ec29d044516362ab8b8680fb23bc180405d911a237c1c582f300b9002603e80091cbd11861eb83d907160bcc193858d1bda30ac1808f4112aa22240df80b50a1221c42308e3e93b332143fe81bf02c20a9445fcbd50e6a3d4a004c07d0012398a443cc9b1abd1bee64d830089131f045cb405d98563cbc45f400980ba0e2c03e82f300121bec2e285cd0b923b9424489d9110e30d44e189bd11de23e41808d8506d927661908f62891317141938c3505e60c9c79685c50716270c4e488ef10f627542448a7514723caa37dcee51e7a1bec3ff48cd8e9211946c58cac801301f4466800893ab00940138304938f1a0c75749278d361dea02dcf5114e1002602e807d0012016c4e789bf138d142e4a3854080b7016c3fd87371d5e01f202dc05b00fa216444e44538b1e357a004c07d00b6216402e838b13aa27444e789d311de249c4df899b1abe37d43ef8597113a1c0437c850b007627645128009006a222448c8a3d08a6144434d84848a170e2c6af858b0abe0bcc2858c350a6602cc182821b042e3abc39b860b0efd27ae12087310e7a092c46f888d0db62a42285c38b0fbe1c046af858b1bea0f5c1ec838b05e614cc0598301060a009c10b850b043623743bf450b812a142a4eac7fb10b2227446ec7371d5d22fe1b781bf049522e60598f36913b1edc587405d80ba398c03e42c58f6a2d7a02ec07d00ba0b1473a458d864e33e4503886e858b01f402d884f1096163445c89d1139e275c477887b058a22741e883831d6122764278eac858b23ec1798b7314ae285459e83d107060c8420584090602364c1b6836b140e060c16280a3037e02e444e88d710d618e412548b980fa22e41e88ede9173016c03e884f06c62ccc2e28ee88e130f443ff458d80b601f4427858d13ae) (ReplayFast.packedGroup 6 0xd403c443f837e023e0d5821e806f00bc4548037011e10fc24485f716221424047843f0b7e0e2c1798b750b8626f447c836d0206315a2e1cb751dba0e2c6af87df0b161ba42e18ba08bef1224047843f1532296c50c838b05e617dc2e985d50c7a270c4de88ef11f231246158a0706d634943fe81bf117d18f62ea85d307160bcc6af838d0aca164c2ca836d10de24045ea89d71a4917de047843f07160bcc5ba85f7138623bc18080b305ad17de047843f153228643008c3a8913023c21f8b1109121f0c5b285cf011e10fc1938abd0bee27144cd83d1167e06643fc85bf16ea167431085050c791bc637c877a8c7b170c5d08b530dd2249a2fbca9914b628641c585f68913023c21f8a9914b628641c5848918aa27242fbcd5f0fbe0e3437485f716ea174c52245f79742162c1e88b3f0b7e170e29985851eea066476f4489887e2c441c584890a13173c77a448985e60c04059846185ae2dd221fc38b05e60ca434c8a2b135a26cc4d589bf191e23ec4cd8c491abe1f7c1c689d505fe34946f586e50dfe1ba40df843f06d627ac3fe443f9bd60bcc1c589d50ff23adc442805d11ae15942e142c786d61b043fe40e9935a26fc6af838b0fbe130464783291bd623ec47983d91d1e174c006408f974e0ca4587808f18aa26dc61486870911023e19482f307160c0405982d716e6173c7af4037805e00dc76e808f01d2231c59f8a75145626ac62487ff087e1fea047cc61174d01ee0cc86f0806f00bc1c582f31152180403d8037011e1ffc4e889cf11a623bc43b89bf11f6357c3ef838d06d60db437286ff0dd2118409982f3071627541b18c2b060228ac0de81bf15322954437888510e624e446b88a30cb2092c33a807300ee0b1c6bb82a11e3e011c111804514ed023e047846186523bfa047c38b05e6231c18080b308c20bcc1c588c7060202cc3fd8509153228ac04789ac8a131cdc21f8efb16c910fe39d8737140e0bcc6d983d707161a6451589ad136626fc43c8d5f0fbe37ac37f877511123a3c01ac8c9006a3aca01bc8a9005e01ec1c582f30c0200dc19483271432296c54c8abd033210fc3ff89d1139e26fc47d8d5f0fbe0e341b5836d0dfe04cc4378885114e25544a385210212042c49a80d10366150421e886a887f00dc1948327157a2a6452d8a1907160d8c21f88eb18aa31244e487fb1a4e357c3ef838d0e621cec5d0858b0dca1be45228a5916e910fe01b8329064e2af454c8a5b1536286418f838b05e60d8c5178b75087e273c4e989bf11f6266c6af87df071a164c2ca8a45110a21cc39d88d71146142418280b9001622f2284c21b042e1dfc2848b52887f14843fd8d270e6e1cec21f80b30097012c080443f9e820e2c17985f7060a06fc0e38a451abe270c4de8935122618f421f856e948b164c2ca8e8e945f0ca45888327157a0b5c2ce80b3018a14bc18281bd038e2e3c22d8a61145e273c4df87df0dca19643e086b8945f2e3c3fd8d270e622e8438b8a58806f231c01b4a17937a244c2b748ff92022722463c38b05e623ac62a88f9189227244db87ff0ff6349c6af87df071a28ac398873b17421b9437f8a1914b62a64747813314dd00de1c582f30c020c0405982d7006e1ffc230c9cf011f26fc79c403785e60e2c1808c2b037e281c6d9803713a2273c4e98877137e28ac6af87df14b62a645ba8deb0b26221443988d711462d4c5008461017100de1eb8c2b037e281c179838b060228bc3fd8d270e6e1cec5228a170a4223fc46381f5011e3d0401d803714b615046968a2a811f023c0498a990d3228ac61e822291ff227c46c824b14ee0dbc47e88ff126a24f431e843f0aed29de08581070171285e61581bf140e0bcc1c5830116ea285c5158deb012129163fd873b1a4e0f5c1ec8c2b037e281c179838b060236cc6f680b5142e148445b89c3137a21dc4898a2b14b62a6444a8e8f10e2164c10e4a1787ae0f645ba8a45150228ac7a089ad11f622b203dc07b174d1bc61a086f080f70ca41c582f3142e0c0405985330b16357c5a889c30d3a01ea50bc32918aa26dc61482a58d3a2d4203dc877185100be03d802f1cc506d60cc8622805f01ec17988a9005e06d450b8a5f153a2ea45a083d107060c841524a1794ee21342df8363142e3c5c17985d90bae173c5998a4515020f441c183211daa243c486890b11de23ec6248d930602281c1b68d250ffa06fc0978bd50e6a22b253bc84d0b7e0d8c50b8b730b9e3baa50bc5a10c461fac3f7814b05260f020dac1b51ce927be220845c85af167429941b5913a216c17987b7036a0b5a44dc68f058921f644d85da85af356c2df89ef16120b5c4ec868f161a1cd431686e7058a21f44b54a03940634745b84a0393b21fbc2d08a0285af356c4f78b050b4233843f7861f09a2314a0dac5bf05ae216c3db8d5b13de26a2017c07b005e06d245dc44509f211ca286c5b70fdd06d60da889c84ff188c31484f50a3906d675680e986423cba017c07b115203a473a802f19be06d477889d11b1a06d43db827f16120b160e38d7084ff1edc58641b590b63d4a017c85b005e3bc46ad885b06c634fc4e88d3313ae274c4e7802f0f6622ec4cd88fb05e61edc586873504fe0b143418c330c66344472b8a33160227b45388b05119a29dc0f7850d036a222475083d907120db245dc9d10f66))) (q (ReplayFast.packedGroup 6 0x1464314443f83320d040804387966e2c245418ab4836729b459c412d90ba329c0cb812c806f0f44017803714362a6c5d68c69167d023605580ca806f00bc454803706520f4404688f3087e06cc3e5869d16a906ce589832905e626b4647830101660b5c5bb85cf1a8902361e883cd070206ca01bc3d1005e00dc4f0808d153a31a453a4367935a1f2a01bc02f115200dc19488f307a20f3401788a906c60e1c21f8b13168221741b38abf03320d04216828b079216cc06286290c461f0c16b80fb0a2e03642ff443f90a216c47a58d5b0fd631a438e8b36870f0f441e681b3870e06cc5898b41157e2174541438783660d9e2ac8b54843b0ba43d1403786520bcc1c08367070e00dc43b87cb0d3a08742d88b54843b08745aa4387865228746d988510b6231543f989b70e3a1f2c3498a0886cf297c0d9c8511e5504b621587950c5100de4e887fb12a20d9c1c3838907020ca41e883d707b218040d980370f961a7434984ef09be3a3c43a8881129614842ad403787a20e040d989d10ff625441b3838707120ca417989ad191e00dc0968f411d1e227c44085290a4e02e47a7886c825b0ca43a284e90aee15cc290858b16de025c245885113ee1fcc38e8a0a806f26b44b68381036627443fd838707120ca41ec8037087e1374096848914462c4a26ec3810a1110fe1c383d107b20e244d6896d13a21fec1c08329006e10fc096854d09b910fe21f8ee88a130f4421f809709172c4c5a08b671e862afa0d9c9d10ff6260c4a8836506ce0e1c1c4838106520f441eb83d90ede06cc3e585590d0e1a4c27784df1d1e21d444089930f52122a26fc74509bd13be01b84dc836727443fd898312a20d941b3838707120f5c1ec876f05e626ac0d984ef1e823a3c43a899311021ea4294852710da06fc4478ed709171d3424586cf098215ca277c9d10ff60f443a2855909bf2d544288ebe836706cc01b89ad191e0e0419482f30606071c2ac84dd96aa122642887f315261c745b6443f90a2356c50189f6843b21443f741b3816614cc01bc5b10b3a2dda017c8a9005e00d456c80370365084e6018300836728b44f28a6b0c02084c56d81b3043a273c3fe87371cc90b1e0d2826d049506ce4f28a6b07160bcc3ff89d1139e23bc4df88fb1abe1f7c1c6836b06da04cc37f86f912aa21cc44685691146231449a81b3039a30ac18280ed14ed084e51689e514d60e2c179860104261ffc69287fd190a087439b89ad15aa0b1c4e189bd11de23e41b5836d02c222544618e9917960bfc0d2826d03990b1e1c587df0ee230a410dce5304363942109c38b05e627444e788ef137e23ec6af87df071a0dac1b686ff0df204cc439888d12aa228c4628569126a06cc0e682ff060a0cac53b4037958a1edc56d803707a22b245628ad90426086e19582c71545084e10d8a2d13ca29ac1c586011abe1f7c1c686ff01d637ac62a89b7042510f60d481cc806f2b1401b89bd189227ec56c42c7812e2b2c7a180d18a9a2b3201bcadb15b200dc1958ac507160bcc6af87df071a1b9437f86f915a60b1c3fd89d10f862b3406888ef087903463fd89d31336273c49f89d1128e0f441eb83d9145a2794535859510de229c47282d1148a14843e4877f09be13742a085770216034221ec9e514d618044aa813d0f821ae47678304858f3a345624037806e086e4e18877042730a434b8aca806f28b44f28a6b07160bcc6af87df071a1b9437c8ad3006e1fec4e888ef10ee0bfc61481bd1e7d00de37f873b0ee23a3c6148c031bd500d601788a9006e00d444e8213193a086c7658601043a273c46e87fc843b0e2c17989bf11f6357c3ef838d0c7a0db437f813312a9086e10d87b31519086e34187371c263ada109c89d006a084c19387f90b7e0e2c1798f19138e086c4e189c511de266c78b85cf1cb60b5c2ce80b3060a085c3bf85051dca216c30f421b8b7e357c2c58ee510b606d2109c035113a0e2c1798213138623bc18080b305ae396c2e78f16842723847658c9d0ff20f5c1c582f30c02357c3ef838d0dfe1ba40758deb026623c4475897b11f20dbc78b85d71e82236412581b3035624cc29f866d1d5d03ae4aa85d31d1d017647e89d1058d00d61c582f3113a00d43ff89d1139e23bc4df88fb13aa357c3ef838d06da1bfc765813311c2221469982f30c023abc4aa86830e6e395c02e4035913a00d44de8c4911ba1fea01ac3d707160bcc6af87df071a1bfc3748ecb193a238401a8595148a2234442873b11be1fec4e38eaf13a2273c69988fb1cae092c1b7805d821615a44358635126900d61c587df0dd21bfc1c68d5f006a0f5c1ec88e1193a3b2c179860112aa04f409989c71d5e1cdc3fd89d1139e23bc69988fb060a395c1b78f55042e084c10d873b0ff627444e98d3313361dfc26f866b1d5d00d61eb83d907160bcc7658c9d11c200d44e189bd11de23e44898c4918560c0450387fb1a4e06fc39d8bd511b2092c1b7812f014621bc456886d0b263a8410e403587161f7c37486ff1abe0e3464e8ecb07ae0bcc01a8e8f10e62224446873b1146232446f87fb13a2273c4e988d311de23ec615830100ba06fc50088710172149c2468935087a18d427781f50eee1de40758222806b0f5c1ec82f31bd604cc47888eb10f223e4624836f0ff61cdc39d87750ee210fc12588df11b6) (q (ReplayFast.packedGroup 6 0x188a530c39510321022320c1c30c81296639a87fc94ab05ac0724a418ffe321443e4a2f8df61f7a511c7451121286e3818eb5141712f43ee4a0781460432501c39b1d4d28062e287ff0ae20f34081837888230c442088312920710d4249439f90e6240c1cf49fb8bea1602162c68f058927de41387cb13eb24cc4d549eb874e0dda4f0c77b08fa199202fc3cf00bd27561ec8dee938f07f41f2831c9373097c36d4995833210b24c9c693038e25d668f87ca92a318bc318886a9297021c23a49278e6e3732491c4671a91247e27d8586920307246b748f38e2e1c5403348ed86a22376063830e918f11a42358bd6917f0ef41df8066917b1fb43f5865902a6336245bc3af076236c403384d50fd522b669f85a70fde1fac1d783b109aa019a453c7c916d1220608c85868f932b042a78b568f2b0de41bf828507951de61bc828506fd1dde15081ab04911dc61bc837d056e37da36ec1dd0cb11b3e1ca8321038e1a5235fc96d132d0b163168a8b05891a566c688ef0c9218163d582fe8bef0b5c2ce8f750b0a27742c3456182da066a25bc4b1089d11ee54380150026262223cc63105ea24d2228c39b0e0a1f7a202c63105ea250210bc8150df218ac33b873708f61ff43fd816508a211e43328cc9137225dc6998029097a25b44df8999184a1f7c75b877b0efa04fc13c888d110a138c20288e711220b4401c82171b523b2c52d4479902a1cdc23d87fb0cee18ac37c847909d612dc4cc89971b1a26fc32387dd0866158448f853d08d9158625e8917089d12de40a873708f61fec275847900761ff422881650cee18ac37c8eb70ef6224443a8937124612dc3238971138a1f7426fc4b90c0a011a25bc4eb086612dc23685c9008d11ee39b86770c56205437c89d1139e274c6c68d33137e266c6128647187e33b469d87dd0fbe3adc3be8279034612f414d813f10de223447288c505a2302c0e544798e6e19dc31588150df211ec3fd89d113a636344cd84790c8d11ee39b86770c56205437c84df1d6e26646c6847b0c8d137e39b8677102a1be426f847d0ef5137e01d87370cee18ac40a86f91332265c4ca8d8d137e31246128647187e1f743ef87fd04f2113409f845110de0882228c7370cee205437c82a7053a33b44ba877c870f05bc070422189d605945ea40eb816a0bdc18040e98a6614d40a98c7281233924610404b974a2e7401bc63317dd00c634987ca805b005400b803e801b00bc4548363006e1f5c00683c310ba0e2c1e68d5b01d2012c01680311621012e074802f11520d8c01b87d7001a0f0c42e8d5b07160f3458480318062012c0484031806203a601788a906c600dc3eb800d078621746ad83cd01d203ac588804b157903ae19480e9005e22a41b180370fae00341e1838b05e6025c07589c311de21dc180855b01662c0421f8aac81d70e2c3ef86e506520d8c3eb83c301d631544db855b16022ab426f8341033229b4080828f0367053c1e440eb9abe0e2c2c5832908a103a607480ea825b174c65640eb96a62c443e1850881d315642a88f4481232af455a802d865223ca006c03707160f441ec802f0ede22a4300802d1dba29d451c8b3f13ea23cc59b8b2f0ab61a744d689ab137e323c47d8c491abe1f7c6158a071bd6003452286e501d606f407488cd036500b601788a910ba00dc1c583d1079a00b40188387025a23cc2b04031805e00dc1e883d70ede0c9c1108a2700622e3c2c580910bed0886193838b05e623c44758c5510f223e44e489b71abe1f7c26085f714322a645a98b8f008a071c68086950e0a08841128e9711c6239446b886f02663b0c1b745f7871623cc2ad8b4a80630c9c283402d805e22a442e8037079a00b4018812d0ac2156c4d685c3937e323c45b456196222a0c55e455b8d3a30a2096c31f065210a40cc8abc80632c045418aac805b00dc193812d005a00c450d85390b16339c2ad8d5e825b22a4017885d01ce00dc0968c551392357c2c589b711d60c9c17986010ac224cc2e185090a663dd46378045071631544e487df1abe23ac62483270c7e1dbc2ac8a1914b62a645ba859501d623b43df8689173103ae260888d01d6262c3fd86bf0e0d158601b8c551392357c2c5838b0fbe26dc4758c49064e039c01788a90a6614bc7ba845908b617dc33a869f1852137c5cc8a1914b62a64022850911da31bc5ba8561195a29122fbc0e71eea00dc1c58c5513921f7c3728d5f0b1626dc4758c4911f20c9c01782f3115219644e085c30a1215642fb863d8a2e32e22fbc6e50b1631bc2548b750ac215a43fd836f0e621b0436e8ba08b872c043e084de8a1315642a78b6489bf2d4c5a68687185104b6454802f10ba356c0738327006e0e2c1e682f30c0230ac4ea8a07060206f40df80b3016a137c0968a6d0a66162c2d985af1abe019c4de82e9084e0d7c32c86750f860c9c1798c49126614242a78b6514822d7c53e8c290c6a03a44368cad1e81156e6328c288a132d4c277c551168904b642e8d5b194e16cc09644df90ba356c1c582f305ae14cc2c585b30b5e357c6538067138626f4174887711f2312421582950c3a09043d387a306de19d43988c290ff615b45ba4037805e22a401b8e751e96137c77244e9889214ba26fc8571ab631a226ec45b1ad5122e2e987fa809706641a0842d05160f240a7804a8913) (ReplayFast.packedGroup 6 0xd5470b44f989f211142544ff9803a128c1324ff79aba128403385a3022616127e6c16f1f991e4e31187930c413fd60a4819a9fe305e47f84ff38c5a34043778d910e8e1924685813f04f221cc437895717aa17342ea859a9fe305c42c24fef82320df27f6c2590db53fae39f8af2940f066431345758aea15bc0b08a069fd30ba42174fe782ea02c2331c4f10cc5034e069807e9fcb085c57a4fe39aba185c0cb8dff0f453f866b98cd31ee53f7e0fd823a9fbb25044e788029a9b35346c841638bb21ffc0b185409fb7119c7ecc73f19913f5e7b98fd599a61c2270fc62d1c3d3f4e233867b199129265248ac49fa30c845624fcf964e1be45904fcd815e048a016cd5d002600b26c7c62b1b1d3c6e78d8d489f7b357400a80170026263a741c6e50db22992732c2bd1c433574741400d85f2003201ac20f006900be3fa802e80130be400449018d7a38823bac8211f7919de33b8e648de71bcc48047699aba050c03347678ece02243b447738ee61dd2006c20f001900d63fa80349167207c4594c21905e3082463c03b118d249e40a8926805f0be401740098fea002276bc0391dad264e19489929d572094755446f904a11ba770ca0d1dc1026640d80989e4f18b479344dd8e3e137253fc82514fd071633e81c4939b14044e64e3d8d3a38f268cc6331a313c0e33e8f0292471a044914221807608827e5c8191af5271e19f89c6896f10d425b4f078f623c1a784c2b51e113e1e27c8f869cc706dc7314387815e0e1a7e4cd5d002a004c00b89529f8f357400a8013002e267a7e2c0bd016132466ae8c909d07005474140b5816a0c0a7c1cc6b1f053f0e6cc85809f8327041bb4fbf8cde1b6a7dec5c91a4d3eee00c80ca9f73172c39d8f1e9db71a6c76d4fb7902e1f727dac38b145d3ece2e58cac9f63031c7d7c34d06213eb61c587de9f5721647544fa9836e078a7d3c2610db53e962248c348d9f0e543678fa393861f7a7d0c40b081e0a741694f9f89d2191a7cec74b182e0a9c7c74f9b869223727ccc01b01953e5e6a887fc9f2b323c1834f9384ee09f42074f9184ea0b4a7c7c62b0ccd3e36377862d1a0219241c081bd06193e2e19780309f131c343f84e138e6a384c6e14f87888a11d27c2c70d0fd53e0e39e877e9f0304e42054f7f8b2a164c4374f7d84c63dee3b586da9ef31edc1ff4ccb8d3601141968cca9eef27443fd4f73870a1f7a270c4e109da1dea7b8c7351ae53dbe25385809edb0f446404f6b859e103a7b3c4870b013d9613b84089ec320fc3f747758dca1dd43f8838108113d7e0be840a9eb704841be4f558dde19224b7c6f912dd3d4e4bd89d31349300e601840a9e9f1a0468a4f4b8242161a730c5211cc230f27a2c10101fe02ac0724f3f818e14ca79ec38515f93ce6175879e9e5f0eb41bb4f278dce1b2278fc81b0ff536565e78d949e2f09843704efb86220c340a78efa9e270c34780c3a90756019a77dc29300cd2fce12f8bf29de33bc42c08585094a047c5398ef584be0ddc15f86da9de33bc412f8ef50afe12941bc817914e53bd636c85870a02047c5394ef186fa15fc3704c6b853a31aa775c7dd0fc21bfc1c788849dd30de41bf8153050a019a772c4d702a6019a4f3c52713cd16de76f85b71b5e3234771c3af0fd939562bb856f02be04cc72a4edf8fde1fac1d88c8c9dab2f7c1df87ee9d9b14dc32a83129d87363447786050c95342e3818d0a94e729cc00a8013002e267275fc85305d61e9a304c6090c061f82304c9c910f6182275bc7fd190a056c14f8bd49d673a9c5a0881f17613a9e409882b168500a601480270c9d3a8602c898d0e0d367e321860494d32f2c6028cfc923f247c2c2495b94d2005400b801312b522b66cf88ac916f367c45b40919b3e024245fcd9f117d00b66cf802c87f7367c1fd48f39b3e23ca6fecd9f1bf939c66cf8e70917b367c45e40e99b3e03a274ccd9f1e2516b66cf85ac99c3367c6704e839b3e3a0a71bcd9f1c6d33a66cf8ce89c67367c7194e4d9b3e3932040cd9f010135666cf8d589c63367c7184a139b3e284a03fcd9f00fd00fe6cf803e8107367c04140419b3e0102021cd9f008536c66cf8db0994f367c6534daf9b3e36ba6e4cd9f1b9137fe6cf8dfe99eb367c67a4c8d9b3e3232634cd9f18d126a66cf89a898a7367c6294ce59b3e33925fdcd9f17f530266cf8c089837367c60d40679b3e019a5facd9f17e92f7e6cf8bde97ef367c5fb4e9789aa1172746c5cf0ff539d626384a89cd705140914e658df23092731c28304c5396e0a4842a9aef05340ce4d71828e04926b7c151061e0c4c1a781e293b3367c4ec4d6b907e1faa6adc74f0ce534ee0f78ef90ccd276642a89d89a5b070417a83029a3f0cfc18e4887910e30aa67bc761137122ce2e788b299db173c6934ce78f0a18920b3c109079e059a66cc5d50ffd32e62eb8cac993b085c00f4c9b885210943cc885e98e71cfc3fe4c6f889618bc3254c618a2e1e7261ec5cf0ffd30ee2c0815d8a021b620adc15b02ba1ffa610c2cf072a373219ec33d0621300e4df890c97f30d040cc842497df162c3ee4b71832218825b7c33906212db61538b6c834706b40d182fe96db0a6c2044a9b875a0c4a54bc39105fe09ce13984089527097c1bf4a8f91860732545c4eb0cc92a1e15f83fe9507097c5fc4a6f8b16))))) (q (q (q (ReplayFast.packedGroup 6 0x27446c68d330c8e2e2c867cb5d1712248c5a550bf970e2d5c5d28b9d1c4a1afc69e4fd994ca2eac5cb8b9f171a2d8c85f8fd8a19b00748598580a1972ec45b385c9170942ae864821721562d72864cb7d0b922d7a863cbab16c617245c050c596ce151c5c250c397562e5c8248b9ea1832d545b3854f157d42fe5cb846716a142f62c3837521771edc10581ba9b37366c5c58633171142e64168bab102e2e02416c815105942de0dd831b041520b64168b86a1332eac40c8b3c9aaf08a40438d570ca6247c22d837506e204640dd80670ce2081484c829505ca1ae285ac5870ce20dd40dd4d579aae0074859c49908b942c65b285c91705355e48f83710fe20dd411483cd08923c5c2c085ed0bbe355a857c7ff1c9732943234d57a01219d435986bb03f606ec0de8e4b215e355c4b58c49177a42c26abca651c4a33f43278b8b16962dec39a8d56a1632e8452c8baea15f2d8c5d38549170142b63f887eb074e219a855c5c916f542a65d48bb1175a2e8c04c8b9099fb2d945ae8b6319fa2d82114c7b10451429e417882d1669428681b87f084534284329891f08b60dd41b881190f721ae40dd806704520a52852c54d15cd428e5808b0f161a2c2c69e8b06a1431ee43595009a0122ea45d688331709427e040807f010622643df8df78a9a2682366c4b912a912ae120855f007a008404180811bee09944b2826900ca0a1439a84ab0fe216047de85bf102a1ba43fd89cf137e224c36687df0fba04fc2598954a13b04640a7837c92b704643da85850bba17c4009847b113214cc062855712b5327664e894ea137019c2508e309fdf3c047f7509985760ffa072c16f015e039284bc06300ca0f22503c85d140d311633c8f8f188a1f2a18ac1dd068e0c524d4c89312ed143642a850d135142560f787438e86199a833c01520cd122642e8488a127133426986289e3718cc78d509185be423e1f2842ca11b247c6cc85869d33169c74c87eb0e260fec0a2814f2117247c2c38d990a6d42263a987550059421e3d1879d055a0a0435682ec9b2b38c46ff8d94a10b0e0482987e11d4f3a9c59f8819175d420e2699052a1032f24063853309a636c445f907f83b20c5273ec1071cf93b0641a832f1d8120f641e8c70a0fb1ba4610507b87163eb447f836ca0f303741a0831ca0ef0e2c6f45075809208d2309c6130a5d41ce25386d8a0e30e54205506f868a025c07c506d8bca1472835c827175541a615887a2a0cf004c00b8966a0cb2d0c41a8baaa0c7230c4445061802e004c00a89a0a0bf20ac5cd4eef91aa0db42c58eeea0bb019c82dc45b0a5d416680385329fef178c7fb505786a6066407d4a238e8e288a82ac7990f1e0a52829c3b50766019a828c5850b02046425080669eaf0e5440c890f13862744530840b181635ec13b8eb702723d5a827c3af1bf53d862d88f609df70ce477d504d954e0cc457f45618c52158430f4c7199ea31c482544539062114a825c7ed0fd616e445f50498e7e360c6885047909e39c27bfc1d106193bae3f787eb18e31c8c45f4a4593b618ac638438d935a26ac4df8c491a4a3dfc1c6873b0ba63c7a1c6c3d9071a29144488eea9eff26ac6248d25135a26fc1c687ff190a17544488bd51efe3baa822c25d0029410e2d88d6a93eb18cc4fa4ef787a236dc77b836a840b08140fc86b8a0830fec3f8503f8f2e188a81ec37d02e2049281dc19b0c4140e61d283a300cd40de1d89035875e019a7b2c7ef0fd60ec41fd4d41861a350418945b790a216da608c62d1a021bbc608427d84fa3d92139c27904e540ce092806702e20ebc818c25506ed40be3a98755002540b636c86e105721d4c711502b817a14ca772cee515a61a1c5c44ee58cf21a4c56a4d5d9aba3b92774cd5d1dd13bee6ae8efa9e27357478945b79aba16da76fcd5d1dbd27666ae89d8915b357445648b79aba22da048cd5d012122fe6ae88be87f735741fd48f39aba23ca6fecd5d1bf939c66ae8e70917b357445e40e99aba03a274ccd5d1d3134fe6ae8d3e99c335746704e379aba38da674cd5d19d138ce6ae8e329c9b35747264e319aba38c200acd5d0029004e6ae8012802f357400b4db19aba36c2653cd5d194d30366ae8c0c9b5f35746d74dc99aba37226ffcd5d1bfd365e6ae8d9699eb357467a4c8d9aba3232634cd5d18d126a66ae89a898a735746294ce59aba33925fdcd5d17f530266ae8c089837357460d40499aba0122033cd5d00cd2fd66ae8bf497bf35745ef4bf79aba2fda6b8c37d06ee05c46b850298c5619e432350278e1a1b7a812cd5d0b521694033502382962372810c835064a2f324fac9f51799407e19d9011818e404280ec889020a22527aac62d1ea9406e14781e6a0330c8c07550179aba22fc3f6901585220c4a44ccd5d002e2262396cd5d1b621cb232ecd5d03ba1b7432e84d51df5404e3118627099e1472780cd5d1e0140466ae88dd06220244807c28f201b054c1e34ce79aba2f7c36d47838f06339a711cd5d002e388a805cdcb0ef54026804882710522e02804cb83105a2e9a070c82710562cf2055c0ab01c1380e0bc8e02a00f35742d785b300cd40162d2858692eb1a2c4ba50038dc21b6415c8262a003357400a8013002e026a7ffc2b704c53b566ae8ed50fd53ff659d881f17413fee7598bac8b5b357442785ac9c2f) (q (ReplayFast.packedGroup 6 0xfcc1ef83e311da31ec65285df20ce005c7de8965129e1ecc4808fc912d61cfc66b4ca58b7e112433a85fd1ab2140427a845500ce1ecc3e6821d21a531ee2df84491776177c833801722a123b62df85dd0bda419c00b8fbd131225944a78817215d0fce89c8229211a04848ad85810b7e0dc43f8811906ea3fc41e684490cea0fcc88783ff150e0224158808108aa019c14a916118f61ecc47686b503b2444c7fd48ed837a19d435881e511da2c5465290c121b220644e89148994b366c3ff8b09223a274263dc1bd0b7e19d45da8ca518f61aec0ec8ae121f6387a63dc5bf0cea1a9c63d4ca5a19a438a63dc1bd03ca3cfc63d8ca5175945862ee87bf22761ed443187a30d650fce2df83cd08920fbc1f9915f0bbe419c00b8fbd1f8e25944a78819215d457e3db915d8f862eea8adcd990886020a8accb6916ae15345d750bf976242fc5d551578f7e1aca7f5cfeb15e145565c78ba1175a2d4c5b28b991fb71bbc7ed51539026447a8a8cfbd129e22644b28813215f18b437790aea29f2e4c5d88b6916ae38b45ce8467199145362a98b7aa29714cc87a908ca293200c59d873f1671451e87a82d69ce739cc38451459746450e39f8b9aa14f429c59e8831170145065a58b5d0a9e2ad289fcb2516422ca45348b26a27b0d34187513b899a146a89cd08d02e244de87a8532a26b204c4b450fb97862c4270fd0fb1c4a1ffc4e888770f96387a899c81d170144c65d58b8710662eba897c8530f4544b60a28fcca2571f0c2fe506ba0d62ebc40a8ba6a1eb02b487a512997522d0441c8b84a17342e45d88ba910422e1275ccb9117463ae45d44a6594ca1f7a88ac217174d38967128bb0a21b13343d14c8180c601941e3422984523fc400a911521a2440464050d18ca64432640d11504523fc400a83f5211a0dc43f88d990b0216fc1f783df05620afc00e83cd089219d464087b321a23fec4088e832227444c893cbb11752208c5a05113a21244427fdcd9b0cea3fec358911317222ec45d18ba90ffe1b9c72551259b1a191a889ca6522221ffc4e889cf1b1a26fc32387df166e0e54577511197262bec5d58b431c4a2f444d34ffb96262c543ff8b0913a236347fd50d18f6600743e68e8321a21ad2741c7a3099a1172640d115211a0dc43f882291b3216047f8801507de0fd41ef82b1057e00741e68e830d6619d46404f8b90ee1f2a640c449176a438c22e84cd0f46218c2ee8bb898f72ed463d8c81176131ee82690e121f626ac63d8e249d0744541148ff1002a44341fa908d06e21fc46cc85810b7e0fbc1ef82bf003a0f34224845d00ca13347c581bd176a19d435d8b1503a2444c3ff8ae11d0627444e78d8d137e193c6058b369f1706f42df83cd0cea1a9c88881e90bba14cc0638ca5223e2eb2652cbb5194a3e2c640cc8121c132965c78baf17421ffc6528f54a22b08a47f89115002941ae409906aa2472d4c890cb650a9e2af288fcb550a9a2d9a88ad101222944766c6864aa237155c5604e739ce63aaa866cd9b22321ffc86689d0a2332d5c88bc54d16d1445604280190a6643d4846510794ca441c5c85113975a2e445d180991751444615882bf0d4e1e8c0f48863082e3e6c627510f901a1602886c2bb2217096c0dd5109902a4262883cba30dce2ea2870d04d0f953e2e5d88b9321c22b7c7c58b42a20b22a485a8b28a2071ffc3fe90c70e6e4322880c2bf056e1b6a87fc03515ed43f642e87a2a1c7438c5d750fb92d625c462489b30ffe1f2c5d750f982f205c42c150f791522caa87ac143024543ce35586af21e3431485c90ef915243b658c8b1b0a8e2c7a792cae91e4a2bb2875cb5316ca151c5c14419a1b62ebc20c8bb0845308a40438019123e048c0a1853299670bcc65950e995e22ba4579892315cd439e0dd87bd041543963198666a1bb22a458c8b1b0a9e2aa285ecc530fe142de8298f0f866e0c3220cc829170d08a60448229123e0dd420c86530d5a1a7c85b4419923e0dc43f88229003a0f34224867508321a9422e84c71e2e2f742c085bf0bda177c85e81bd0f6e2c545898f0f21b3366c866cd8d1a66192c74e50bd8d4a1ac404490bc9e1f27443ff8803102e3c3a859cd8d1a663a747fdcd9b14613a765c58b5d17122d2c2338d189463192c4808af3038e2b5a20cc91f06e21fc411483cd089219d485990cd0bda13ec2ef8f171d3a436c20c86a7177a438a20cc91f06e21fc486684fb1e2e19d411490b30bda177c74e90db09ea14042df83cd21b20f7420c87ff13a221dc51881bd1ff628d446e90b59ca21f2a70fcba1171e387c5d64a319e2e112433a90b51461106620e84190f4543663f88089003a4364032845ca1b7437486d8baca1bb204c40e8b849ff72e845c78bad16ca2e0c7aa8ca5192528c63f883cd0a6643745188bb59d4e3fea518ce9d1b36438c8728e5314622ed43e589ad10ee25b43258027038e28b45358ac91eae2b72872c0c71469438e5d08b8f17322eb46398ca5120143866028e249d373a6c5d050df97161cfc5c450b3803a42cc5ee50dd87ba1f1286dc817170543661768d5790c61e8a114c0891aae247c1ba87b30452435e32990d58d5e42ea114cd570f66247c1b887f10452112486685bf0bda13ec2ef8f170cea434e41690c4a1a30d3c7bf50c5a18a2d52416cd9b14ca3f6441690bf0986) (ReplayFast.packedGroup 6 0x4094134852d0562134c2c583cd0cea45cc329869f22de44ac1ee83a305d20a5412c8b15162242d44d689ab137e312458987fd0ffe32143ee87e11fd60e745868c730e8e17345be474798e61bd43a38ee0a25708a42d391730d3e1674509886322fe2eec4a5c7c32256252c1ff517f811244ec8344387870e15128bec6e10db612943988c1720cd44ae3e183ff02ea05e42a24a13845227362ce918e87f30fe45c28bad106e2d02208c7510db50fe61fc8b3f10622e0a1fcc82910562cd21f9d10104b21b6c37084a50ed50c5658686e9161d0ac611483f30ca60c5488091930562284c35586af0b3a14b42d390b90f6e0fe43da841121dd0ac600e82b1139a05e400b4a138452464c18a91010b3a45f40bc8a130802140489550d3a1a62da28bed193062a0fcc8808653045214b42d3915d07f2444c2008175082245f435184750a8a2eea8bec41922eb22a457e5127934a2c6a88ec7c3163543ce5948d5f15ed426614283128563006c25382b09b97372c84c8b8110462cd284cc821104a2cf26e5cb87175620e45a1480d91522cb2279cba710422e0a1fec81f10362cf219ec5a300cd0c56279817904520fcc329859d0a5a169c40683150f6a17f4879833d22250c56114859d1776203484c82290b3a169c20c90250a5a0fcc27981790b7e194c269858b079a17b489d83fd0d721f0c1fc8401062a0b9415b8dcb052a2c541c087ff139e26fc3f0910596aa154c5c243fd82f20f3435683fd0822466284cc80d0452167427981790f7e17f43e09112901b2034279c22922ea13ca73fd099224d3596835911c9a7b05448c544f387e6194c11484d30b1616742d4852d0b4e464c27991050d4234f41fc9113082211d48bf90f29a7b194c73f86af0d4242e44548b2516562c7c5918b27163234f46b24e7fa16e39fa882c59d0b5244148ae911308ea4652889c08722f944162d3859d217214b432983cd0cea1a8c3e083f9082222a48828b2516562c9c8898b2c89e7464c11485a70a5a0fcc2ce8653079a1ab434f86ab233213cc20883f889e70f342ce85a72332134c85b84f2a33310644548b2516562c8c5948ac7165a2b8c58c873f06521ff48cbcc4b0ab513ce2ce85a70b5213cc8cad17f177513ce23a808709e60ff28c9c7bb0f6208a483bc59d1775372e8048ba1175a2e0c5a98b99174e41dc69ecdcb1a7943a68748af4a3232e8c5aa8b671736248c5d44315a0a60c528c7c7bb1775106e20d841d0c4d46360dd8080a317054c189518997062e9c41c8b3ea2ef45dc070c0e1174e20bc59f517796822eb441a8ba8882f0cec18843f38452105c8bb81790af20fcc8b98bcf230f140400b5179850a1b8270cc2571c32005289cc38b070a2b92712c0b100fd386e59088d5166d105e114859d22f245dc0bc84171c361ed420bd1770b7e45e411485a70b3a162c1e684490cea106471284171775389688390a90fba270c4de8d8d18921ffc71244178cea11241e691790452169c8bb85bf0b3a106426981790bda1efc6cd913b07fa409422e80170f860afc15b821d082e41540de913887fb0ff44319069857e41a28c2d053061d460e8c18b85104a2d028c1c819102e2cd28c0c859043945fe8bd87c30a8a36640ba917d811210028bdc5451f9a16228bcc80d22ed45b600a916ca2ef08a48b991758036110c1585173845245a6269845ca25f021c0b88d990b11386e2fe80890f6e100269cc2e9225d0ac6158858892b7366c3ee89c3137a36346248e250c8e437c3fe42b1828e05c4091422984520ac469c8e1b0ca6440422c8ff108b645a48b991630106258c7ff86ab0d4214743b586db04b2019c3e6895b0bfa3ccc2995173a2d244045fe90510b0a020c12c83710db60a543c5866f0ed545a64069168a2e3131c370516f9e020c4a70dcd39056238fc70d5169a0a2096440586da9c371b841ba85869a7345a422c82291fe20ac4880865308b634e44e6801312c6386c20087b71fff004c8b24e1b9fe20ac48b482290ca6116422d880d1a7344041e685850b02386c0818123094a026c03081451ffe1fc436d898f0e62202c1fe840112ce42dc1a18cb311f6273c60b89690d5634e270dce1b002545a68b48ff122de004c89b891ea2df08a41588ff11c7e161c0918061200545b60098a36a2d744dc2c25169a2020ac288acb8f175e2eb488a8b98a27331ec4e887ff162931ee6c6864b16110fce15f86d8856308a41f9865322720ac463d8459211a4544090896322ca459e3db899ca2cb020c4b4854d0aa641842ee847aa1b334d463942b181120adc1588d991e96161c04083710232115c86c5163802613ec7a5516192d2456e4d0854d12c545465fe915b0b0141de5948ba1175a2e9c83b8af6a05740ac5ed51138e6a444a6a1d0531a850246048830ca29342d487f51358832177c8338017002644d47de50ff96522ebc87f8adaa0d741ac5d88bad10362ea288ecb2b17622b7401a8af8a22726b44d589bf18921ff45968ba5175641dc57d510fa0a60c4a884ce530f9543e65948af705e60db286cc29500cd426684c9109105e2d0a869cb1b005e2ba2866cbaf17422d4c5b28b9918e6119c857cd351a313fee5d286e91755387e58d8cd78aa22aa263dc0871b3243e2476c2f307060db21f9c229079a112433a8ff122724234090837102321fc48ad85810b7e))) (q (ReplayFast.packedGroup 6 0xa528fcc18b23f93df606290589ef7218430f4d1fa3f21f1261dc4a51875290e12982db85b60a5248fca43085605b42c2418ba08a46320a0cb71100a389c329802b0f821ae47bd833f08b6347c42f8c9b084e0b7c17280670282062c48f8f7c9a3f1ae48fa91fb01aa347c10290450375347e01f80411a3d3dee7bd915c82bb12940ae40af83fa0c74057803f1c6a46b28d5cafb064a2d0a776ceed167945ae8d590f49ef71f0440288611c4e00ac22d91f523f6147429986291fea03d405e80ef063a08140204c2386720c325b8c80520d6389c33a8f7b184645ac3518b7108b6414c8de920194aa43fa5b8ce0d20d6116c829851d229226ac6248b710b0a16fc9038532a3cf0a2c1e44b719c1a05141e482850db61d845b883f2a2d73dec4028e270ca6116c900916b1776313c29991f90bda02f48f35207829e0f2414286db0e621fec58a5201a3ea11d490052058fbe1f8426089550e022c3a900c7c5225b17748964c2399020f0c61192012169480e7178b14a40319bc36d828523ff019c064905898473dec4028e270ca60f0c64087c523f2308c735891f23cd47f60408a72a25b16148968544a3f3021c8d585f10b093dee3e08f7b100a389c329802b23fe1ae419f91f9212e48043e191fd094a1b646d58580a403021c04291ab0ed6161436d8177050a3c2418e51ff9ef6201471386530d7247e484b91f523f647f68f380d5867e004c0fe89c705be035483a51fba3ea178c8d58584a3f3414c5b784c7235d47de0178960a3eb12942ef8580a3cf4634822828523cd463636d8e65231a1daa5b8c5e316e13dee3e083c3100a389c32986b916de46bc0a780c1094a0f1c14291d91ef547ce2c285870be636628a3c36b1f87057c0874f6b80920d7411a42778efe09dc3bd49fb96723dac56a424b86de0db4151824a900b451c2fa91f11f86021c4fd8585098e05a48d487bb100a14743128bba9f8717d40438fc2a3e317d404389fb0b0a131c6cc87512351451e8c785e1228e16128f7c395162d47b66d989e8828305140a051eb86b603da72dc14f1cb547a6030811723cf020413151e5884e10ac1a98d54a3c7418c0e5421384261f2a8f0d18b16d146c68ef84a1235a1b6c12991b0a3bf1b6415c86e0a3bb1d848d686db04a645a68d88532a00b0cac5534e27a2d2389c80286b2a3b72c2c39b8b0e993b004c7de8fc9002a327483351d984a6475c0404f7d802a3df28ebc1f7037547560098fbd1f9200544a7801f0df240a28e9c1cf037547465958dc1176146ae042876b235145ae2c084a50a6645ac8d591cf810a1daa8e6c2530db5472e08e807ea3931be47d650059c1a38fc22e91030db24014031876102e60fca8b4d16906e1471e0ec830ca38b15345ab51c39612085c58751c1842e2cf28dfcfad15d90dc61b8908d233614ca8dec419115146ee5968bb115f646e61c5836ea36f1b6c29991af094a46b48d8825305020a0c89a8013200243f445490b7133946b682286da9c4f45a4713502b82ee02c2713d02b235a44ac0318065098e389c88151a9822604748d48066a35b46b481551b58be21f1268bcb431662345c59a51b3980a3cc28d8c06704c602fc04051af8b02466c2c351ad9c7e1adc3a786d89c4f161c7138019200546ae2c2916b0ed202b48d4c17f00fd469e6ce8ae0a34b2d845bf8d1b1925468e0e38ac4a343169c8cfc371233b4234667919b82e643d28c5c551158140ae881902b0b3a462a8cccd3510054656557854d1559464e3ac82e321f945fe3e58b13135a25b48bf518b8bbe36642f191470b0d40ae8818e3f08ba018c26990051c4e2eec3e1902b1621461e87d8ae094ab2c642a98b1e93e704044f98a5501f945fe5848b0d1c8637128b9cb2107a22cda881ce3f08ba134c2c04fc596560f445a04fbf8e7e35ca68dcb2507a22cea652c1c715f1256e17187a287e7004c09143718b0245ac0438d9880570fcc22c802a85632d445b1854f157508a611487370e6a2e52114cb970e7e2e7a015c2b107e63f1401582290b1611242ce85a706e21ec485c9107079a19d43d9895b0f6a43121b8c2b100560fcc11487b7204a14b42ce8fc51f7e007435887b11a360ffc1d1837103ca0d2c187437184524094158802b07e61edc7e28fbf088611043d8859d1a360ffc3da85a70b52007400d8ca506e1346e3e6917e87e700ac158822909a6252c68d91730d4240943d883f29a3708a4269802b12960f348b986a10b3a169c3d890b90f6e1ed48628b152206274c4cd90a292971aac22e402b8056116468d43718b120dd41b882950f36252a871c5ed1775346e1148d1b0b3a42d43594fc588861b848808bcf06ea16240bc91869a3700ac22182b10452409450982290b3a0ac42248675231e3f1468d83dd079a169c2ce841921c644be58090d18aa62c1a68dc2290b3a169c7df918f22ba346a7e2c2291aef167485a4d1b90c645fc1ff4a1384b21b824a5d055052a41a43c587478a06005a015c2b10452134c2ce852d0b4e409450987472256217c8b986530d460fcc5dd87c31a36252c1f083a305ca0a541ba8255041a00ac1a98c4e805710bc11a8d7701e63f140154d1b856208a4269808921a2020409080b10a86346a895c6ad08b91d1e114859d0e8e1ae485ac7bf17753efe0bc912e990b09647df47478452169c2ce8a130832) (q (ReplayFast.packedGroup 6 0xac63e687ea812300b435786ab0ca6276c048852d0b3a026c3da90f081371f44188409188b600b435786a10d56276c048809b06e21edc61d851d0a6645ac2c287c9102242e431485dd0332229c158881521811f263da90ef1876147442d86290332434c3e48d77005e2bf26bbcae70a9e2a9204dc09108b600b435786a10d56194c4ed86751cfe026c70c8b13162a46ec6bb4e23810e43d270cc7b7005935de5638b23165a2c9c5718b17164a1cdc83e409b8f6a30ec2998e7f0f6e14743e6809b15c243b40178b14813730ec73f91fb0c5205240cd80bd0316259c8fb809a8123116c01686531aee0d2c0484d77805a1a8435589db1aee354c257914a9aa7477c61d8d529aef00b44ed86530d561a8422d8d771b32021c8a54d77894a14743da87cd0fa214cc79f830d019245ac1e385610b0a0a146d586da93b71ec4016480597122b5459c89db15e108c65a88b810a8e2d8a108d0a7225100b601685a7042235dc0164211805a2014108859d08310846402802d09a6162c71386530cea0844356852d0b3a08c45948b83175e2eb48de910f167e3bf442fcfd511a908c62ce8bbb0462443c4548a548463162c11888a91dee2cac4d689bf1cd508c62c5831306220e0418f87cb135a26dc4df887b0fc22cac5d88b8516262d0480f846f157d084601682310b3a0842118c805005a134c2c58e270ca600ac33a86b90b5214b4812859d10be2eec71182e504620e0414291050d720b9433a87e1138627144de8877133631243e58c4f063e10b40c687c3162a38642df85429c3338642a28f870dc2428a70cc0f301ae08d401f81f71c32428a118c231084e0d4c0ce8e39010e337423a85449c47388c77b89ad135626fc6248e6b16562ec45cd8ba916821cdc6b94ef78f963bb63e191869c472dbc1898faf050a438443b8e231386274436d90850e624742752c3291d1139ae3f09139165a2b8c7e58b16900b20148c74d7d8fc244e458f8ae31b462c5a4a3d13923de2b8a402c59d005904763de8b10814f1f843ee8da70dd22c9c46a8b3c805b00b48cf811c805b00b405387c11621029e0168e270d461a7c402811d0fd619d40538867217a131c1f9c66f0db1029e3f883810fd6204442a845b117e2ecc3e08e531a2e1f2c4db887b15fa00bc5728ac307a23b02016ce27100a04743f587f107022044329802b0cea42c410786ad08b630ec45f8c5308ea219c896802d14b62ca45a98b99175e2e9c57b8b3f16ca1cdc17983d108ce35cc4e889cf11de251c69988fb198243e41b587a9020616142df8541199e029c059830504da21a2016c7eb0fe2314c4338c3b08ea44b488c802d015f2c642a68b1a805b1fac3f88c5310ce47ec61d8475225a22fc1c088110f8a00b45cb8af11672326c17983251dee3a9412089d11afa1b6a016cc3b015e1f2c277831f199e031405e802d23b2019a057cc53117e30ec1078381135a26cc4d58c8f12f6312477685bf0b0a39ac0a283f3015e027c0338253063e09a467387311ae62cc451c8b2f15ca33044348d929ddb1c2477687faa1631fac3f886530d721e1c36d82851c6e053c6674fbf96fa2c7c7df8b3495732c945d18b7f16762b5c7558ab8a0031e6c2164fff8b7e188a277d1950a1213ba7facb1907a22cba7e3c139081d3ef6009915a9ef71ffc7bd8d1a805b3884016831c9ef71cfc64d4e239366266c8518b129b6b17742c04d659f5a2bc26a1c6e90ef905067fa8622823b04740a0914a9a2f2c9c0178af499372c8c1e88b38828304740a0416f82ee05ba5b8d0b1175d160e5968bb116863fec7b9416f82de160a2a1d1db0ff505060438d99095d04764028e270ca600ac0a086ad08b630ec2a1811d16e2326c36d91ad1a86161468b913b1876326c8db4d1790ba388a64dc75514e52dc608e8e27100a050435686531ac904762a18e2708b620140a0869f0d5a194c08e91a916e1047648f8085041612bc36b811d0b0a17c45dd4b71a36a161208ec11d037601fa2a1ce271876116c40281410d5a194c0158c9b1ef6106489d8b71216e22a46da90010db646b48d880811a86161405885430bf92dc668b886316e13dee61d8d6510ba42dc6da86db235a350c2c28e23a2d2087414282e90c2e10aa6dac7310eaa40bc00a900120ce3ef4711834312d20bcc194838b102600347528db49acb30ec68b86db235a350c2c285332362004c7ff89629a8747a471b825307e5345e5da87310eaa40bc7e380152002419c7de8e231132258c6b9832f232d326e713845b02821f0c48f8bba96e3421c36d4a439a2e35cc5959127163d247e2f18585235205a43c387890c4905064028e270ca619d45b8814119361a8c706845b0a3a3dec48f8d430f7e19bc2fe86db235a290c2c24d438c0219d4706851d1ef641ac2af866f0db646b41208d43234e45246b290ff135a39444df8c8f11f647b48b291bb23ba40028ddc02f15c145968d38a9f165a2bec8dd838b1abe04cc9024a43a3d2019c52183f29a87350c88780c9024602044b191650b09247e33a8e270ca620145b8814119361a8c706802b08b614747bd91f910be19bc04291a9123d47e62f185850cde46a27bdd06b1a8245244d58c4922ea3dec68fc5bf2405326e402814116e2389c329845b1876347a118cc9b046210aa68fcd1f23f2004c29991df017e46c403386d70566) (ReplayFast.packedGroup 6 0x261c3e18891197226820cec19d10221fac0168ca51a46161c08c84af033a20446ab809917ba0fcc403802b089219d420c8bb50bbe177400a825b05c60ddc1d18067099a1e8c398914f22a645520cecd5707e600b40158ca51a46161c257819d20fa1fc445b83730b6e1e1c3cc81f721c600520fbc1f7058106760168ca51a4612bc1f9802b033a0ddc12d86bb002906766ab907d22561334032880717ba02440168ca51a46161c08c84af0b7e02641f98d9b0056112433a838106e60f2c1758e6b146e43bc6da85ed002a07dc16087310f0e1fec74489d1063e10b40ce907918f606f485850ef9cd62eec873c85d21fa1cc4744831f085a06642774e6b97262e948648bb0994b201c8814a31a21226b44b68d9b1cd628c4652864aa1a72c2458990c91619433611487fa97bb0fcc403802d005647cc08f8d5720fa38fc5ee80150eba096c0fb82e1058141f6403901f81321ada712c75d108e256a6abc80701321aca51bcba1175a43245c74807805a194c51b88070fe20ebc1d88e36900f026432983f3146e1ab4403802d012200ac33a8e251a46161c257901f04aa0ddc14583a320fa1f1410084f50a02177c6ab507d9b6a17b489d88632161407e08c8e369c4b06841b185811bb2121c6cc826904aa3a0c04484db06ee07ac10583a30f862ed480f91191c4a41f45b0854d169d41f68248fd4a03f296c54c8ba1175e2cfc5cc90cd0c660f541e98d110e7e01e44bb88df112609243684e25976a394c3e589b310ee25ec88c8e2515e62a445298b9514222d845d18b4f1676119c7ab87f90cd5389672987cb136625ec6888fd4900f00b48f88e250be617844038e39a27642c2712c5811bb2366412a808921cd28de01683f30ca60264048802b146e389485687f1075e37642ef85dd0bc6407a712c6530d72012c6ec8d23095e389435d90849c4b08140fb87c50bda38826ecc5810b0a131c08c8066809741ac33a82551d060ddc0f5820507462c448c38dd90f96430c4d989ab12f63124261804a9bb341ac8c387cb135a26cc43b89bf12f637641148b0b21ca2c326ecca9f1442298c5ce8afb174a2ec46ec90e4946f1eec337c7bd19390fce04c802d005619d48a885bf1a463d2c25789690102254c4b2804107e6259c39f8e8910221fac89a43f392d217bc2f08a36808300fc020831f063a2672116c02d20fa414204cc099045a38fc1f9422d813200b4015822d0cde3932116c099005a08b47ac83af0762321622d8066845b02640168cf70f821ee4351869f1c1a0244015867520d608b42df8c85098e15fc1bc837f050a019c0a78a7302ee3892642cf4b0db225a44b387311ca23a22116c099005a321482840999c7200b404c91031c7e12bc33a80910d4e3d2c3dc822d08ba01940f482030d7717b42ef8bba845b11244b489610102253c4b289090c5a071c194864b12e226cc3e58811226a22dc3f940999c7200b4015908d023e04843dc80990d76440c11690b49bbf349c39a8dde845b07ec2ef80150406096c11690d2813311248a885bf0131080e8428203002902664b4894f003e259404c89669c7300b404886530d3e1a8c846845b023e048408c80670f7219c47418e3920fb0ebc3f84e8384aa06ea71cc08322a216fc83587c10cea19c4842907d12d2007c4b28e510e6a3a22113c227058132966528adc9bb337645d58d591685376639a87f91eae2cf26e9c8930d9535661ca8de8895709841bf4091805a00ac04884d30a5a4094178cf011bb245ba048c4ab0f6614cc0608091005a12ac87791030f621ed46ac84ab089200b465590ef01223cfc0158533220616fc71f87b11e2e0bc40648e3908ba019425785fd0112140435887cd0fa23a0c6e982ec85e3366c33a90bf220e42e411487b50ff6392c8a0409189561ecc25582d70182032401587b11e7e00b48778cab1c7e117488184af00ca13342ef809113b61ac442b81e305e21582048c01504b60ddc1d08090a1df194c22d87d11e2543b61d08f9a89573cfc2558c4ea13f40c403344ab8a6603040648f3f005a32ac01584ab21de427c71f845d220612bc6da84cd21da13bc4b450ed8bbe43b400a879905c6158284fc02b005a32ac87785330956030471f86bb220612bc2ef90f1213e258a878c1d103f64212877c5330956030479f90ef1c7e1adc0249103095e36d42ef91610613074400a825b03ee0b841bb8309046943be35984ab8c02030406486750ca6116c7898f0100ce0c7c1bb837904b2094412a811f12d225948a885bf0bc244d44b384ab1d12007c39f869f12a543b600a820304b6434e33782c0a19324045e88d009cd72e3c5698b3721be39aa858c015210a38d415787a2840300541009084a15725a4040808300fe276c3dd916ca14f34cc01b50a393a2273c69989bf232234446f48b969b9b39fc5d88b9d17562b7c5a18ba51ff61ccc1678dcca10b442c00a507d92ce442c833501f802a096c0dd82010f893f565a6854d16bd39ae1978e889c4f1d4484d4e198db2477c3b54d778a9a2d8a64ecbb9162105be0b780e28bf302242fc47c9a3061f2452191a51c5e1cfc864402d805a38fc22e84d3157120b685f90c51fb242ac4164ab9a35e14ca4edc081010601fc64e48a78fa2026c147830e8f932c4c4e889d71b1a21ec55c8901161102463e68560805b00b404887cd1d31)))) (q (q (ReplayFast.packedGroup 6 0x256c1e546718132007c22184af0b0e046402084590d4e00ac1a186bb002e1d641b98067051615fe33882c0868700740f2834300ce13342bf87590f461b5e15683768aff00746f0434385020b740c582948503080c00b4099803e110c2c384af08b2046404c802b0d6e1aec00b82e103160ddc12dc4551e01080e0f4816f85020dda04cc16f003e110c2c384af008211642df867501321aec2fe84550702112481c87c30339026633a84591da21adc08c85bf0056080c03384cd0d762eec3e1801705c21e8c39891e50131080e17381e9002e09441bb41e989ea14043d1416f803e110c25784590b7e177c2ee8017003e110c02085870232007400d802b089219d435b82e103160ddc1c0901b146e39ac0b7819d21ce133481c416f85c219d40fe82c10e621e24744831f063a08d40b780f30c5106767358a37230e3a241018b0a8317094415c910d00cd026658891871d1101062578c3b23be005a00fc02d0082026440887eb003e2ff42c08dd90f62062c8a88d991c7e1ecc12a808921ad062e0168259098e252c0158e7f033a0e8c6ea401f80821ec40168041013220443f5818b1a4612bc7a5802b0892007c3d981e91cfe42e43b385df002a096c1bb903908b61ad416f81f683d300b402084490122026440887eb0316348c7a5801f0f66161c08c84af00561aac358894b00ca13340f4834306ee1b5c1e5434384b600543db85df16262c5440b8b06803f19d44b2898f12ce205440b801f13121aac35285dd129e258c4a98fdb1341062e02087b1005600b44038099008202440c58343133a3d2c4c78967102a007a0c5c8110d56252c71f84cd1e96263c4b38819102e267c4c48e150bed0266020802d013215fc0c585810b0a45446ec8d9906e61ecc147808921aa440a0c5c0410562062a350cb4f16c2151c5bf418b80821ec401680410afe026469185870702062c3d983730b7e112433a87510d421e566cd8e6b04521fec4e889cf1b1a26fc5328eb88d4316fc1c086750ca61a8435787b703761ed40f584c308b640e2261d0c31b9a130c8518b0c8ea302640168091008215fc0c58d230b0e0dcc08c84af0d561ac4352894b00ca13341e581e90daf1b5c04490ba8daf2164858457f81320104016809100561fc42bf9151206237622bfc7b11a46161c08c84af089219d42bf818b06ee095412d80150bda177c3d98c851059062e691818a8aff348c25785bf089219d435586b10d4a062c1bb825b002a1edc2f685df16262c2c2bf8e5c8beb375c56b457fa1662744208c7fb04071cfc586418b9e96459a04cc041005a02642088bfd0b021614828811f06e60a3c3d884c712961294016819d0406062a0cec4c712961294040819d0db5104602082b101320d0e0168751005600b404884c70afe40e4299822d829e1e5204cc02d00561fc404c8dfb20a106763b586a11c7d026602087b1013200ac0168dd5008206744ce8f4b0f66276a0cec099005600b402086a1133a354a04cc02b005a375402086ab005a38fc7a5894f0d6224243528953089202444b081c71e6225ac62480830102440c2df84af129601940318bc2808300b4015819d00820d0c04c841120a208b41d19176882320443f583f3a0d61784804409990221fcc8358099101e160436b8376868701040ce802d00560d0c1f9858520a208b41b983a308222ed21f9c02b005a067402083430ea2204426388b720722ed42f083f8868720446ea87f301322ff48288969131e0964409841112cd02666ea899d1e9612bc4b4898f010220a489a85e1131101060ce8099005a00ac33a83430bea01044048751098e40dc4038a830bc20fcc8554809813217d4020802b005a06741a1880718762f747a58e190db2178440487f321552f76015802d133a0d0a020c02d033a01045ee912b098e1d425eec5f5203d201e78b857f095501061a185bf033a00b401586751baa201c895806300ca131c7a584af12d2020404180410f9626ac6248bc39c4e426c83387310ff5201e1a1819d005a02440158675178517d61a1819d013200b40158675187617d435688070ea2131c2f78a838ea215fc25585bf06fe096412f8067029e2a0c8159162950725a44a9801f12ce010439b8e88900f17bc54145f58ca60d0c0ce802d012200ac33a88070bea2f0c1308de303752f0e2f785bf133a3d2c25786d9205a25a44b089670e623a922f7c5ef0bc22eea541ce19133b15fc1bc480786860674016802b0ea2131c3a8857f06fe096475d80668ea3161c1b986e08beb026435c43f38bea048454191628687067404c802d012200ac22485810b0a414411684c7094a09641f9875122560ddc12c811f17fa0e8c147918d023e2fcc00a88991f920d0c3de801f178647546028bcc8ea30fcc048819d005a414412c8585023e160425280990056112433a837717fa0e8c14787511c9a38d400a475192d225844a78953121244240e391b287e7067401680990ca60fcc3568581094a161408f905104b21b6c7328bfd23b2474c8c6889912c61eec6fb43f3805a0674828825900560ddc0ce802d0b0212942c2811f20a2096436d8e650ca60244116826917fa026433a83a31d06267c4b4898f221226b44d589bf1892254c040803d006602444b089690db61cc431f86bd0d721dbc3a8896722fa0f4c7e58c0b0ff605942608707133a) (q (ReplayFast.packedGroup 6 0x944842837703d60e0458584c30fc2431c4e190a7161905763b384770a06005423d90610a8e258a025c0430136007c26986ab0f6a252c00d86b1012e38fc2ce85a7204a14b42d4858b0056112433a8589009605747e68123010e02140b4913b0eda03e48c082030afe1edc3e4415d8f6e057410182f1162a2c245818b1321661aec4e185c91b222dfa0aec85905d240e4215842706ae3552025c0430d5638fc04d8589003e134c3da86b1129616742d390250a5a162c0158bcf17d6477c50987310ea61e2c1428283002e05a40ae8313009502463158cc08097080c87b880d1afa334c52140438086273400f404383161acc0c5801f0b3a169c812809b0056194c22c802d01220b7402587790242010c5dd418b803e16742d390250a5a16a404d84d30b1600ac33a818b0af627bc3e18617088616248bd8a130d6e047c354874703b245ba3a3c41916223bdc4d689bf16261f7435a86ef229a2c0235acb4f0aa62dfa354c2e7207247941bb87970f0e09443a346178316026c00f84d30af61f0c2d3859d0832409401584490cea00b477481210afa010c509825506ee0e04869457b8316007c2ce85a7204a026c269802b0ca61ab422c802d0f8615ec2c48121023e010c12a81bb03ca082c43180891c71010e021803f0a8915ee2be8ee88af3409416ec259204a1b842be877883cb0ba481c829482db42e40f28dca8137026c113801f0b4e167416e87b502d90b7635287b9217105b611387b1003e16742d390250136204411385790056080c85c85f905d207a489d85fd230205b43b691790855026e11387b5044e1ec400f85a7013507964278ce08137089c3d9809a82bb10ac3e984248137057400f902503ca026c2df858b089219d46d582dd218a42fc35082291a9a3a2a16ec01f0af22f3c36f82590059079600f857b005611648128779005905762ce801e8137089c3d887b5003e089c35584d30b3a169c812852d1296007435886a50af616fc01584490cea17e404d8ee904ce229c30b81e511520ba414a90f707020b7204dc01f044e134c2ce90250a5a1ac404b894b17d6057412c82830bfa05dc0b680f9013643722f7c81b22650b664198b3c856322a49004227803e16740c587c3225e2c420c5d077003d026657b8bad16520e2c51b401f803e110c04c82b10b02062c2f7801e831702643d88227003e110c257818b0082026416c8443095e005c2f684490cea11643d9882c85b302243da85fc844f007c2218587023212bc0c5809900561ec42ef8017044e1d4473f4227803e110c25785df002e010401580990f62161c08c818b0b7e112433a845908aa019c35a86a905b21d9c11383810f291ad63d986b484b740e412d80668ea3115416d825100cd0dc6171842a8317007c221804103160dc230bc57f0c2e42cc4e8845685bb2c948648b208317026467f818a8407460c5d88b8710622d0a0c5c01f0886161c08c845500ce02643db84af0f6201040c5802b08921ed416e8b1523061fd435286b10d5616fc33a85fd0d763c043e682028d772c2458990b313a21fec58688070ea10b76033885920720ba43e884268317026442b87eb003e062c16e461797462d545cd8b671f8a1cfc8cc8d4685bb110c55c418b803e110c2f185df002e477c2ee802b01321ec435286ab0cea161c08c879b0d76185c42b818b089211543db806705b60b743d187311626453c40c8afe8f37007c2f185df002e02642218587023200ac3d891df0d4a1aac2ee86b10b7e19d435d861710ae112422a87b700ce0b7412887a30e620b6c0cd8f3f1626453c8598f768d77110c2c381190bc6177c00b88570d4a1ac400e84550f6e18a403382090f361e247034099803e110c04c85808be740fc3104099803e02642f7c44300820dc22bfcb2d176239ac1c28b4288af3dec3fd43fd87f22ebc5d38823167d0fe61fe906487e70a045d78b3f104a2e0a140c281103e207459a4281970e20dc5a14099803e110c2c38119013206763f884552069026600f84430b0e0464257801d0056026440883f3050210645da913505c606748c984cd0c2e40e421542dba0720dda0cec2db003a0a0489a83f3176a0b8c408802b08aa1adc0339039033a08bc21342db850200743298457033a019a140c3f30be6178400b83f9227638920cecbb5226a40e412d40998bde007c22180410b0e12bc04c819d08b2115422485bf2152441c33a828107023c0481c87df222226f462487c11c55096e12882da833b02643598459003d026600f8443008212bc2c3802b01320674140825b0886161c3cc8787023215fc03283cb10ba42d22bfc4430b0e0dcc257903910c6177c2bf801685030464015837708aa019c12886bb002d067608c828106e6116412d867508920e043cc87870056067422a9038833b39ac51b85bf10c628c40ce85df002e0b060fe82c092132d2c404c54d16b90a063cc878700560a0435d8017044e115403348079fd61cfc5cd839516711d468649142844f0944113829485030a0435b4343838e2b6a140c65308ae1aec033801704a2415204cc01f088601042c38119095e00ac224867508b20264353834305020e843e08b11178245fa338c54d16610a061bb828103170ab40c54281803a0a04132434381321a9c00f84430b0e12bc0208459023200ac1a186bb002e1d643388065099a) (ReplayFast.packedGroup 6 0x1e5c6ec85810a6e047c4b48bc90ed2012424c830883ef0ea40ec8c231621048e0098bad0b7e3ba40918af709922ca41798751204a1e1c7b785810206128425280670226045c3b389690eaa0b8412e81f70af20f34372907a8ea316fc38880cb1dfa2e0a264c5bf0ea21c442648b10824716fc51b8123204a3dbc2c091031461048e77485bf12a61c44091495384421d424a7cfcd1f0e15122edcf8f054e1ff2110c7111ecd004e2df8a370cea157c0098d9b04422a245258b8921be2d2c5c585db0f9615342a9855916ba2dec4a98ab48bb726cc4d5897b1892344468c8cc118e60a9c27581650bb508860098a371b3616fc774820f0cea157c4a78a5f153a2e6c5d18b55228a08843e5854d0aa615645b38b85157e254e2ce822712ce3bb2110c9ad136626ac449897b1892344468c8c73054e13ac110846302ca225449588c919f606ac0f9494f802628dc6cd85bf129e007c69b8e3f0dca25c44e28de70fb9253e297859d039d247e0c790f490fb0ea48e347958e0a3a4a3a2c9bf12da16fc377879500521cfc3a28a8d149e3fcc5a64013802637fc38885bf146e40943c385810d53050c71f85368027004c0ae85bf204a1e1c2c084a1150515e6354822f802a1d548d641e590ba316a009c5bf0026032c0e7d15d225d048e065815d0af1032e032859d18ae3dbc48f9136807b0d4c0cc842e806721740c88c5a802716fc00987110ea100860a58624802716fc51b8013169645343a880650246167448f8bfd23ea3ddc4a740139dd2008428f85bf0ea23d9c12c80650026073c0bf91d303ca3dea009c5bf0ea23d9c173825900ca048c019812108f63d6c2c483a3051e1294431851b0f4641a4817801307e202f41068f6a806726242a98962804316fc09186750abe18042ce8c5723ea2ff48288119023e09a47b38f7712a600cc010896112c600f44c780cb133e0c946bf887c819716747b382e704b205746df885d07460794117842f0332032c299487d8c56302c1928d7b0e061f2c4aa89b3141625ec3fc816507a6199466084eb10f90dfe1e6837e802711ec7f380128247129c35486bb02453e067f780669ef71cc40f581f9230e31127bbc6bb002936fe28c8dbe9ecf0ea4173825903b20a52781c8bf0fdd223e780888e98032e645d0873f153228646a987fb1a6a05a2264cc0108f63c0c3a987550ece047c2644f039c9a41cc4b44c0187e20fbc3b384a50ea6300436f4efb8e9211ac3324ef79e062f446fb4ee9946e1ada760c5a70e1a33fa75dd0251d7303242994dcba072372a752c7870ed214ca740c7c31c8d39ae3e18afc9cbb22fc3f84de5a072379271ccdff0405389e3aa82e307be3f8c2154e259e02372e1bc83770232372a14ecef9182e0a74153821e9c0f1c3c0ae8dbe9bef1c141cb87de9bc7172c2e68bd510de16641cc87e09bc307bc3a58f8e9b9b13043234dcb84b2019a6dfc70f0942167c26c4a0b936e21ec4d689bf07323e043f0403b937e25b43818a0b205100e601d80390cd134de33a84491a6e007a6bec2831f51355e27389029aa71fec4e78893137e27446c68d4d1eaa24046808c15097a09e409f84e51d02240a6a2c96d137e3e323c7c78f19ff05742974ce187ba0dda66ac1c71ea91e5644989bf1b221e5460a4c819df632046114cd3865e0cc45514ca596461cfc5924c7b818214da61dcc3b03be2fec7ac4c3b851e1c4c0eb88bf0942400a602c5a70a5d2fce5878ac51d822bfa5f5c5e30b092f864c289d297bb21a44a04a3792ca28dc20d8bba946f1f0c51b8b10978718d43324b1d89c213ac4cc8d331a312a0e3b48536946f25942bf89650f8628da521cb190a9a447251bcb010aa614bc2ce8b0694631284033879b81921e6a4f7c419176a204c5aa85590a9a2afc5b385dd0b3a089a068c0d11595276e1c582f306d52736573854d15d126e60f78b1c93432c544cec7c32231252e5aa894b162525be4958f4092cf167479f495d8b163cfa2edc87512ba154c2ed49658ca2007a4adc5591581252e2a68d44913340e464f488f8b0e1b541be48598e6e2c2a419c4d70a5d20b611487fc903b0e8c5f0480791261b223adc75b0f4507860f0828f1f811f4e78083788f9333543fe479ba04a14da3cbc5850b02046424e8066899316142c484c91dd11e562c58f6688f7048423d8bfc8f170e8c6f18e828f0f40942c24767802622623a8d02520a1005e00a80171f791d1e19e90508d771d544dc433d8b3e0cf2354c4a50ea61b6230bcf7506fd0dc61ef83708aff106c5de457d83be45ba2bdc1df0cbd15e65e48c4e8a3f2d342a98b7c8a071f0c89744c38aa62c0223dc779204911de0ae841b8b3a14ba16ec1bf05ea07b4447425b86f20df415b8264844f06642f94203843a019a0c5c28f079505b628b841a82d32e6468c8ba082bb007c3d982268247005c08f858881372cfc1ca8af680971f3480940439b7e2c52016c09723d500ae872866b08ce2d3a00fc0430f62010c04d801f02ba1ed42ce804b02da169c2d4858b089219d4015802d0036110c2c48123010e38646cd90c51fb225bc745402b8086007c0ae87b50b3a012c2d3802b089219d42bc882c82bb010c00f859d009605b42d390250b52026c269858b005619d432986af08b2147c01682dd0f6e1d9c3bc81210afa047c3da8477218a0574281808104b6))) (q (ReplayFast.packedGroup 6 0x3b4e31990949da341bc07d4ec185e63ed26c1c5a914b919863308d8285bb18dc16e4d398e4a34e2754c2f32371322619f90908e5b135c39642d999120b626abc4b11aad13be3e384ee9d4702247fc49038962240a73ac4431ce935761498d5c8e731c4c32c41f18e7207c43334e9d8b92375a749c0a3049530ee3898c3b0cb138e6265872a9c531e9c707851a9c4b3894344868115b138965a88683159538860ee8c229a1314946844e1b86a21f52704c3590fa9381e0ee8fae9bcf477c73186e09bb3216c7544dcd8f622e7203ec07d1ead372e147806686970d2c3ea4dbf864e2a9a6dacba90e6e2ec26c2c087239d360e11487331749131630f84f1098a14726bfc28905160c4a6a9c82f1ee534de80587dc93e7031c1a889f29a3b153c5534d0f90ae1ac404b8357033203fc3138f4502ea400267fc8191fc133ee7f58afa99cb2d3c39f8b5699330a24147842a991320d441b8b8085b30b6459a4c77906e2ce262dc54d163130fe0ed8294980331dc3f84b6f83ba2dba5e8c14500cd2a7625e8dcc951b07646114a83967a0e0c57a4a5f83b62a82527c6331c5128de3dd8bbc94630e0c10949f997ea0a141e349ef9c361f743f08fcf0df20e1459e4965868e46122bfc2e508490c265938f731679004e184811d00250c2600987bb061225942bf49c789aa14ba4c4c54d169517861948a268613004c4c485e10b3a0c224d4cb371ee62c824cfc1970c49263e1a9842c9313463c00940d7821e32241694041894e010201fc0d7007d004e51b80130d6525be8d785369223244463949698a6614bc7ba908c92cf09647ad4963856a06e410649619cda3a8a4a9c2411831223e147828b0469220606282d6901303140aa479b97be1fc23cbc1191c123e023c8d1c700cd1d465e48f3f21063e6a3a2c261037515e637f85971f6d0ade3e18b5e84bb2d8c10b8b6683ef365c3f540a5814a02e20b4cd0f125103ce79f911a8027004c51b8baf16ae3b443a2911681ab2b04019cbaf004315645ab401380261d445cc8033004233942df88110cea0fcc59f85a10bba2d940798b2907a23e147fe873f100627446998d4716a500860198ce501aa00cc009881107e616843f5879100423232079c5a11dbd0356019801319ca204468e83f281970adc1bc4033946e1d445c78b990026204433a8419176a2eb401985bf0bba177c2f18b650ece0b8c35b8b5308ce032c5d081690e7e25dc4bd896d13a63d5440181bd079a2c4419f80d503fa271c216823501e63262065c5e30bbe15e43b3409985e624ca019c751175a004c20c8a37171e2e6433a8099002610645da80cb00262ed420c8a370ea2204401985dd0bbe178c3b382e30d6e2d4c01e91208067004c20c8751175a2ed451b8b8f1732204433a86b7006602665d086ef0e7e2d4c2ce8b8f173218ac2c08745090e2d9436489a91a8d00ce175803d009216748fa8f6f006616148818d8480670bac04c81f703ca00cc648819704ba019a3a8c01310221d443c7c5a719ea3e143f58c8d1b2e0514845475193de004a2bcc2eb0eaa3f8c2ce862913ba1e4436c40cb8132315c81c9053028a0f246ff80ca89d7303c4b544c99f2a26b223dd03907be10aa12ec34703b208d2009c01304ba169c264847b233a14ba264c0130b4e28dc2c08e3f180911ee2d3878f1dbd0c26720858084bb3b0400941cf87060c94204401f963e0bcc5764013946e19d42af8013003e073c5c78c011759073e2af86750026007c51b81cf223e097486f8d831d3909767ea83090a9a09721bac1391f4109765b089fd14fa0972184c9f914f22d3c12ec73f0ff6354c85741cf803e004c51b8745039e089e8a68b4a839f28dc3a2851f0cea28dc3a291050abe073c4e88d8d1a6630fc26486b50aa61cfc68c8a851aa5073e3fd873f0d69007e00f8bbb039e3b4a00fcee9039e004c5cc8a37171e18ac00f8b29044e27446c6847a844f1fec3ff87090e620f3459f825d1621073e51b81cf169645345a587451011073e11389d11b1a073c51b859d0e8a3f5431584ea844f089c1ba8308844f15e400983091dd2167411347458b3a36d471f841a844f1ffc1e687fb0e6215342ac822716361c24598825d1771089e3e185dd154e089c71745798612007c1bac55317ce2eea00fca370b3a14bc00f8e3f110237fa184c0131dd20c240e78b4d0c5616741ba89d11b1a13ae69b852e86eb1fec3ff8731079a3fd412e8b0086133ba41848375099345745804375969a18ac33a809906ea1f2c4d6896d08f734dc20d437595ce0c945808b2f07ba372a184c221204a0c243878cfe861340947128f8100ce0dd43cd888f003d097619f82eb013221742168427032e06440cc80671c7201241478517046a07f471041f78132048e175834710ba414c21340998a32381a009ca371dd219d42af801314b62a645cc8b8f16a62eb4315812317421bbc39f81f715ee097459480991f5a113422589c3138a26f46998985189205a436487fd09d625bc249425d97420c245cc873f0c562d4c54c8a5b14320d8c3a28977139e05a468887fd09d60a9c0b280791122237c12e43098de62f44228425d8dde1ddc60886cb073a260c4428d8d1a1507de5cc873f175a1bbc5a981f716523f8459f83471a8a25dc6a38efe83ef2e6439f8bad0b7e1d144e787fd079a11ec0fb90250f0e) (q (ReplayFast.packedGroup 6 0x1943e790ee810702041d685a71ae236c41418bfa81030eb43f780830b4e0202041c3ad0fda1fbc26b8c370032020c6fe80670ee202b4776408380c235ba040c3ad0fda1fbc6b882871b6101fe041808100fe005a81ec3ad207a3cba500cc491226280261bc3ad0fda1fbc61b83fb0e52051c69e81d704b5446e5a586e7169d43c637b839b0fbd3f6e3998fda9ad720fc6b590f10fd929ce539911aa2ab0c947ab512d8e621b7a6adc6a71ab529ce5fb912c948b0bcc5224017802e1edc5394f858b623e128a9c0c5032a03e23b3cf610b620a4c6b540178ece005c3e18a728697376442d834b1ee9339e030825919cd3fb638b8feca2a31cc47fe454b96ce152c55f514f991a03247a44d0f81923b32025c7b50f6e37640cc8d0f1f9a021c025448f891e1d043644c6798ce1f2a8a6c66f153d452e2e4866f1629452626a8c52a05740ac20d514382ee03fa7a9cf5319813e8e34a8fa29e7b2bfc79e8b12a2770df41bb8171150d44e61e683770087010c57e4e439c862c4a716ce2d176144de57f8819162544d604482ec945f3b048f78a2ea06716c48195133a06e0de253fcb0715c22a9c57f8a7f15f944be41a8bcaa25b1fbc38d8daea253077c033512788c611945eb4433886611b2890c4e9205103ce0798b86a2371fb43f583af1b5d44464f3889480fb0e5403e510d9aba412a2fec1770bf9442e24f86d88bfb19bc2fe5105974e2e6401b8ba092cb031c29a8f3f09a62592881d05320fe019a87bcf6b16d108ee0e881f9047502d619582f7016943d64b68f5503821bcc4df862d1b22340454e82fb073a250444489e712a93ace27b85010c4d0fe67598cc307f1408e064835120460402878c5b5117d43be1878f1301920a44033498f879a06644c750e78bde44c2871d0e3170143963df8bbca1c7154c5a850dd8cfe3a2232ec6a30cb9392e31686e71c96349a51fc711147e1e7a86cc10f04951b7635186dca1af419458550d58dea1bdc44450d395920ccc55550c383ae196285fc04705a223a449d50bb831a263a85ac10f034a0dba103c1b9040d42ce19c865c84cb0a0c13250b1837a3dda817c6970d322b2a346c68d174e2e343488b508d1b40bc3468b529ddf0e14777502f8d1640ba1e4cc1b03b6019a0a5c427085a40e4829829302960f22857c397149542ae5be8685169142a683290a7969a1a445c450a3978e426e5a68697172d4266174879e81eb10ac07a842685c33b943e542c185c20b0280acd5d202942568028ae0a123076c11b508b83ae197a116c22d06f142261618d42983b12dc60e8902a10b2e8c3168b909cc7398c84c508383be2a82840cd09128141f64208e709f873f0c1b7507ba0ca1a14343870b0dba2b2a7a3cf4716a141e65aa8559157d417e82f8b388cdf1eec3d8866ea0ef329c3d082891835382e1728e0aa0e72cbc1928ae68f1707543c5506fa02e2be2833c1d50cb1419633c8685169541868298f9aa0ab0fec03387f1051e19621b9c37318121fc2828c7bb0f622eea81fc34d0cb940d621491e708590b6616c9188a06722dc3f75031a0720de2817c69716951a363468b8ea05b2ea43458b90a05719440ae49a9a20e26fc449902b14ca369c60a89a8a0572ea45d18f271721407e8df8b1ea02f2cac4768b409b1306346c4500b97422e3c3778bac8d271a443498aca8307060c2055001a2de0ea4141837c833f067c0a4814d0a6529ee3c3902514f51b8e71f86e2900b201459148ad915a30123b0c7610dc535466a887fa9ffb096438886da9ff309541be4ff38d922f843fe4f0b9e162e1a7f7d039085133966728b4c9fcf215c7044fe5a11237fc36f4fe39f6a2afa7f0c6330d953f6e3418d2a9fb32bfc4118b0e883f145c2ef87a505d2107c19e86249bb7376c3ff4dc984be37220f3c29103cd3f5e5908b23165a2c9c10b8b2a9f9b0d5c0cc8f449f93096447986e09f832d444118b2e9f7b34745804fb7902a1f227b5cf6b16bd3ed655b8abb042e2ad27adcf5b16713ebe3408f8e9f53056c2054f9d823e2faa577cb151ece2c2a548cbab0df22e4a544caf115f62be47f28aee94a728445298a9117e1292e5048a4b15122fc20fec2e103fa08f2065c0cb06f90ace3d3879d05660bb2208c41116153e5665386569c4b38945cb8ad50d362d327c7d0d91a31370e3738dc29f1b2c2458686e7161d3de614983ca8df71bec3f049678d1a2d323cbc3ad0f2e259c827808100fe3de25fdc7cf06191e5e5fd8cab0e321e5a7c0c06103be306a7bdcf011e260c3c0ef80c300cd3dde32f815d0cb12f0e2348bc29edf1ffc3fd83cd0e6239327b5c25d16b93d9e8e18b12869f0d3c357865c9eb7470459b42af847e08ec157820c9c131ac47044eeb9cc61b6a74cc9cf0e1124c64c289309c270f3c4764d598dce384a094c019025100ee409803a905f20bc6ac4df7903237da048c67b012133be1a690808cc31dbc3304ce99d3233a2661c851198636bc775450d90aa14346778c529bc720946f147978f2e019a1c6c82707193bfe34986ce8c1320a43044eb781263ada6e3c0291b8d39ce40b8e728b0739fc2c14129a06604a2006c7f50019343e6878dd89def206477b485f9032217a76dc8211db5186630c8fe29dfb20647eb4eed80ca405a774c6791f3900d617c803483e318dc0f84de18cfa3782178c06505e1) (ReplayFast.packedGroup 6 0x1c2c38a88f314f609fc3d884af0e261b94118427f90b616cc0cb827e8463389485c823117522ec45cd8b771b6a2d542888b84846342e41188b148a2317148cc8d148463389428887b5046114465838511169a2d1c39b8d4e8a2314442c785471e99144628888591a6d29ee38987b10dca1c2c3b08e2516262bfc5878b1515c22b145858737184128ee2d9917a92df075c0dd48818b9e2c0a3b0c7b70f6a23cc8b086d59606155651d8b06895f12bc38b8ebb11e512be4408dfd0cde1c4c38584af21721b5458f855511511b564798d830cde37f4389870b095e42e42aa880d0ec2155c87f45558e2e40942aa8dfd12de074c0fd81bb0daa2ae24b7c7171bfa25bc81280bf11e522063d98555895e23cc2aa8d8317b5155633787130e1612bc85c8dfd0dca15545d48bab174e2c9c57a8fad137a1ed462490c70f6e150a2aac8f31b0619bc389870b095e42e46fe87170dca29ec2df8c4f1e0e1edc2a189cf137e155458988811ac915562aa8b1891031cdc44089cf13a626fc4cd8fad203e3d3c57348818ff61ed43db8968895f23cc5178d9d1102459219ec33d095d045e08b807e9b3b1c5c19e87150bba3a923b2c1d323ad1d863b28aa4802b1d8400a40bf80fe02fc299496f894e11644b74a2f91e6367451780c905ad367638b87150ed20b5a3b0d0450ec128be38b833d11e616142df87b711020b5c479814901661c5c19e91f51bfa1c54389870b0dca1474314881110b63c1c5178af915ca3bf45714a2f9b3a320c5178b129bfb23cc08c8717204a161c36a837d213a03a20a8c1511b62169c0608283207905361ee83a719521fb426b8429084e053414680669be319bc86348ad8f6239fa1abc84d1159012e3da835703323f348a1804a93e7031c1a8809720462f243da89f308b623746e58310882f031c20b450b8a1627426a7c58f1a9d328e0848bf0886b15c42b7812f086a2fa25fbc74d075e2fdc6d887ea8e9b1fbc2dd8dfc80eb01cc03a874c983f02042d38ccf018a1e6a48acca305fd171e7ab83951be1164648a891b11ae22444358059183e171c29485909b1f2df47868b868a97152c5c24c83954e2b841918afe92d32c1c8a58b0292cf018c6de8e5c8d43053c147830b0781020604091a1180902063da8081115a213435040818f6a259c1458081171a19bc5d588ad109a20445b190c70f6643345cb822913a234cc0488b508103169c040852f199e03147b240818102169c4b44967990622b440885a7051614bc224908d02323d943d987b51c7e16042df90cd13a2363469990cf0dce392c6c78966990722b4337884d19053d9622d83fb21413b8e7b28db10e523b8a8d2c2bb0415404e04381910bce404a8c0cf5b16813f8e7f18ac0924f1c041cb89268ecb00bc55447638ec61d9400b4d9796f62dfc3738b8099eb17146eb4a458222380c1bc884b82ea1512145c7b7051515565548555163d1ebe17987ae8f1f173c582428b8516212c63846a58b6a314a29ccb690a422de2145cc690f6a14e45848b0305161a945858d9705161e3c3588aff15c22b1457e8b050a4229120fbccf50b6207dc7a44d979096460467a4725810e02143b6428b8516212c39287ef1b2e14ca058c0b100fd29fe53f8b148e4b0a2c3928db09c8b2cb41798afa8517212c3f585b910961fac3f6815300ce0a2c2d8884b1c511e3e425878e8a731c74355884b0a7135664118d58925b0eb454d837d015a050c81e44e789ce092446f892d00f217546ab46d783322174217421b8436391456842ef88b2197a10dc21b158505be212816f0dae0bba1dcc3b91b5d3fa63988f9687730ee47f4508f85c6423a7facb51169e3fd452c4d038b62340a65eccbd0cbd467e1db919d90aa1fca1fbc3bf07ed465e3d88baa997b32f43f84cf199e20aca2f4c5e9232d3b6e3ba89cb1db53a7e3858e9ea333272c3fd51978bd6005a7fbc6570cb2379c4e08e7509fa1b6a3aac7530eaa005a257cff7095d285e50b87dc8107021c0415193a00e267a079c0f3175d463e36d84fd0dc146360bc8016a3133dd41bc4a9387de2a4a8c2c0c502a614ca8c1c2cf0d1e087a8c0d037109616e476f4dd99bb2320a8bfcb5116aa2d2c10b8b4c87ff0df41bb817107fd45f639b8e8c87ef36f43f643f587ee0fd400b4d4f902e17146a7517ba0ba14cc2419179817e01fa8b6c26106f945ae3a583d70ff9267e42e899e9db318d476c516987da0fac00b5167957615445b1516589de448a284d163157a2d4c3df8508a0bb401c82e416b82d618828b1c7bf09dd321632c865703be32128b0c0c922bb16cc299515b8522078a877c02914110f861f083769e970f8400b4f338e6a2e9a776c6a705d608da73cc791106713544194791868e392482987909ae3135429b4d6f898e14ba696c70f0a321e7263dd03907c210aa3acc7590eae005a63ccbad1aa22eba61bcf330ac12ff60638f48827707040058d2d05fe04ec73c496fa04a25ba5fdc7fb05561ffa45ec35318f1229e46c886d109f042c1254797962a3a3458147719c363cfc06388a7200d14e63f5865709a622f2041c08907fd0206041801b0032020441d884f0b4e2ff47a58c7b0f2e348a041c08319561dc41fd80c91536195429c47718ee2020c0408cab10962fec4e3872a97f73ae45ef47cf8a5e14cc26a87688ee3020c6558081075a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cc179881904e201341c58c8f13b622e40274051839a10f437c8a5721022d8a027c301060a0c8401381a5113a22344d39024809b01344708a98809b323c1c582f309ea02cc180832514ea013440888131052209c54f8a85097e2a52026cc8f07160bcc27a80b306020cac533832514ea29c4028804d00d601b4027806900b6292c18281c1037a0c7c2f08a6b0f8e28944ef88fb137e3eb43f08d010dca1bbc37c86430b162a544a082eb109e2a042b489e711b6092a427c041208a02f40fc82368a0f3cdc3f144f5937e0e2c8a688131e6e1f8202dcc8f137e0e2c179805b150245344098fad0fc21b942c581a98a66025605990b10609024e4148c4280b7024c290805a8127323c4df838b05e6024c7d687e31022204c4158829104e162c54f8a75150a2a5425f8e9081271b940d4858b0b1e1f64542884f0a0e0c9453a8a95012601b4035806900a2013404a804f06520cac5358a7114ce29e434b87c11dc213d44248a9f0e6e272c7a844f594f206640da8c890c5213d42a68017202629f2427c50706520c941958a6b14e229d453386ad05d6217447f8e0f1a6d141e647850683531b9417989410c7e2894036806b00d201444ef804d009e23ec64789bf0716357c4948811102620a44138a75153e2a1454a84bf185606f40d48a6d1dc23b641658707130e235c427886a897f0ca41958a6b14e2299c17583e911fd10f6321843c897b12fc25e87e2a1831654633508d85c621740cc86d7085a3574834447b88f6005a67bccf7002d41ee7838adf06522eba83cc69f00254116353801287130e24125503d807e02c23c3c7871eed409646281cc9dff1be477f4f9d8b3a3e72811c01d1f813786147814f00cd1e1e0e981db00ce045c3c3488191021fea4bccde10e960f4c4bc488191022c1280fc1d500cd402e299852f018a2f7c0ce4ff7818e03a23b5cef50ed53fd605e85329f9b064463d4fc18db61b8427e84a89c6b38d43b549cb93961dfa7d4c37707e20fbc00b4f85811202142ff416787aa05f483840cf819e059a6e6c7b31b9919863308b9c9ea704d47704dcd9ea63e141148dcc9f0b1ec43304f65969a1ccc5a74f538452465a7a7c1bd1e1d36d66da8b9a94e721345394f4d961e2c346a48b0a97ff2ffc06585850b0e13ec00b4bff823e2ffa793c7351e4d3c362a68b509a2f2eac8358d16891730844488a23091503a618881df01d20c3a456c7d711593a4e05c800b1d253b3639d85d31d1130066008d0f9b620ef46874c0198020fec06483bf1d9930067a68f0d18013d3629b8f0d88b63972687cdb103be0c4c6d881df0b760fec296865e997b3b8c6878db10fca077c65e4d0f9956343c1fd4ed593a221dc8704ebb8b2a2222752c191002d36fe6df8ae09c1300bc572454b8a96357a4e5c9cb1d19210e4218d2996022a9c2a78d289a9f385c56248438f6e2c045848b0d0c5a1ecc585867b1c12210c42b8d4e9c131edc5868b090c5a2c043d98b0b0cf63a9457f86ef1c121ec44f98ac5162a2b8440c86ce9d4b1ec45a38d4f8f6a2c545838b030e7e3d4a377c6ef1a9d37be1ea8dee9cff0e642cc8c669bfb401c79f46ef8fae37f437742a98cd20aa43324ccf87aa3ea23b0c74b0ec11bbe3eb8ccf0dde402a721c33b11b9300e60187e0999f1f5c6674dfd8f86390a6f9c5951be5376610e90068ddf15343774db98eb23244339475b908e1d6a3b6c79f1c1e1db26cec6291acb0ba48034c6190ba1d646308759002e0b8c3cf46ef96c21bbc5ae4d4f969e1bbc5a54d3787ca0f9c00b4ce3a016333e3db8e42995b21748298429084e065c1748066901f17a44074a8b995a1d245454c7d90a23e1262ec6a300251e8635382eb1e721e8442e8662984317541ea87fe983f18ac4b689bf128219dc17d87de97e3066442e88bc97b71a6c5e94b778bae31f2118c2311fed1d363a6910d1da92d1e70b8097009529ee42685b10a5e1fbc8a487ea93771edc57e415d9b06020460f85a7180a333c55c8bdf0d42057439c8e3e8283147404384f5028123fe0cc8341085913b6276829f1121219601d8ee917e10e4637e8391039218145f2485987aa36e23c7c73d0ec30f4c3fe45c1864a44bc63289a68b5b23cc642454b91fe276a288cf490b62031424183fb20ba419c05e44af8a66120c05e4435804a10d2247cfc11fe910863e3800c87f318cc2474359904a3172140d07b178d04961fc828082431f1c87340c18b5a020203fc0c100fd045608a807e8237046c03f40df81be01fa05dc0bb00fd02f605e807e81c7048403f40ad815a01fa04fc09f00fd006e00d812480330064071427f979a1f2c3438ad884231c4c1088bad11e609fc2d98533018a41e213fc7130422338c5c242118f6a08c435784af0e2e23cc389870b042203141ac87b10f6e14cc82c87d52172170443290c50b161b946ec87dd137a31242a142118ec212bc47987150e261c2c372821104fe1edc3d88e7f2182144478342118f6e08421aacb470a8e2d62108c23100921abc3b084af11e61c4c38586e5149a195410883550f621f54157823f217217042118421218237547838543139e26fc4dd421184222d24559854f16b508463858713095e084437287b10a9617047838543139e26fc6ee8b048a232c0c3c78543139e26fc288854f15ce2f645974511954a2f6455542318f6e) (ReplayFast.packedGroup 6 0x3eb413d838b0fc2130433a8027009e013464782f3065637b461489551366361c4bd83d9001a3a3c1eb805b007228b43538ee080271b9483c80131c1a1bba05bc51710ba26fc1c580b710263eb43f086e50b161e74280861e816f013c03d82f306c62c4428b885d037a0be405b8adb038e2e3c0d485df0a0217945ba879d16ca14843e084528353145c42e87531c1e196c174845b200e267c03340b78a2e21743eb82eb067e1e9c11b831b097d01ee337804f191e0e2c3eb82f31b260c1418f80b3087a06a44088ea7083201ec05b8539157a0c9c5888adb05d61ab40fe8e0f1c22145c3a9c7212326329a29cc66f009e0bcc1c58c8f1b260c14059843d035201ec3eb84191d4e14e45888097087d14e63eb866f009e06a420c8ea7033202dc179838b191e364c18280b3087a204418f82eb0d5a22f412185391922424482c4539833214e445e40b78cde013c179838b191e364c18280b3087a06a403d80b7162114e60ba9056816f0bcc027866f0716323c6c98305016610f40d4807b171e1f5c20c8ea710220c7c4df896d016e2b6c1938abd0332423c07d80d9002e145c29c8e150cea162c7aa87e317421b943aa8dd88a73013c3378c8f05e60e2c18280b30fae06a420c8ea71b2610f403d8b8f016e2b6c1938abd10220c7c28b824305d2401c70a424383321e0c36b40b78cde013c179838b191e364c18280b3087a06a403d87d7083218047538811004a0c7c02688fb137e25b417c836305d614e455e80b7109e07f428b8e0f0f4a1b9425f875319e61f8c32683cd1742250425e89db1966090c42dc56912a907f61758d37085a064400b804903f9213e4b686750d4e2e643158a0e8a73013c33781a91d4e10f410782f30716323c6c98305016601ec20187d7083223ec073863b066a0f3447a8cb3113e04bc457407b8fae10647538811063e0be4194832b1026086c58a8ac105d601ec31d81990dae34dc3c190450d5a1a9c29c8b931cb22e723c1c5171c1e1e947088d5d0f0520a64df8fad009e23ec1798941001a1b0c4ed478785f20ca410d8b0715fe2fc4802463b85d6166e42e88fe8353323c179838b060a26fc0d440df81be02c221ec38b191e013c1798305137e19bc3eb906b035322e43f040ed8cde013c02688fb191e26fc1c587d705e61dbc8358fad0fc237a450184c10352165421e8d93060a0094439888d1146237c0768e92887b06a447d89bf0716013c33787d70ede41ac6f48a030fc23eb4260804d0b2a009c44688df0c7615a4462858b191e0bcc4a0843d041e00d483d8e90835326fc1c5804f0cde1f5c3b7906b0fc23eb42608a03009a323c17c81a90b36009c3c3820f065246f46f588178c0225523c3c1a90b361f5c4df804f0cde1dbc8358fad0df20e2c3f08a031bd223ec3c341a98fae26fc027866f0ede41ac7d686e50df20e2c3f0858b191e0bcc5ba81a9171d1e1e3c381331d5218ec0d28a8f11b51e1e01389bf009e19bc3eb876f20d63eb437c838b0fc213045018de9009a23ec1798873111a016c45888c511be25040e6863b015206948a3459b937e0e2c027866f0fae1dbc83587e11f5a13045018de9009a23ec64782f31b260c141958025027a21cc44688a311be3a4a036c9bf07161f842ca8fad0982013447d82f300da166a357c2c713b518ee1c582f306da3aa415182c68bf32cc42a68b2e8b37016c4a044f5809a26fc1c58fad0fc2165486a84c1009a23ec1c582f300d601b44a0406b8c761bdc03544bf884e425c0a5445397320b2c5d089410e1618ac5c742cb85962dd21aaca5b14322f5a18ac04f1432296c02688fb13b632cc122810719450b2e5b28b990a420b2a035c8fb0c721b0c035406d8ad2279c0d28ea880d739f41b7405b84f6418c21e404f9e0e323c4df838b05e601b40278301016614cc2c58d5f102a2272027c05b009e1edc03687f50fae1ecc577885b063e1f543db86af012e012c035404f80da013c64789bf07160be44568b3d1f5a1f8437c86e50b162cdc2418315005e1abc3db86591906074c7fa4315915a0be461581bd0cb21abc704406d809e3ab402d8c8f07160bcc17c87b71c2e2d1c0358c2b060206f40598a490d56457460d406b85f236fc562405b9cbe016c4df88171f5a1b9403586ab1d9e26fc1c588170fc2162c64782f31e4501ae73489bf102e0e2c3f0858b00b6323c1798f23009e071c3db8d4f15fd016e4df806b00b62272035c9bf07161f5c3fa90b90fc2162c7d686e5191e0bcc0358b7b00121abc32c81bd1e4501ae3d989bf07161f5c3fa90b90fc2162c7d686e5191e0bcc1b18c431cd2002435787b506aa025429b845b08b201ac3c386591b5617e4775406b937e1f5c3fa90b90f6e0c547d6405b902a4722027c81907a223ec4df8c0b00b618fc377804f05e63bbc65981031f96162c2c3863f13b9013e4df8fcb18161b9447d83d113b60904027805b0c7e1bbc2c586db0dc21d4c73a852e80b726fc605804f0ede0bcc47d83d1103209c47e584c1009a32cc0998c8f00b636cc446898b0e0e30ac4ed86c3118a06940e6820f00b22564034c9bf1f9623ec1e88cb30266302c260881905e600244a086010ad2166a02dc05b137e3f2c60586e5009e0c8c2c582f3191e0e2c78c8fe70f6e2c24583845303522c1202dc7b71fa1013e4df8c0b1f96130447d83d11966)) (q (ReplayFast.packedGroup 6 0x19bc03d801301da00145d387d70072106410781c7171e06fc0e1881114b6009c026893f11f626fc1c582f305f20d8c0368b65012a0d0c34f8b75012e2e6416585210b9e01cc76c88a709b63d0421e8cb30fc615bc25a8e7c812b004c02780ed000a2e9c01c88110fae19bc20c820f03320be41b1809700e6145c6ce824280e706648478d37002e166c21480d905d206cc07b406d812e3d0a02ec5e7002d00e602780ed000a296c009807b004e013447d89bf07163eb43f0827b098200e402e89db034a01b410781c700df3a8403d8027137e3eb41c587e1098209ec026866f009e1f5c17c84f5102e46f2036c9bf1f5a0e2c3f084c100f609ec013804d1112013c52d82f300b601b4003894080bb01ec01389bf1f5a0e2c3f084c104f601340098005007221cc47b88a3009e039c2018c8f05e6003402d8335060202944a04039809e03b45d388fb191e0e2c3eb82f305f20d8c0958599026637ac5c1836d063e21740cc83cd20690016009840311f6323c4df838b05e60be440987e1007200142cc81331bd601741b6821b079a0bac3c3859b0d8d00164df88131f5a0e2c3f084c100f609ec013804d11f60bcc4398889111a22c446188df012a0024107805b128200140388007001606941b5836f07b2043a003c07b137e3eb413d838b0fc213040268027111a237c44488c310e622c447d82f3039a340412580a9021e01cc0af86ae800b00140378007148e07340498d0121b1025603d8027137e204c7d6838b0fc2130413d804d0072004c47d82f305f2180442e819900ba016c2e18941043622f41e6885b196500e640980ed14ae00d4038803901da2e045b98a57137e3eb41c587e1098201ec13d86e5004e013447d8c8f05e625540998b0f1d523d740d28011171a014604a82d6802309ec01388fb137e3404321824b1282237c2928523002100e60768813006a295c03887d7009e0d8c33782f91a2e26fc7d6838b0fc2130403d827b004e01341798df5111222144618039038201443e18b0e80732dcc37281bd171a317432c401381da19bc02787d7002641ac5d38a57157600d403880b68027013c4df838b0fae004c86d80390012083c07582231886291c03842239562155c5b540eb8026013c3eb90db001226fc7d686e500f606f48228659137e013c3eb801321b63eb437786bd0abe00e41c587e1098201ec13d8027009a23ec64782f301d640141808deb10e6223445188df016e3a4a075c9bf009e1f5c00990db1f5a1b941c587e10b161bbc0208039001241142af82eb098201ec13d8027037a0134179833f046e07e404f80b714522acc55a8df50382190c44488711282148c3e18aae816f26fc7d6838b0fc2130403d827b004e013464782f3065637b42ab8954807326fc02787d70026436c1c587e100f606f43378e4f068600e456d82eb16220cfc024823e80730be410791bc8027013c01c80b7157a004c027838b137e01ec0de81c7171e323c1798327060202cc0758ded009a088c16b8b750b2635843f14223838e2e3c52d8027037a190423081fd9db218e45cc8cb11741004e02780b70072004c56d8b1110ba0cfc0fe41a9804e21cc444805b116221c44a08527021d02de01c80130c02204c02e85c310ba0be418f900503fa086a02ec07b137e204c7d6827b07161f84260802701da013447d8c8f0bc210841948cb31bd63a8442d88288073180403d802701da013464789bf07160bcc33a80b710263eb43f084c104f600e42f08421065237ac6148ea110ee017201cc813009e00e45148aa300e24114558407180f626fc7d6827b07161f842608027009a01b475d403980f626fc4098fad04f60e2c3f084c1004e013464782f3065637b401c8955111201c403640b78cea004c03d8027009e013447d89bf12da0e2c1798a5b157a0d0c5ba80b715b61ab43538b8f16a62e640e481c11db218ac4a08d0b13ce39f446d88890496165468340b7809e01ec1a18b750cea013464789bf07160bcc0e38327171e37b4075869f062a2d4c5cc84bd0b2601143f184bb096a02dc23285d30e92225c4928484816f013c03d8343191e0bcc1c581c7171e26fc5ba804d064e37b407583150b261f8c37281bd0dea2e8432f8e750386009c52d81bf0d3e2e6476c887111b623ec125810910da2d4c022867510ba3d0476b835513b60a5c14c874b0482005c11186df0322233c3c48c49100616fc31340138c0201ec02789bf0716136c05b81a900261f8c21e8b75068741e48228343171d10f60278a5b00f6009c02688fb07160bcc2ca859306360db4754826d1d1d0c6e2c98595009e296c03d804d05e615a4085831515b61ab43538b8f173207245ee431594b6009c0e38641171e1a7c76c8b988027217428b80b70c0206a418d804f157a296c26d8087191e0e2c17986e50fb2004c5ba843d020e0c5437a870317422e3c3aa86ad043a2b6c19383010166416221ec07b004e013449f88fb07160bcc1b68ea90fee0f641eb81a5222215c218ac07b04f61b940278a5b004e03b402683148637013c52d84db010e01ec01380ed009a26fc1c58fad0fc21b94260827b00262dd42ca83159d1e0c545d08ea10eaa071c3d182eb15b506a626d807b004e03b4027804d137e0e2c4098fad0fc2130413d8013007228a455884f50b2a3a8444481c700d900e603d89bf1026) (q (ReplayFast.packedGroup 6 0x2c042a38b07052e2c1420d845b05ae1ecc2ce868108ce27444e78d33009e3d344dd8a2f1eee378477842978f6e3c1c3da8b031d5e1f5c3b78f671602151c583868108ce20543d9855f0b9e14848be854f13a2273c5538d33127e013c05b8f4d1376019438b8a1304b2121c7e0856f0b16120a143c7d7226e2c0c44089a51f3a2c1a118c689198105de75985ff0c45012e04b804b10ae1ed414587b10e62021c392818f052e0a1c3e881770c4e188c3c2859d04623a7c32b89c11cea1b82118c28b1e0e2c243da8b0316021cc4585809112f6274c89b888082ef1f1404b804b031e3c1c2df85e302f205dc0b980f9045a010c40189d111de34cc5818b01046220140488b08850f063c42b80ff050e1f5214bc18f10ae0d4470d80ff050f1e240bb862684db0e841f0423f8d2639dc569422b960e2bfc41c8831161e0a2c589422396fa31dc5cc418d831a036c07d41fd876e3e6a02ec5e500b906fe41f87670b623d845fe852f230a22dc1e04175946605d46dd41b397ea09844fc41a98a1645f20bacecb14b6153451e412f8e7e3e3c21c8ff28223098412c811b0222127c0334115810a021c7d483fe821f25a43fd40f78b5e1222076cd0f0a6e116c45f831281d7162c46a40d5822a019a05bd059018a4172054c2870f9d025640d8c4c8127162c26b8d691f2d01ee3568ca080e7031c7d881d920b101be53888e115321f0c03740718b8a4332037ca7d0a9a29e2036cc6b05a101ae8e58bea80d30014194836680b701fc299404d832218743aa90fc80730d1c65b4033806616542c9888c80671f843ee83990e062232009c11917fd004632b865908b6074c0ed8a3b00cd002e5fb8d3e800f329c3908f7c800b0e2c3eb82f305f2323c027866f000a001c83d91bd060202cc005801119f22b0404b843f162900460058c8f07160bcc3378005000e41ec18080b3009e2ebc56f85e1172601ec0df8acf05f21f5c8de80ed1756298c01381bd009a26fc00880131112279c4a0850700d63a82009c55f20f60c0405985930fc61b9437a8ba516ae025c32f84590ab22b040cc80f90a9a2da4299803f01b641642d982570eaa0ba47f290fd09e239d2008cc8f07160bcc3378005000e41ec18080b3009e0be43eb91bd05ae2de2005c04f0cde00145d78007191e0e2c179907b060201ec56f8acf0bc2298c01380ed009a26fc7538fad0fc2130409e806e800f19bc0278005175e0be400380131d4e46ac2e140078022083c337804f000a2ebc03d8027009a23ec4df838b0fae0bcc5c3841901263eb43f0827b098221cc02d88b1128200e4003800b034a3f0a009c66f01da00145d582eb0022013c5d7807b009a23ec179885d00660c7c1958b15158218ec69b83cd0486276c6599045034a09b45bc810b002500ce33780ed000a2eac03d81bd191e0e2c1798301016600cc5c985330d5a01462d98c1a806719bc002838b00f606f402780ed1756323c179830100a2028c059885d05d6004402681c90382004c0198ac103320d4c5f88243046e32440ba80fa8067013c3378005006501461c582f30cde03b40028bab009e23ec1b683cd00a100860108ac08027083c531802712da19d482286ad0d4e2de45c9801316ad01465f880d480272e744348ed91a162fa2008c66f01da00145d5804f11f6323c1c587d705e600444088ea708320bac009830119f204bc560898f06d9004e33780ed000a2eac02780111d4e0bac3eb841910222ebc47d831f06562c54560863b079a34dc6598243020e41145bc40118cde03b40028bab009e2ebc47d8c8f137e0e2c17982f90fc23ac40998deb170e0db419591ab162a0f3431d8ac0800b0044009804f0cde001475382f91ca6170a008c013137e0e2c027866f000a3a9c3f08fad0dca01ec47d8c8f05e60d8c10780690b3204cc6f5859506da3aa487d83251666069451c8b350f862cc4008805122e501a64df804f0cde00147538fad07161f84260807b04f6009c02688fb05e621cc02d88b1128200e41ec83d1147201c4003800b216900e64df838b0fc201ec47d89db196606942b48006802726fc027866f000a3a9c7d6838b0fc2130403d827b004e03b402688fb05e62cfc1e889db19660694099888d10e6262c4ab8013128215a4003820f00d1004e13d86430d861c1a002c07b004e06f4076866f009e23ec3eb82f3002600145d38039102210640cc806d15b60bac1a988bd079a276c65981a504da01cc5c781cd0d5a23041218237192205e404a80a902162dd42ce81b48153066445e82eb06a61ab411b82431922055c4558a5b10d607f40874095820e2dd42ce8ff080e723ec02780ed174e066456d88bd079a32cc081835305d61b5c03d81bd012a01cc0838b750686090c11b8c9102f2315a04ac8fb079a276c1208cb3009e01ec0de80ed174e0bac17980a9021625045ba862d19e60d0c5d0841f0db608dc6488293067901ce03d88fb009e03b45d3819915b622f41e689db04da0694659866f14b601344df838b05e60d8c039809502ae05e405b8a6f0fc502de38181a8812b066456d88bd05760d4c1758c910802090c18c822b01fd01ce0278adb06a601ec0de80ed174e0bac52d804d137e25b41c582f3046e3bb45a9867506862e645ba886902120c6c68581a90fc501b60278013000a01b41a08b1080db013c0028b11009e) (ReplayFast.packedGroup 6 0x16c40a7829300dd206e5c98ba514d22eaa40bcf151d19132626487ca825316e46d885a7206e04a47fc47f78b7236c42d3825720451f9619481c718a200c23ecc0c111cd1f560408343128105a61ca83070c0a02cc325844902d11f463998a4f1fc2143c3be84db096d1f361928a6916c11ede6e4880e8f6b43f428b85191f9a005a35fc73b04c513ce5e986bf1d69111622284711c310486898812109e51ece12a88c903e5034e0c780d301f11e96629919c8f0b453c6814771810e021423a801d04191d9e3738b3684df16c41374753869a41fa392c7e514ba2f7a36ac36b04821b82366c247083d1b0e063913c8d1f1b0c3478a1e8d872b6433e8b968a37031c70342b3856638a489a851a8c87116c32146b1968a1a245af46af80162eb2355c06120ed03a6063833b01d1182e35690b28af744a485b455583f2223a272c0c90af6019a26fc06500c64172249c6a10cbd101e3438aca8537210461c87ed0b72314a137c85518fd04be00e81e2800719fc10a86330e6e04bc1378d270006260c4498d33132e2782137c67f13a2274c699899b13c108563198737163a1fec4e889cf1a66224c33284e5149d04be33f8737025e15546938003130a224c4e289970fba137c3bd40038cfe0a6c203816504aa23240bb892f04c61cdc5278fe10006270c4e28d3310ee266c6888c290efa06ac10a81f280071f7c3ee813f04de12cc2b1806b0006124a2aac67f139e274c4df889313361f74527877b0966182c023412f880e19fc14d8737126e24ec097822b11d21fec74490491bbe0f544e78215137e224c16887df04de3f82203c67f053618cc39b87fd1f6e3e3c04a8ff313a2273c4e984b309ca34cc4df8893133634443ef8fe10efa1dec305826f080e085423e90be825f18cc48e822b02ca17647c7812f08d90a6e31987370536274c52c8c6b054615546a1429b8e6e266c4bd877d05363442349c737136626ac4cd8c4918d61df22e1cdcd0b85196e06480ec8c871c7c32d46419442283439f8a108c77074401c46399e02032a2fbc13f05ad17867728d4a8b8f1bbc3ee45c39e662e822c8c6f70dea013a2b4c66f16e115566e989968a733944588450b84ae019a1c9c29704a9060e1c981828a0f08ac02744f5a00e01be4e38066806701bc019435580de0d52276c06f1d41139e03786cc82eb05d40378a40891705d4037848a89b705d4037859089af01bc0ba84ec897f05d40378906897b01bc0ba8864886b05d40378434896b01bc0ba85c6890b05d403784e6827701bc09d447782ea01bc893446580de05d48aa407d82ea01bc03e446180de05d487a445380de478a21ec1751a110e7e037839e884301bc0ba8de2883f05d40378e7c883701bc0ba8f56871b05d44a8435782ea01bc511435180de05d41c6434f80de05d480e434b82ea01bc72a434382ea279a19ec1751d6d0cd603788c6863705d4788431982ea01bc7a0431580de05d474742d780de2552165c17510d90a5e0ba8870850f05d4435426382ea01bc5ea425582ea01bc44a422b80de05d4448417782ea01bc43a415d82ea01bc445407982ea01bc03c414380de21ca060c06f111901660378058810301bc444406b80de21ba027c06f1109012e0378ed680832b54569821715b1004669a809080171ec478387b71d5e0044589828b161e1cdc02089bb0096030404083570b4e002c1158dc10f9a275c6028ab910f6110c0278c3b1e41013e060815d14fd012e78387b700222c4c1458b0f00963f644108a7b160d012e3db87b516063c1c58285cf1d5e0044589828b161e1cdc3d9854313a234cc6178b07109a2c04233868101223d346748b0880831edc0088b131e0e0a2c587804110223f6441083a71e562c1a020c7b700222c4c3da8b0300821edc0088b131d5e3c1c1458b0f0e6e1ed45818081161a22044e88d3312462c02020ca730aa900463db87b50daa1edc12a8b0f0f6a2c0c0088041000e3ef2020c011052e1edc12a8b0f10ae1ec43da88431bfe1c442d98a4d0a6603140a781490f2618a428b87851d2e17dc2ff86e3003a3e1470182628023012c3db829715c2095458788570f6a2c0c7578f071602010432b86590022116c22c89c1158a1a240358b0d0e7e351c4bb804f1376050c3cf8289016e34720a1c65708b61164035865910ae1ec43da87b30e4a050c803905d0a6642740a4817682871ec43db87b3051e0a2489d837707be1db2035cfc10db616743aa806b20ce0cf2020c7b71602012c12a8b0f10ae210c02081431a5a28fc03341439d5e1edc584867b04aa2c3c42187b51606119c14b8ae11e0e1cc43aa8c9712ee25ec00289d313760a1c7d58d1c80831ec43da806300c216cc526853308ba38fc0a78143029200740208bcf20060de40bb81790c45012e3db829715c2095458787d70f6a2c0c78386b10d5611dc5628b0910862c0458285cf1a3a2d1c89b8aff18c626ec0258ffd1efa0b2a025c7b70f66012c3aa42cb9b2a3ff4803852e852f1edc12a8b0f10ae1dc469442558fae1edc3da8b031d5e3c1c3b78f6716020954570834f13e6347212ac7b70f623c1c3da8b031d5e1f5c3b78f671602151c5838737102a0be414b8b050b3a0b5c20d902b0906116c16587fd0ff616fc2c2834b015a1da40a1804304aa419c7bc913885971edc3eb8eaf1e0e1dbc7b387b51606)))) (q (q (ReplayFast.packedGroup 6 0x2c7a0cfc19f1e7d0476005811c912b002c7ea8b98905720ac6c0489180162c42163c8d7050e0b1c637488f80163272446c00b209a2c42445c00b22c9222600590ea910b002c5d68ba1171e026c86448819b360b844d688930d962b5c5c5899315e521d60058bad174230445c74873a00e120a06ac0d50db51d7605d80b08d87211431245b78eaa3ff21f7c33115810b0612f83ef058108ce3ae8016833f2f2426986c31f6233bc780900e8237154455540f9875a32f2016c00b18d216dc29985350b7216ec22c8129007e02c408d819f01f603e40168233079121c60058861028121be1c08f4e8ec7001474c4265a2362d420dbc1b704c908de11b82488d631ac456644f78a0213dc31043cb8ec62a1a0a9c153079521b66fc806690d704b42114869804a009c183486593762ca2418c8310a65216e77a86e10db60ffc27e8fa8906f0b9c14a40ed8a6e03b422d86551cb90a2e41b87fd05163e5a331c70b0db61b6433190868c070f4441b828b0c061c2242bc7f1109f0ddc12c8db0909b0bdc14b41e387420c4c187834703c504a62dd8128850319d41404843935631244d9897b0e6e2ddc2338cc10c6f19ac31b87b2813b0274582483b859e3ad40e38d7517b5018e03180c50a62402c22e48399ffa401a41acf61208601bc7a44831a01602f23d2cf6d0f95126e42e8e010f4901ee175807a82231a1c769863310262a2c6398dd702ca12fa06ac6d904be0964088801709363a8c06a409d801602745ba482998962f2a410c3df1e9520161758347084d1f1e381806a8f631ed40cb8dfe89eb16bc03284f522e214ba20ac13905ad07a63c885af0bf61bf442e84890c3e06440f484150ee607e43e1801906391dce636805a8e770c2c29941e98f220bac2138d37138e07a237ec19901ee418217ec62b151612f204ec7c30139086632482fd0fbd056617586d6813b02745ac40d787060bcc19289d1139e275c477887711f621ec5f683010f960dac476840b152e102410c81350532056405180d685a7238c16946958c6e0a5a347c1d30d463f7a069c0bd01a518be3428d468c1b18ac64a82a90f651816299852f018a116c82a44f38cde0fca240c81118e10e4666990d286431a1c3e542ab87323f1a145c9d710f6183420542238eb6083c17c84030f8e3b9414586e50556323c4d69109103e417c111904317390aae1078ee505161b941558b89038e0c8417c858b08062014240803109e626b45cd896d0fe20e041c844f3864200c44d68c8f12da071c2c58395072318141838fa50c950a2e155858b05160aac10782f90b16100c0058b9909020e4440244819022100c76f905e87232e242c588f112e213a475a428b9712071c190820f05f2100c1c886951386120464789ad0fbe44241454481838e0c8430289930d9e0a2e5cc828b17350e465c48381072a2e6c1458b9913263e246cd42ab9712071c190820f141a2e5c34782cf09e60aac25c800b17321f2c4d689b3136e25b4647887910f60e448c182250e7604fc02c891b0dfa264c75a862f0902113a37ec20f0642071c25c84f30f9626b464789b710f625b41c889b310f2460c39d8eff0df91cee279840310511bf63728e6f173513ce4118835173a1ec45cc42ab972e0b3c5c4820f0d1e071c190858b0806208415588f1191e266c43c89ad0efe2f4c5e58ef90dca1be426086fd17322e6c3f587f10ee620ec1c08b9d13f61cec1ea81391dc10aae4108b97059e2e24107868f038e0c842c582ab0f0213cc4cc84491b1a19243d58c3506050aae0e38321041e162c20186e50df2130437e8b9b0556266446991830fe20e04414cb6d10510aae16781c70642083c2c584030efe2f4c37284c10dfa0aac5cc87cb136621e48c18ef91a4220a650689fb060e068c09a81f511920202155c6e508061fac3f8877310760e041558b9d13f60c1c39d83d51ea520865cb8b890642243c43b8bcb0eb7002c5cc4413956e15645a643ed87d60fb400b84131aba1d6a3fbc2e918f51dae03c88e683270d4c0c945fb866e146428b8d37195917d669c8dae8bcb0bac01e44f98bea2b52263c17d07aa2442238c3951032270c4e88fcb0fbe11142ca8590888b3084096822a859b0b34493437f84be0dfa15ec18f01b203fa105c0170a2e179450342098412082c8d282bd1c99110e2e28c4912261ffc5fd8fb30ae2057c25f4141986e13340a0442398422fec131441d83f21d1215ac04700b224ea158cc491d19081e15a8206846f236413141b987da42ea0a8c1b913b20edc7cd9047189d004e1db907d13b239c48238c69002608dc8568db104b2413c496841d02a2336a11bce710e262f7c38c8e4901921e4420e8a9b1afa3cba009c5a700261e6a0dcc9d9208e31a46278bbb024f39c4408907d13b2411c39281b91b6216e42d387e9046e049c158423784b2284c6738fc109461efc3b541b99ce21c94408907d13b2411c85681270f8645d2093c3531ce2411c09387f10a5e14cc2118c5308aa116c26380bd0dc2379c0dc9157046d049e1a9882120fa276473890470b7636c42dc87f70fd20b94093852d017a063422180170bf644048ef857f09f203bc2a2444381b636240bc85450f7e11120c6c4711ba1049e17283530a6a0634093903d08b2110c3e186e11bce1efc3598963046d20862d38d8315721e6c2508c5280df) (q (ReplayFast.packedGroup 6 0x16042c288d9090e051436882490342038c24e8dcb05dd16865178ce31a0a047651785b111221f0408e83e519c63cec4488a2f00161abc47a8f3b0b16230c26d87c3116e3a344e789bf1f96222c07488ae8b37186c3cf447788ea32bc177853503be3e621f4c5cf103235421f2c8910f8628bc1f2900705d222442cd8a2f07ca16c467188b9112216cc2d7857b115e230435786f5200e0ba413484db10ba334437283cd07d20f7469b8f3b10ca16d47078a55000a0e2c179875b0cea1ab44bb86c10c661b3479486651cae3b4c49a85d50a5211da1f2ca2f07ca21740da8a348b3b16742d080668bd7012470580668b6b28bc28b885d0dca1d5c2fa879d0d3e338a280c6fd11150f96517885d11221b941f28ce30a02314c2da87ea8a0321743f98daf0c2a18442fa82e90a0234dc21543e5912217ac356809714ba1f0c517889107ca0b8c2cdc59b11152976517885d11221b9402e8a5d002e145c280821d200e298e70a888a94bb222c1a082bc8bd722443728a2f10ba297469b87c10bd6005c171859b1469297628b85010f3917ae42e80850bd6179c3b682e9016e222a52dc85d0a2e13f44cf820280f7217403d42b985c60ae43d14a35912222b43e18a35116d295e08f85df0b09189628b85dd0c49167e2cf8caa94ab1ba4517885d0dde230466886e50e62002c34f8c610f3e1e740ab82e90a320d5c033812b0b212946356885d05d606446508c7a940f414c28c8a068d8323f44e8836d06d6042408386c1048a013c40185d3045515f679f80c7016e16bc2be4a358a9e22e23aecf1d0a8e22da0ebca35116d051e5e4845917923cfc26985871a7a051c0eb875c94970c3c18981dd06c129263dd8f3a948f1ab46d04a418d5a1db43cf82bf05720dda51ec231117108de15182369477116432b4981932a22da351c6a3130128e678e8a358a8e22e2376c45b22de194c0ef82b28dd71bb4375804e94671ef479d4a2fa2be2242516c7c3119d28a619b8e4920b615ea512c4870b011fb617780e2836f02140db8114899f178c26780168b571fb43f585ab18a5288e1b7836b020e0c52366c8031fba273c29388fb06da1b341b54a19943214ca4f7c5a713de286650f8a190a5d287e2c0919b013928666918d991c4616124f7c5a70a650046460875b0016004474e49a9868602024d1c8cf132b1f0c44848378f8622da3b3c7c111211d0e59e876716751d06074888a854b40bc1528ad88dcf230445e86e71ccd1ba646086e91179143e2ac8aa4896f18cc5b6874285cf18cc3a08c4084cf1ab417390670f3e099c0ed883684cf0ae4133413b9a9233244bb8d3312da24fc44989990c921b2460c83f90a1e1df424884b7034a04ea428caed1ace22ba412c7bb15d2429445748238a7221241f582df063e265484a481f977e2242338c353085e053c07d44bb8efa12ec3bf41258cde04922ffc98f0be32cbc3e186708bdb268c69a917c883b136c297429989b616020c3c1d3083904ee14c813a80db01b40c3400185ea00020bec959135101be037904282df0f740b740cf82fa033a0b3c81902cd03567d380d480071ba400145bd80c23f222afc55f0bfd161e2af85bc8037157c00d44a98abe12a204ec587013916162c2809c81c7038c04e4117822e02722d2c5a5013916a62d4809c8227044c04e41198232027208fc11f0139169e2d3809c893b127404e45ab8b5602722f1c5f10139177e2f1809c8bbb177c04e45a38bba02722d0c5a30139167e2d0809c8b3b167c04e44db8b3a0272252c4a50139133e2f6809c8933126404e44a7894e0272250c4a10139024e2678092827709ac26d4001800204ea0a0c52d028101be0378f6082df0d040b745d181c227ba0f4c34703d1033e2e880ce8487217412141678646059a0fbc85103ed1e1e5f98890814f038405343c98d5a0f22076cd0f01d9000e413800287c30c943c3411587c204523c7c8251bdd1d8640f876088a7208c3c743b990aa0ee2013c02708a5284e032900084770ce411d4a11868e440a507c66f176527ce8558f1c93cf40b435746b58d6a23024f0ca5510c9277e8d58f3a93bb294473349cb978a22ba10dc21b1e5116062c0809c938f2ef43e1898e8b13162404e47478e8e02724e0c7c3139926ee57c86af064a2d024d3c229114e3a224d2c229117a1d6c4608e671bae2f8460c46678cfe199a3aec03f0eb9002e0058e9a89e7002c279498f8016461a29cc00b0a7115a6005856886ab002c1aa43fd80160ff24c5c00b1c39261e0058c788d1b002c346450980161422079c00b01e5260e005910485b3002c16c409b8016026a4acc00b22ed0fce00583f292af002c83549558016445220cc00b0831254600590f89277002c8de41218016048249bc00b227d24b60059122924f002c879492580163502070c00b01c1247600590fe9223002c8ac4907801633f247bc00b20110816005820491eb002c5da48e980163b72006c00b001923860058c4e919f002c51a48c780163a121b0c00b06c1218600588609187002c59f48678016219a460c00b17410d76005835c86b7002c1ad435f80160d7a45ec00b174d218e00588629173002c5a948b780162d92457c00b15ed22b60058abc8f8b002c3e246b980161ae2359c00b0d651ade00586b6914f002c5db489f95f2163c576489d80162eea44bcf731bba) (ReplayFast.packedGroup 6 0x324c2df8581094208a43df864e8b9317bc2e487fe86f70274604837a8b93317c2d385ef0b7e17242c085850c4e198432746839c821602330c7bf1059193e6f88a5916c1189e2d3879b1eb21aa230dc5a70bde1fd44338ccd0c2b1fac3f782930b0216146038bd08ba73dfc03f45a189421b822bfc7a10db1144625386d889fb3acc3da401587761284801809d0b0205cc00a44f1894a208224ec57f016d126e17283a304b230fa1f5c19907ae20841f583a30afd0fae0cc859d07d6128481c80bb00cd0fae8ef80170bbe16021ebc4a50b7a0f5a1f0c73d0d7d0eee3af849c87731b647fe84a100cd0b4608f875501a9090e323864f0c6209e401342338e7a0b4210cc83318a505564b689bf043102ee08c916d02aa02ec253809c837316a429941a9828a16120c9c4d10a39052e2e7852108ce06a207dc4a50b0100f64c78539063e224484a8b01007a03ec58782eb0d5a064c58a8847037208cc38e871f02960fac00b866104862c1a119c84705d63ce4707823283272244261889103262c4c4098539007a03ec58786ad131e0bac5709095063e2c1c1f0819910ba1b5c03d83cd20720ee43608afc83271fd429c803d01f62c3c356898f05d62244570909508060c7c7b4871d0326383c24d8b0707c206641dd86d68937180476240fb91222c048688891160203ec3758b1481f703ec448849b162613c460b87370c362c2a278c49b1626224484a898f033200f45708539063e273c0028afd02c202dc2bf88210c362c2c0018b0d0b7a13f47f6449b912242544c7819916021dbc01e88550a9a2c0c2d8852f036a18a422d906c81f700f44c780fb0a1a1a0a07dcb01112203ec868415d8dfe01aa07dc8911626209c1e6876f01f605721ebc59d05bf12942ee858082bb224484a898f033200f45708539063e223c3dd80b7162a01942bf903905262bf43518005139e150a07dc891212a263c0cc8b13104e0f34580876f007a18fc570832b0a72083c18f85bf02ca153458187bb162a02dc134806503b615fc1c0903905260a148d38afd0d460bbc1eb8b0b00062c3452f82df0b16136c2968d5f0ba603ec4e189bd00f2057401f88ef11f2231446f88a3034207341258a7706090b7e310851d09e213dc36f416187460e9482e403d912242544c786830332058429c849b10aa00f417282df1b5e168224dc891093614443138aee8bd317342e587f90efe09dc635876b00d914464488b0121a2144458981611ec11446448849b161e05845848b01212a2b8429c898f063e1f5c2a98b0703322124411803d08520b0c1f1851107162bf224dc1611602224484a8539131e0c7c17586d721a10fb626784a10b010586580889116122b8484a8539131e0e0436886e7161e0bac3538b0b0c56185458383e1033221741e683ed162a0eec58988130936162c04987e11f2e40e44de874b234e2bf462488f912661ffc2a6836d02c215b40ba449b90ba0664570849b0b7e17ca24dc89110260f343ff85a1139e0f7c23a43bb90ba314c1dd83a7191a1a9428c911320d2463424d43eda12a263c0cc88230bd245a428b83ed0d851b9e368876f0c361aca313c62716011b4658088910c361b443738aef0dd715343dd8b028dcf2c04448898f18a61b9c35290d08dcf2c044489095131e154c583852f0332215484946d19602224484a898f0a721b440c98c530a324342368c539131e0bac4488ae1212a0c7c5898615160e0f840cc885d0f060f348b48821162a2bf440983b90d8300144e78fff0ffd1a0e30a8b068cc3154c44846278a9a1efc58143b9870222442c583b91aba2c4c3cf88131fd1186e3df888e8c2b130c44845a1911e01743114511960222443488b13104e1be43ef89c5133615342a9878116062c1c282805d0c4d127625286d888eb001457e419390a60bac75f8723191a314c0c9440f8d0619fc794421b85f20ca410d43e590ce1fba1b9c8b706562aba124c661175506064ac86af17362ea44dd90dc82d7017423a851d002e05ac2a2411d8dca28bc448811d0dce1ba435785b120863cec28687f107fa1f040c087c30eb6143446185c3118216c445e88b711721a046a3846712f63ebc4e983d1219a3a3443285bf206e0ec42c085850932127408f837301c61d9400b41818dca28bc448811d0dce1ba435788c10f8216c43f88381208614341fe88c31e76170c3e188b7117a3ca4167875b0d061b948218f3b0b62334445c86b91a8e119c288897d12f63ebc456887b13a60f4c1ea8249081e2ddc11581810dd50c9e03f916112de093c82e4249865a0c9c461919f115d047644887c30dca28bc44883e5023a1d9c2d08249146622dc3ad88b90b7e30c435788c10c66230c00588191bae274469982311a8e3ca433a861a816308b405842498ece23043728a2f07ca04742d08c310d5e1bdc3ad88c30c2a20444228f3b00161b0479486d110ca22dc45c84670d123e3c12483cd111614bc299848308b6031484f80bc8da322dc3ad86331ae61b364e88d3314791b0637286ad0c37368451d85f48c2b1d9c3728a2f11220f9408e85a1116e30c4460875b0c661ef479d88f5001622e430d8e8d13a234cc30a8cc08c371604297861f0a2e366230ac675147622e43448f291b4217d67fa888a8b6b038c2c2424990ca18cc3328f8f12ee25ec1e983d51126274c65c8e8d04c6))) (q (ReplayFast.packedGroup 6 0x1e6c5ef81931b5a0f04142823709061b848c784a90a3a168c310891f0b0908de71f86e083cf16c429980b3003600f40f391a7046e2bec5a18b5717562cb434b8a30846f00bc2d881e70086006c031852f089214cc059803d046e181433a8d790cc108de8d3803d0d1a2b8449b87cb042626ac1c18a831892296459d41e78b6200bc2978449003600f40a78b0d161e29a458440ab8b461a0a031c5b1005e02ac031814f003616c47ac91a7070200f47a48605016619d410989cc80c72c54346801b007a1f2c4d58c49015600bc2d88063008638bc2df8683036f30f458140638b62018c0c9c5b10f3640dc418826109e905ae250853301f33c5c05e40ab805e16c40559119003600f4302814f0cea28646bc80f8829f14bc302845b0ca24282055c01b007a1a343e589ab18922c542d880f90a5e38fc2c085bf1c5500be0fb88910b62064c0b5888b1e9214bc0178f590e26120c22d814f00ce0a14370918f095100be059804900360d7401e868d21c226b44d989ab12da323c4cd8879189200bc1c0814f1f76406c3df86b3055e2b8418391a3161100be346801b0a5e01241ae803d0f361fc43728e97003a11040f387bf0d660abc570802f16862e4c5ab8bab10762b7a017c543005e16fc57e8545148a02aa0b5c01b007a16c40db888b1e9202cc297845b02d60e040a79037234e010c82a867521c2084c4d58afb189219820b5c5b1036e222c00d8f491eea05ac3f880430036469c2d881b71116120c7a480b300920d7401e83fb22f208dc76a866115f62d0c5188b2c846f2f1c152868f213505ae2d8852f08b6120c89980830f7e032c0b541b78b621a3487089ad12da14bc2248b09161a3e346e241938036064c445419b829e05141de8536832716c47a485a31eea1612076c2371831006e076801b05b216c4408874d033620f45fe8d6b1e060fdc0c9419b80361bac16c417b970e0f4458f401b803622fc2dc8f3f11161f0c470817b003622fc2dc83bf107e35ac0c9c4d10ac105ee470801b02f631f445f87190b72096c1df83ad11163d24350819a82f72384661801b075a010c45f85b904b60e040db84810d1a14246cd852f0892133458a8193105a16fc4e889d70c42363443d817b081619b2249ce8d0ff617145ad43bd813a348c2c2429185223efc5bf40f981f22c0a042c5c91e69006e042801b0b62414200dc0851b62124c38d874d1a1e16e42dd85a70b62219c1de80c71c86006c5e48e3f1bce343200dd04f04b2284c08a8083003612a4309449389261eec04285b11139124e0428d0f0b7216ec6d885a70b6206dc24083bd018e390c368823f179211742498b070f96010c4d58c4918be2c52249d16f0dce284a1dec0850b622382042c73d010a1eec0428f6111390a462e28456851b2c7c7858d72832724dc6bc87091dce1fea044c0890325021604287c3010a390c445419396762cc46768b3c811302245b08b631ee22c6a044c5cf187a1c2468d8ced164d021604480850b3d03e62e78e2a81131fc43f780f910cd02160db8481077a1e1429784490926206c0db8f3f092614bc7a480c90f0a012424087f110663a5c327801d05220a343df89250d6608e410689a7011202142df81932075124e7a480c920810ef679f88e0861f26b44b68f9e836f22440db874d061e0eb43f4825b0fce1f0c1de892c88df22e41f2c54f11590ef620b80c70a6e38fc6f3430f836e0c3c4488e4314590c3e2d8873c836f06dc2d888911b620ef472189a2836f0f945fe88c311220f9445684f7036e096c73383ad10ca22e43e187bd116e230c79d85c31ae6274469987c10d81096e45f83ad0e4e116c2498536836f17bc4c58e671ec23cec2e188bd023a230434681b710ca0f446b98d5913a211bc79441b79cce3d8479d85c3118222f44b381b71e52370c6ac8997079a224c4a98f2e836f3d8419c86c31846074418785d304b606dc00d84ca8cb71dcc03345ef9ec23cec2e188bd023a388479488b90d3634ac4cc88d3199606f432d904089ef330c1f2cf3f07c911be6c68d6318450f9627b88ad1e3a2244461848107ca0eb45198865070222f42e1846f1216312440085c50bdd0f9644887bd07ca13de41e8f3b1e3a230c45684810e560e041d6886508de242c624835913dd066e29787731c7e1b643df8e351b0a066c27b473d9d721e6a395c7f101f33ae464640ed9a1e03b407c80c907f639743f8845b09251c8e5568331165d184e3aa902689030c7c24086130e560e4439185b9009214bc3b9883308b607e40e8823b046a1f04359879920951cae39185b91e7d1c8e3098481063e22fc721830f061a032403381d907211bae66183fc8c27120430988368dcf06dc00d46c3877a2a32309c53b113a167e5fe888a899703242d383ad10fa167c3f785d300ce132c22a86130b0112064468cef0d850b6624082d88da30ef43a946c3903e2f0446146c1801602443ad46bf833203da21fc3dd033223fc21f80f705d21da444c46a99c5a2f645d846a58b8a3a2232bcd6d0d46116c6d890bc8993195c32f8675037a1322132cb4d16960994814466d966e1d0c323464f8e56189e0338db10a66053c3f8404b99a209541aa804b1242395c336868908d9186e78e812119ea3cea2f7c5a70c021fd42df85810c2a219c6b78c528b9317bc62f85a70c36172462987ff0ffa) (q (ReplayFast.packedGroup 6 0x241d3819d0b4e17243f883cd1b7a0dec40e87ce80e304845e589ad12da224c4d9899b1356312400f90e500e1007e345812116fe3c2c6cb8aed0de6306404181a5003d0786267802e802700240098127833a06a45de8127001105462c5858481f70544004402f81f600ba0d6c5810b0a3e1c1c341a991c206762d8800910aa3cac10c87ea8337173c5a241938a1a00220c1c26f001105ee00488550b6232a44ec85ab0a1a3cac1498e3918a6287c6b8417592621b2a0a2ced90d2a2502094cbe30a29047e6be885a82070cbc19040ed83123e4a06bc40d1f22102a05fc5bf01f500d625d8034810b06b40f940838c5a2f92031c25910b5017e5498016806b0ad43bf402f802e047c2c2402d8c0205d200fcd2714b21cd4270816501d9002600f800909e61eec031401f80120ff40fb83f28013002445c802f001226543ae4009833a002200dc8d7009d00260048b2f001200bc2a98b34801300b40428035010600bc02f8ec903261c7400d802f138e002447589ab0f96278433a8ecf17d9002600d802f032600242e28c4906b238bc58c8547223900264e3801f163e27cc1c180090f961ab44d689ab191e312417f8291037a1ce202fc02d010a064c01a871d0106006c01789c70c7e169c3f883811b5a02fc09489ad136626dc06b8c8f11f625ec43d8b57165a20347228b9d0d0a2fb402f820f0d5a14bc0de873903360ef45d28067020612dc173826906de09540d28a8e8253169c3e588e10cea181206bc01b005e020c01685a7032600d438e87f1177a36b44d58c4901ae16fc2f184cf08ae1d5436d82530c4d035e2c28581028a253a05fc01b005a064c01a871d0b4e1fc46d680850ede00bc5c38b1f02f614bc00480d708b244ac38490550b7e06a2016c1831d7a006c0178193138e00d405f8183177a00b44d58c490e3a17143ff87fb03c207ea016c71d0f96238433a814f147604a43e180bd005907ee0fd8183017e00bc5de8cf50f862c320fdc18301063b1a0f0c1fb1ede0f3439883af206e0ec471b8e050d5a0782102c2f51099060e017811597ce2ef205fc085032600d438e801b005e271c2d387f1070240dc22d853701661322041c01b005e064c01a871d09ba1a7c51d808313c222a43518da1079236c405f408383261a7c38e8a3b1106137400d87c1206e1fc46d881290d460a2414187bf03c2045427f80831b71021600d802f10a100d600d802f138e064c31f8f3510ce33a4771820507a209941798383006a0a3404289d1139e275c47788fb10f62fb41808a970aae23b41b58183034a073405188c5114a02e2146c28d17022d244e886971f15099600d802f1b15081658f8b25164e2c6439a86970d4a3a242d385bf0c2904260848e12839f0bcc1a1841f11b60e24040419d8f76073a0c9c19d0f76064a0fdc7ff079a215a0e7c02f177906760178f35032606744ca41bb8f8600f20cec193003600bc0ce81bb0f86271c0e784c303f5073e4e385c5140a007c59a8b7b163e2bb40bd82af07061f2c4d689ab136e23ec624887b06da073c205810b0ada0cf418d8e6c8377064c3e181ba83f72cd458f82af0f4906ee00d85a70d0616fc0ce803d234e06ec46188af10ca0e0c73d8708837700bc58381bb0aa62d2a0ddc19d0086006c01e85a70d0616fc0dd8b2f15ce2c64384882901ad06ee01790d0833b06747828192833b064c3e18891033a00bc5fb88670e1a06ec0c9801b138e07ec102826520ca1efc85342af96f61a445a4426597ee1f2c74489ab0e6231247d387ff10620f343f4884e840b17145f3419d832606744ca41fb805e23820cec193003600bc4e381fb033a08144e888770f96154c83287bf169908160c987c303f6064c3df8410833b2dec5a486911d1206746c741fb805e06ec2e28be7032506ee0c98f05005e064c2d386830bc6133c0fd81bb132907ee2d38bf704be219c309870d094242820ddc01b005e271c0c985a70d0616fc3df87c30822274443b90d70f9506763e08b06832700bc44e417b82f62cd20b5c4a105a2027207cc1f90375022635381fb0ce500be01787bd03ee00bc3e180888153143c5734089803602a44578f3b118600bc2d880f910ca0bcc1c183d102d624b42418f490c0a14bc05e80c5040a194c82e81bb0482095c1b58a1915d602220b5c8c310ca0f4400d88af07060bcc45b85b111163d2429780c51c7e287c61e8e61139e262c47d8bdf0da903e62d880f9116e22f479d88b90b62399c4458f490a5e03143e084490eb61cdc7e984670dca04742f687f1033a05ac81b40a9815200bc2d8888b09063d24302852f017a03143288653040a41740dd82850fe103e60a7888a815313bc2d8801b1e9214bc06284491c7e02a450f80f917be1e6c1e08285046d03e607c89d10112277c40d40f98d1a363443b89070f96153483940a98b6213bc2978e3f08923d24017801b206602a43e081930e4a402c07c4193922208a40c989d11b1a241c2a682648327064c7468b3116c61f345ae40a98b6213bc2979033005e38fc00d8683013a16fc2ee80a9206e1f9c22a87c102d61a344888229219a3a244e885ff1a660c9487440a98fe202a47d4425b8a6e38fc04e41e795f6205c57441bf864a17fa0c9cae915f62bcc6768af4805f20d40174063837e222a017c1f7112200bc2d8801b00c614cc29780c503ce) (ReplayFast.packedGroup 6 0x295c011c6b701a1003e4b681c71e6219dc31589bf143611442908df3128201ac040820510fe23942258ef30aa2008a000c009043e18047728269038a1af413782e1135a25b44df8c8f198e0004007821715b226ac4a18c49136625ec014816921ed06a62d181e10b02097c1ef84a105b505a600481218f862bba014c62b151625b466380fb09b6071c2748f30801f11445cb8ad50df226bc0e38a1b03260b5c0278ecd0052011a000c21f05c226b44df84511dca25b466389b710f626ac4a18c49136625ec0028001001e06a40b48ac7159204841ca8ccf05f905a64df8c8f12da071c0b48f2c835318ac545813b0ede06a44df8451159a2b2442c8fcb097a08ac16982aa8353323c4df896d038e3cc40b48449053a2cc2007cb3915aa088c7e5400185c226b44df84511dca25b466389ab189226cc4bd860110ba0004007862b151600ec0d486b701a21b946ff8d4b184a1f7c09582d703820bec3ea41a9937e11440ab81910bce12f43118df309b5034642e87550f3a1e7c28b814e801f0004201876f1dca0b844d6896d198e2b54007829a8003034417089ad1dca26cc43c89ab189225b46638895007618ac4bd8a8b10ba100c3b78005137e1af40e385130dca0a8458d86b7168a31bc00084db035100060e384511be6013c03583c511ca12540008ef2854326b44b681c71e6211247728cc71356250c62489b312f60a7607d841c8353295c16887550b0a1e7c2ee814e81f718ac290894105ee03ea007c1a9001d0a6e26d80aa852730a44d58c4910261114027829187324302137c9c115c10716134821f0c020714137828d90262682141cf0516d109be3778d9b1dca0b844c989ad13ca118456b41c58dde087c7728afb15e22bcc5618feb102630a46228e89110226b44d581ef03da25b44df8893189240a40e287df182a1ff41b2848484d700246d242698012252a132c2f318b108ce0048b5480ef1bfc2c98d4a80530f143e589ad12da00a44d58c49136621e449f81c713260a7463787a90f560e3403b822a82bb173c4d689ab137e31246f98a030fbe2ddc0ae8422808f1a2c3e589ad137e280c6f989b3133625b476685c10df226bc0148593018201ac04088e7127224640238dc70de21e040e3823284a7295c1dd8cf6848f1b6c51f879f055a0bb2122c5a903c103be07785f2844f002488f421f8f7e1f0444742198f7e1f045dc42159e1a2d8a0fec169168500c62a48b86800300c44d6896d137e286c2288df3028622c4040893f191e01a40e38c6f008a081400087e505fe0d0c0fdc7db0ae907de610848b06ae0f4c60b41f590ba389c02e400f9a9616543e589ad12da00a42c989bf08a2020448c80c111ce232c5ec89ab189226cc43c8c8f001d06a638287cb135a26fc6f987030182239c0408919119626ac62489b310f2323c4b6800f838e0a7416a821f03ea003c00086311c7a113c3254193827a04fc1834183832e004a0bdc0bd0a6105d642e83410332423c31282bd002d054609f8649153a09e416b414f85c6005a051c26307c2138c37840778fca125405185d50aed00d603b8c6b006905361cd81c91f4504ee3a585da824f34646888c73054e0cd2090c12b1be60e746ff85a318ce0b440a840fb880a3ba440989bf08a200ec002893f0b9e37cc61e804f097a0d2c143843902c5020e1ce8c67027a084a037c1191bfe0b4200fc09911d6289a009c3a5029d0026004801f0a1a007c0c18009003e215403785b113b232a40098f29115e399c4638865038e0bcc0d488bd02f6226c162896b12e614846248c0f18aa22dc52485330b863c9c0598c190ad60c141b28802803f004c00f8890802700246348012803f06a40418c01003d020e3de8013106e004c79d80831182047478e806f1e5222f476d88b88107004c090806f123a007c3898009074e0f7442b401f8f7a004c00f883700120edc29d8f9b119d007e0098f3b0242399c0378f29117a22bc48e801f048203ec2e188c1113613ac60c406f835201bc0418013116e22e4009854703263c72037c01300de28cc00980fb11820474004806f067e399c0fb875b0c56229c04188b7041e049c29085cf027621540a6886502ea060c45741759182047445e875b0e6e0bcc7368f1b02ea3f744bb846b048e09141ec81fa8277173c460811d117a1d6c39b87f51cce18ac4538cd11e3a048430d85472092269409d8e4b042a377c4e789d303560a841358469127e224c4cd87d0824f1fd400988b7117a05ec78e85690242151c3ba8e4b042a273c60e812683f71ecc4c141f78f8201ba041c083035331a4004419d83220f9c216414f904210aa093c8931e4d020e3e1806f9122004e009800910820a6c0418f2b0b62314c26a806f0a61020e51b801280e31f0c488401380260674764401380e23004009407180e2169c00980fb035228642d3814e80e301c40ce86c703f600f40938083033a048415281f70d4907ee0ce86c7007a020c00980fb03520674090800903ee1a9433a90a30cae1ca4396860483ef1cd435a4083833a2c1a00fc00907ba27aa009c19d0d8e01c400f81a9002607f4004401380260674090803d179626ac6248b07024e38ac2e289ee8027004c038c19d21c5004e009801f833a089a009c1a9001243b4009803d033a0d8c0908bcb135a25b444989b3133626ac624801f00e2))))) (q (q (q (ReplayFast.packedGroup 6 0x87c33c87cb135a25b44df8cc700522ec457d8b87168600146d186a9165a162c2c7806f013a161425384a500ea133c00b85fd02f212ac0584075801226b45d88005165a2a4c58a40298012106433c87cb135631244d9897b135a26fc4b6862b00522be45768ae504f21e3c73f82fc8053002420c8029177a1dbc03a86790f9626b464789bf1bea0e7459a8c6701ae071c0c940758cf21f2c4d689bf0c5625b413c89ab189226cc4bd887705fa01d459a83d508c901d600486790f9626b44df862b12da09e401d8059125e030446f8081114226ac62489b312f60bf4027800502762a2c49f8c8f0b9a1e3c74487ff1bae2cec58b8aff0e620f340af824d1ede01d4052810d159201bc16083790ef2054c0f040758012001458b8aff128204a4102806f086208b406f40478012000420c804700ea03ec79a86790f9626b4002862b12da26fc13c821f198e26ac62489b312f624fc647800100762a2c77481151bea0bf404080c100b2050c02785cd1142232449088df125e1ffc6eb824d02be2ef429d8085014a043429581f31b5210ec2a9846c821b149c2c784950ae502963d687e5021a0292042c0010cf21f2c10f89ad12da331c31589bf04f2001401d89ab189226cc4bd8a8b1dd204546fa82fd0b9a1ffc5de853b079a020449088c90806250410281290262083c0428da908c610cc81486ef02b60482098c7ff079a0484098815b80de40c409bc5a50e1e05aa098c6ef132613e2094c58f088504863e191a6821b071c16e8f31016a10dc14340fb8012011c03a86790c56000420c87cb135a25b44df821f198e26d44af89ab189226cc4bd893f08061dbc57d8aed00762a2c0868f2501f63ac42cc8ae31b22171c3f08381026204dc090806f193e2b82090c5990b8a149c2b9860f092a154c094410d801200045768afb00ea19e410f84190f9626b44b68cc7135626fc02384031e4a03ec758859915c6171c3f08381140201bc1bc80cb1042133c252858881f700245768afb0cf218ac20c87cb135a25b44df8279135631244d9897b05fa17344ea8e8915c633ec004803b0cf20e7c6338ae10b16227c0f0806f152501d610f80010a3d011e000802984d62ef2000c66f0012180410f8001041e09a40148957114e2a243e589ad12da331c02380fb1756035c03a8f5a81f718ac3e589ad137e11444b686f9135e307c33b87df153a070409f89a90bed01d600480470c02255c45387cb135a25b46638461000a3f5c4d58943189226cc4bd8217173e01d426d81a9001243dc2a6917e80eb002445389570c562a2c4b68cc701f6048412e4047801218044ab88a70f9626b44b68cc708c200147eb89bf08a226ac62489b31336083c5cb8b9d172a170437c89af1eb61f7c09f804705ae054427384ad0de21e04398806d0e5e238c25384a5071a2084726809e808f00245cb8957173a1804023854d02422d7a014c00904d2000410f802911ea01d433c87cb135a25b44df8cc7021a2bec5a180050d5235ec596858b02b601bc52b85850eaa177458a82c1002d056e33c87cb135a26fc5ec87030c5625b413c820f1be600cc04088cb02b60a0a0e2c7550581056e33c87cb136625ec4d6862b0a4210144a0820508d236a415481f2821b19e43e589ab189226b43b7820f0c02043426d80d715ca00142308b171676295c03785850b7e17743ff837f002d035e33c87cb135631244d9897b027626b401d862b12da26fc13c89b710f607140ad83d514161f6406b41c58cf218ac545813b05fa01e41cc88e706ea319a086c6790f9626ac62489b312f618ac545813b135a00ec4b689bf04f2250c1498ae501f63d8a03ac009005223d4134821f173a071410f8af116720e545068601137e0014680845118163f2c5918b950dca1c0c2c5807505ae295c0958755077101d610f8af1167228343b7807513fe2d7a03ac9bf08a2302c3818df30286228c4588033132202040358c8f072a367c6808005127e173c290894105ee081403a8645060e154405c40758f963a244d5807518920434211848d0aed00a601489a08153149c0e74029805219e40fe800105d62174134821f185226b44b68cc70152136c00789cd000a0ab405740a98cf218ac4098c29135a25b44df8279135631244d9897b1516250c175885d054202a46f980fb097a055c2ea87550ffe0f341578e6b03ea43f43da85191bc90abe175885d16362c0c19f82c10f6210b2054c2a115c6088c05442798e0a1f7c13c8648854319e461489ab189226cc4bd89ad10260a841c790c0854326fc40987950cf218ac545803b097a0c5466c402984d2087c5ce881300520a844d642ad94ae01bc3aa8585013a18642ee84a108f50a86134821f15e200040028b230446104a0facdff0b66065c1d281f50f2507f6150826903fa204c782422390ba088a150c26903fa0a7640991188447179435f903883fb09a437781fd0cf2352c3e5858b135a25b489041fd84d2087c5068af1172a00a40fe89ac8053087c01441fd8c0242a423041c5935a00a685487ca801f136c2d181b50f8606b2000c00904d2000447a8813238a2da404b8b570ab22b047a18b14800309bc0e28269043e3b9417089ad12da26fc647800115be071c0fe82e1135a25b45ce8adf038e19dc5d585130dca3b940028b2d198e26cc43c84030052003c141402989b6) (q (ReplayFast.packedGroup 6 0x53409583b7138505ce0d583f101b2063c768822d02e603543c6862083571d540e280170db206ac71f8e9483573ff4436413b8002060445b83bd19a2062473388af1e760034461809b04ba1dbc047886501ca017c29085cf0eb6041c79481c70d9e3bdc38181630b1604ea0b1c7e1122a270c4de82f505ee23bc7618913086a0c1a09dc0011cce003412e88af0312230c1de8cd11e76026c3b7808f10ca060407281071e521b3c372888b0d6e04ec3aa8246820f22dc02f8f3b0b9e09740c4809b020e162c803915106f5041e445813b038a041a09dc3f101b2063c768862302e608b2083c755002e145c314861f032a13ec718405f89b6017a072c0010eb6062404d88c3077a18044578e6719a20474460800b074e05347d1846118260e6c0e0890d12ee273c25b83be80bf295c03782df00bd023e179800507a224344e787ff14c21ff425a8ccf09ae0a7c0e381c905a50036000800d1121007e80381990d7e40e4033915301ca2022006c7c1001900661ee81990d7e0d047f7400d80023cec4578e6703120064460800d1e5233544b58c2711221f0c09d88b6801b000479d8019001a0b6c1de818102c500660008e670eb63cec00682db011e20441de88af0032265444881890c563ca445b8521003e0d54432401980021d6c79d800d05b606041ef808f000222dc29085cf0d7a399c31588af0312334443282f3000a0e2c3d78933126a25dc49e896b137a23ac47e8efb185607240e080190b161f8c2b8856f0e06041c085841f0872288c02782a9058e22e200cc811077a006428b8a62811f00043b38001077a0f0c45b808f023a22bc733875b03563ca4289896b184e04ea0d5c08f00020ef41e1816382c606ac4324163800222dc4578e6703120014082c9770275023e1de84db00020f0c12582df003202a43ad401980020624457886507160bcc733808f13620064794408f8002399c3158189115e21940028977116e3bec46882f3102a100c668870300323ca40e38a271a7623c4475897111f224cc79885230a4a023c08289170596113c0f68d12820b0624457886507160c64131810512a1023e51388eb11f2071c3818705000a234402b8315009e23944ed843d05aa023a00cc0011cce18ac0c488af000a25dc45b8811077a22e4233866903d62244175833f1a6e23fc83a831d084e067400c901a801b000479d8181116e00341de8001115e33443008e67031223042308977015204ee36088b8801b000479d818107820034054c0010ecd00361de86bd000222dc4578e6703121d6c315800d0152219412585cf0a4204ec2c987dd142e270c25891248277000445b83bd1cce22bc35e875b001a02a4432824b0a4206240a6862b080633441a78f29038e144c7d1896b073a312461389431266020461e8cb90276081425f846902c50d3e00088b71cce22bc35e875b001a02a41ef88648497136c01440a9831205343158cd105e600141c58fad12ee273c7d189c3137a3bec09d81c11b1a24d447c86470a46149445c844d052e236c1a7824a801b0004733875b0d7a22dc1de81890e0a1c0c00680a9078e0f7e0d583bc878f224442e8355812e10fc44541ab8446222a054c5210b9e18ac457818919a2219405482f312c2165473087490629003600081891cce1c0c382862b077a180445784db00522194179800512ee273c77d813b06aa3ca40e38a27001a221c47587ff035624cc29f866886ab00047338189115e0ef426d802910ca00144bb89cf027618ac77d838b05e61c0c38286e50c020bac45c809108ce1cc4334851121fa146422e81ab186a1bea0d5c189115e21941c582f319a20b5c6f5813311d623e44998ea912a2148c29281ab07b20d52054c8af03123344432892705e6221c4e189bd038224d447c80a887871efc00743c18ece0b621dfc4851bad0ee673383b90eb50ef6000818111110ee633d88b8876f363468586490c8e02040e0844b0686081449a418180022652004c0090301051e0048146876300242c343af801226ea1d6c0091fad0e9e00488848737002443a438d801221c20d9c00903650e26004900e870f00246da438380123f8a1bfc00923010dee004898686eb00248bf422d801208b21b7c0091e790dae00490f686cb0024842435d80123daa1acc009202d0d5e004906e866b00244f3417d801205f2192c00915dd0c86004900c863700244fc418b8012062a182c00912b10bee0048c8085db002486542dd8012451216dc00912ad0b66004895485a3002420c42c580124642160c009220d0ad6004893a855f00242c142ad80123f12143c00911ed0a0e004901084bb002447a424d801228720fec00910c107ce0048ba2839f002443141a980122c4a0c4c0090d5d05ae0048b4082bf002457c415b80122afa0a9c009175104c60048b9a825300245c2412180122ec208ac00916cd043600483c281f700241e340df80122e42058c00915b902960048b2a810b375c82489cf0eee374a02bc7050f8d00be26d8299005e12846f24047937e24a460584c1102626ac4db8c4910f632e442c876104c608ac4a688b50e0e015c7c98551031100060008047121101d64098c291d12352c4d68563100d011e0008e3a805301bc0ad84f10139003e42e800e8003000451b8001043e00a400486c715dd00a6000821f0a3e002402380010832) (ReplayFast.packedGroup 6 0x2c05981bd026a0b0c26b804f0e16416414a85930482152a025c00d0276004c45788b9031200144a2875b1e76012c45b85cf0a42119c2a08109111603342d98199194e02343568a4720ae28ec05e408d812e03fc1a08890809704ec42e800d002622bc45c8189000a273c4bb838b05e61d6c79d853b011a162c01f86750d5a3ca404c88c1023a002c3198ed305ce34644bf87e308c6200c4e183d9126a14a402540998b66329c803885d0eaa087428b91cd002d02360c4838b05e61d6c299852f090618f4059845b09520c040a488f111d623bc460811d001626144e1863301321b242b387e2805300a4134403fa00e0ba42d98ca702ce1e9c3cf8e0f0eda00fc30e8e65057e01243e1842d193208e41af402984de02342c5813b001a00a45ce8b2d16ae0e2c342882b18ce15645a188110a9a2b040cc8b69200e001c174803f0d5a025c6988b14807f401c047906714761e9c707803f0c2232bc2a24029902602342c5813b001a00a44a38c670cea015c028c887037a0142014c8130b160034014838b110e319c0de867500a106d63428b008053217420188130b1600345918b190d0a16bc2d990071852319c65382e90702068c0148755009a0f2487e842f0856145c69b835e8053099c01441a38dae0d0457e408d802604ec04689cd2232089c40980af000a22544d689cf185204240cdc5f90e121a140cd41099116217453185170abe06d2046c013001a18fc3b7808d04ba04244f48afb02be2bc4571811195ce2b9434283d1185220ac4d689ab136e282c2c989bf189221ec0888f728213023412e8109173a04840bacb2d16ae001434283668213023412e801302ea0934098816b014a0ab411982f30d0a1f2c4d689ab11f631241ab8109025a45ac384856d0216051412a4175811a251c12e80130a6602cc3e191a700860c0437d88eb189223e4717856519662bf2046c6c51e0a0234135413d8ab2056a046c13b0026204c42e800d0a6614bc241863d016632bc22d801709520b8c09e817505e600141c58ec1139e084c37286750f3e1cc415f87fb1cb616fc046854482eb2aa42ac8b188293005c38591de827b21742018007033202dc0c084af0c52419c12787890cea1b7c0148c28802704f409d8013001a222c26e84db000e14cc53684af018a407a09ec7bf002504e64df88930fba1b242c58a24824f0e544d689b3135626dc4df8c8f12f6312443d8bd91af643c465c876110b2130403c82d711ce04f409c83011f420bd417b8687024d011e02389ac822309f463984ec81df2c5c5918103158d00a64d689b3135600144bd8c4916462b1c0888b24802704ec006801304ba05240c488af1e761d6c45c88c3013605d401480ef116e230408e800b08ce18cc3ef89c3137a27244778d33189221ec6458231199e32e45b681a30f6505d60c488c3115e334426d886505e60f44743807c829304ec006814916ae00a488b41498026097409d800d02ea070401481c5136625ec07781c702922bc45748ae71fd618bc57941c7826208cc08a82dd0c5e07ca0a4c0ef04ba070401484db0292222a0d5c6870d0a2b2a0a4c1c50c0218fc3b78007095e02dc83381d50cea3a0c0f589b312f626b42fc88951a22011c5b040ef835600a626d87c30a66168c0cb80290b02052405b8f8720ce03bc2a241c189b606040d6c197111506ae02f87c4832f136c3e185a3035905d6009825d02760034300863f0ede05d40cb81c5139a089c0e086bd135a001458b8b23008e2c6a0cbc4db001a060e4458181800e291c25741758026097409d84db001a14cc2d180b30f8600a40a48a4715c206a44a391a704260c0433a8c8f20ce26b405b8b010ab6321a0a4cca702921e4a014c4db0b4612bc0d640138276136c006800f10ba004c0148865031222bc79d875b117222dc002846712ee05d479486891a32065c460417583022242014c13b001e00a4113407b8a9a0452014c13b001e0a7403d401389b600a4009817480f704ec007800d00f605d44e681c5135a001459681ab038105d604b800f0f8a21740e384db14ae005c171818302ea0f7442e8ca70392146422d82b90c2e14da0e4d03900ce09447d441c789b6145c2ee899f0b02329c24c8a5a838b1f2c35888950a9a101a0d5c85d09b6065e38582df111606d424185330bbe08bc05e407b8276003c26d81ab0019004e175807b10ba40e45208ca7032e189400941ab8d5a222c0d5848320ba001c83385f4838326b44d9800512f62c8c58c8b1b194a18bc59241ab90ba222c8c285e483030bac356807b09b60cfc0c08199032e17aa0c0c85d0c4a34dc21641678e1603420b1c591009e164c3ee413b945e04ae2818bbc81cb16a403340b98e62198a054c5a90b4a019a047ca4d1f29015e59186851631003633780a9001a00041dc400d80020f0400088910f82000444880011e76003412e8cd10312399c45788c301361dbc04780e5030222dc3ad862b10ca0ef402f85cf0a4204ec0a6812b1e52071c36789791dee1c0c0b1859500ae020443588a113a2275c4778d33126a21ec6978efb05ee02e40b38262829b219479d81890b16401c3f0837b0e2209644e189bd0e621d243a586df126a3124489848705ee0d2c3ff412b91160ef40008cd10312399c45788c301361dbc047886501ca017c3ad862b117205cc3728dff17b2))) (q (ReplayFast.packedGroup 6 0x2640148895179a26b405ac005015d00d633f8737012a3a242ea83db1f0607bc01a89b908fe19aa059ca2b179a2b5204cc0290f862c2c5e684751359021e52b82df002d01f60cc866f02c205bc3e2405786a606641f5871711e616741d280ba8053001c7a3800715ea015c10d802900020064587819902c205ba02bc00700ae06ec10a40698bb20f643ff4057800e085402b87bb1755015e003801900023d1c034835303322bd45cb80b72146015c032806105ca30a45939039084a26ac1e68c49105a23cc24d406996a21f0c6bb405f8182020446281cd016a0a5a00ccbbd00321b1c20187bb000e0a1c15a8f35160e00fc5858539000e103c13f8737012a26cc4d58e89133631242e585cd0c0e3e0c25f403f800e2c3a014cb97164e2b643438068803328dc363803d041e001c14384031e6a00a41c381290262054c33f8095003236da014c6c7160e1b1c00382871e6a00f41078403000e154c8518b4d16a230a439b8095003326cc4d58e891336312430385e88027154c0944007800e00f43e08007007a1ef400c8013111500660438f3b115e06240148007003223a412e88c301363ca401f805f00fa136c0c0405f8d5a1c2c51d8a470cb202f40ed9058807f021c457801904ba004c45b875b1e7633440c480290c02399c45c867b007e2304360846112ed00fe043875b002622dc003803d005222bc00c88e91e5222e42338e670cf618ac0c4809b1186097479d803f10ca041c02f85210b9e053446681730dca302c0aa8ddb138625dc1e983d508f21ecc64a403f8c560f4417980050ec639844bb85bf0bb2175c26d82990c1a38fc25381a102f50066003831f007a00a400c803f012e21740cc908f0d7e0af40808017018a145c7598ca7040500660148199007e21740098087116e3cec4578189000e00f418f8e670032219400289771172025c35b86c1057a040406880c51bfd021e04380131399021e0148013000e086c0df84ef007f21741758007007a2fc42f281991a6e145c75986291aba43f2014c0131139007e4df8eb113aa0bf2009c1bb000f19bc003400d855a30f408a4007807e00a40068013003e04ec043809706b6222c00384dd0d3e1d647a28195194e306c033906705121aac2cd84ae810f003400984dd003e04ec1e485b3030500fe3e080128053003409d8013003e00a4445885d09ba001c2f291850791001e34f8097000e02dc51d906701a500a609d800d0026007c445875910ba1a7c05b80072131007e3df8013802604ec0068029007e06244578f3b003e0974461809b00fa265479d88b71122173c385809911160fc40438189013609740c780d91da2031411680d509be1cc4033837b0b7a162c24184a881331c2c35d85b70eaa005c8038fa70db2128c2fa407d8eb633440c488c1023a002c3198bd9138a26f44c28c491fc20fe43648c211bae31cc15184910ac60954102897e803f01f4014813b001a222c1118099012e007a03ec03f1329012e31989ad135626fc4498c490fba1b242b18dd6807f004c09d800d007e01f411389cd223222542fc825d0c02222c073804b038a0e544d689ab136e26fc6478c4910f637cc4948bd910d230843b084450b2622d4076804e80fb3c143e18ae10f862c2c3e1800d007e0974009863f0ede01f40d581a9185226b44d58877137e323c6248df315fe0e544948bd90ec221a42c5859308e214cc2768ac50166070c183407d827601f43e1808d954e1564580407d801a012e0c085af0b660f2201fc03f223200a409d8051007e003409d802916ae012c03e8161200e0ba4046895a807f00a409d803f019a003452880971116007e0c8885d00321afc3fb801e819b00fc014813b001a222c04cc85d0032088c0cc86bf012e40e400f83710e420ba427e8016807f00a409d803f00a3179c0c8885d01ee188c6b28c7a807f00a409d800d007e08cc025816100fa401c174808d027900fe014813b10ba00340b0804b00fa16cc803803f194e0ba433a8c291356312404680990c3a43f43988c17079a014204cc42f08560f741af408d90ba066436b83710856005c02e816c80fb058442e863d0a66005c41082e301ea014621387c306bd012e0b0885d0d5a088c01f863d0a6620848c440298026012c0c488af1e76219400289cf0052097446183d1187a2602014c04b10ca06244578005128a1d6c79d8029002604ec006885d032222e44ca88b70b9e148423385411116033407b808d05d619c41e4404b809609740288b9d024205d457d40518096097401481570026014403e824d02be04c40b582ad05e608cc34287cb135a26ac64788fb1db231245f6826506b245ac09681a502160e4a03ec05100960974009800d0c7e1dbc03e89e902222bc203ec051009609740098005135a273c614807d0f86066c44a407d9616015e00289ad036a30a2028c04b014a2b8c4f88b1700ae02bc61488770f86010c20d404b934209bc014813b001a012c1348087102600144d68c290cea01440e2889511162fc43428d37160101460c8885d0bce188c2c5805080970294409819110ba021c0068057015e30a42f389ad0c4626fc2c585b3200e1f8465382e90702068c66e84770a8900a6009813b001a00a40c48cd1115e3cec43282f3000a0e2c48689cf0096097408688c307a21c246108d7300fa12d4838840904e6) (q (ReplayFast.packedGroup 6 0x94c5834025807e001401280778d2e2c0201fc005007d009600291a700321fd40218009072a06fc00383050f96084c43b80250835011e0048395003206fc00383050f96319c4d689ab136e16544df8c8f189221ec5018869199e114c01540298f7e0002004c01900021efc2fc40058f8200063378001112200044578019118600a419188ad11d23ca479d8007117a1d6c39b82d9031204ec0fe83050f8622dc45c800500121a044e889cf1a6626fc6a38d7b1182162c0c384ae8053000479d8007117a1d6c39b82d9027600640fe87c3116e001400489cf00521a0445c4009800e006418287fb1d1a0022014c019118622bc0c48601000e0c144df8c8f17b235ec37286e90b1600a46f9819307ae021c0de8a5704021fb454940298312001c45e8019118622bc18289bf17b21bfc6bd8c8f059a1cdc04d8cd105ae01ac040852122fa25244e88d33178608141808145203202840a5855c8003000458a8047000206a4570813b0c0200a458583950032263c00383050cfe40841668c67135a26cc4d589b7137e25ec624887b13da020c37f8bd8808f000401f40298002006457f40098b7e136c26282988003267409d800700320c1401483af0262054c1c38001179a025400489b3055a16fc4bd87c3022a173c26d82c50b02161410882df010e129c08c80d51dea16d40c58e348053011c0148007008e2bd4578800315e63c5400c8ae5139604ec18287cb012a3a244d583cd07a216fc6248ae30f86079c26d829905be021c2c284a71b92097c08c85b50da638d40c5885a808f04ec300800700320c140df87c300fa01dc1ca8047016626b44d989ab136e26fc647897b189221ec501892917b221a4260808316be27ec0ae841481070e5466784530e6e19fc149808305ae0b3c1554047803206fc000863f000e0c145cb8a1516c62b6413f80470d0e1cfc74485cf024d01de3e1807680fb1f0c00c81bf0002001c18290a30f9626b443b89bf191e01dc1ca892910d2162c20d83cd00fa222a041c29305ae020c3d582f50cce2a2c3d9407d8032001c1a284af03f2074c07c831d011608d4078853280ef00642fc40578f7a0b6200cc66f00321d9c02b406d80da01dc27885bc80ef01b41d18dfa80db168c3a340578032001c16c806d00ae22dc002807700fa026204fc5bf0271026600c846e80fb001c03e4077803222dc002800705b222f416d88b907ca1d6c45b8f3b0f8a1a0439b818907ba01dc460892302c234cc5fc8999211101de03b80b6800b3cec00388bd0eb61cdc16d88af03122474432820f000a22e44bb89cf0d02119c66080691a4a2ddc31b40778e2e126a036c0191e3a075c02bc019132900f61ec8cd88033087c00c402f940637d47dc82630af201aa015cecd00ee141a00cc019044e09ac00cc0070032209c10a800700321eec16d4019803200ac01e87c3112900a60dd89cc8033006402b89cc803300ac01e802f005600f401483dd0656086c18f801900ae01b48ca819902c21272036c057000e0d742a6837480af06ec0154029805600f4014802f8f8602ea014c02f00560ca4014867f007a100c39b87c3016a25dc4cb89cf1e3e45f409685d5163645ac5a2822b11c6015c23e809880af09dc036877e805f19bc017802b133a00f2017c02b007a00bc10d80290032000c10b87c3013e015c1ee854d09b605842418b4f193e3754071405786e6015c5b0409f800e1f0c337898906d500be337802b007a26740158329005219fc00c80030e6e06ec04f80c50bb2175c29e80bd12ee273c3358665182e0a9c01740c58e6e1fec4e780bd800a316a04fc00706e62c6c5b08199000a273c78f85bf09b60a6431082df0942147204cc66b0cca00be0d787b28057001c015882513962bec61489ab189200bc36281e680bf1c043be82750fbd00be0158af1005200644128afb000e272c78a8099012a0f340018af31d1216fc017402b8056017c44a4035810e09642ce402b80be02640008029003219fc5e689ad136626ac4df897b1892280c01580771be602f44f68081006a2c0c2908bc3040a05144fa8797161a0f8c0b08dd506ee027c12c8872806b00ac00c809900be100c3008029000218fc1b180350e621ccc06280290a9a1cc404c8019238a21241f1880f1b923d92062cb6916c221241f187b6817b100c30080010c7e0d8c01a80bb8f7a446201acbcd135a26fc6f9867f00ee280c4d58c49136625ec43c899b127e323c0018737012a45f476687fb02ca27f4035804f01820204482826311560f14462869303e20a9c01a83430cce07343d5863505fe0c0c24a81fa805700ac02f809900020064003807d111500ae00c80290132017c015866f122100ae5e680950006083c33f89ab18921cdc3fd81650b7e0f344d9897b005e2d845a7802b054e210a02fc9ff003202643dd80bb0f860d8c01486010806017c58a8bcd135a26fc6f98a030cfe01dc5e689ab189226cc4bd8879133627b4562806b120a00d202fc7bb00022c541078bcd135a26fc6f98a03135631244d9897b1336323c33f807706c618fc20180030e6e025476687fb0b7e175458684bf00be1a4c7c181990dca1414310849b200d017e33f89ed154e12fc0f882a700be18d433340bb8f862c2c00c80990cde1f0c0008029162a02541e6819709b602dc3c584ae813302644e686c50133) (ReplayFast.packedGroup 6 0xfc12e800700e200b40188b9d165a2d0c79a8bab010219fc5e6882b135a2c542c589bf1aa61b94041800101d207745b7838d0cbd00c60168071006228345918b9706a2428c6144031812a00b6038803f000e00b45ce8b2d162a2d0c12e8001070a28843b7863f0c162b7c3438103105626b44d989b70b2616544df887912f621ec7b980e915822d5c02280a1006213b403584b705ce098a018c2c904f60892016c03d1616000401f803d008601c412e80070096014c0168031185219d404d89bd1ee62354372858b1476430c02d402d800218fc65f805d13da00b2029c03d15f9012e01f8aff007b01c401f8007007a2c8c0008b390c162b5402e88b3056d00f6000805300e200fc12e80070c16022c0258031035630a2018c3d1135a26ac4db8031137e312443d8f7311aa04b4639803d22d609f42608a52809701c401f825d13e2329459280ef158e26cc025868712f61bdc37a8ed30525014e00080070d7a1dbc038803f04ba18fc1408c29135a26ac4df8c49025a022c610876102ee2634521808d1ee6014c02a8706811700fc2f84071811601c458a408b81662c2c0458095807e02cc0218aff04ba001c31f8095164e28545e3802c8167001c052c7c300f902861e78f5e813731246398b0c81333314000408b8002022c26d8f3f035902361e8802c811700fc003808b173a2c540008b2d1686182c56f86871056162c079408b807e1b1c021808d000200fc0458685165e2c645a48281070a3394145408d807e022c3638043039e0974003863f185226ac6248c730ffa1cc43318ca50c8200b459d408b96462ce464d8b7d070a180c304885e810700048b086b90b59020616d8b9d17562f344d68893137e19fc7fd8ba504921f743ef8fe1149e18cc1b4856713ed01f63a0800080ef0004642865f03ba1ae2034c00110ba0cdc2fd8e49194e15ec22d85af211614dc26c807f092e197c69b830b0852109c0c8814e80bb06ac5a6869d15a901361868000807f0004003803f22c24174032857b001a0232023c00122c24174032857b0766077c42e8ca705d20bbc14a8963221e0c9c272805d183614b431e8ea50be500fe003800d11c1005e00083371c9215ec2d28a28801b00041a48ff680131cdc02f4007800e002412e80170262029409080df02d60ab433c80950f96054c4d58c490e1235cc00685bf05da1cc416e803b8002136c14c84a7094247fc299871102fe01fa00bc017000e446200bc00100120974003801717122cdc5908a0922e600b4772914100e63a2a016c095185220ac4d689ab136e00c44df8c4910f63dcc639827d003f13042764017801209740038017141a2c8c59c8c9b16be42a41c28c29105626b44d580310c0626fc62487951ee630f438182d6802f0004004825d0cf230a44d58c490c5626cc4bd8ee9135a25b44df8279198e26dc43d8007002e0a8400f802d00d20bf41c78c670b163cfc08d803187a2282a016cb3116b60e141e88ccf0059005e000800904ba19e461489ab189218ac4d9897b135a25b44df8279198e001c58d8b1710b20bf41cc8c670b163cfc66b4009800e089c000800905b60b444098007002d002600480070f8900260038909000e3f54000800700122da433c87cb135a25b44df803100762eac37c867710de1f7a01dc001002f2da437e918a801300fc00380010cf21f2c4d6896d198e0a8401d89ab189218ac4df8279136625ec00f80090dde085c5de84db1e7e011c8b380010dde136c16f8337005232b417184a1002e177c14c4047879a34dc05f87fe807f001c1d68b1b177a000437e8cd6805300042fd885d066e067437286ef0eaa1e8a004c6790f9626b44b6862b137e09e46a585f70fbd001e1358001000e002412e82db10261bf401040098f862c543e180091dca1f2c4d6896d198e001c14d802915f900261358001000e458401787c30012204412e82db068e1bf41758025222641d415d8c9100ba1dc4425402f800207640e890070cb5009600082eb0dfa0d1c0918805197614642d788330e76064431e90fd1cca41d2004d0a90f862c543e589ad12da331c3e18007004a0024014cb0b05422c22012c001041e0eb459189f1165a2c843b7881301ae19e458b87cb0dfa0bac0f489ad137e0094297858b200e352c2e383b30dca01340f24025800219e43e589ad12da0bac1a3862b089240a432586e50dde06f483a8e3f03d6258c8968c4480130a6c003c7c30352001c57e8b151dca0b4417089ad12da331c4d58c49136625ec58482d1161626fc3ca801f160d001e10782d10012001c8548001070a1f0c201804305a21f2c41589ad135626dc505858b12da26fc624887b198e3dcc204840b04fa1304035833d01e500263e18afd1e5a00248548b0905a21f2c4d6896d198e3cd41508b0a801342a40008025068e0b443e589ad136626ac4bd80090f2201942d284a1003202743e791de801325b46638d9b13ba312400440258002031c79f85a90b4a284200cc5a507d9002600089bf12da0b446a28b95174a2dfc13c801e800f0eb459189f1165a2c843b780d6800b0be4000c001000a2242000c26f000200140d4400180021ee400380292231001e002803f00ee009401f800500120e5400c81bf0002001c18287cb18ce011c4d689ab136e162c4df8c4910f62f6441789ed199e114c3728b0d005e)))) (q (q (ReplayFast.packedGroup 6 0x1c01e807b0cea0204009803b194e1c7c061916f0caa023a03dc01d00f60234049c0010d3e3e046fe408d8002007403d869f1f02001c01e801304ba00ec372871f1ef60c7c0388d4a80f7001c00e807b010f15f4000407b800201ec00e803d002609740e786c717821f2c4d58c49028e021c05c8492810f31244b4841080f7022c009801d039e0004003803d0026031c5e48f3f0dda16a465340638fa60002029c59d00a50076000801d004a031c04b82330352000419d80fd01ba01ea00ec00100260974012823f010e2f043e589ad137e007400380c71e7e000412e858b200e171c1d4901500c5022e0458000810f00c400e40619dee25e4149405380a6000201ac06f019600d41be405380de014a00ec01d004a0182038c95d0001018600080c7000e14cc5e484d3076245bc22e8061025d007600080250026073c0638001000e023429985350b52169422e916f00ce00748ad8d7f0f7e1adc7144053813a021c2508638804b0054009c00121da001e337800700a6004c0128bc08027000400380530126223418f801303ba2dbc71082fb05de0324024807f0aaa03ea009c00700a6024c44680130f8201c41bf83310705024e029801480e71f0472340538002014c003831f0126391c72480730af6019482e800700a6024c7408bbc80e7014c00380931c8e015400987c1008301cc7da83330081024e0008007063e3cfc5e484d30505014e0498053005a458a04dc37516ad024e04980530026001c18f83250002077418880c901364172049c0010126388482983b5002601da049c0010026014c01687910b5e1acc024823b0ee5014e02988e080ef116c419807680e702c4199815a8027004c0398007111a00545e040738026001c363807300620e42044cab506622cda039c6c700021f0c039407187de2d0a02dc0730001010e0b5832f0161009600080070722390c20b83891e7d00560cf800080270094119801500250096021802509dd010e00086fd00850096000804310ba001c18f80250f86391c58a81991026025c07f80db04160b8c217842d0702414c1e680930911015656f8333158100960218007063e1f0c000805505d621748b0802f004a41d48898c91032203dc3c84055800206645f8815900aa05e420090530a32423424440558002281c0ac405392ca0002021c0010ea22382003c00700a6089a00ac0010ab21bf40ad4007800e02cc00a87b904b9005600387b9002900ee0e78cf105650056059804300e2001c01d8089054a1f2c4d689bf1a96162c00a805500b502260448000805730840154043800201c401d80070dca1b7415287cb136e21ec05985091fee0cec02180b480e3000400a803b000e1a7c04084dd00ce03242849059028e00048b08bbc802b000401d800700e200544e188770f960a94044c51b0a11005600a80710166001c053858b00023cfc2844015800202cc01d80070f82010c58a8015017a23ca00ac001000e00ec3e0807101661b7400a83bb054a02b43e58459135631243df8c171c5e11cc39885bf0db6081c3398653124a022414283210b0901c6000800700e200ea059c03b001a142400340ad8002420c27280e50a6d01c626e869f010202f4033403b80e200ec37780ad0d1a0b6c02287cb1a9604fc4d689b3135625b44df899b189243bc05b82af1b4e02cc24787351a4e05f402f8d150ef6158c27340b7800202b4346803b05b601141c08053016d02be3c88000815b000402980ad047e2ef4039c073111502b602980af015a097401d86ef0f96352c4d689ab0b2a25b44df8c4921de1f7c6d380bb1ee617e205dc25d165a2c5c0fb839702c502be029808d80022ef4445808b89b63cfa02ac0011e7e14cc1c6852e8077015401d8053000219bc12e80070f82283c021808b137a17e444580af01d63cfa045cc49036d015600387b90002014c056868d000e02ec3e589ad137e25b401d8055161e02fc04587df070202347cd91e0811b000434687cb135a26fc4b680bf01161f7c1c08f9b011902fe62390ee81771ee416d40ad8002014c2808bbc8077001c33787c1162a19bc01d82db0d1a1f2c4d689bf015a001c2e887c10b1626ac6248e2f0b7e1a0a056c0010cde00ec16d868d0f9626b44df80ad0dca014c3ef8381016f3e6c44540ad800e1f04029866f00760b6c34687cb135631244d9899b135a26fc4b680ad01761cc45848b0f135e1be4378805f21de1f7c25c813f05ae18040878f34815b000400380150f21022600085110db2128436d808900ce0c6c12b80ad062502262888113235a045a01dc001016e0494044823f0f9626ac62480070e9e19bc3df87c1177a347c01d4089800e00043a780891bfe1c4406485a90a6e3a5c37184411e12356a044c0010f7e1d3c36c86db0a2222ec0448d5b00fe07fc7318f08816f001c000874f016e02ec6ff80bd819206e205dc001002a1b6c2888d7d221e0324285807e816f00043a78e790afd02d61b787868167038418440a1a2ce1be48a0409b80ca1e4204accdf1a9502361a88e1e802b01942d2801481173f3c37c8351172502067c0800080e31ee4003405b89e6225c6ee8b3480ab1f0400340538f7e001a025cf3f000101163e58c6514c900fe37e8000807b0004356903e8063000406384171c860a3c82c402d80e60002003c66f005a001c05281a8805b) (q (ReplayFast.packedGroup 6 0x2c3c57f829108a62c2c00489ed005500e60008007018a003c009808311c1006601480390002004c003801904be00ec069810d1dea02fc479403b8e2a168201cc007000201b40954019800e07842c58d4b0dca000400c807b0a5a02b2014c7c30039003e00787c5000201f4007c00f0002004c00387c3004e0d84014812b006b03c482e402980ca02740664027812e1ab404c8643194e02fc06c402380de001409b81cf0cc6018c1f88754801f003c0004021802e1f12007c013003a011c470400580a602dc01a400184d2004c44587bf00021eec00e40018002001c1b180230dde366c00782db000a009c02285e105c204fc4d689b3135625b44df8893133625ec6248cc704f2191c54e806b01c6013c1e280290452433441680211aae0f541e98c1501462e7a014c2db15be2e745d58fdb1749009e009804100a9008601481f71729003e009800f10260082007c0131116008c6cd86ef0002004c0078b9300aa009a007c00f0046366c377800100261f0c72380271716437c03a402f813e375a007c0231b361bbc0008013001e0e4412e8039004e136c0559140801f001c0118d9b0dde0004009802f1c8e00e4007888a8073004c168802713b9008e01180130706156404d402380460072014cc2105f9009609b806f01a60df41bc8d7d01aa0c5c02640238046001c000802901e237fc3e182090072162c299852f004a1d1413086bb014e0ffa014c0070052008c12e800100260e4417089ad12da331c3e180390b1e164c59a8b7d16f62b440308b8680730004009825d0722001c2f08c670dca0e0477a83ff1afa0352014c13700de034c065837d03c209640724023800e000401482d1003a07d401140298002001c01787c5000e0004009802f1c8e00a42c585e10dca04ac011c051004500be0598ce11afa03e2014c0070a5e14cc05f8dff004a38cc13080f70ea90096083806704b208da000c001003b004c27740018f76001c000825d05a2024c01c80c9005d00165c68b891726000c5c5400182d200040098025000a366c00e80290f86223401340299b36004c5c98b8b21be022403a40279a961f2c2c5830e803b366c012853b0002083c00987c321c222344d68d4b12da331c58489bf0fbe04fc4b6864904f22a7401381430a56069c4a04005804a00041078013000e1f0c00e90e1111a26b44d58d4b12da26fc62485930b2a1f7c0028b8917262cdc0968c210ec242ba002cd4b0b2a164c2c584e900090096000800701fa02bc01c81bd004a366c3e18b090c9225c408389c517dd0096057870f00490006014866f0076204c12e8001152100ee40986ef0dca1eec12e8025152100a600980290ede0284014876f0f861eec19240298cde004c7a386ef0dca004c014803b000217e41988aaf0a9a1c8a01dc013004a1f0c446402980763f543e5803b000217e44d6896d198e004c8f0820f01ae2422000c6ef000e037437280130166024c17580fd015e04040008455093e442c22387c5181a327c0148d55018500ee3e589ad12da331c37786e5004a1f0c58580070dde1f0c3e589b312f60374372820f00263cb40218b93158218ac024807f18ce0e042ab803b170d01fe37786e50b16041c2978e3f1e2d01260098ac100ce02fc82c858c8087035c584403ba0b2001c42d826100fe115424f910b08be111a012c00701ba004c059809305d603f4057810100021f0c35d8455093e08340c688210092040c675823c803b037409b806f01a6019c06582448027007401d815300260cd404a8699010202c2009c03b035203a4009801d0076037c06d8153060a03cc0548025037a0d94021897481b703a400e82c10153001c046803b0026007418280bd01ea02d405487bd0242009402180c70f9606cc3e189ab0e620ac408a40a9800e03d406985a50095025600e90a280571f2c4d58c49005500ee003803b010e00ec00e8013000e02f4016853320b2162c2d780b701d6036407a8d7d012a0b0407380db02e20f2c36d4081810203fa04ac013003a0c145e0809480f716942d480d9013a019a01dd0e5007500f607380a904b500ee5de803b0026007418280fb017a042c3e185331782389435c85a90b16352c37280ee8077004c00e8305000e02f400a87c30a6614d401d84d30dca0b0406980d90f76047a00ec01d000e01ec01e8bbc800b001412140018ba60002086ca4b0001042e0a38000821332fc00041078ee60002081c805000104060f1800081ff197400040fd8c76000207dc51b000103a60748000807300e400040f99e1e000207bc26d000103d6721800080ff01fc00040f3882e0002078d161000103be6428000804f001401340ed96de0002075d0150001039e509800081c700141cf40e19a8a000206ec2210001036e178800081b345bc00040d5924a0002069cf010001034646e8000819b3c4c00040c99c920002063c9e3000103166e78000818732d400040bf8192000205ec0c7000102ee00281ca81730c4c00040b78752000205ac3ab000102ce1d08000814f0c2c000409d83be000204bc1dd0001024e1a38000811f0ce4000408d86760002040c34d000101ee0008845018e3cfc82c901505e235fc1fa880b18e900f63dd801c807700040638013002a14cc5e0858b0bc1007600e822704d60076003801d010e3b2400e803d00f601740498001003a) (ReplayFast.packedGroup 5 0x1400b8018800b00040018007001e22dc79d80050b9e148400a836300260974461875b1cce18ac00888c1023a002c0048dd7186616542c989d1139e363469989bf11261b046fb80330d961b2402c88c511be06c4248891b010a113c33e80bb0c99004600088b71e760974733862b00223ca400d86cd1d19006e008801b0e62222c41c804a803700040018f3b118622dc78e858f119e006c01280d10e620e041f44025817a006c06880c7016a06ca00dc001011a2242008c05b113900160018001000e005400788b706c6004c12e88c30eb6399c3158f3b002222b40028f29004a19f477b8979065a230408e800b003600ac2df8dd7005227442638d8d02a20022015c0030002002c08e88c10eb618ac09c81048053375c04289d111be34cc6168078800b000400788b7002a004c12e875b1cce3cec01480051182002c44880010006023c45c867b012203844bb402980023cec009825d002a003c45b88cf00230004733808b017a3c7401e88b900de004200dc0010006001c3ad8e670c563cec460811d001600a41ea84c70b9a1f2409f80850b2e006a014c00100063cec005811d11821d6c733862b0052171c00489c3138a172c6c6898504c62404364892b120500a600180070b32165c060806b11be098c2e58084802b0004001800700260974461875b1cce18ac79d886507a200ac794867d1dee25e401688ad001e22dc00a85cf187a3bf442f89d113ae1c0c2ca8d33019e01ac77d8262802b00b40148014805b0054018801880570054016800f111500a614d888a802b000400380030026230c4328f3b07a20e1412e875b1cce18ac78e80151e5219f477b8979005222b47558e73030a0cb4487890d180636344df8a9d084100a6001800110ca3cec007856900e2217a00ec00100063cec08e800b19fd005600a88e0803300044484013801e04ec01f888a801f00044ca40098002000c79d88c100163532003c00119a1000e0c480018432000485180030002001c013805c800742a4000c01d0f7609a41468003063e0004009800901fe01ca004c00900060c7c0008013000e003c1c8888d012e03b406680bf00ed003e00180010026001c0628e470f8613ba004c0030002004c00380271c8e0e4403488e08007004c28480030012003c3e589b312f6266c4d68893137e001c1b18a21173a3fec5d28bab0492352c3ef80371fc2293c02f813f0eee12cc00d4003801e00a40048b0b161a000c5874009801e00640fe80091e6a00040098007010600d404b80b71542050405c4019801e002400380011e6a0314041400980521f1400c800f0f9626ac6248029007226cc4cd89ad137e))) (q (ReplayFast.packedGroup 3 0xe00080050006222c07488908007000479d800b001a230c00281091e521cc44328009000600d4078809d0f860c6c06a40038006000478e810b0b8a39cc456400d8002001400788b7000222e400683e4801300040018009001e22dc0028f3b0eb60084013825d1e52004400988c1023a18cc45c823112ee25ec4e9802e80270014004800f0042008c3e2400980023cec432800911860f4412e800f116e00143ad80111ae627444e78d33137e23ec00e80078002000c00383850c7e1dbc35e81091e5222e411887ab11aa3dcc138836d0266007a008c0011e76002400780050e62002c008808b111500460e786628013) (q (ReplayFast.packedGroup 1 0xc00288b9001e22dc003854f010e22b2003c0011471000e0008865000a3cec3ad8003001a230c12e83d11ae627444e78d33137e23ec00e80071301) (ReplayFast.packedGroup 0 0x88910f82000444880a50006000402b4003800222443e0866f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469208 : (runProg 6 (evenMask 217) (s2469208,get4 s2469208 0) p2469208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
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
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h27 h44 h58 h61 h100 h106 h123
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2469208 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3235 u61 61),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,Z3921,Z935,Z935⟩,Z1586,Z2435⟩,⟨⟨(R u71 Z309 71),Z3353,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1086 70),Z3997,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1812,Z2653⟩,⟨⟨(R Z579 u108 108),Z3596,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R Z1292 u58 58),(R (R Z4065 u27 27) u100 100),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2004 71),Z2768⟩,⟨⟨Z751,Z3803,Z751,Z751⟩,⟨Z1481,Z4143,Z1481,Z1481⟩,(R (R Z2323 u105 105) u125 125),Z2885⟩⟩,⟨⟨⟨Z35,Z3272,Z35,Z35⟩,⟨Z975,Z3937,Z975,Z975⟩,Z1622,(R Z2483 u108 108)⟩,⟨⟨(R u1 Z370 1),Z3415,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1122 7),Z4014,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1886,Z2675⟩,⟨⟨Z625,Z3645,Z625,Z625⟩,⟨Z1386,Z4083,Z1386,Z1386⟩,(R u57 Z2076 57),Z2792⟩,⟨⟨Z792,Z3835,Z792,Z792⟩,⟨Z1508,Z4159,Z1508,Z1508⟩,Z2358,Z2908⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3294,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1004,Z3959,Z1004,Z1004⟩,(R u65 Z1670 65),Z2542⟩,⟨⟨(R u106 Z457 106),Z3488,(R u106 Z457 106),(R u106 Z457 106)⟩,⟨Z1158,Z4031,Z1158,Z1158⟩,(R u6 Z1925 6),Z2704⟩,⟨⟨(R u70 Z661 70),Z3703,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1407,Z4100,Z1407,Z1407⟩,(R Z2196 u59 59),Z2818⟩,⟨⟨Z854,Z3875,Z854,Z854⟩,Z1528,Z2383,(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3312,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1048,Z3976,Z1048,Z1048⟩,Z1747,Z2594⟩,⟨⟨Z521,Z3534,Z521,Z521⟩,⟨Z1196,(R Z4048 u27 27),Z1196,Z1196⟩,(R u7 Z1967 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z701 7),Z3763,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1426,Z4127,Z1426,Z1426⟩,Z2277,Z2845⟩,⟨⟨Z892,Z3901,Z892,Z892⟩,Z1563,Z2411,(R (R Z3181 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3245,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z948,Z3925,Z948,Z948⟩,Z1609,(R u44 Z2442 44)⟩,⟨⟨(R u71 Z313 71),Z3375,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1095 70),Z4001,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1857,Z2657⟩,⟨⟨Z596,Z3613,Z596,Z596⟩,⟨Z1307,(R Z4070 u27 27),Z1307,Z1307⟩,Z2017,Z2778⟩,⟨⟨Z761,Z3811,Z761,Z761⟩,⟨Z1487,Z4147,Z1487,Z1487⟩,(R (R Z2328 u105 105) u125 125),Z2891⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3276,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z984,Z3943,Z984,Z984⟩,Z1636,(R Z2487 u108 108)⟩,⟨⟨(R u1 Z386 1),Z3427,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1129 7),Z4018,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1900 u69 69),Z2682⟩,⟨⟨(R Z631 u69 69),Z3661,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1390,Z4087,Z1390,Z1390⟩,(R u57 Z2083 57),Z2797⟩,⟨⟨(R u1 Z802 1),Z3854,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1512,Z4163,Z1512,Z1512⟩,(R u106 Z2362 106),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3300,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1025 u5 5),Z3964,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1693,(R Z2563 u58 58)⟩,⟨⟨(R u106 Z466 106),Z3501,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨Z1174,Z4035,Z1174,Z1174⟩,(R u70 Z1940 70),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3726,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1413,(R Z4105 u100 100),Z1413,Z1413⟩,(R u44 Z2229 44),Z2823⟩,⟨⟨Z863,Z3879,Z863,Z863⟩,Z1532,Z2388,(R u44 Z3072 44)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3317,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1057,Z3980,Z1057,Z1057⟩,Z1760,(R Z2618 u59 59)⟩,⟨⟨(R u44 Z540 44),Z3551,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1204,Z4053,Z1204,Z1204⟩,(R u7 Z1974 7),Z2755⟩,⟨⟨(R u71 Z714 71),Z3774,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1433,Z4131,Z1433,Z1433⟩,Z2283,Z2854⟩,⟨⟨Z897,Z3907,Z897,Z897⟩,Z1567,Z2416,Z3200⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3264,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z952,Z3929,Z952,Z952⟩,Z1614,Z2463⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3382,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1102 70),Z4005,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1869,Z2661⟩,⟨⟨Z609,Z3619,Z609,Z609⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4074 u27 27),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2028,Z2783⟩,⟨⟨Z775,Z3824,Z775,Z775⟩,⟨Z1492,Z4151,Z1492,Z1492⟩,Z2333,Z2897⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3280,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z995,Z3948,Z995,Z995⟩,Z1640,(R u57 Z2497 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3446,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1144 71),Z4023,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1912 6),Z2691⟩,⟨⟨(R u6 Z641 6),Z3675,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1394,Z4092,Z1394,Z1394⟩,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z2806⟩,⟨⟨(R u1 Z809 1),Z3861,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1517,Z4167,Z1517,Z1517⟩,(R u106 Z2367 106),(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3304,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1032,Z3968,Z1032,Z1032⟩,(R Z1717 u42 42),Z2579⟩,⟨⟨(R Z495 u27 27),Z3509,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1184,Z4040,Z1184,Z1184⟩,(R u70 Z1947 70),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z677 70),Z3737,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1417,(R Z4109 u100 100),Z1417,Z1417⟩,(R u44 Z2233 44),Z2834⟩,⟨⟨Z873,Z3883,Z873,Z873⟩,Z1538,Z2395,(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3321,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1067 6),(R Z3985 u27 27),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1783,(R u123 Z2629 123)⟩,⟨⟨Z555,Z3568,Z555,Z555⟩,⟨Z1213,Z4057,Z1213,Z1213⟩,(R u71 Z1988 71),Z2759⟩,⟨⟨(R u71 Z726 71),Z3780,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1457,Z4135,Z1457,Z1457⟩,(R Z2299 u61 61),Z2860⟩,⟨⟨Z911,Z3911,Z911,Z911⟩,Z1572,Z2421,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3268,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z964,Z3933,Z964,Z964⟩,Z1618,Z2471⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3388,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1113 7),Z4009,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1880,Z2665⟩,⟨⟨Z616,Z3635,Z616,Z616⟩,⟨Z1365,(R Z4078 u100 100),Z1365,Z1365⟩,Z2051,Z2787⟩,⟨⟨Z784,Z3828,Z784,Z784⟩,⟨Z1497,Z4155,Z1497,Z1497⟩,Z2345,Z2903⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3284,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1000,Z3953,Z1000,Z1000⟩,(R u1 Z1653 1),(R u57 Z2505 57)⟩,⟨⟨(R Z443 u42 42),Z3472,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u71 Z1152 71),Z4027,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1920 6),(R Z2698 u100 100)⟩,⟨⟨(R u6 Z648 6),Z3690,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1403,Z4096,Z1403,Z1403⟩,(R (R (R u106 Z2169 106) u108 108) u122 122),Z2813⟩,⟨⟨(R u65 Z830 65),Z3866,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1522,(R u106 Z2372 106),(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3308,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1039,Z3972,Z1039,Z1039⟩,(R u106 Z1727 106),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z506,Z3519,Z506,Z506⟩,⟨Z1190,Z4044,Z1190,Z1190⟩,Z1952,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z688 7),Z3749,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1421,Z4123,Z1421,Z1421⟩,(R u44 Z2243 44),Z2839⟩,⟨⟨Z882,Z3895,Z882,Z882⟩,Z1550,Z2401,Z3172⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3335,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1074 6),(R Z3991 u100 100),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1800,Z2649⟩,⟨⟨(R Z575 u108 108),Z3589,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1269,Z4061,Z1269,Z1269⟩,(R u71 Z1997 71),Z2764⟩,⟨⟨(R u71 Z732 71),Z3787,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4139,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2304,Z2875⟩,⟨⟨Z926,(R Z3915 u100 100),Z926,Z926⟩,Z1582,Z2431,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3237 u59 59) u61 61),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z937,Z3922,Z937,Z937⟩,Z1587,(R u44 Z2436 44)⟩,⟨⟨(R u71 Z310 71),Z3357,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1089 70),Z3998,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u44 Z1819 44),Z2654⟩,⟨⟨Z580,Z3602,Z580,Z580⟩,⟨(R Z1293 u58 58),(R Z4067 u27 27),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2005,Z2770⟩,⟨⟨Z755,Z3805,Z755,Z755⟩,⟨Z1482,Z4144,Z1482,Z1482⟩,(R Z2324 u105 105),Z2887⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3273,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z976,Z3938,Z976,Z976⟩,Z1628,(R Z2484 u108 108)⟩,⟨⟨(R u1 Z373 1),Z3417,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1124 7),Z4015,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1890,Z2677⟩,⟨⟨(R Z627 u69 69),Z3651,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1387,Z4084,Z1387,Z1387⟩,(R u57 Z2078 57),Z2793⟩,⟨⟨(R u1 Z795 1),Z3837,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1509,Z4160,Z1509,Z1509⟩,Z2359,Z2909⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3295,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1013,Z3960,Z1013,Z1013⟩,(R u65 Z1673 65),Z2548⟩,⟨⟨Z459,Z3491,Z459,Z459⟩,⟨Z1163,Z4032,Z1163,Z1163⟩,Z1926,Z2707⟩,⟨⟨(R u70 Z664 70),Z3716,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1408,Z4101,Z1408,Z1408⟩,(R u123 Z2215 123),Z2819⟩,⟨⟨Z856,Z3876,Z856,Z856⟩,Z1529,Z2384,(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3313,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),Z3977,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1749,Z2607⟩,⟨⟨Z522,Z3545,Z522,Z522⟩,⟨Z1198,Z4049,Z1198,Z1198⟩,(R u7 Z1968 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z703 7),Z3767,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1428,Z4128,Z1428,Z1428⟩,Z2278,Z2846⟩,⟨⟨Z894,Z3904,Z894,Z894⟩,Z1564,Z2412,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u123 Z3255 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z949,Z3926,Z949,Z949⟩,Z1610,(R u44 Z2446 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3376,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1097 70),Z4002,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1860,Z2658⟩,⟨⟨Z599,Z3614,Z599,Z599⟩,⟨Z1312,(R Z4071 u27 27),Z1312,Z1312⟩,Z2019,Z2780⟩,⟨⟨Z768,Z3816,Z768,Z768⟩,⟨Z1488,Z4148,Z1488,Z1488⟩,Z2329,Z2892⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3277,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z987,Z3944,Z987,Z987⟩,Z1637,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z396 65),Z3441,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1130 7),Z4019,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1901 u69 69),Z2684⟩,⟨⟨Z633,Z3663,Z633,Z633⟩,⟨Z1391,Z4088,Z1391,Z1391⟩,(R Z2086 u42 42),Z2802⟩,⟨⟨(R u1 Z804 1),Z3858,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1513,Z4164,Z1513,Z1513⟩,Z2363,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3301,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1027 u5 5),Z3965,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1696,(R Z2565 u58 58)⟩,⟨⟨Z468,Z3505,Z468,Z468⟩,⟨Z1176,(R Z4036 u100 100),Z1176,Z1176⟩,(R u70 Z1941 70),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z673 70),Z3732,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1414,(R Z4106 u100 100),Z1414,Z1414⟩,(R u44 Z2230 44),Z2824⟩,⟨⟨Z866,Z3880,Z866,Z866⟩,Z1533,Z2390,(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3318,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1060 6),Z3981,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1763,(R Z2619 u59 59)⟩,⟨⟨(R u44 Z542 44),Z3563,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨Z1207,Z4054,Z1207,Z1207⟩,(R u7 Z1976 7),Z2756⟩,⟨⟨(R u71 Z717 71),Z3775,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1450 u61 61),Z4132,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2287,Z2857⟩,⟨⟨Z898,Z3908,Z898,Z898⟩,Z1569,Z2418,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3265,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z953,Z3930,Z953,Z953⟩,Z1615,Z2464⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3384,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1103 70),Z4006,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1874 u5 5),Z2662⟩,⟨⟨Z610,Z3620,Z610,Z610⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4075 u27 27),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2033,Z2784⟩,⟨⟨Z777,Z3825,Z777,Z777⟩,⟨Z1493,Z4152,Z1493,Z1493⟩,Z2337,Z2899⟩⟩,⟨⟨⟨Z88,Z3281,Z88,Z88⟩,⟨Z997,(R Z3949 u27 27),Z997,Z997⟩,(R u1 Z1644 1),(R u57 Z2499 57)⟩,⟨⟨Z421,Z3467,Z421,Z421⟩,⟨(R u71 Z1146 71),Z4024,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1914 6),(R Z2694 u100 100)⟩,⟨⟨(R u6 Z642 6),Z3680,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1395,Z4093,Z1395,Z1395⟩,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z2807⟩,⟨⟨(R u1 Z811 1),Z3862,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1518,(R u106 Z2368 106),(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3305,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1034,Z3969,Z1034,Z1034⟩,(R Z1718 u42 42),Z2583⟩,⟨⟨Z501,Z3510,Z501,Z501⟩,⟨Z1186,Z4041,Z1186,Z1186⟩,(R u70 Z1949 70),Z2729⟩,⟨⟨(R u70 Z679 70),Z3739,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1418,(R Z4110 u100 100),Z1418,Z1418⟩,(R u44 Z2240 44),Z2835⟩,⟨⟨Z875,Z3884,Z875,Z875⟩,Z1543,Z2396,Z3096⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3325,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1069 6),(R Z3986 u27 27),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1794 u100 100),(R Z2643 u113 113)⟩,⟨⟨Z558,Z3570,Z558,Z558⟩,⟨(R u57 Z1223 57),Z4058,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1991 71),Z2760⟩,⟨⟨(R u71 Z727 71),Z3783,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1462,Z4136,Z1462,Z1462⟩,(R Z2300 u61 61),Z2861⟩,⟨⟨(R Z919 u27 27),Z3912,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1573,Z2422,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3269,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,Z3934,Z966,Z966⟩,Z1619,Z2475⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3390,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1116 7),Z4010,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1881,Z2666⟩,⟨⟨Z618,Z3641,Z618,Z618⟩,⟨(R u123 Z1366 123),Z4080,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R Z2059 u100 100),Z2788⟩,⟨⟨Z786,Z3829,Z786,Z786⟩,⟨Z1499,Z4156,Z1499,Z1499⟩,(R Z2351 u42 42),Z2904⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3291,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1001,Z3954,Z1001,Z1001⟩,(R u1 Z1655 1),(R u57 Z2506 57)⟩,⟨⟨Z448,Z3473,Z448,Z448⟩,⟨(R u71 Z1153 71),Z4028,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1921 6),(R Z2699 u100 100)⟩,⟨⟨(R u6 Z650 6),Z3696,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1404,Z4097,Z1404,Z1404⟩,Z2170,Z2814⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3868,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1523,(R u106 Z2374 106),(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3309,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1041,Z3973,Z1041,Z1041⟩,(R u106 Z1736 106),(R Z2590 u113 113)⟩,⟨⟨Z507,Z3521,Z507,Z507⟩,⟨Z1191,Z4045,Z1191,Z1191⟩,Z1958,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z694 7),Z3756,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1423,Z4124,Z1423,Z1423⟩,(R u44 (R Z2245 u42 42) 44),Z2840⟩,⟨⟨Z884,Z3896,Z884,Z884⟩,(R Z1555 u27 27),Z2404,Z3178⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3339,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1076 6),(R Z3992 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u44 Z1801 44),Z2650⟩,⟨⟨(R Z576 u108 108),Z3591,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1274,Z4062,Z1274,Z1274⟩,(R u71 Z1999 71),Z2765⟩,⟨⟨Z739,Z3789,Z739,Z739⟩,⟨(R Z1478 u125 125),Z4140,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2306,Z2880⟩,⟨⟨Z928,(R Z3916 u100 100),Z928,Z928⟩,Z1583,Z2432,(R (R Z3232 u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u123 Z3242 123),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z939,Z3923,Z939,Z939⟩,Z1589,Z2437⟩,⟨⟨(R u71 Z311 71),Z3372,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1091 70),Z3999,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1822,Z2655⟩,⟨⟨Z583,Z3608,Z583,Z583⟩,⟨(R Z1294 u58 58),(R Z4068 u27 27),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2011,Z2771⟩,⟨⟨Z758,Z3806,Z758,Z758⟩,⟨Z1485,Z4145,Z1485,Z1485⟩,(R (R Z2325 u105 105) u125 125),Z2888⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3274,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z977,Z3939,Z977,Z977⟩,Z1634,Z2485⟩,⟨⟨(R u1 Z377 1),Z3418,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1126 7),Z4016,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1892,Z2678⟩,⟨⟨(R Z628 u69 69),Z3652,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1388,Z4085,Z1388,Z1388⟩,(R u57 Z2080 57),Z2794⟩,⟨⟨(R u1 Z798 1),Z3839,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1510,Z4161,Z1510,Z1510⟩,(R u106 Z2360 106),Z2910⟩⟩,⟨⟨⟨Z161,Z3298,Z161,Z161⟩,⟨Z1019,Z3961,Z1019,Z1019⟩,(R u65 Z1679 65),Z2554⟩,⟨⟨(R u106 Z460 106),Z3495,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨Z1168,(R Z4033 u27 27),Z1168,Z1168⟩,(R u70 Z1935 70),Z2713⟩,⟨⟨(R u70 Z667 70),Z3718,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1409,(R Z4103 u100 100),Z1409,Z1409⟩,(R (R Z2218 u105 105) u108 108),Z2820⟩,⟨⟨Z858,Z3877,Z858,Z858⟩,Z1530,Z2385,(R u123 Z3050 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3314,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1053 u69 69),Z3978,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1752,(R Z2615 u59 59)⟩,⟨⟨Z526,Z3546,Z526,Z526⟩,⟨Z1200,Z4050,Z1200,Z1200⟩,(R u7 Z1971 7),Z2753⟩,⟨⟨(R u7 Z706 7),Z3771,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1430,Z4129,Z1430,Z1430⟩,Z2280,Z2847⟩,⟨⟨Z895,Z3905,Z895,Z895⟩,Z1565,Z2413,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u123 Z3256 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z950,Z3927,Z950,Z950⟩,Z1612,(R u44 Z2448 44)⟩,⟨⟨Z315,Z3378,Z315,Z315⟩,⟨(R u70 Z1099 70),Z4003,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1863,Z2659⟩,⟨⟨(R Z601 u5 5),Z3615,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4072 u27 27),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2023,Z2781⟩,⟨⟨Z771,Z3817,Z771,Z771⟩,⟨Z1490,Z4149,Z1490,Z1490⟩,Z2331,Z2893⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3278,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z990,Z3945,Z990,Z990⟩,Z1638,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z399 65),Z3443,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1139 71),(R Z4020 u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1905,Z2686⟩,⟨⟨(R u6 Z635 6),Z3668,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1392,Z4089,Z1392,Z1392⟩,(R u106 Z2161 106),Z2803⟩,⟨⟨(R u1 Z806 1),Z3859,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1514,Z4165,Z1514,Z1514⟩,Z2365,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3302,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1028 u5 5),Z3966,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1705,(R Z2566 u58 58)⟩,⟨⟨Z474,Z3506,Z474,Z474⟩,⟨Z1178,Z4038,Z1178,Z1178⟩,(R u70 Z1944 70),(R Z2724 u61 61)⟩,⟨⟨(R u70 Z674 70),Z3733,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1415,(R Z4107 u100 100),Z1415,Z1415⟩,(R u44 Z2231 44),Z2829⟩,⟨⟨Z868,Z3881,Z868,Z868⟩,Z1534,Z2392,(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3319,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1063 6),Z3982,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1768,(R Z2620 u59 59)⟩,⟨⟨(R u44 Z543 44),Z3564,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1210,Z4055,Z1210,Z1210⟩,(R u7 Z1978 7),Z2757⟩,⟨⟨(R u71 Z721 71),Z3776,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1451 u61 61),Z4133,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2289,Z2858⟩,⟨⟨Z902,(R Z3909 u27 27),Z902,Z902⟩,Z1570,Z2419,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3266,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z956,Z3931,Z956,Z956⟩,Z1616,Z2465⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3385,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1105,Z4007,Z1105,Z1105⟩,(R Z1875 u5 5),Z2663⟩,⟨⟨Z612,Z3632,Z612,Z612⟩,⟨(R Z1321 u122 122),(R Z4076 u27 27),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2034,Z2785⟩,⟨⟨Z778,Z3826,Z778,Z778⟩,⟨Z1494,Z4153,Z1494,Z1494⟩,Z2339,Z2901⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3282,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z998,(R Z3950 u27 27),Z998,Z998⟩,(R u1 Z1647 1),(R u57 Z2502 57)⟩,⟨⟨Z424,Z3469,Z424,Z424⟩,⟨(R u71 Z1148 71),Z4025,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1915 6),(R Z2696 u100 100)⟩,⟨⟨(R u6 Z644 6),Z3684,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1400 u27 27),Z4094,(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z2808⟩,⟨⟨Z814,Z3863,Z814,Z814⟩,Z1519,Z2369,(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3306,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1035,Z3970,Z1035,Z1035⟩,(R u106 Z1724 106),Z2586⟩,⟨⟨Z503,Z3512,Z503,Z503⟩,⟨Z1187,Z4042,Z1187,Z1187⟩,(R u70 Z1950 70),Z2736⟩,⟨⟨Z682,Z3742,Z682,Z682⟩,⟨Z1419,(R Z4111 u100 100),Z1419,Z1419⟩,(R u44 Z2241 44),Z2836⟩,⟨⟨Z878,Z3885,Z878,Z878⟩,Z1544,Z2398,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3328,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1071 6),Z3989,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1795 u100 100),Z2647⟩,⟨⟨Z565,Z3582,Z565,Z565⟩,⟨(R u57 Z1225 57),Z4059,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1993 71),Z2761⟩,⟨⟨(R u71 Z729 71),Z3784,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1468,Z4137,Z1468,Z1468⟩,(R Z2301 u61 61),Z2863⟩,⟨⟨(R Z924 u27 27),Z3913,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1575,Z2424,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3270,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z972,Z3935,Z972,Z972⟩,Z1620,Z2476⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3412,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1118 7),Z4011,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1883,Z2667⟩,⟨⟨Z619,Z3642,Z619,Z619⟩,⟨(R Z1369 u89 89),Z4081,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R Z2060 u100 100),Z2790⟩,⟨⟨Z787,Z3830,Z787,Z787⟩,⟨Z1500,Z4157,Z1500,Z1500⟩,(R u106 Z2356 106),Z2906⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3292,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1002,(R Z3955 u100 100),Z1002,Z1002⟩,(R u1 Z1656 1),Z2511⟩,⟨⟨(R u106 Z451 106),Z3477,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u71 Z1155 71),Z4029,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1923 6),Z2700⟩,⟨⟨(R u6 Z651 6),Z3697,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1405,Z4098,Z1405,Z1405⟩,(R u44 Z2175 44),Z2815⟩,⟨⟨Z845,Z3873,Z845,Z845⟩,Z1525,Z2379,(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3310,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1043,Z3974,Z1043,Z1043⟩,(R Z1742 u100 100),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z510,Z3522,Z510,Z510⟩,⟨Z1193,Z4046,Z1193,Z1193⟩,(R u7 Z1962 7),(R Z2749 u113 113)⟩,⟨⟨(R u7 Z695 7),Z3757,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1424,Z4125,Z1424,Z1424⟩,(R u44 (R Z2249 u42 42) 44),Z2841⟩,⟨⟨Z886,Z3897,Z886,Z886⟩,Z1561,Z2409,(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3341,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1077 6),Z3995,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u44 Z1804 44),Z2651⟩,⟨⟨(R Z577 u108 108),Z3593,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1280,(R Z4063 u27 27),Z1280,Z1280⟩,(R u71 Z2000 71),Z2766⟩,⟨⟨Z745,Z3792,Z745,Z745⟩,⟨(R (R Z1479 u89 89) u125 125),Z4141,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2311,Z2881⟩,⟨⟨Z929,Z3919,Z929,Z929⟩,Z1584,Z2433,(R (R Z3233 u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u123 Z3243 123),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z945,Z3924,Z945,Z945⟩,Z1598,(R u44 Z2440 44)⟩,⟨⟨(R u71 Z312 71),Z3373,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1093 70),Z4000,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1852,Z2656⟩,⟨⟨Z590,Z3610,Z590,Z590⟩,⟨(R Z1295 u58 58),(R Z4069 u27 27),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2013,Z2776⟩,⟨⟨Z760,Z3810,Z760,Z760⟩,⟨Z1486,Z4146,Z1486,Z1486⟩,(R (R Z2327 u105 105) u125 125),Z2890⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3275,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z981,Z3941,Z981,Z981⟩,Z1635,(R Z2486 u108 108)⟩,⟨⟨(R u1 Z379 1),Z3424,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1127 7),(R Z4017 u27 27),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1895,Z2680⟩,⟨⟨(R Z630 u69 69),Z3654,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1389,Z4086,Z1389,Z1389⟩,(R u57 Z2081 57),Z2796⟩,⟨⟨(R u1 Z800 1),Z3840,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1511,Z4162,Z1511,Z1511⟩,(R u106 Z2361 106),Z2911⟩⟩,⟨⟨⟨Z163,Z3299,Z163,Z163⟩,⟨Z1022,Z3963,Z1022,Z1022⟩,(R (R Z1687 u105 105) u113 113),(R Z2562 u58 58)⟩,⟨⟨(R u106 Z463 106),Z3500,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨Z1170,Z4034,Z1170,Z1170⟩,(R u70 Z1938 70),Z2719⟩,⟨⟨(R u70 Z668 70),Z3719,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1412,(R Z4104 u100 100),Z1412,Z1412⟩,(R u44 Z2228 44),Z2821⟩,⟨⟨Z860,Z3878,Z860,Z860⟩,Z1531,Z2386,Z3052⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3315,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1056 u69 69),Z3979,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1754,(R Z2616 u59 59)⟩,⟨⟨Z527,Z3550,Z527,Z527⟩,⟨Z1202,(R Z4051 u100 100),Z1202,Z1202⟩,(R u7 Z1973 7),Z2754⟩,⟨⟨Z709,Z3773,Z709,Z709⟩,⟨Z1431,Z4130,Z1431,Z1431⟩,Z2281,Z2853⟩,⟨⟨Z896,Z3906,Z896,Z896⟩,Z1566,Z2415,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3261 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z951,Z3928,Z951,Z951⟩,Z1613,Z2459⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3380,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1100 70),Z4004,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1866,Z2660⟩,⟨⟨(R Z602 u5 5),Z3616,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4073 u27 27),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2025,Z2782⟩,⟨⟨Z772,Z3823,Z772,Z772⟩,⟨Z1491,Z4150,Z1491,Z1491⟩,Z2332,Z2896⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3279,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z992,Z3946,Z992,Z992⟩,Z1639,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z405 65),Z3445,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1142 71),Z4022,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1909 6),Z2688⟩,⟨⟨(R u6 Z638 6),Z3670,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1393,(R Z4090 u100 100),Z1393,Z1393⟩,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z2805⟩,⟨⟨(R u1 Z808 1),Z3860,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1516,Z4166,Z1516,Z1516⟩,(R u106 Z2366 106),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3303,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1031,Z3967,Z1031,Z1031⟩,(R Z1715 u42 42),(R Z2567 u58 58)⟩,⟨⟨Z481,Z3508,Z481,Z481⟩,⟨Z1181,Z4039,Z1181,Z1181⟩,(R u70 Z1946 70),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3735,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1416,(R Z4108 u100 100),Z1416,Z1416⟩,(R u44 Z2232 44),Z2833⟩,⟨⟨Z872,Z3882,Z872,Z872⟩,Z1537,Z2394,(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3320,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1065 6),Z3984,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1769,(R u123 Z2625 123)⟩,⟨⟨Z554,Z3566,Z554,Z554⟩,⟨Z1212,Z4056,Z1212,Z1212⟩,Z1979,Z2758⟩,⟨⟨(R u71 Z723 71),Z3778,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1453 u61 61),Z4134,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2297 u61 61),Z2859⟩,⟨⟨Z905,(R Z3910 u27 27),Z905,Z905⟩,Z1571,Z2420,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3267,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z962,Z3932,Z962,Z962⟩,Z1617,Z2470⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3386,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1110,Z4008,Z1110,Z1110⟩,Z1879,Z2664⟩,⟨⟨Z613,Z3633,Z613,Z613⟩,⟨(R u123 Z1355 123),Z4077,(R u123 Z1355 123),(R u123 Z1355 123)⟩,Z2045,Z2786⟩,⟨⟨Z781,Z3827,Z781,Z781⟩,⟨Z1496,Z4154,Z1496,Z1496⟩,Z2343,Z2902⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3283,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z999,Z3952,Z999,Z999⟩,(R u1 Z1649 1),(R u57 Z2503 57)⟩,⟨⟨Z433,Z3470,Z433,Z433⟩,⟨(R u71 Z1150 71),Z4026,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1918 6),(R Z2697 u100 100)⟩,⟨⟨(R u6 Z647 6),Z3689,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1402,Z4095,Z1402,Z1402⟩,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2811⟩,⟨⟨(R u65 Z824 65),Z3864,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1520,Z2371,(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3307,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1037,Z3971,Z1037,Z1037⟩,Z1725,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z504,Z3517,Z504,Z504⟩,⟨Z1189,Z4043,Z1189,Z1189⟩,(R u70 Z1951 70),Z2742⟩,⟨⟨Z686,Z3746,Z686,Z686⟩,⟨Z1420,(R Z4112 u100 100),Z1420,Z1420⟩,(R u44 Z2242 44),Z2838⟩,⟨⟨Z880,Z3886,Z880,Z880⟩,Z1549,Z2399,Z3158⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3333,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1073 6),Z3990,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1796 u100 100),Z2648⟩,⟨⟨Z574,Z3585,Z574,Z574⟩,⟨(R u57 Z1226 57),Z4060,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1994 71),Z2762⟩,⟨⟨(R u71 Z730 71),Z3786,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4138,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R Z2302 u61 61),Z2871⟩,⟨⟨Z925,Z3914,Z925,Z925⟩,Z1576,Z2429,Z3221⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3271,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z973,Z3936,Z973,Z973⟩,Z1621,(R Z2482 u108 108)⟩,⟨⟨Z368,Z3413,Z368,Z368⟩,⟨(R u7 Z1120 7),Z4013,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1884,Z2674⟩,⟨⟨Z622,Z3644,Z622,Z622⟩,⟨Z1375,Z4082,Z1375,Z1375⟩,(R Z2063 u100 100),Z2791⟩,⟨⟨Z789,Z3833,Z789,Z789⟩,⟨Z1502,Z4158,Z1502,Z1502⟩,Z2357,Z2907⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3293,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1003,(R Z3956 u100 100),Z1003,Z1003⟩,(R u1 Z1659 1),Z2541⟩,⟨⟨(R u106 Z454 106),Z3483,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u71 Z1156 71),Z4030,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1924 6),Z2701⟩,⟨⟨(R u6 Z653 6),Z3701,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1406,Z4099,Z1406,Z1406⟩,Z2181,Z2817⟩,⟨⟨Z847,Z3874,Z847,Z847⟩,Z1526,Z2382,(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3311,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1045,Z3975,Z1045,Z1045⟩,Z1746,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z516,Z3524,Z516,Z516⟩,⟨Z1194,Z4047,Z1194,Z1194⟩,(R u7 Z1965 7),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z700 7),Z3762,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1425,Z4126,Z1425,Z1425⟩,Z2276,Z2844⟩,⟨⟨Z889,Z3899,Z889,Z889⟩,Z1562,Z2410,(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3352,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1079,Z3996,Z1079,Z1079⟩,Z1806,Z2652⟩,⟨⟨(R Z578 u108 108),Z3595,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R Z1291 u58 58),(R Z4064 u27 27),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2003 71),Z2767⟩,⟨⟨Z749,Z3801,Z749,Z749⟩,⟨(R (R Z1480 u89 89) u125 125),Z4142,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2317,Z2884⟩,⟨⟨Z931,Z3920,Z931,Z931⟩,Z1585,Z2434,(R (R Z3234 u59 59) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469208 ok2469208)
