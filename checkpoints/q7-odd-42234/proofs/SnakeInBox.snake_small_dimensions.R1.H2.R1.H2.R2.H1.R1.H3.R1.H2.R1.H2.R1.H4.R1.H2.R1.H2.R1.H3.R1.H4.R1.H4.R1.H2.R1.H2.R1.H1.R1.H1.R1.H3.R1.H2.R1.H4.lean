import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2437894 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 2072757) (lf 155655) (lf 155655)) (node (lf 8412526040113757855876) (lf 1917061) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216705591) (lf 6510321741)) (node (node (lf 1302663) (lf 1157564759124345024) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 16107315312) (lf 1417261) (lf 1417261)) (lf 13624713411) (lf 9445746397715736690848)) (node (node (lf 88520954929301) (lf 3211569) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691405331) (lf 139650460008506) (lf 3691405331) (lf 3691405331)) (lf 120410416455883) (lf 62129453998121)) (node (node (lf 6375858207) (lf 3424615) (lf 6375858207) (lf 6375858207)) (lf 864792845495992488) (lf 8265082710607389065360) (lf 132507192090799))) (node (node (node (lf 73733) (lf 8523849851) (lf 73733) (lf 73733)) (node (lf 8486285992611741450374) (lf 12214919222) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 105015911309487) (lf 1826911)) (node (node (lf 1543675923) (lf 3514795) (lf 1543675923) (lf 1543675923)) (node (lf 15906250925) (lf 131951596797976) (lf 15906250925) (lf 15906250925)) (lf 1026930679425286276) (lf 13134568226422339960868)) (node (node (lf 1269787) (lf 3440955) (lf 1269787) (lf 1269787)) (node (lf 12685058213) (lf 138551887888456) (lf 12685058213) (lf 12685058213)) (lf 6241787981) (lf 1080992018976014504)) (node (node (lf 87045020344130017658339344) (lf 3506547) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 104466222637210) (lf 1531274456747098132) (lf 9372026984762365821102))) (node (node (node (lf 1122313) (lf 16980484317) (lf 1122313) (lf 1122313)) (node (lf 128104984289447) (lf 1917063) (lf 128104984289447) (lf 128104984289447)) (lf 96716463925156082222497824) (lf 140202833862863)) (node (node (lf 86321931657363) (lf 3326223) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 100067638165556) (lf 11879702695) (lf 11879702695)) (lf 1646665) (lf 61029808136231)) (node (node (lf 981886983952629915) (lf 3375433) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 104465954168982) (lf 15705342052) (lf 104465954168982) (lf 104465954168982)) (lf 1695823) (lf 13429734148748914294828)) (node (node (lf 2885984291) (lf 3441023) (lf 2885984291) (lf 2885984291)) (lf 68723570810925) (lf 729113) (lf 132507192074449))) (node (node (node (lf 1286277) (lf 140754603065534) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034107016) (lf 12483436602) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728441) (lf 12986944727638820388896)) (node (node (lf 10671562903) (lf 3277089) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783085) (lf 123157516910646) (lf 106114751783085) (lf 106114751783085)) (lf 128107132035269) (lf 7047274597)) (node (node (lf 14832345243) (lf 3490139) (lf 14832345243) (lf 14832345243)) (lf 3825639449) (lf 16040845519) (lf 9298240007368016167084)) (node (node (lf 55528894308389) (lf 12214255621) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472877) (lf 122610379350219) (lf 8892402629997261095088)))) (node (node (node (node (lf 9518817198302440767492) (lf 974951) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 16912523388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216672799) (lf 8389369933)) (node (node (lf 1695903) (lf 3162371) (lf 1695903) (lf 1695903)) (node (lf 7315234859) (lf 17046839422) (lf 7315234859) (lf 7315234859)) (lf 6778560579) (lf 6778806307)) (node (node (lf 101715631349911) (lf 3424565) (lf 101715631349911) (lf 101715631349911)) (node (lf 1482805) (lf 125357211287616) (lf 1482805) (lf 1482805)) (lf 129207314784459) (lf 128108608659625)) (node (node (lf 14966595743) (lf 3342701) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 745555) (lf 140203907735759))) (node (node (node (lf 1122437) (lf 8523833403) (lf 1122437) (lf 1122437)) (node (lf 26940786663461) (lf 12886007872) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866527) (lf 69825498701855)) (node (node (lf 5570256915) (lf 3227913) (lf 5570256915) (lf 5570256915)) (node (lf 8707709976289488486564) (lf 100066832859176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12027628456416746422278) (lf 15638241445)) (node (node (lf 87421711769747) (lf 3350935) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339772796967) (lf 126458467762266) (lf 31339772796967) (lf 31339772796967)) (lf 7315628109) (lf 131407411765419)) (node (node (lf 123705863954585) (lf 3187075) (lf 123705863954585) (lf 123705863954585)) (lf 1548349) (lf 14564253847) (lf 62129856946281))) (node (node (node (lf 7379382255801213173892) (lf 1153060608667254972) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222821) (lf 16912539772) (lf 101716705222821) (lf 101716705222821)) (lf 11806208974138999439392) (lf 14967070879)) (node (node (lf 702645114753925252) (lf 3211543) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819226795) (lf 119858847760436) (lf 12819226795) (lf 12819226795)) (lf 57729259970569) (lf 108203214782563847118569510)) (node (node (lf 1946378261) (lf 3195211) (lf 1946378261) (lf 1946378261)) (node (lf 1515577) (lf 15705358438) (lf 1515577) (lf 1515577)) (lf 7449731147) (lf 132507057873069)) (node (node (lf 6644097059) (lf 57349) (lf 6644097059) (lf 6644097059)) (lf 106115557187765) (lf 5973286937) (lf 141303419347177))) (node (node (node (lf 1679517) (lf 140203706269886) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 13422960712) (lf 129204361732267) (lf 129204361732267)) (lf 141300197695649) (lf 141302345490641)) (node (node (lf 12282159251) (lf 3309861) (lf 12282159251) (lf 12282159251)) (node (lf 132504104607919) (lf 131953610063926) (lf 132504104607919) (lf 132504104607919)) (lf 8560262142083443769540) (lf 62129454243913)) (node (node (lf 12684861589) (lf 3375457) (lf 12684861589) (lf 12684861589)) (lf 3825541145) (lf 101553310987325458780586000) (lf 1957999)) (node (node (lf 95119098552483) (lf 12885991488) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401697948) (lf 122060556427466) (lf 1007735)))) (node (node (node (node (lf 1204359) (lf 7986798647) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 1187975) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405487) (lf 123709890977949)) (node (node (lf 270353) (lf 3227907) (lf 270353) (lf 270353)) (node (lf 7315234853) (lf 102264782405656) (lf 7315234853) (lf 7315234853)) (lf 6778626117) (lf 59930430972003)) (node (node (lf 119307280490633) (lf 3359031) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339638464533) (lf 138551351017536) (lf 31339638464533) (lf 31339638464533)) (lf 129207314768067) (lf 132506789388489)) (node (node (lf 12819095703) (lf 3408241) (lf 12819095703) (lf 12819095703)) (lf 94905178124558541550600218) (lf 6107586579) (lf 131407411994799))) (node (node (node (lf 73735) (lf 1711436586065690684) (lf 73735) (lf 73735)) (node (lf 57727649128457) (lf 14630838362) (lf 57727649128457) (lf 57727649128457)) (lf 9371810785588751548590) (lf 12913288357932668928030)) (node (node (lf 10403111059) (lf 3260685) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 119858042454056) (lf 4228259887) (lf 4228259887)) (lf 13893181639) (lf 130307497435301)) (node (node (lf 120407060603027) (lf 3473729) (lf 120407060603027) (lf 120407060603027)) (node (lf 93696104730989123407855638) (lf 139652607492186) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906480331) (lf 129758144315562)) (node (node (lf 123708011454621) (lf 3416479) (lf 123708011454621) (lf 123708011454621)) (lf 33539064504349) (lf 14497136790) (lf 13577312605488510992432))) (node (node (node (lf 630801) (lf 14093884496544902398014) (lf 630801) (lf 630801)) (node (lf 128105521160357) (lf 10201735192) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744829) (lf 17114587295)) (node (node (lf 1237015) (lf 3490073) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 15704948788) (lf 16040583343) (lf 16040583343)) (lf 114912455614661) (lf 130857454854342)) (node (node (lf 4093911069) (lf 3391829) (lf 4093911069) (lf 4093911069)) (node (lf 4362543159) (lf 16108044400) (lf 4362543159) (lf 4362543159)) (lf 14027448519) (lf 139104127639757)) (node (node (lf 11476983971) (lf 1089553) (lf 11476983971) (lf 11476983971)) (lf 103916399665325) (lf 123709622395033) (lf 141303419347121))) (node (node (node (lf 385041) (lf 141304358904033) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 15033573472) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595480224) (lf 123709890961569)) (node (node (lf 48929945346069) (lf 3424553) (lf 48929945346069) (lf 48929945346069)) (node (lf 132504104607913) (lf 109963645616186) (lf 132504104607913) (lf 132504104607913)) (lf 8560262142083443769480) (lf 57731273269289)) (node (node (lf 1302559) (lf 3514795) (lf 1302559) (lf 1302559)) (lf 101717107974297) (lf 132505178595533) (lf 69826572574799)) (node (node (lf 125906229436579) (lf 14630821978) (lf 125906229436579) (lf 125906229436579)) (lf 1564735) (lf 122060489179290) (lf 1007715)))) (node (node (node (node (lf 1597587) (lf 7919697976) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 11275395112) (lf 127005338427555) (lf 127005338427555)) (lf 106115691372703) (lf 139103322218653)) (node (node (lf 1319057) (lf 3350935) (lf 1319057) (lf 1319057)) (node (lf 12684992683) (lf 123155503644696) (lf 12684992683) (lf 12684992683)) (lf 125907840311491) (lf 57731139018789)) (node (node (lf 7969822190145161576596) (lf 3522871) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464594523139899412) (lf 125357748158536) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1679437) (lf 1080992019110461640)) (node (node (lf 1318945) (lf 3359091) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 6241804309) (lf 140203773452463))) (node (node (node (lf 1122439) (lf 17249050861) (lf 1122439) (lf 1122439)) (node (lf 101716168335525) (lf 15301927012) (lf 101716168335525) (lf 101716168335525)) (lf 9371806279240076607646) (lf 123710025195679)) (node (node (lf 3556941843) (lf 3211535) (lf 3556941843) (lf 3556941843)) (node (lf 4228243495) (lf 15704850472) (lf 4228243495) (lf 4228243495)) (lf 127007486173379) (lf 61029942616163)) (node (node (lf 120409073901723) (lf 3342661) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091751) (lf 131956428636256) (lf 105015777091751) (lf 105015777091751)) (lf 14832738501) (lf 68727060930637)) (node (node (lf 8265006124671624773776) (lf 3539325) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738221977645) (lf 6510288969) (lf 141303419363565))) (node (node (node (lf 9887797121271134814212) (lf 141304358887615) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123428) (lf 12080783412) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744817) (lf 12986944728738600517712)) (node (node (lf 87421443301523) (lf 3244315) (lf 87421443301523) (lf 87421443301523)) (node (lf 62126769446953) (lf 102266795671606) (lf 62126769446953) (lf 62126769446953)) (lf 128107132035271) (lf 1071984270166769830)) (node (node (lf 6241624093) (lf 3539285) (lf 6241624093) (lf 6241624093)) (node (lf 35737953542169) (lf 139654083887216) (lf 35737953542169) (lf 35737953542169)) (lf 14966972619) (lf 132507057823917)) (node (node (lf 55528088969251) (lf 11274616837) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021021) (lf 52232909905947) (lf 132506789224625))) (node (node (node (lf 9961593105864873607174) (lf 141304224686273) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 837765199746654370) (lf 15436226662) (lf 837765199746654370) (lf 837765199746654370)) (lf 4765294659) (lf 9445746397716005191888)) (node (node (lf 84628054252200188107210772) (lf 3244331) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3691421747) (lf 126456320278586) (lf 3691421747) (lf 3691421747)) (lf 50032947060803) (lf 7047258185)) (node (node (lf 2080595991) (lf 3457381) (lf 2080595991) (lf 2080595991)) (lf 106115288703145) (lf 123709085556937) (lf 13503521126143398363182)) (node (node (lf 6641602578041397330052) (lf 15301910628) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823350956091) (lf 53332555816989) (lf 811059))))) (node (node (node (node (node (lf 286727) (lf 1876149) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 16107044869) (lf 1368103) (lf 1368103)) (lf 69823216705583) (lf 8389402717)) (node (node (lf 1433735) (lf 1157564759124213952) (lf 1433735) (lf 1433735)) (node (lf 3288703019) (lf 16912449553) (lf 3288703019) (lf 3288703019)) (lf 13624729795) (lf 9445746396616225063072)) (node (node (lf 84122774184073) (lf 3277107) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959840803) (lf 109964048269376) (lf 3959840803) (lf 3959840803)) (lf 129206509478091) (lf 7047028777)) (node (node (lf 10805829787) (lf 3457383) (lf 10805829787) (lf 10805829787)) (lf 864792845495992472) (lf 8855378520966094717072) (lf 140203907735783))) (node (node (node (lf 172037) (lf 8389615707) (lf 172037) (lf 172037)) (node (lf 8486322024707362447494) (lf 12482723847) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 105015911309471) (lf 53332690034767)) (node (node (lf 1812111379) (lf 3547567) (lf 1812111379) (lf 1812111379)) (node (lf 12684992677) (lf 138548666662936) (lf 12684992677) (lf 12684992677)) (lf 1026932878448541828) (lf 15906709733)) (node (node (lf 50031738724379) (lf 3277117) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148056213) (lf 139651399532616) (lf 12148056213) (lf 12148056213)) (lf 7315529805) (lf 131407546245323)) (node (node (lf 87046200935750735069642768) (lf 3539315) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 855787295844155546) (lf 1531272257321074708) (lf 9372026984762097385646))) (node (node (node (lf 79791760605864921497911300) (lf 16980484285) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335497) (lf 16107044871) (lf 101716168335497) (lf 101716168335497)) (lf 11806208975238779568176) (lf 140202833862815)) (node (node (lf 99516071190675) (lf 3490067) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 102266661453876) (lf 12819243183) (lf 12819243183)) (lf 44535120453701) (lf 108203214782563847118798918)) (node (node (lf 981886983952621714) (lf 3408201) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101167352037526) (lf 131956697071716) (lf 101167352037526) (lf 101167352037526)) (lf 5436465223) (lf 132507057873125)) (node (node (lf 3422855203) (lf 3473791) (lf 3422855203) (lf 3422855203)) (lf 68723570810909) (lf 6510288969) (lf 132507192074417))) (node (node (node (lf 1417349) (lf 140754602934462) (lf 1417349) (lf 1417349)) (node (lf 1400875) (lf 12885426193) (lf 1400875) (lf 1400875)) (lf 106115557105825) (lf 123710025212121)) (node (node (lf 12282175639) (lf 3178789) (lf 12282175639) (lf 12282175639)) (node (lf 132503030849709) (lf 125356540198966) (lf 132503030849709) (lf 132503030849709)) (lf 128107668906181) (lf 57731273498697)) (node (node (lf 10805813397) (lf 3277151) (lf 10805813397) (lf 10805813397)) (lf 35737953443865) (lf 8781650092566125297862) (lf 8855504637150434525356)) (node (node (lf 55528894341157) (lf 12214902838) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472861) (lf 122610379350171) (lf 9445818464107209818288)))) (node (node (node (node (lf 1204357) (lf 974903) (lf 1204357) (lf 1204357)) (node (lf 96218610196643) (lf 17046683653) (lf 96218610196643) (lf 96218610196643)) (lf 96111964126363120197550110) (lf 8389369885)) (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 92369177608216) (lf 3288703013) (lf 3288703013)) (lf 5167980613) (lf 6913024067)) (node (node (lf 101715094462601) (lf 3473717) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339638579237) (lf 126456722931776) (lf 31339638579237) (lf 31339638579237)) (lf 120410416439491) (lf 132506789404873)) (node (node (lf 10671579287) (lf 3285391) (lf 10671579287) (lf 10671579287)) (lf 34638576115739) (lf 680003) (lf 140203907735727))) (node (node (node (lf 1220741) (lf 8255135803) (lf 1220741) (lf 1220741)) (node (lf 31339370061863) (lf 13422362631) (lf 31339370061863) (lf 31339370061863)) (lf 140200551833775) (lf 69825364451407)) (node (node (lf 82814444134824463330082835) (lf 3178765) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433647) (lf 102265856147496) (lf 1433647) (lf 1433647)) (lf 113812943986883) (lf 128108474179749)) (node (node (lf 102815008792731) (lf 3375425) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638441930791) (lf 15705260122) (lf 34638441930791) (lf 34638441930791)) (lf 14027432139) (lf 130857723322570)) (node (node (lf 123708011454623) (lf 3219847) (lf 123708011454623) (lf 123708011454623)) (lf 35738222026805) (lf 14966907031) (lf 62129856913489))) (node (node (node (lf 7379454313395251101828) (lf 2089087) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121808009) (lf 17046683655) (lf 97318121808009) (lf 97318121808009)) (lf 106115691421881) (lf 140202699612367)) (node (node (lf 810731505810817156) (lf 3227927) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16040452267) (lf 123157382692916) (lf 16040452267) (lf 16040452267)) (lf 99135754527527676485877828) (lf 108203214782563297027211302)) (node (node (lf 4093878299) (lf 3178833) (lf 4093878299) (lf 4093878299)) (node (lf 35737953558581) (lf 131956831289446) (lf 35737953558581) (lf 35737953558581)) (lf 6375989319) (lf 139104127639781)) (node (node (lf 6644129827) (lf 1089543) (lf 6644129827) (lf 6644129827)) (lf 106115557187757) (lf 15101272265) (lf 132507057856721))) (node (node (node (lf 1679533) (lf 141304359002353) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 14630469649) (lf 102815948431523) (lf 102815948431523)) (lf 7121298999747529801888) (lf 123710025113761)) (node (node (lf 12282224791) (lf 3162407) (lf 12282224791) (lf 12282224791)) (node (lf 106114751766697) (lf 138550679928886) (lf 106114751766697) (lf 106114751766697)) (lf 7969930299079227113608) (lf 62129454243881)) (node (node (lf 14832345237) (lf 3408225) (lf 14832345237) (lf 14832345237)) (lf 94298575369917379513745432) (lf 101553901283135817486237712) (lf 69826572574823)) (node (node (lf 99517145063587) (lf 13422362629) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401632412) (lf 999920078253801626) (lf 974947)))) (node (node (node (node (lf 1335431) (lf 7986683961) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 10200743943) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405471) (lf 139103053766861)) (node (node (lf 401425) (lf 3260675) (lf 401425) (lf 401425)) (node (lf 7315365933) (lf 105563317338136) (lf 7315365933) (lf 7315365933)) (lf 97926681079912863791333380) (lf 59930162520133)) (node (node (lf 119309428007061) (lf 3408183) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464596172608782372) (lf 139650862661696) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 981897982156300482) (lf 132506789388457)) (node (node (lf 14966579351) (lf 3441009) (lf 14966579351) (lf 14966579351)) (lf 94905178115550791936065562) (lf 5973368901) (lf 140203773485263))) (node (node (node (lf 188423) (lf 1711436586065559612) (lf 188423) (lf 188423)) (node (lf 89462576903014139050622984) (lf 15033171975) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9371810785588751548574) (lf 15101321435)) (node (node (lf 84672462880915) (lf 3293453) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449485359) (lf 123156577386536) (lf 7449485359) (lf 7449485359)) (lf 127007486189767) (lf 15369543845)) (node (node (lf 120409073885339) (lf 3522881) (lf 120409073885339) (lf 120409073885339)) (node (lf 93696104703966975552176150) (lf 125359358771296) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 14027432133) (lf 130857655943338)) (node (node (lf 123708011454617) (lf 3441021) (lf 123708011454617) (lf 123708011454617)) (lf 68723570860085) (lf 122060287819926) (lf 13577312605488242360368))) (node (node (node (lf 368669) (lf 14093884496544365527102) (lf 368669) (lf 368669)) (node (lf 128105521225897) (lf 11274616849) (lf 128105521225897) (lf 128105521225897)) (lf 106115691389105) (lf 1843297)) (node (node (lf 30238247673875) (lf 3522841) (lf 30238247673875) (lf 30238247673875)) (node (lf 8781505959783715651750) (lf 131953475846196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502125765) (lf 130857454854310)) (node (node (lf 6241394717) (lf 3424597) (lf 6241394717) (lf 6241394717)) (node (lf 3825655849) (lf 16913350780) (lf 3825655849) (lf 3825655849)) (lf 14966989007) (lf 139104127639725)) (node (node (lf 93469629776035) (lf 1187973) (lf 93469629776035) (lf 93469629776035)) (lf 103916399665309) (lf 123159866572952) (lf 132507057660081))) (node (node (node (lf 647185) (lf 141304358904001) (lf 647185) (lf 647185)) (node (lf 129204361715875) (lf 15301640209) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933327044768) (lf 141302345474257)) (node (node (lf 48930482233367) (lf 3457321) (lf 48930482233367) (lf 48930482233367)) (node (lf 7084346957107568115856) (lf 119859250413626) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262142083443753096) (lf 7584161893)) (node (node (lf 2214846491) (lf 3375461) (lf 2214846491) (lf 2214846491)) (lf 106115288719529) (lf 123709085573321) (lf 69826572574767)) (node (node (lf 99517413531813) (lf 15033171973) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244535) (lf 1810525) (lf 1007699)))) (node (node (node (node (lf 1597603) (lf 7919566904) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 12080021511) (lf 127005875298467) (lf 127005875298467)) (lf 140200686117047) (lf 1008927827197264028)) (node (node (lf 1450129) (lf 3416479) (lf 1450129) (lf 1450129)) (node (lf 15906218155) (lf 125354526933016) (lf 15906218155) (lf 15906218155)) (lf 125907840344261) (lf 13134568226422340206660)) (node (node (lf 7969822186296669536392) (lf 3178809) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12685090997) (lf 126457259802696) (lf 12685090997) (lf 12685090997)) (lf 5167996997) (lf 1080992019110461608)) (node (node (lf 53330676293663) (lf 3391859) (lf 53330676293663) (lf 53330676293663)) (lf 103916399583387) (lf 6241853509) (lf 9372026984762366017742))) (node (node (node (lf 1237127) (lf 17249050845) (lf 1237127) (lf 1237127)) (node (lf 92919941079177) (lf 15435874311) (lf 92919941079177) (lf 92919941079177)) (lf 1581121) (lf 15101321423)) (node (node (lf 3556974613) (lf 3244303) (lf 3556974613) (lf 3556974613)) (node (lf 7449468967) (lf 131952670539816) (lf 7449468967) (lf 7449468967)) (lf 15503777987) (lf 57731273482279)) (node (node (lf 120409073868947) (lf 3211591) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015777091735) (lf 138553498501216) (lf 105015777091735) (lf 105015777091735)) (lf 15906480325) (lf 68727060930605)) (node (node (lf 8265006124671624741008) (lf 3359103) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723839311925) (lf 794713) (lf 132507192107217))) (node (node (node (lf 1286289) (lf 141304358756543) (lf 1286289) (lf 1286289)) (node (lf 8560081976655523119240) (lf 12214255633) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744801) (lf 12986944728738600517664)) (node (node (lf 100615582834835) (lf 3277083) (lf 100615582834835) (lf 100615582834835)) (node (lf 91880723694654925561987088) (lf 105565330604086) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 114912455614601) (lf 130857387475110)) (node (node (lf 10805813403) (lf 3359067) (lf 10805813403) (lf 10805813403)) (node (lf 4362543157) (lf 139654889193596) (lf 4362543157) (lf 4362543157)) (lf 16040714443) (lf 139104396091597)) (node (node (lf 55528894275619) (lf 11275378728) (lf 55528894275619) (lf 55528894275619)) (lf 106115557138605) (lf 104576584825608357357961290) (lf 141303419117745))) (node (node (node (lf 1302673) (lf 141304224555201) (lf 1302673) (lf 1302673)) (node (lf 1053937981860438178) (lf 1916945) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033730115) (lf 8302034753247350751392)) (node (node (lf 84628054252196339615170568) (lf 3260715) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3959857203) (lf 15704997946) (lf 3959857203) (lf 3959857203)) (lf 50033081278531) (lf 7047258153)) (node (node (lf 4228112411) (lf 3506533) (lf 4228112411) (lf 4228112411)) (lf 106115288703129) (lf 132505178579145) (lf 132507192090855)) (node (node (lf 8412490009117514285188) (lf 15435874309) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356211743) (lf 8389369947) (lf 679987))))) (node (node (node (node (node (lf 286739) (lf 16913301684) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 16107217008) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705567) (lf 6510321693)) (node (node (lf 1695879) (lf 1157564758318907584) (lf 1695879) (lf 1695879)) (node (lf 3020251173) (lf 16912621692) (lf 3020251173) (lf 3020251173)) (lf 111063963566275) (lf 6913040483)) (node (node (lf 101715094462613) (lf 3375413) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840787) (lf 119859653066816) (lf 3959840787) (lf 3959840787)) (lf 120410282221763) (lf 132506789404901)) (node (node (lf 10805829783) (lf 3539303) (lf 10805829783) (lf 10805829783)) (lf 833265998702641304) (lf 8855446076609906966672) (lf 132507192058063))) (node (node (node (lf 303109) (lf 8389615675) (lf 303109) (lf 303109)) (node (lf 8486322024707295297670) (lf 12483354682) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551866551) (lf 69825498701915)) (node (node (lf 3422724115) (lf 3383707) (lf 3422724115) (lf 3422724115)) (node (lf 15906218149) (lf 139648178307096) (lf 15906218149) (lf 15906218149)) (lf 1026932878649892996) (lf 130307766132933)) (node (node (lf 50031738707987) (lf 3277119) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 123159932829786) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241755205) (lf 131407546245291)) (node (node (lf 123705863954589) (lf 3252619) (lf 123705863954589) (lf 123705863954589)) (lf 103366643761306) (lf 1531274456344330260) (lf 9372022478413690945710))) (node (node (node (lf 110512261243017) (lf 16980353213) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160359) (lf 16107233392) (lf 128105521160359) (lf 128105521160359)) (lf 11806208975238779568160) (lf 14967070927)) (node (node (lf 99516339626131) (lf 3277077) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 105565196386356) (lf 16040468655) (lf 16040468655)) (lf 48933703852103) (lf 108203214782563847118798886)) (node (node (lf 1286173) (lf 3457353) (lf 1286173) (lf 1286173)) (node (lf 855785096552431766) (lf 138553766936676) (lf 855785096552431766) (lf 855785096552431766)) (lf 6376005711) (lf 139104396091627)) (node (node (lf 6644080675) (lf 3506559) (lf 6644080675) (lf 6644080675)) (lf 95507501207548606221221916) (lf 53332287234073) (lf 141303419363537))) (node (node (node (lf 1679493) (lf 1153061708313116862) (lf 1679493) (lf 1679493)) (node (lf 1342097980676988962) (lf 12886089792) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 141300197728433) (lf 141302345490653)) (node (node (lf 100615985488019) (lf 3195173) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751783081) (lf 126456051843126) (lf 106114751783081) (lf 106114751783081)) (lf 128106595131529) (lf 57731273498665)) (node (node (lf 12684894365) (lf 3318163) (lf 12684894365) (lf 12684894365)) (lf 4362543145) (lf 1712209) (lf 9298226494919463764140)) (node (node (lf 88253503491431971867082756) (lf 12482723845) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7084401006900703232156) (lf 121510733373595) (lf 9445818464106941382832)))) (node (node (node (node (lf 1335429) (lf 8523800679) (lf 1335429) (lf 1335429)) (node (lf 100616656707747) (lf 17046741118) (lf 100616656707747) (lf 100616656707747)) (lf 96114251527134608588390430) (lf 123709890977997)) (node (node (lf 927837191354318982) (lf 3195139) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315267629) (lf 98966247473176) (lf 7315267629) (lf 7315267629)) (lf 55530505183301) (lf 6913024035)) (node (node (lf 119309428007063) (lf 3506485) (lf 119309428007063) (lf 119309428007063)) (node (lf 33538661834773) (lf 15705047104) (lf 33538661834773) (lf 33538661834773)) (lf 129206509461699) (lf 132506789404841)) (node (node (lf 12819095707) (lf 3309935) (lf 12819095707) (lf 12819095707)) (lf 94905178124558541550665770) (lf 679955) (lf 140203773485287))) (node (node (node (lf 1351813) (lf 2072701) (lf 1351813) (lf 1351813)) (node (lf 57727649128487) (lf 13422878792) (lf 57727649128487) (lf 57727649128487)) (lf 140200551833759) (lf 69825364451359)) (node (node (lf 10134659219) (lf 3195149) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 105564391079976) (lf 3288719403) (lf 3288719403)) (lf 13490512067) (lf 15906676933)) (node (node (lf 120407194837147) (lf 3408193) (lf 120407194837147) (lf 120407194837147)) (node (lf 30239992635415) (lf 131956025983066) (lf 30239992635415) (lf 30239992635415)) (lf 13758980293) (lf 130857723322538)) (node (node (lf 106113677893785) (lf 3375485) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311931) (lf 14899937478) (lf 62129722695729))) (node (node (node (lf 237585) (lf 14093884496544902529118) (lf 237585) (lf 237585)) (node (lf 128104984289445) (lf 17046757502) (lf 128104984289445) (lf 128104984289445)) (lf 106115691421873) (lf 140202699612319)) (node (node (lf 810733704834072708) (lf 3408153) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819226791) (lf 125356405981236) (lf 12819226791) (lf 12819226791)) (lf 99135754527527676485877768) (lf 131407277777095)) (node (node (lf 6241361947) (lf 3342673) (lf 6241361947) (lf 6241361947)) (node (lf 31339772813337) (lf 138553901154406) (lf 31339772813337) (lf 31339772813337)) (lf 7449862223) (lf 130307900350669)) (node (node (lf 11208532131) (lf 1106053) (lf 11208532131) (lf 11208532131)) (lf 106115557187741) (lf 15101272217) (lf 132507057856689))) (node (node (node (lf 918828892453732484) (lf 141304359002337) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204227498147) (lf 14630920282) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595545776) (lf 141302345490593)) (node (node (lf 6715326495144419672198) (lf 3227943) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030833321) (lf 139650191573046) (lf 132503030833321) (lf 132503030833321)) (lf 8560226109437932765320) (lf 7047274569)) (node (node (lf 14832607389) (lf 3440993) (lf 14832607389) (lf 14832607389)) (lf 106115288719541) (lf 114912858317001) (lf 62129856897103)) (node (node (lf 125905424130211) (lf 13422862408) (lf 125905424130211) (lf 125905424130211)) (lf 9298010295745849426076) (lf 122060556427418) (lf 974931)))) (node (node (node (node (lf 1597575) (lf 7047159865) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 10201653272) (lf 127005875314855) (lf 127005875314855)) (lf 140200686117051) (lf 139103053766813)) (node (node (lf 663569) (lf 3293443) (lf 663569) (lf 663569)) (node (lf 11879686315) (lf 109961363914776) (lf 11879686315) (lf 11879686315)) (lf 112713432342723) (lf 59930162520101)) (node (node (lf 6789122479188201341064) (lf 3424567) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464596172608782356) (lf 119860189937736) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1053955576194228418) (lf 128108474212521)) (node (node (lf 14966841503) (lf 3457393) (lf 14966841503) (lf 14966841503)) (lf 94905178124557991190806554) (lf 5973368853) (lf 140203773485231))) (node (node (node (lf 319495) (lf 14020088513050138345532) (lf 319495) (lf 319495)) (node (lf 89464347826477860678582280) (lf 15033491552) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9371810785588751483038) (lf 123710025195727)) (node (node (lf 1220629) (lf 3326221) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 125355600674856) (lf 4228243499) (lf 4228243499)) (lf 15503794375) (lf 1062977070777794724)) (node (node (lf 102815008776339) (lf 3547567) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104730989123407757334) (lf 126458870415456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14832771277) (lf 1941613)) (node (node (lf 7084274890716363292816) (lf 3473789) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570860077) (lf 14899789974) (lf 13577312604388730732592))) (node (node (node (lf 630813) (lf 14093884494345342271550) (lf 630813) (lf 630813)) (node (lf 128104984289417) (lf 11275477032) (lf 128104984289417) (lf 128104984289417)) (lf 141300197744825) (lf 53332690051153)) (node (node (lf 10256524826167014998022) (lf 3162395) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1450033) (lf 138550545711156) (lf 1450033) (lf 1450033)) (lf 128106595147973) (lf 1071984270166769830)) (node (node (lf 4093878293) (lf 3473749) (lf 4093878293) (lf 4093878293)) (node (lf 3825655833) (lf 17047568510) (lf 3825655833) (lf 3825655833)) (lf 16040730831) (lf 139104396091621)) (node (node (lf 1351717) (lf 10200743941) (lf 1351717) (lf 1351717)) (lf 139100906021045) (lf 1794139) (lf 141303419314385))) (node (node (node (lf 253959) (lf 141304358772929) (lf 253959) (lf 253959)) (node (lf 129205167055019) (lf 15302008932) (lf 129205167055019) (lf 129205167055019)) (lf 9445602263833815416992) (lf 123709890896033)) (node (node (lf 31338296188949) (lf 3162411) (lf 31338296188949) (lf 31338296188949)) (node (lf 8855234388183685070992) (lf 123157785346106) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1663051) (lf 62129454227529)) (node (node (lf 4228128799) (lf 3391845) (lf 4228128799) (lf 4228128799)) (lf 106115288719513) (lf 132505178595529) (lf 69826438291535)) (node (node (lf 125905692598437) (lf 15033475168) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244527) (lf 6510321755) (lf 1007667)))) (node (node (node (node (lf 873787397950718084) (lf 64878166081592) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875364007) (lf 12080701492) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117039) (lf 1135028616763637916)) (node (node (lf 1712273) (lf 3449251) (lf 1712273) (lf 1712273)) (node (lf 11879686309) (lf 126454038577176) (lf 11879686309) (lf 11879686309)) (lf 918844288368394372) (lf 13134568226422340206628)) (node (node (lf 7969822190145161576584) (lf 3359035) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416622757) (lf 15705112648) (lf 12416622757) (lf 12416622757)) (lf 7315497035) (lf 1049465172316979368)) (node (node (lf 35736342732825) (lf 3424627) (lf 35736342732825) (lf 35736342732825)) (lf 105015911211163) (lf 6241853461) (lf 9372026984762366017710))) (node (node (node (lf 1368199) (lf 17249050813) (lf 1368199) (lf 1368199)) (node (lf 128104447402149) (lf 15436144742) (lf 128104447402149) (lf 128104447402149)) (lf 35738222010401) (lf 17114603743)) (node (node (lf 3557007381) (lf 3260687) (lf 3557007381) (lf 3557007381)) (node (lf 7449600047) (lf 138549740404776) (lf 7449600047) (lf 7449600047)) (lf 15503843527) (lf 61029942616103)) (node (node (lf 837756402579759250) (lf 3227975) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015642742935) (lf 139653010145376) (lf 105015642742935) (lf 105015642742935)) (lf 15906611405) (lf 68726792429645)) (node (node (lf 1335331) (lf 3383707) (lf 1335331) (lf 1335331)) (lf 68723839311917) (lf 6510288921) (lf 132507192107185))) (node (node (node (lf 1417361) (lf 140203773386943) (lf 1417361) (lf 1417361)) (node (lf 8560118005452542083208) (lf 12215001142) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557171377) (lf 12986944728738600452128)) (node (node (lf 10268893331) (lf 3178785) (lf 10268893331) (lf 10268893331)) (node (lf 91882494582086001678942224) (lf 109963377180726) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128107668906183) (lf 1908841)) (node (node (lf 10537361557) (lf 3391835) (lf 10537361557) (lf 10537361557)) (lf 31339638497305) (lf 14966972615) (lf 139104396091565)) (node (node (lf 29140078370853) (lf 12080021509) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138589) (lf 104576584825608357357961242) (lf 9445818464107210014928))) (node (node (node (lf 1433745) (lf 141303419248833) (lf 1433745) (lf 1433745)) (node (lf 1053944579064430763) (lf 1917073) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6644392003) (lf 9445746397716005191840)) (node (node (lf 84628054252200188107210760) (lf 3309867) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3557187619) (lf 131953878499386) (lf 3557187619) (lf 3557187619)) (lf 1486230763086635074) (lf 7584161865)) (node (node (lf 6375596059) (lf 3359079) (lf 6375596059) (lf 6375596059)) (lf 101716973658265) (lf 132506252353741) (lf 140203907735787)) (node (node (lf 8412526037914533249156) (lf 15436128358) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823350956087) (lf 68725718605901) (lf 13651140118577370775602))))) (node (node (node (node (node (lf 548883) (lf 1040503) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 16912449541) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216672815) (lf 68725987057693)) (node (node (lf 1433759) (lf 1157563658807279808) (lf 1433759) (lf 1433759)) (node (lf 4094009387) (lf 17046683665) (lf 4094009387) (lf 4094009387)) (lf 1613893) (lf 6778806339)) (node (node (lf 119307280507029) (lf 3391797) (lf 119307280507029) (lf 119307280507029)) (node (lf 92484965266054652776169490) (lf 123158187999296) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 129206375243971) (lf 128108608659657)) (node (node (lf 12819112095) (lf 3309933) (lf 12819112095) (lf 12819112095)) (lf 864792845361676440) (lf 8855446076609906933904) (lf 132507192058031))) (node (node (node (lf 565253) (lf 8523833435) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 12885426183) (lf 1384489) (lf 1384489)) (lf 140200551866543) (lf 69825498701903)) (node (node (lf 3422773267) (lf 3178761) (lf 3422773267) (lf 3422773267)) (node (lf 15906349229) (lf 98967321215016) (lf 15906349229) (lf 15906349229)) (lf 1630279) (lf 15638241477)) (node (node (lf 10404368998033204142098) (lf 3309887) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1499191) (lf 125358956118106) (lf 1499191) (lf 1499191)) (lf 7315497029) (lf 130307900137643)) (node (node (lf 106113677910169) (lf 3449251) (lf 106113677910169) (lf 106113677910169)) (lf 104466155389082) (lf 14967054487) (lf 1974385))) (node (node (node (lf 6198790635083801870468) (lf 139104127525053) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 16912449543) (lf 128104447402121) (lf 128104447402121)) (lf 11806208975238511067168) (lf 17114587355)) (node (node (lf 99516339658901) (lf 3162391) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745452199) (lf 109963242962996) (lf 11745452199) (lf 11745452199)) (lf 48933703852101) (lf 108203214755541699262988326)) (node (node (lf 2214830107) (lf 3490121) (lf 2214830107) (lf 2214830107)) (node (lf 104465886920854) (lf 139653278580836) (lf 104465886920854) (lf 104465886920854)) (lf 7449747535) (lf 132507057873101)) (node (node (lf 3422871587) (lf 3539327) (lf 3422871587) (lf 3422871587)) (lf 95509714830349899919622172) (lf 6510288921) (lf 141303419363505))) (node (node (node (lf 1417373) (lf 1153061708313116862) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 13422362641) (lf 102816082665643) (lf 102816082665643)) (lf 141300197728417) (lf 123710025212065)) (node (node (lf 10671546515) (lf 3227941) (lf 10671546515) (lf 10671546515)) (node (lf 132503030849705) (lf 15704965174) (lf 132503030849705) (lf 132503030849705)) (lf 128107668971721) (lf 7584161895)) (node (node (lf 14832378013) (lf 3342687) (lf 14832378013) (lf 14832378013)) (lf 4362543129) (lf 62128917192777) (lf 9298240007367613317292)) (node (node (lf 88255274378863047984037892) (lf 12483338298) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808194401697964) (lf 122610245001371) (lf 9445818463007429755056)))) (node (node (node (node (lf 1597573) (lf 8523800631) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 139271) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405495) (lf 139103322218715)) (node (node (lf 139273) (lf 3219847) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 100065759117336) (lf 4094009381) (lf 4094009381)) (lf 6778593349) (lf 1876069)) (node (node (lf 88520954912905) (lf 3522869) (lf 88520954912905) (lf 88520954912905)) (node (lf 33538930286613) (lf 131954281152576) (lf 33538930286613) (lf 33538930286613)) (lf 129207314800843) (lf 128108608430249)) (node (node (lf 14966579355) (lf 3375473) (lf 14966579355) (lf 14966579355)) (lf 94905178124558541550665754) (lf 6107586627) (lf 131407411994831))) (node (node (node (lf 1613957) (lf 1711436586065690716) (lf 1613957) (lf 1613957)) (node (lf 57727649128485) (lf 14630469639) (lf 57727649128485) (lf 57727649128485)) (lf 7084410014100092207262) (lf 12913153249393756454942)) (node (node (lf 10403094675) (lf 3244301) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 109962437656616) (lf 3288719399) (lf 3288719399)) (lf 127007083520195) (lf 15906676901)) (node (node (lf 102814874558611) (lf 3440961) (lf 102814874558611) (lf 102814874558611)) (node (lf 93696104730989123407855654) (lf 138553095848026) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 14832738507) (lf 1071986469458493610)) (node (node (lf 123705863938201) (lf 3391869) (lf 123705863938201) (lf 123705863938201)) (lf 33539064504365) (lf 14899937430) (lf 13577312605488510992464))) (node (node (node (lf 368657) (lf 14093884496544902529086) (lf 368657) (lf 368657)) (node (lf 101716168319113) (lf 10200743953) (lf 101716168319113) (lf 101716168319113)) (lf 106115691421857) (lf 17114587343)) (node (node (lf 810733705035423876) (lf 3424537) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16040452263) (lf 126455917625396) (lf 16040452263) (lf 16040452263)) (lf 99135754527527676485861384) (lf 131407143297191)) (node (node (lf 2214830101) (lf 3375445) (lf 2214830101) (lf 2214830101)) (node (lf 3825655861) (lf 139653412798566) (lf 3825655861) (lf 3825655861)) (lf 14027448523) (lf 130307900350637)) (node (node (lf 11476967587) (lf 139269) (lf 11476967587) (lf 11476967587)) (lf 139101174472891) (lf 14564270233) (lf 141303419347153))) (node (node (node (lf 253969) (lf 141304359002305) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 15033171985) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545760) (lf 141302345474265)) (node (node (lf 1253401) (lf 3408169) (lf 1253401) (lf 1253401)) (node (lf 132504104607917) (lf 105565599039546) (lf 132504104607917) (lf 132504104607917)) (lf 8560262138234951729288) (lf 7047274537)) (node (node (lf 8117414157133615939732) (lf 3490145) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974313) (lf 123709085573325) (lf 62129856897071)) (node (node (lf 99517413499043) (lf 14630469637) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808193998979228) (lf 120960977551514) (lf 974899)))) (node (node (node (node (lf 1335443) (lf 7919698008) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 11274616839) (lf 100617059360931) (lf 100617059360931)) (lf 106115691372719) (lf 139103322218701)) (node (node (lf 1187977) (lf 3326211) (lf 1187977) (lf 1187977)) (node (lf 11611234469) (lf 119856968712216) (lf 11611234469) (lf 11611234469)) (lf 125907571876035) (lf 59930430971973)) (node (node (lf 7969714099905612644488) (lf 3473719) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363446580124630417428) (lf 123158724870216) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1053962173398221003) (lf 132506789159081)) (node (node (lf 8191210140627843104918) (lf 3482023) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559979) (lf 6241804357) (lf 140203773452495))) (node (node (node (lf 581639) (lf 1711436585126035516) (lf 581639) (lf 581639)) (node (lf 97318121824421) (lf 15301640199) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588483047582) (lf 140202833862875)) (node (node (lf 1677893651) (lf 3162383) (lf 1677893651) (lf 1677893651)) (node (lf 7449468971) (lf 126455112319016) (lf 7449468971) (lf 7449468971)) (lf 13893165251) (lf 1892455)) (node (node (lf 120407194820755) (lf 3178821) (lf 120407194820755) (lf 120407194820755)) (node (lf 93696104730988573316399126) (lf 15705309280) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 15906513101) (lf 68727060930661)) (node (node (lf 8264866511433774596240) (lf 3506557) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570860061) (lf 1777753) (lf 132507192107241))) (node (node (node (lf 630829) (lf 141304358887647) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 12080021521) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691323553) (lf 53332690018385)) (node (node (lf 10256632915856606773254) (lf 3195163) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 62126769446957) (lf 139650057355316) (lf 62126769446957) (lf 62126769446957)) (lf 119311039013063) (lf 127558852591782)) (node (node (lf 6241361941) (lf 3490133) (lf 6241361941) (lf 6241361941)) (node (lf 35737953542185) (lf 138554572243056) (lf 35737953542185) (lf 35737953542185)) (lf 13893198023) (lf 132507057823949)) (node (node (lf 29139809902627) (lf 10201636888) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021037) (lf 51133398278171) (lf 141303419314353))) (node (node (node (lf 385055) (lf 141304224686305) (lf 385055) (lf 385055)) (node (lf 129205167022243) (lf 15435874321) (lf 129205167022243) (lf 129205167022243)) (lf 1597507) (lf 141302345441441)) (node (node (lf 48930482233365) (lf 3195179) (lf 48930482233365) (lf 48930482233365)) (node (lf 8855301943827497320592) (lf 125356808634426) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 50033081294923) (lf 62129454227497)) (node (node (lf 6375612447) (lf 3424613) (lf 6375612447) (lf 6375612447)) (lf 101717107875993) (lf 132506252353743) (lf 69826438291503)) (node (node (lf 125906229469349) (lf 15301640197) (lf 125906229469349) (lf 125906229469349)) (lf 35738356244511) (lf 68725987057755) (lf 811091)))) (node (node (node (node (lf 1089541) (lf 6980042808) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 12214255623) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200686117023) (lf 1135030266232406172)) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (node (lf 12685025453) (lf 15704719384) (lf 12685025453) (lf 12685025453)) (lf 8412634141899923931268) (lf 13134550210374361710628)) (node (node (lf 7969822190145161560200) (lf 3391803) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103915996881045) (lf 131954818023496) (lf 103915996881045) (lf 103915996881045)) (lf 5436448837) (lf 1080992019110232232)) (node (node (lf 53330676293657) (lf 3473779) (lf 53330676293657) (lf 53330676293657)) (lf 104466222637226) (lf 1531274456747098180) (lf 8855513644349823500462))) (node (node (node (lf 1630343) (lf 141304224653533) (lf 1630343) (lf 1630343)) (node (lf 97318121824393) (lf 1916935) (lf 97318121824393) (lf 97318121824393)) (lf 35738221944865) (lf 15101321375)) (node (node (lf 83417800140907063963435012) (lf 3293455) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702699) (lf 139649252048936) (lf 11879702699) (lf 11879702699)) (lf 8486430125394151096454) (lf 61029808365607)) (node (node (lf 981871590655615122) (lf 3342663) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465954168998) (lf 126459138850916) (lf 104465954168998) (lf 104465954168998)) (lf 8707854109071898132676) (lf 68726792429613)) (node (node (lf 2617548835) (lf 3408255) (lf 2617548835) (lf 2617548835)) (lf 68723839311901) (lf 729161) (lf 141303419363561))) (node (node (node (lf 1679505) (lf 140754603065566) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123400) (lf 12482723857) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557171361) (lf 12986944728738332016672)) (node (node (lf 100615985504407) (lf 3211553) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318524526761) (lf 119858981978166) (lf 97318524526761) (lf 97318524526761)) (lf 128106595147913) (lf 62129454243941)) (node (node (lf 12684861595) (lf 3440987) (lf 12684861595) (lf 12684861595)) (lf 3825639465) (lf 16040714439) (lf 9298240007368016167116)) (node (node (lf 55528357437477) (lf 12080685108) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472885) (lf 104576584816600607743361050) (lf 9445818464107210014896))) (node (node (node (lf 1695889) (lf 1157564759124345056) (lf 1695889) (lf 1695889)) (node (lf 1053944578930204834) (lf 16107044881) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13356277955) (lf 9445746397716005126304)) (node (node (lf 84628054252200188107194376) (lf 3178801) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3959873587) (lf 138550948364346) (lf 3959873587) (lf 3959873587)) (lf 113813212455107) (lf 7584161833)) (node (node (lf 6375596055) (lf 3408231) (lf 6375596055) (lf 6375596055)) (lf 106115288604825) (lf 132506252353737) (lf 132507192090831)) (node (node (lf 8412526040113556504708) (lf 1916933) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956063) (lf 68725718605853) (lf 2072805))))))
set_option maxRecDepth 524288 in
private def p2437894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32063a187e098ff20343ba884c91e3269c4784c7d913a20ca63dc4b50b612fc6013802517e131e63ad87e698ef1d5c3f34c4b8eb6312a63ac41b1839227644e890898e722744a94c718ed631be34286c298db1a143634c6b881e0d02634c2150da5319e21283a098cb193c631c79710bd318625a86d098bf201c40d4c5d842a255a62dcbf912d13166166808c98af241c4964c558b82206a629c5471099241e4d8890698a3172c2d74c4f8dda2072626c6330b5d25d64d8897498971d7403648d192e22342624c63d10c5311e25a85b2988b0ea41d04c43922226f44954c41979e1af440c4c3f91fe23564d488d4987b21442a6884e91af26ac46b4c3b8e6e1b7c5eb4c3985e211ca61bc6ff103d30d61d6883291e7227c4794c338ffa24144de89989863191428785f0985f0f3c1d04c2d86e60d12615c78310c130a625d85b4982720246094c27936226ba612c21506852f96013802317c9308e20a8b8c984318944284c1f8c4216ba60ec36d0681306e2e58c198afe1a0260bc37308360d1260ac8091035304e377881c982319242da4c0f9016206a606c2f108e9302e3f4881a981314442f8490f9146243a603c2f104bd30161f0806c92af0dbc1a148a19142255a601c979132e2552600c31717ff255c4b8890c97fb26c44a84bfb86f207dc12c4bf9937a26ea5fbc73713ed2fd632385b497e717dc4194bf18d0a1a7a476c9a511d92476452891c97df1e0c36c4bed804a008c18b49479142251a5f5c80910392fa625a86d6927b269449e4be786da2f7a5f2c5890b452f8e3c187e497c321d42e5863d0d012f7e1ef847491f7262c47d4bdd85f60ecc1894bdb937a25f25ecc48f0d3d2f5e342869c979b157c5e64bd58f32157c0464bd384ee1cca5e8c77b0e652f3e403884e979b0b440464b7796ee2cda5e5c5310bdd2f1e3c48bbb90d6217a5d1ca9901762b2a5cfc32f0d8a245c4c1c99713052dde5dd8b3b17462cf45cf8bc716ed2f263ff8b32978f1ca413a827704de29c451a89f5178a02342ab850d0ab216d400e886910be037420a8503015a02c41cb81bb107605bc0364bc5885219444344ba397762cec5bb8b9f04ea09dc1378a71146a27d44138ba3164a14442878509003a0234036813b0c2a2f025e1c16107412eee5bb8b9f04ea09dc1378a71146a27d44108823167a2c94288850f0a120074046806d177604ec214816d07412f061d08bbd832a17b25ddcb77173e09d413b8a71146a27d44108823167a2c942888bbb003a2ee609d85ec975f104c1d04ba9913e25e25d0c205065d2dde5cf827504de29c451a89f517522ddc59e8821104e2cec5928139026602345c9806d0e56184c2b085e896ef2ea45cf827504de29c451a89f516ee2cec4118b25027204cc5dd8ba100da17a45c0c53d0e552dde5cf8ba9073a2ddc5dc886096ef2e045cf8baf0e4a2ddc4244b81973e2ea41ce8a71146a2ef45d0818f17012ef653889f502c22e4c3954ba9946a29c45d78ba90be22c944138b3d10462ef459d4bbf8b6e16b25dec3a108522e8442f8bb990721caa5d4cbaf173e09d413787e917522c944138823167a2cec5dc872b0e961d145998b39177a109420a8ae1160e2004565834b16d52ef65d783a0977321741d04ba994e228d44fa85ef17762cf44108b3b175218540364baf973e09d45388a3507362ebc59e8bb91676208c59285f117771934325808c97732ebc59e8b9f072e1fa41e783d5160e2b2c5da8b390ffe2ccc3798bb786b620625dac86b17671df44304b978012078c5cb4baf973e0e6c1378a7113ea20844138b3b164a0f640368ba98c2617ba5d3c61300d92e7e5cf83a5146a29c45d38b3d175e2e84399872d173e27d45d48b3b10462c94287808d1763109c1d34baf974e2cf45cf8429074d2ea61ec8b92974f2e7c53889f510422cec5d383a51747208459d83d917452e9e3988b9307b20e925cfca71146a27d45d3815f173e04e45d28ba1167a20845d18b3b17261cc25d2c72d0e660a9c298806c973f2e9c0af8a7113ea2c945d28823173d2e9e5388a3513ea2ebc09c8133073e2e9c39687331726143c59d808d10422ea25d7c7e9164a209c4118b3d16760e7c5d38425082a1cb45708b070e8a1d2c1a88b3916d62cca5d6c5cf0b612eae16681d29753109c59e4ba7831a29c451a89f505a202343c9855b167a1cc4410882716762c940998b92974b2c944118b3b104e2cf41e783d5160e2b2c396877d0f1a2ce459a87e906b61b9c40c4ba394e227d4410882716762c941eb850900d92e863ca8793011922e645c88ad80b2223e44788ac973f2e4c59d4b9d911200225cdc5110e612e660048b9780b222244d488aa972b26f44884b938ea61d440364b918a1e2e3e32585e8971b0f241d04b8b901e10044274b89877620c25c3c4b50b592dde4008acb10de2ddc1ad8b06970b12ac5c1c50b09092e0641d886296ff002403c888d135622e25bec8b900f1227644e89b296f712043954b7986ee04725bbc86d10d62ce45b98b350ffe2ccc3798b6b103e202c2db85bf0b822b8458b8a99096a2dd607185b096e71b9c5b8c80910312dbe25a8b6d842a1b5a5b5c6f310312da6373881696cf2b3c3738ad296cb0d6c56d4b6395b60d945544b6196be2b6c1ad8ac096bf0d3c1a88ac496bb2d7459f86e716852d7637086f31695) (q (ReplayFast.packedGroup 6 0x29726bcc4a70b59325e4358c969ad3027404d807d00fe35e46b487e69b57027404d87351b561f826e1c20f0da5370602d805f0ffe18726b7c5c9103d344e1f883f91a25265e04e80970dba1b9c6b784f0932b265c4ca4dbf8dfa36f62df88169b7721b43404db990ee1a026d7ca5506fa29626d6c66300b6017c6d6866f0b96173430e8a6914a22f9c6d78db09b6f0fe44274daf8b6e1be45f5881d14f2201c6d78a889b6b1c443f348bb917601e25f3c36706aa0d845328a5d17ce29626d9ca5106ce29926d8c7ff14e936be6d1885e9b5b016c02f861a9b571dec53e4da99016367c52e4d51813a026c36e8d509b27364c42f4da78e06207a6d2c7690fc5316e62d865a9b471e3453e4d2386d2348c52a4da18dda29e26cfc86f19c925be4b8896e9b3b006409d8d3a9b371cdc34d4d99904a0ecc4194d9786a2303a61ac825186936562128860935f1cd46c987e29137226c4d7882e9b271df453e4d9197b626b26c7c7af137636364de898e9b171e8c3954d89994220ca6c3cca11099361632d88331b07309c4b54d818b8635ee37e88169aef159c2e186589a87129c6a14d4990d635226a7c5c71a9d32760f08bd6922332744884d55890e13aa331c05f00b6198c31e86470c35198e6aa8a890cc629c46bb8a8114fa201c6bd8d7f8dba35f62dd88169af71d1404e809b012e35e43bd87e714f221e453285bb102e206c69c86ef06920d6c53a8a5514b207dc1304d79813a026c3f2883f0fc135de6aa87ff1512198c53888070b7629d46bac6f3102d35ce11487b09ae31cd434d4d6f896a29e26b6c5bb16d135ae05d83169acf08143624d65865e27046adc9a712292f7e4e08981934e2602423c9c51142167a331ca8917be2964331884714ca356c52e834f1aca29444038c5f0b7e29a46b388189ad31d143d24d67813a025c36e84f1096a16ac53c8ce30dde29526b2c80718a9356e40388a51ab6026404b8d6381c60dd408e4d5d8b822072452c099012e0d241b08d62908f201c3198a6d104e16243318d550c4217cc1ad8d65114a256c4dd85dd0bb62134428812109ea1da41f883f914c20e84423872b14f92f7e3198a6d0cca198c6aa85f31512209c2c48d5d14ba2f7c4038621013602646b288a5137625e44288a6507e20f7c2384d659aca356a5efc09b01320d241a88bdf14c935964a7809d0132025c40c881b0dba16fc53484f109e616ac2438117016a16926aec8070132025c5f38a651aba357c6b1ca511ac3038c08e4d5f8b82353a6aec34906e2356e40d8d598b8229426abc05b13a6038c07480c897cf026c04c8be69aab017c02d861f0c661872689c3a114c13346689881692a333444a84d499a9229f26a9c099012e0d241b3811d14a135463f287e70f061d5453c86e114e9353e1b3881a9a9b0ea44194d4b900629d26a4c09d01361df43a287e29a8f123c2cf4d458ed21f826a1c7690d85348e04d809706920d546914d418dc22faa69fc21b0db534f610d86d69a7714542f849338136025c36e86fb04c22952451c8a3126534e640486e1102d34de04d8097042a095a69ac349103534ce246869a9a630fcc1984d2f8b1616345cc488d93562232696c4b509d922e645c807897c7027404d805f00ba1e0c5f187650fc134ae17c83309a1f026c04c835b069e343c5324d2987561112693c35b05f60eac1894be3813a026c4358be29a4b1c3c36848ab91560162689c09d01361b743798d129a47097c10a8a5c9a43207c40b8d1f86b60d3c1af88071012299452e8a55151229e468ec41b1a37085467f4d198176168268bc6f9173b123c34d488b91162e7268ac80314b1343e6878a5c9a271f9c5404d118de62a02687c41b08e534361dd88329a1702ec18a498d891e1a6c601859e8ef301e43bc88bf12ca2632684c7ef017607841ae831687d3120429684a287cf0fa403383e69a0f208441989ad114a26ec5c54c778afa31da682c3731a07085412f4c0587c63012680c78704321b4a67fc373067d33f60d886190cf933ee25e8cbe99f314f403686190ec933de29c849c99eb12ec67986d10b6a1e1c3c280eb011933ce00d84bb0da21b5c3c3821e99e314e42514cef8f0e1f92676c05d00be02743b287e699d717c42f485b50162185409e4ce98b5e135c2da4ce7830a06442384ba78c2a2e9a433c41d0f16219a672c41b10c5338e1bf81b3023933862e8868099bf12cc3684cdd8e06336e1b2881e99b318ec33c4cd78e161b4a66ac1b3181932ee4048cba99a70bc42364cd1913625ac32d4ccf9012205a666c20b04b9332e25885b0999308341a14cc79016205a662c809198925164cb8944998b1bb440b4cc38c76330625885b2997f1e143684cbd8dba206265dc6ed103132e62db881a996f16dc40f4cb590162062659c4a70db532c637c881e995f080c1974cad901232ae370881899531bec40c4ca784061b4a652c6ff1031328e4178ca197f226b264fc57f0ef61f7264ec9bd12e525e640783fd10a124965ed8972913f25e4427889f1385102e03c840b117a262c4924c9b86c2206a64cc807102d325e3c1885e98a715146294c9586f230e2649c4b509e132461bc8c0c991f0b942354c8d86f20bc423548c186aa303a44cc07911322302645c3b3071d32264a889b112d5321e23f84be8eaf1d5c0364c858dde2062641c8071031) (ReplayFast.packedGroup 6 0x2742c24583813a160a065c02b0195032601580c8819b00ac06642f581360bd2179c09b05e506d604c81b4837702640dd40478072011a024c039009106de04c81b6979b00fc5e640ed807603b2111c03d0445087e01e821e893b00bc24e40cf8056033a17bc09b05ed08060168200837302640dc4225807a0892110c03d0441128e01784a2893f00bc24f44a5805e12920ffc02d03fd07ee01681fa83fb00b40fe41f9805a07e26c6c0991b1938360158e0c9b6714b46d943e9805e0fa2733c1eb03e609ea444c6850d161a3400481e7111226a44714e65852a0bda731c19f06b21112730c16d0c3e397e03583ee9cbb011408e4e5b8a1e1cc272cc56d09d5395e2a886d09cab12f436d4e53836211d2728c50f0e55393e0d684749c9b15842a987e49c971f7c2aa87e68987130c3d74e498df2205a723c50f0f1e1caa722c04509e1390e25a85cb09d139062e585ac9c7f011408f4e3d8ac2157c2da4e3b82720e82484c9a7121138e611b86d29c6f125c2424e35831e0e82719c57d0cfd38c63a3874900d938be137839e9c5b172440b48b7916e01e2715c29b04f538a632088649c4f190c4314e25857a0aec1974e238812388631488509c3f055c18a48b380b225944594e1d82d619ea70dc5c3102d38663ef85370fc937a66f487ae9c2f06c42384e15904220c2709c6330b59223644680089c230d2440c4e0f8be617a2447c059111e2402706c0af02ba0332705c1cf03fd382602281149c0f06642354e0583a20e7a701c8230bee20ba700c1d5040609626ffc78d10d137f61a78cb49bf716dc40b4df989361ad26fbc277073d37d61e488049be70d3c5b54df18c8e21a26c6c18302b606da4becd8d12f937be28684849bdb21f42bf87e49bd71ec46f4c831184e26423b0c3a7073e057c5d247578eb21d5a3afc75f00d61d826f3c685101a1dac3624de5842a0cfa6f1c2ff08020e3a6f0cb8b109e377e1fc8ada8867086c1a344318866021c2184151936625b4303883302a2196a6eec55f0fc1376e2118bcc9bb30b2c13d46198c2e18640364dd788c2114419f43e580d201ac1f24dd5832a10d26e9c41901be0d026e8c5370b012636342898c9b9f0bfc1f9832e9337266c3fe4dcd8e8a2ae25cfc205173d316601e8c589b971e2c21388609b930b9c3c587e49a8f16e42c48d469b8f0bec17c8ad89b8b10b432888629b771a145a448b7935222da6d9c4810a29249636189250d35364e434885f082a221a16bc2d70f69364617d83129807167c601869e9ab320844174c818be630d2620c6df0d3526ee04e809b0ef632024bbc737091e20bc4a9cc730b3d24664d38952922b269c4bb48cf934e233a44dc2f91a1a0d2c6dd461b90421cdc6388d91105d017e02d805f1b262a24403861b122a246440b861f0dba364c54488070cc6027404d8099012e226c34085cb0b9a29a452886ed0e06357c53c8a551a0a299244dcd931512201c44d8a810cc619bc43e85af14ca038c6af8a509233198c2db85af01c6356248acd931512201c331809d0132016c02f89151232206c2db86810c3d246648a8a5d0cc6027404c805b00be0d5430f8a510b9a1a0248aca5d0cc6016c02f89bb122a187c33785ad096a29a42df8c0e922b29746c98a8911362a0402d805f122a0ff448c49bb91362a0402d805f06a2246630f887d14c9245648a80d10cc6016c02f85af0cde187a48aca7914ba364c5448a851042201c44d8a810cc601f403d85f31376299421b888306a219bc2d78915100e29741a88dc514c2208404e809b105e20cc6868735075229646d98c41066a246449a89c710322f3c36e8d44988329e404d8099012e080c1028a5506fa095c191811e9377226c540805b00be21f430f4915936626b44d389bd122a26ec62083349b8b30d417f8dbb9366356c1984d69926a246230dc89b1502186c41d809d0136210453e877b0fc5186e6c98a890c36183c538880711362a0441d8d7f1ad1364e44d8a811a9236ec44d8a810cc621c46c94d3b803202c469d4dbb80b6017c30f4dad94a22e760718a5c9137186c5ce860f14e2226c53c8d6d901235b244dcb9d113616dc6d685cf14d21bf44008d2114b136b65ce883b0cc6226c5ce8a510b6e2f9c53e8ccf1b53317c5444b9d913616dc331805b00be187c33785cb14d22e7453c86fd14fa333c64c8a88998f331c52e4d37803212ec07685b4999f1e3442f4b9d8dfa226c2db8cce914b1a1439b8b9c9137198c6d6889b0b5e038c52888a514f22024508c5c1102d229644d86630b5e038c52880e90b5a36b44e98a11096a12ec534801d0b92207c1a488a506d2296452a81eb1a6d226e6d6866314ba202c44d8a790b5a12d46de8a68913729746dd880b1b522a146d686630be616b444d8a891032198c04e809900b6017c1a8861f14ca21d4340489b913629726e0c37f08d5226e3b58821094e202c04d809713a6284440b881906920d4c1aa834f14aa294452c85bf01ba29a4256801d03d6095c13082030e2a1b2453a897f0e6e226a6ddc6630b5d36ce03d8a1101da02c41d04da98cc6186c3078a711b5a16ec6be881f100e202c2d78a8914ba36a40718db29b5b1bf44cb8a688c37198c04e8099012e016c02f8dad1b8229d430d861d0d0221dc6dd887b15022a2453286f3100e357c40c8a5106920d446a9811f1aae))) (q (ReplayFast.packedGroup 6 0x24642ea82fb07663b3c5298a17116e2df42dd8ecd11c6235c2c68e91024e3be402980bd0d1e0c6478bc1c103cd16362c680b90b4122d64c188b49e2b10041f88f1515662aa42dd881b19360d247598a8a9e2b10047678ae106be206c64185c11ddf16fc3778a99162e3bec59a45478cb6213432c81990a8e11bc23988b7053e23741f6814503413a563138eee92cf259c74a4f138e8a2b42788cad30ed62b3a787c70b18c13c3625a85b49e1712d436d4efd8d121a1c44649679dfa2f22317c89912ce18ba77ecefd1e093c262de8c9a9e0f074413c4f059d9e2af2781c913137e0cc442880d1183d315e1d58c569e032c4c1f98aec9dff22f44b9869c9dfb3b3476785bb1d220d843ff8a8b156a35f469c86f9156e2abc77dc0e318f53be655a8361151616ec31080e30b5e173c7248aae9def3bd410d85b50c8a3b9a63dc5cf18f53bd610d84bd1dcd3bce09085ec9de31ffc5394e9b8662389474d80d49ddf314c32c4e638ed62c2a62bc0bb1cc6315c18a4eed84da1cb20cdc3ab03361112775c2fb076202f418a4ee9831211c2773c015002200f2772c5591b653a565538acb15aa3a54771c7ff15992f2659d8ab31d8a2f22770c4b50e163b7e3bd86d09dbb2cd43b58b389db73b3c55f4ed98ffe2d1a76bc47f0b693b563ff8b269da70d7c1d7c2fb075d3b463ff8b2e9d9f0d7c766c5bb1035300605d8c011a31162e2c5858d11153b2e3ff8ab49d93038c08c4d198b7a34622c8c59111213b1e1b288189d8b0d7c6544ec39d222062760ca77147622e275fc70316313af607185ae9d77163c4ae4eb99a4e08bc2214eb785b2110a75ac3751d67038c1a043af875e07760ee83129d6317d42d04eaf9146271a756c2d906ae110a755c40106613aa63b487dc9d4f15442c04ea5880a100c45c4ea3824a2e6232fc0950122197a536ca6d002a004400989289d43124c00489389d3f1e345684e9d905220ac5984e9b919622ea74cc89711c13a5e46e81a09d2b1bec6be4e939d260d941ad8aa69d272ab41af8ac49d233a441a9835f15813a46553834f15513a3e1af881a94130eac5044e8d9052209c5794ddf85fe0cba617cddf185d3a2e327865100293a262a9855d09e13a1e1f983ad08853a1613b87609d073a0c5548369151d3a0e1aa835315153a0640b880710162bb273fc18f027d39f65a386fb157d39ee16582cf03a539e610c86da9cef38c43954e758116156439989cd04f139ce38586d09ce3209457d4e6f8aba15642424e6d807e00ec2d84e6590462caa705c3f908022b6a6efc851149a377a638c18f027930be577897915b128e651c8b50949b203c200885094931efc3e4872a948b20944108b00948329042e185c91531290658b85c7152928f604b804a94731cdc5a04a359666171c54d4a3181d20d02516c823104a2bca514c2f50542289614a872c944301a409e4a1d807e00f436d4a198e5627343b341f9839e07e250ac1e117b9282617d835703c20c4a4f8c51109092736395829b0e650d8e0cf8363089107e614b81f8937b1b7c638401d940a00724d3c9e9134d26964f189a4934728244d149a193ea26824cfca0d133d2676500899c933727b44cd499993be26624c6c9d71319262e4fe898a92e327e44b8496593b625924b0c9e712c124a64f889289363103c617408d93a6023201cc029007126ae0168e0a93530afc732404b8052012a023c029008d012601480488087023c0188042811b27340464015802a0232009c01301190046008808c803b291400e49a7945200724d2ca210039268e524801c934328d400e499f949a00724ceca410039266e516801c9333287400e498d942a00724c5ca3d003925c651c801c92cb286400e4961944a0072494ca310039020e041801c8103020400e403f807e007201ec03d003900e601c801c810b021400e403b8076007202cc92900b10026494800880f3259403c489592ca2252458c98b1161225e4c588969127262c4494891934a2242473c9a511cd232e4d288ca9153269445449499356252247bc9ab11ed23964d588e491eb26a447a48eb935223aa463c9a9118d22fe4d388be92bb26c44cd495b9362257248fc9b1123d22f64de88bc926b26f44ad48d3926a234a055c9710155240e4b889608ffb268c3fe48c393421ff245fc99d0ff922f64cc87fc916b267c3fe430792060c1a055c8c3015501e645f8078916322f403c4059916a0162457c8af00b1225e45880588013225c0044895912a0022449c8930011224644880088c371b7c30d49258d0a2492371c6e3131933d600a8cf499e7005467948a58dd222926aec3611ab934de00a8d36911300944444e23901e388a638c80d18e133b604d8cec9bcf1b7c6f34ddb807e376a6e9c3751ba532763728c9c9aa321ac6a8486790e6219a67ec87b19f9343e1a48d0e97ab00fc5ea40d58066035216ec09305b9068604881a0834702440d14b8b90522e2a16dc09305b5079601281e483cf00940f340d78066035a104c0350411081e01a8206895300dc2544493804e124a2b4c0950ad115ae04a856a8087008402140bf804602fa735c821171139a64108bce9c170a5c7054e65813639926e8c09d1ba126ee38289ba990f00fc6434cf7805e33da678c02f19e1161e04e8586897f00fc25f44a1805e1282025c0390095160604e85808b0b) (q (ReplayFast.packedGroup 6 0xfe455684011552342c7b18f749eef0d847bb4f798de62ad27bbcebd15153dd6310840115523af47b9ca8b1ee3170464d4d0b87f22ab42008aa91a163d8e2db881b06c22a2c7afc5d11ec5342e1fc8aad08022aa455d88291a160d845458f71135a2fe47b1884d0ed63d7a7b8ca8b08022aa46cc85fb15623dbe3198ebc9edb07140f34f63947a3b1a685c3f9155a10045548a1713b2294c1d982fb1a160c5405a80bb1eca2a2a703c68b117d35ce7038d731ed60d7c3108c830e061bbc58f8b871695381e7b18e069ed716dc7474f698a52261e45989869ec722d46b98f629ecf18cc2f64f6583663b227b1c3b310520bec1af8f6310a227044df8909184e0c54747859d1b313d8e1f8840115d23a3c2e08eb515413d8661385fb1b313d764d689350bb53b261ba8ec89e4722844614ecb89aa11fc24f4e2d909a1dac5a448b59e462af455d88b51d262dac76548b59e4611f445a8abb155e1bf451e8ec31d8e38b454548b59e462af423e887b157620a417d83891eba18842e58f5315621ffc55a85890b5a129c25a88b5156d3d7655d882905f611f43ff8ab50de63b0c2e5887b1eba21344df8b6b06c22a2c0d98f4f156216244ae86851ebf3bec55b4f5d8b96276c52a87690ed62adc25a86db043a086c2d68f5b8c7e18ec7734f59812a024c3d94f578132027402f867e9eab20a42018773109d3d460d9837508dd198e7a88099013a198c3414ec7836617346b14e0786be32941af8829161e0fe476388511382271c4848e06916b1a1445a89bc9ea733f43078f4f0bda06ac09e80b1189902ae2c482fb017204940554f51813202743404f239ae63c8a7a7c60f0c6619f2791cf2316ad3d362e68ebc9e931c0c40c4eaf9d5e2142792c3ab1d6d3c8e1af8ca90ffe2d0a703c8a31c0d3ae62e58b869c0f3ae45874d7386be3292679c607076e20ca52cc3b50e771cec41847c79bce1cdc6b98bd688fb3d244168cf315ae11f4441887f0f8e18845658e9914b23c923e3c7c710522a9c42889bf138a309c4b78e990e06381c5634e999afa2b2a703c43b14ae27745658aa70dde2b3c7a687870f0a16340b886030b763b34419882f06d20ed41db8e988f8f2a9c1f8840115821f1c3108a591c0d33d6148883094b3296455386dd0e061bbc5638acf096a33d469e85b501d226623e3cacb154e3c8c2008ac107e22a9c56387c71c0f320c1a483691d662a323e3c3f110522b2c7a687690f8e21344df89c5184e25bc30185bb1d9a20cc32d83490752381a7a6caa70dde2b3c36e8c609e9712f42da4f2988323ca27a4ccf315962b54553847d1e923a4c43c8ad30dfe35f27a4ccf30a8d3d1e2e78ebc9e8b1204296849e8cbb360c32e4f439e323662454c8a9115d33ce05e8cf29e831ffc5ad4f3f8b12167a79ec0a101a93cee3428b4e8397072c1324ea592120c52685c3b3105224144878bf9137221346cc88310ee21824305873b1d49227644e8d9886bb0d746854f2f913a0c52795c6031b313c5e2fb8d98930f261c3a04c5786b2315a49dc93b09513c16395883f0bd13b3e49a89689d5b0eac7564e9787f221425e4c5570a2918a679d85e8817b18a423e8bc9105a21fc3d3888308760ecc41482fb1d9a0d7c1b08a53142e2a2c30185bb1b3226cc4d689b7121224745fc896f1d2e18945588f2f109e0e3c05e838c9d2f20a44288403080a0bec74a8659102e196c74b8f2b116e0c6447288dd129606840298055028e15ac1c986f91e2d2f265e4847d1e0a3b3c6be85bb10363a4c43c8abb0de63b2a2fcc5f91e793ae61d58eb89e7b048c2ee4f3b831e17ba470c1a11162238279cc21d0db53cde75e8a9c9e6b085c19f4f3395b621e457443b185f60ec270fc70718c10ec61d88e1e9e5f10047978aa89e6314a44564f258b763c9262bc2fb18ad3cbe1f883f91d6a2ab2777c2630e5911f623e8eee9e5b0ed4418828907193cae202840316f93a6632d86590342148c74c4eab85fe3aaa794c4170b193c9e4288403080a20cc41786591d2a0ed429188b887230e341c88305024d3c96748881a9ddf151c5658aa71d2216ec1b48eef15193c8e3818d7c9e4314ac2c04eef902e1bbc3818acf1df62b1a4b3c3ad033e11122c6ca590022005400989988a8f3b34565447d99e616341c48967148a20b423e8eef1566294c50b8ab10bee2dfc6cc83f1080a100c1fc89b3135a26dc556891917f225bc31283490b1234642dd85469ddf0d7c23ec58d05f6259c1d98389148a3bbc5598a5313b2285c55885f70c4a2dfc6cc8405080626cc4d68909126a2fe46c88315109a162405c88bf0bb6071423e4eef8b1a259c7668eef164a0e2452285fb1b3226b45fc881b1906213c2df86dd0dde1da458b8c6116693bbe592840115c20bec1d985fb1b3226cc48483151036320c05d8eee9d2f197c74a865b116e053c74b4b7f8bee18946cc8ca110a111f62a4847d16fd3c7e15a82649e3b24244904f1b8026259278cc9b71e2b25bc32d4ef983820a141324edb81c6046a1d7cd91075e075c5cc458d8b1a33ce76d8b3c8b1b259c1c48a451e2a1634314cab306be2acc53889f51906206c36e86ef0e061bfc2e08b35162e2ce454c8c7b19f63bec63080e101ba33cc3c380130075163617d83b30c0636644d6891d17f20e3c1c6884f10a202f615b86270c52180c6cc89b31212) (ReplayFast.packedGroup 6 0xecc4168f2b1052100417f806100ca26b45fc891d149a0e3c31081210c3e17b24bec94d141a20b44f1880f005600b42dd8d2d140a25f419283491d9925f640189f9129a0c6c74086dd0df63e244ed494d929a2ffc73f8415083a107c046800d12f939fe005800d001e3eec5ff894d13c6218443a8873003a191c73f4d2d90163f04405800f001a002c6968999069e206a73fc80b13ea002c006800f00c239fc7de8fc11f6e34b6015802d064a200c1a48d2c9f83018c03083ed100627e47dfc6f31af93ef6405800f001a002c5c68fb79f6e26627ddc94d17fe21bc0068861082a107420f897d01192ffe4a68bff13c5263e2c4898e97ff0034005800f17fe266442f887513ea3ee64058fb7869e3b32696cb6b13f12ffe015802d10d2217c2288455064925364f1894d083e2ffc40589f5083e0224007800d00ca002c328886310e600742c28d2d1af90f1644b89230789389e09c8e270be134b60178029001e003400586dd0dce1bf44fe8d2d1335389e39483a697ff21d4713498f81762ffa4a6c98f12993ed6408835319493ece1e7839e9f630f241cf4faf858a0bd20cdc3f70335388641484051c413eb6436885e9f57173c2d74fa98ee2189c4264fa785ca0b4a7d2c79901193e8e108841706893e862038e25179d3e7e13a872c9f3b0ff41974db7905236da7cdc5bf13d91a4e6138693105d3e662d586808d272ff44ae86930b3d3e5e4108d0c9f2b06cc2394a018e8628027c4c029005a3e227c9c57f09e53e4627784b513f93e3e0ca818f07453e363208bc69f1700ac01481a9032204527c4c2f104c13e1e3c5878901193d66343868911153d460318029005a097413082c105ed37ae410876b1bd52fc601580291db52e5e3a2872a931f1e54500497d9cea28024a6c08d0f262802492c8bd135924060c585ec914b06240dc43bd8e7e0ef441b48998e9e1d3403647f980d2019c3b247c787420a641d3465587760d5c0f0861b922a242434e859b8ff20c4a2a5c425073d14865bb882b15e913165bb8af4898729c40098011134112362f685f102da14bc03642fd83b62e5a16dc3c10e7e20c2158c68905fa25720acc8210e6e1a1436f880d0ed60b6c42682b10d86249430d897f1302009c2928975184e264c5eb88311eb21ebc0ac828f00b2314c32a894d091e15a2158c80d10421b7c34287370562264c4c88915184e1a6c417859b102d0ac6410876b101a0b6c426854b091a00dc42782b103021b7c34287371eb21ebc45b8899129624fc261869b175226d441785210caa15a2261c54b08f311e425442db8ed61b7c34288210e6e27044df89c3122a2604613899517ae1a6c5f88de70f8e20bc4188f590f620a3c0df8525055e056445688b3120223a416d8e6b03c912363b5880d0dbe1a144108737091a21344e089c3122a2654261869a891b1dac36f848d1eb2264c48a88a4891b1dac40686df0e6e12343d784c5102d123601b876b101a1b7c34288210e6e264c4c8898f122a309c5fc8bd70d362fc44178831109e0a3c2468159056222b47a842b18ed61b7c39b82b90562379c4be87b097ff0ecc2fd831517fe16827c2c64f1ef71e5c4344f6b90ea31227afc18b01d93d462a5818116f93aa638a804509dd012e7b5804a8217004c00a803a80973b1475488e508fa0e247af882d02160f9c43e866308020fc45718f7100963e12754cf7111ca11f41c48f5f105a042c1f3887d08020fc47548a3d1ea22b747bd8a949d530d7c472847d071220b41f3887d0cc620a42bf87111f1226b45fc8c830dde3e1c0d986830d0205b431083ed109a1d647544f87808e324c54e4f818366047a7bdc375036611cc08f829f02d20fb27bbc62b18fd042e7b583f908020fc4472847d02163dc47628b0910fa3dda085cf7107f210041f888e508fa042c7a88b0310fa3dea7a8c35f1efd042e1fc810b1c162a4c1af8c830dde3bec585410b86be3d7c20083f111ca11f443e8c830dde3e1c0d98f5108de278c5728f81021631ea7c3c87d0cc63e1a7c4c47d11ca21f4331857f1b3217cc34181b31f0f275c0238f809f0b3b1454d4f838ef61b4a7c0c87d0cc620a42bf871109e61ab424d87dd0fce1da4177806d03621a0c34085f30c42361c6cc4f7f8e06320a7bdcadd1ea22a5266cc57719b13d7e7b588e508fa0fe420083f107123d7c7b88f7b150a2bac5888aa310fa012e0d9837508e60a7c1f6816d02d21a0c08f857f00953dee1af8f7119520fe420087ff10ee198c58489f915360f847bd81b30c323df62be86829ef73014014802b13c6275c0d98375023d3d7e1af83f908020fc46548f711ebe21dc3ff8f7796122b8c7a88a9a9edf0bbc2384f638b1217727afcaeb16222a8c43e8f509ea70bbc3f14d0b836611ba490c6331ea5239623e88b51ae62aec68588e50b6e326c40d8a8b1d263d7c74848e5942e294c1d9882905f63dbc49089b3135a242448e8bf9071a0e3c7aa8c3d02fa2df447288f71ec63be47498e9106c20c6454580b51ec924863108a1713b2294c1d9882905f6366452c86090c1622b449089091eea3ddc7484f75862a167440d4921905224844e0838f1eaa30f40be8b7c9edf276452983b310520bec42889c1137e2424613891f1b3229641c685fb0c12182c55888b311d23d8c74883611ede2a2a7b1cb6b0626070414281e69a17)))) (q (q (ReplayFast.packedGroup 6 0x3c006800b13c60074401899917fe279c4f4835b067232944b2433980c6305400f8029005a3d4419c825a982b0b0c17b49e7805a00bc5ff86b50e6a0fc4007800d00161ffc4d189e3003a200c4cc801f0052106c2078a0d13ce29141d988e510620dcc4d6825d17f208545e7876b13152ffe007800d0016278c4018999003e1b745ff89a70836103c50689e711ca1c547cd881697ff1b74007800d0016200c5db8998940321a43df886293c72804007800d0016200c4cc835b06be269c4f189da94032ffc007800d0016280460a898a9f230dd47c4c0e318d53e0607185cd18993dd6212886897ff003c006800b17fd2806017802d0e0a280435a4e25859a0882696cc2712592ffe2df85bb133627d43888bfe93c7007c1b987131f110ae620d8a0c838f0ae44f141bf838e06fc18949e3855e110a032c0a11731007e00f85b71f21007e4f1880b003e01944f4835113c5007e00f89df001e00340058803103620644fc85bb0b7e1bcc37d89f5133628147c089da93db17ec4118832877316242fd85a083bb0ee40ee428b87720c4c145844293a7084c36c49cb8efa221a494c70d0da51eb613a83a680c316ac275401f80ca27a400f89f513c60d2c4058ecc803f018c030830900ca27b41f7801f141a18f471289d71252272c4f1880b0f5927463cb8fa4939701944f489e300c6003c006800b07e20fcc4b0839f1f2621a2494c5cd005600a40d480e1022d1eb6005800f001a007c506863d00ca27a44f689a3077638944eb85cd13c60be41a589d31396208c4948c4d0b5a034407083311226356c6138907125e0c5422189d1106e1eb442f8bcd18911eb6007800d001621c400e87ad1031274603289e913c616746cb49cb93c60be403289e90696002c006800f13da268c1dd8e2513ae272c06883311136244c4838f7493970eec2e6802b0052003c006800b022e31340cc8929088a17ec4968c271a19007e03289e90016003400789ed13460eec71289d70b9a278c17c834b13a2272c0158029101e0ff4410801f0662034408b8199088a24bc495890917f20c544278c3d0812028474d401f90420eec4e889cb003e244c6ad8c27120e24bc4e08e6b1f2e0c4c7dd844510a2213c61e82910a52054c1598177117127b66968a0d0016003c00689ed0c6624a4413862100ca27a44f183fd101e38944eb85cd05f20d2c015802912f227044e38d5b11460cc419780d1022e06642238f99103127b603289e913c634b4506880f1c4a275c005800f001a17341a585ad13da262c40c8fc316e61b744cd8bff140927b625a89ed1f8716fc40d4f8b8b9a16ba7c3c2d1086d34b671289d70b9a18f4436885f10c60b447c38f8b0212038469686809f1717344e9802b0052045c2d981a917993e1e4f182d11c4a275c005800f001a01944f4834b1f1602347c38797003a3f065b9898a976309d45d84fbd84523eee1dd84429f6f21c442f4f9985aa080c014802d0dba08b412d89da9a530d2c1f98d289f270b2c046879304f53e464f180651b2e27a27c0c02f00521c5c7c94f2b90a230f43174e7f84ba276a712c06513d2278c4058d5e9a5b155404647f3877602ec30185bd062a243448488a1136616843f98d0c9973066433e497d8e6e20da4a6cf2f10610196032894d141a00ac007800d001600b44be89df07920c94401834906f227e44b286fb190525f64f1894d141a203c0178029001e0034005802d069e25f44b28e2513f234b436e86ff0e061bbc35a8a05133627f470f87bb197213ca696c9e3129a34b45064e258df634b61a78c828813203c204833102fe2142669c39f058e09ea39dc3c10e752ffe01780290afe172c279497d929a28344f1802f0052003c006800b005a334c1788bff13ea25f44cd87170afe096c6f684ed059e1b3c1124bff99a6003c006800b17fe170c2e3899b13ae1c5c6964bff869e2ffa669c34f101e003c006800b003a334c4f686fd1905334e007800d001600745b589f9005e00a438a881b16e616dc7c8497d99a627e4500897c99a70d3c37c8c8292fb00bc01687130d691a6646187fd1142243c2d183170d322072491c625104e21442ee83f102420e8245ac66101fe159c02143c7878e225c4914179896613b2078c87919a501964f1894d141a203c007800d0016279c03289a310022664078834f13ae05e44fa87ff13f222d44ed837f12fa16dc2e889ed0df2207245ac00b001a003c4d187ff13f203c44eb8a0d100226641a7817913ea06cc43d880f044e1bec45a881d005e00ac014800f001a002c2db85bf1c4a045a45ac00f001a002c4cc88b5141938964cd857f1f3213aa696c37f1f1105e64078ecc81e3003c006800b13462834006800b001e20044cc85c1101e326a032c9e700ca278c4a680f113be28340bc834906aa275c2e6897c82f3203c40d880f103216dc0158029100627e42e086fb13ae276c0d9837f023d03c6506882908020bfc40789d11396007c1d9834f17fe03c418a890512122fe45ca891d136639a45268c3d066238941c78f2d1b3220c40bf88b70a52053445540f1876620a420082ff101e27444e5859d1b32341c4d989ad1ab62fe448e8331187a0e3c05080f102f23a6a5ffc80f103525f601580291f0101964a68a0d13ce278c007800d001627d44be89990016003c006840113ea203c4148b7f1252) (q (ReplayFast.packedGroup 6 0x16246ab8d53100e26fc61390211032343453c86ef1b5d355e3108d53100e027404c8097023e047405a8d570b56206c52e85bf12f229a44e084eb1232121c2d250238132025c02d811f023a02b40665021a03e2a244038c55013a025c2e68d531f86206453486dd1925407e62a85cd013a026402f863d0cf53d5e27a8f568d271a4c24950118ee6101c7344f578e6a1caa68acc730771315652885c118aa29d468a836714ca3d5c5448807102e34e436e8d2314f13d5e43a8f569b532f9c542882100be026403e807b00fe172c742901b150229b439b90109a2b17046d485c100be027404c867b0b9632c45344c5594a234542e0805f013a026462a85cb1b5219ea62aca6914a2345480f85c118aa201c5448871203a2a026d4c63d1b51407e2e08f571b51407637e881e9b5b20941d688309a2b29441b08d148a8b15142a687ae97cf2f9c43688771b59334628885e897cf198c2db8cd11eae2a2480e8be714a21744534901f1af7201c6bd501f94fa1d14540501d9eae2a2466887ff14fa29d43a28a810de6320a5b6c70916d933467ab87ff1512201c33185b719a229d26d6ca891b5a36c280dc09d01324066319867a9b5b201c54086f31bf621ec53286f31906354e1a88d5306ce36b280bc347048a0d0280ac13b07493fde48c8ff70b41044e08980cea02703d432d500b8e6e402c34d50118bf620ba807cd2d0889403609d85ee935f027404d89aea0172ea44da882e9eaf18f47ab500988e610541f64caf995e1b4a803c09b012e08541bb825ea00b026404b807d00f601fc08e811706fa0ddc05a858d14ba0be41dd894c860f224c18349bb937629f2801c74d09321cac2af8484a003103c800815d171940064018067081e0db4192833f073e0e840e8815b03f608dc2354fff85e21f7a76dc7091db53ff61f189da9ff70d0c71283409ff309dc3984ff78fda205a7fac3d107a601b2740c6f31d012eae39182a517561d827f9c275073e0b443964739905e20cc39c83b71155240e48189c49fe319247f7c1370bd9164629e816d00d9163e2c785908db31b6416087e09fdb16fc40e4feb8e1a3fa610986d29a671cf46994fe790de31947f18f5b0ca23f9620f88629fc721bc7f0c7991fbf10744304f5b94ba004c008801513493bde43c8ef585e21f9a773c84f187a05dc1598b7c9db71c343b34e858afe21f434146a1804e00943504e7786b6302c6864e6d8a4e261a6a8c6950b3526365288013002a00444c64d1185f20d2c197448d9aa23442005c00b091938c60058f5a8217002c08548998016226267cc00b1de9312e0058ee6980b002c77b4bf180163a12041c00b01052e9e0058e768103002c040403b801600ea042c00b010900f6005803c974b002c736403f801600fa50ec00b14391d5e00587568c33002c30c476180161d825c9c00b1c612dc60058cf893fb002c62549f9801630124fac00b174d01b6005806c93bf002c5d249db80162e4a4ebc52d0a250bf60af813c811b1bfc379896503ee25c2017c29704f100b60b184708057059c0db40298922122417e401f83be07645cc400f86e6103c6f2400d81d60d02005c01f001e0034005802d005e277c01483710b822632014c02d0b6e007c01580290b820232017c02d005e0d242db801f005600a41b0808d9db6275a017c02d0b6e007c017802b0052003c006800b0b7e17042dd899b13ae27d40718117011a27f425a85b30cd613aa046c08d13f2003c006800b005a17044eb801f0b6e2fc41bb89650df62dc244ec89d17b9018e3c88f9e805b002c007800d011a27e400f802d13b6275c1bb896500c6278a7eec78d10c12816435886093b7018c007800d001600b400f89db13be02344fc836f14092fbe3dd867e941b1c3463449db811a27e40168063003e003c006800b13b6269c1b98a0592ca278e37d881e93b710ec18480ef005a276c113838693b7276c007800d0016007c4f189fd042a018c04689f9103e206c36e86f30df2201c502899b096a2fbc5064fdb897e16d27ecc0e31d7a16d42e784be9faf162445e4fd581d60d1a7e9c15900393f4609e85ec9f9f106c7b54fcd88de11ac3eb887e9f970b543f04fc98de6207a7e3c5770fb93f060cf80f89cff1b7440f402d805a018c04689f9003e0d0c40f8d390df627f410a89da805b018c04689f9003e00a40168fc1067a207c36e86fb1cfd3f1643588629f83018c04689f9003e207c69c86fb13fa37944ed49e3811a34e44fc43398dba205a15cc50f0efe1caa031c349011a27e400f8063005200b469c89fd13c60ae44ed821504ae097416186dd0e1a0bdc19c88168573278c04689f9003e003c006800b0df60d9440b89a7100e0ae24f1c01f011a27e469c89fd0692003c006800b1bca0d044b2836913c50ce600f8809100e27f4506841b1bc9023600f800f001a002c4018999067202341a483610682278e07189d6811b003c006800b13c6007400f808d0b7e17044cd89d71df63f02046c08d10353e96345868d11213e6e2f48f998ac21caa4e8c7930c9621a20bbc17502ee2142046c339003e202440389fd141a02341a380eb13a23e4e36d85ab10d1023640489fd0672201c5068f85003e087404686511ea303ac4348bff8d9e16d219cc01f0672202440389fd141a10ac216808d13a212f432789e98db6279e19e85b48673) (ReplayFast.packedGroup 6 0x408a04bc81b181e202452e809714f1026e03f807d00f6331c2c68a6500be29c404e809b1a961ea454285c50e6a16ec6908e8f0dfe201c5408a8910e61f9a6a5c07f00fa01ec663858d06be26ec534805b14ea1c443838a8114f22024652493b8eda24ea6a4c36d08360cfa691c4011bbd31fe31285f70cb126ee02d8a7518fe1bf43768a81137629e263fc05b14ea017c53885c318fd347e212833e99db038c1b88342998f016c6a54c7f80fa01ec03f8803205129f64038fa89267006409e47a980b636c232ac5cf09e5171602d8a7500be29c430188030b8a189c4d9882f0fd23b32313c05f14e2016c53a85bb00fe01f403d88030b1a180c48c8d211036303c36e87ed1012297468c8a7914a2401c77d8a550e0629a22e2c627069201fc03e807b0b1a017c53885bb06c20d6c5288a6520461ea42e78a68812f016c53a809b012e1712313c07f00fa01ec68f858c8b8b1c24682448d81760d3418a40998c4e31fa02ec3b31061016e80c865500b60d2440f405b8b8a294404c880b14ba038c24689331512016c53e883900fa01741a0834310b2109469149af839e07ea02dc48d0b8a294402f89af0f4e221c02d837514ba202c04c405b891a017c4d787a7110e1714528805b0132202c7c48a5c8133195402f8d7d14e1016e03f807d00f6331c2c6848d00be26bc3d3888712662a2404d809900ba016c1f6846b083629744058df2998f123402f89af0f4e221c32a9019102e171452889331512202c52e8c5581c631d24d7ca8112662a24246887314ca19544d78d5297c709dc39649af935e24cc544848d10e6299432a880914f240643868fc8935f24cc544848d10e6299432a85c514a226bc405880914ba29e480390191f9126be4998a89091a21cc5328d530cab12342e28a5112662a2434786dd0dc21bcc37d8a79150229548038be310e61df452e8a6510163152246c9331512195436e86f3091a33b232ac5c514a224cc544809b0132352432a9019135e0dec239841b198d26be80c8a65135e3f2666d8a54935f1714528837d203226bc1a88a5d0b8a294469c8a791a1f08545cec0e3068526be80c881e8cab2a144d78933151201f403d807f0b1a343c7e48a650caa29542e28a51103e354c2db87e910162e7480246558caa26cc5c487e910313f264998a8900fe01f403d858d1a1e17145288fc906ea40b27e4c09b0132017402d900908e935264998a8900fe01f403d88010b1a343c02f8a711a922a042dd8fc8a05f083419f502d996a2972815c017019940a6690858c99db33b454049af92662a2439b89af1501409e2f383a09b4710544304d49926635245444ced92662a24347809d01361f943be8cec8b8b017c53885c514f22dbe2e38d388b8b017c53885c514d2368c3878a5506d22dba6d1c5c514d224cc5448da318c1409600d84a296df1c2c5b7433385f20cca810c86f085d355624786032015348e783872c8b8b1be4810868f09823554691872100be29c42e28933151234744608a5c9a471be46918d6e9aab1be44998a891aaa21cc810ca651b570d9c6b74d5592662a243c186f900be29c42e2809d01361f943868a551a6b0da440f4cd7883633fa5f3c6f91add2dbe5408a6d8b8e3f22530c78319ad24ce03f807d00f629842c6880700be29c47848a511afa29845368a650d1e017436e86fb14aa0dfc6aa893294c32004542880700be29c42dd86031aea2a0453089bf184e205c69c8d590dba36ac53c4a6180be29c42dd880710022a145368a650136026453083c916de34d42354b6f900e35d45408a6d14ca0fc45f38e6894c3017c53885bb100e298452e8b6f102d298602f8a71100e29842dd8d75150229b45328b8b17cf1da43d48d3917cd317e2dd8c5ea03f3624427501b8c06356280cc05f0b7629c2536ca6d16de40626aacd5503fd2dbe36e86fb0dc21be452a8a7916de29a280cc8071aa536be34286c49aa7206440b85b71aa536a61b28ca89aab026c04b8261039a097a689c26104be07340ff4c5586a23152649c483097d315640c86e10df22f9e53c8f0f14d129b652e880f013a025c1a8881910361b7437086f90b6e29e46498a68911f223c16e499787760be418a4663802e04f202fc66318aa027404c807d00f601fc2c4805f14da173480c4663932e344c532901f1512315433185d114d2201c3d4c09b012e01f403d807f102e206c36e86ed0df21c0c1a48a7914ea2954682826114ba07dc1a7858c8cc7265c6898a65203e2a2462a8be7150a027404c809700fa01ec03f866310fa2a0402f867b2036188453685fb0f52168405a811f06fe36bc37f8a548f53201c410894f12322fe44d9884d102e1ea46ac49979a2629945f38a85203e2a244108c55013a026403e807b00fe16dc331887d1502201c02f85bf0cf6406c534862114da265c2fd85891b5e35544a7891917f226cc4268da90ed21dac53a8e1f14f136be1a48c829aab027404c8097023e047405a85ab1aaa16926d0c60b1065344e62a8d130ba229a42db901f1512201c8108da1102d355e304848b0b3d344e80f8a89100e2f9c542843b1042315404e8099012e01f403d805d00b601fc02f901b0cf629b431085fb0b12355c6d7897910a229740718371022e0fbc7068d129b5f2f9c5428c55203e2a244108099013a017c33d807b00fa01fc80d8a6d0bf6))) (q (ReplayFast.packedGroup 6 0x1b748379043159a1d0c5b345479d3e199c74f903515822d7c5f58acf1012151c3ff8cab15993a7e5f58acf0a8e2f1c569903310be21b46b68aca91d723ac4714beb9d3e2faa81ac42d085616325f5c547192e2b4c5f58ad10a8e217c4368acb10721ffc56686f30e5a0b242c6842d1582202c6be4beb8a8e1ffc5668c9715a61bcc3cb885f20fa21b474c454797d610b420d842b0b1a151c3cb907f20fa41e4562454797d6106c562854715a62b3c5b3880920ee2dca5f5cac1206a217c405854715a641945679075158a2d7c6cb8beb103141d642f8875083e10742c69075102e1b7437e86d109662b1a832c80b0dce2dcc40b8b5f10ea107483a503585a240d4832508183661a02832c80b0a8e2b4c5628b5f16e6365c40c8acf17d716dc37e8b87158d151e5f58ad510be21c4439906520ea151c2168ac116be303a2a3cad510be21c443990650a8e163283acacb0b6e171c2e185af151a16b456380e109621632832cac515960fc4215842715822b0c4058b5f05fe41944898331103603442db85aea0cb0eb44128c27123e30d41c785f30bee04848324547a0fa41d4840885f10e62b045af88710a8d420636e907d10be21cc562907f159e1bb43778ac7154e15d46af8a8d008a12c42e784f0a0ff1b743688c6909662a9c3818ac6a0fb202c4048ac1159e41ee25e89e8a0eb217c4398ac520ea2b0483cc81920ef205c1b385b71d7a2a3283ac85f10e62d7c40c50738f12217a837c6dd0dc2410c567506d8e2e1f9a789c04509d52fae3be8ad08ccf107c20e858c88bf117c5f586671e262122333c05b0c32199c81cc2ef08e92fae22f8beb00b627f442081b10cfe1f4c23a4beb80b6117c424861905de11d4837846d0ce219d48388bcd0b59117e02d87ff159a40e456786e10d0a201c52b89dd14360f3c422884313f22b0c28c857d105241b40d981ab089e118c22f8a8d0fce1f8c2e0876920e619e45f58ac1067e080c6b98daf0ab625fc29f85e912ea2ff424384e315921a6c34f84a10b120a4423b895d0b3e168c181830502ae2e625f5c5c10ffe2b343708beaa0e715846b9833f15822fae1aa8beaa0db016c4fc857d108621143ff8acd20722b3c370867f0d0616dc83687e30ac241cc1a48beaa0e711cc83782d10b1941b602d89f90afa211434185b70cfe210c3ff8acd159e1b8417482f108ba41b482a858d0ac21564835853f09c61c72836ce9117d540e681c906ca0df016c0d5847508e621144fc81951c6541b6789880720da1c2c56385bf20de41c438686dd0fc6212417483cf089a118c22e867f0b7e20747489055067e086c2c68a7515a141c602d88411ea61862837c05b0dba1f2c2be87d913f2212433a847506922072836cf1320d7016c3ef87dd05de15f430c89f9109141a60738080a0cf064405950658bda2b22831cd2d18693c862a78f20a0c326fc5c5505f88020bfc19b505d81b202026c3c8211ab2203c6c3505b88fa2b0a82cc8211ab232844bc505782b22b4a82ac193032a0d02829c29505e5414602d866b03622e4c3f1504f842233fa826c48f2015412e107825ca093039c09b80b2a08f18fc31d858ca08b08743695043832a1b4c36890418aba01f281fcc69158140f63688ace9757016c2888509026604ec0368bab010540ee6508a848a932fe449a8851109a176c15e85490ef140e63bd8ad0a06f16343bf8ad0a06b107c2c690338f262b42818cac305fe2b02816c52f0a2940a6492882ea047064421750198be217a40b0813ca013019c30f5007816204f2802c05b10c6378c42f500380b600440854c418d0a31027f5c6030bf62c927e4cfc90be217a40b085350c3d3f262a7852b0b093f0e1f485f10bd2058429c861e9f8306442d74fa981c216ba2dec5bd033e254468c4fa384220cfa1acc0bb06b23f020ddc1b90376058c022811a9f3b016c13a87609eef05a41f74f5f8f12193c42f4f2d88563a5a783c64f1d831e4c42f4e978f2a218273bc2d10f3d39d63278e49896216b24d1c05b0026005400889a29be713bc27885330945378e0c88bcc9bc301141304db1808a097a6b9c2cf00f5355607585ae80f7016c03d4d5380b61944745801300223d6c01e803b068d352e3ca8b4880970c240254cf3844e33ca472c84b11c902f618480bc9a43201c7e1479d8b8e2f523cdc79b01161e72025c227009533ce4258d728deb1bd46aa401f804a007a014c0250051239618488e499bf20947964b7f904a2dfa05ec84b0179331e27f9002992716fc724498f85f6263a470c09111c131664fd8ec0989720a46f04bd586ce207a544c80710992a164148e969503203c7ce47f386b21fca0eec35703b929e64128cf294b3209452c45f9905617e253ac5611ce90176412805c94e31e1c7f54a69904e3dda526c829149929964148de294bb1e3436d4a5586e63e8a0e5c289039529461638f06943b155c649402f839e00ba4ddc0b11ebd1ea602d8013002200544c546278f1a2b9a2e2c05b0026004400a89a6813b337c04b409b80b61e5c5ea807d0dad025e02d8011002a004c50e407f83260d1a03ec05b18b101ee0098c4a80bf16ec40f405b80fe01ec03e805f14e2016c53a8cc70b1a025c3ff8a850c060d6c2dd8627136639da04bca650136295402f8a710b7626ec534807f00fa01ec663858d012e0d241b08a510b9e) (q (ReplayFast.packedGroup 6 0x2a3a868c36706aa2b6a867ca9f06ce2c32032c3bb06960be442789c1137e271c4848d5b184e228c19783311a1a2e241458315037e055c2948064a19b200444350cb885640fa619cc2717e528265048685186543261398012a18f1e6443047d58faa19f2862c3cd079601b2861c707013943061ec83d700d942fe207833e8ef3201c5e78c3d0ef142f61ce907ca1771dfc3c08010a1731cac39882cb0efe378a5f9c5d5145a2fca85bd0b7156a1bbc59f50b78dc21bec55b4ffd968a1bec55e405b80b63ff22c8c05b0b21002e02d800a9c63016c718410b80b6042a44cc05b113133e602d8cf8980b016c6024bf180b62fc25d3c05b174d004e02d80128023016c008401580b60052745c05b1d151d5e02d87569bb7016c6ed461980b618623b0c05b0ec12e4e02d8b9296e3016c5b849fd80b627f24fcc05b13f127d602d89f4808f016c023404980b601225e6c05b179901b602d806c93bf016c4ef49db80b6276a85ac293078932164048c84a167016c1cf83a104de04cc03650b18e161e14857c4b30da942b602d807b00220054009803f0da942ae34286e10d3535861bb8d60a1530d6c5b950a7854607fa852c05b04ae2fa402450a386ee3aca850c8711891427e4308d73068d32d61a88cb4a13b19f434085350b053fd602d8ff4a13705b41f55099854e0a941924d2d9a5a36b284bc05b13b61cb278dc5ad0b6a173c0764bef8f722fba6f1c05b002a3c6a6bdc05b06861b5c6f186d2981f16dc5b48b0b0f4e20b46bd8b4f17aa425c4438c0e97ab16dc2e585cd16362a7437e8bd49af716dc5b488071af6206c58d83670b9e2a72607c5b716d22c2c6cb8ae5181e218c216842b0f51425e60785b716d22c2c6cb8ae50f4e20b4328863d0f52221c7968b48981f16dc5b487a7105a303c2e688871e0e2d22607c64f0b6e2da45858d9715ca1e9c4168a9d06ce207c37e8b1b0b9612c4443886310be109460790958ab6424e2f88bf50bd2418e0b0900696d320245b44c0f87e216dc607881f16e61bf454e8ae516162c6c21285cb15f23fac59a906312cd42465728ae11ada2ba2847c0ad01d938d60ca8e34a11b0b3c10f508b8032005c251806b03fd42268438b5b10462cc2843c821104e2cba842cb5710422d62841c7310e560b2c13c507f80b6004c008801512c141f61648278a0f3155c2418512a0ef006c286827aa0eb016c284806d0c2204b42f64be98e1e2fa2832c0e9068d411e0f68e7aa07f1e644344f938222202c4038ac115ae08541a38f8501d616343cc8f92a06f19f433f85cb0b0540ce37085bb1931401e0c590069f831c143694f298bf63562333c1330749044608886671b6317045464beb8dc22b3a333c54715ae201c0888667103216dc6d88beb158e170c37e86ed0e062b2c5698acf154e29c47944beb9b62151c56b88070222199c40c86dd0b6e2fac5678b670dde1b845538acd008a16ec565857f09e61ab479482d105861f82794c58d208e3f025f5c05b18c22e1c63d82d1032a2faa6d8c54715ae201c0888667103216dc6d88ac71c9204442a38ad7100e199c40c8db1158e1b742db85611d12410c0228acf0dde2a9a6d8c6dd0dfa1bb45698cfb159d199e333808b0b6e16fc56384b10b5a411c2dd8aca9997038c66548158c763922333cf290b6e199c0ca8fc08ccf0d242c6807d173a0b0c1a4854715ae2b047488b5f08222b0c40a866719131c5c6d8481586922b4c644866705fe20a440a8349100e1c543878045159a2b3c12b876b0d0a07545c589c1122a22fc74fc5930d3d322612f80450ccf16fc563411180b6151c56b8807102e206c36e866705a204445698b670dfe1bf45538ac7096a1b5c10a8ac106aa2a345688c7b0f1e06445f5c0dd0215044633382d10a8e2b5c4038817103640dc1a486dd032a06440c685af0b6a2fac54685cf158e1bb437c8703159e2b3455384bb0d9e0d0c5608b5f05e2097c12c811103da40fa5f5c36706aa2b1420c8ac08ccf41942a38ad7100e205c36e881b19122b3c5b386ed0dde2fac5638aa70cce15d474f8f29951a0d9c1aa8ac51e522b0274fc3490b9e011474f8b5f15823af407181950376047274fcfff05e2116c12f811d032201f2644c05b20ca2b2c2a38ad7100e205c36e881b18c23a7c82186d30da22b1c81982cd097a12ec6bd86f915823a442c68ad3159a0d541078191031a1ffc546899915aa02cc05a80c10eae199c2b285810a6a17b45648c7f19120ee2832c54715ae201c40b86dd10364194569907520ee2b3c74f8cfb20861b4c819807d158206441aa85af0b9a2a3283bc54715ae201c40b881b20ea419456986dd1a721bb43778acd158e2a9c2bf85cb0cce1ab42798045151a0d9c56282f11bd941d602d906515a60b448239075159e1bb456385cb0b5a378c2d7507585a2411c1a487850b1a06442d785b50b9a1b3c546834320df0d5456050658dba1e9c37e8b67158e31842e582d1208e2e1a81fc0b3133140d60ca818d0bd940ce36e86d3083241fc03e4e9f96be40fc7494beb9a722b343a18ad08ccf016c2a38ad7100e206c1a488170dba1f743f08459158a2d7c749836715820bb45468c69159e34e43768acd158e1ffc02288830ba213cc24d86b300da09740d7833d0239151e2a3864f0a8e21740ca90350cce16345608b5f0592202c568872d1032) (ReplayFast.packedGroup 6 0x4c3cb8e54919f18f44048a9d16162be43d483670b82188e2da83f1179a15442ab88090c7a3eb45a685af0c7a20241d68623125a110c40f8bd505aa1b745a588710fc9188e1d687ef0fd2309c48f8c3513da0e3c2f98b29024217aa1fac0fd085610941f88d4b18ea08fc40483f5153a2c2c59a8af90f520d9c3278801169a259c619892d1652309c5fa8c350aae383a1fac0fd0856352c1fa885910b63d2c04b43f59a9603f4215823f12aa0d0c4ab834907ea217c5e687970f06439426180111bc6004c4c6910700390fd66a580fd18ea10ac11f885d0c9e3a2c85684c30b8a26341eac6dd0f3903fe10e807b0f2e38a207ecd4b068e03f41ea821d00f6190407f43d5901218f478c40fd9a960d041b78349068e31d411f880901fa18841fa8a9d16162adc59a864f0c8e01ec6b98b29058e067c2e38809101621843118b4d01420f541cf462390d636121fac21d0463193c03d40fd9a960d041b78349068e31d411f80fd043a3dec03d40ff843a33e42da40fd90122a7459a8ecf1e2902862fb85c7033e29dc51d8af9075a30cc5f983f707ea26cc4db89b9119e25bc451881f0cb611243118231117603f407f88cb0142035a78ac86310d2221c3c48d729d9f2adc7e28d85a20e2d2a6a5c23f101203a48658a9d1a962cd42e391051e2a43dc585819f219a18843238b2907aa0e840908d850bee440a6c2c7ed0fd2196c76785dc87ab1fa41d483d5169a17dc6c250cd90c63dd487f90cca1ef03a41b68b8d07920cfc6c6839f1c0a11ac16382950076042c13d8e8b21f53c5640490cb220a08fc54e80e91e2a0da487b44ff89fe158c29984849e2b44146a590cb01d208fc4048f1516160db419f90fd10e643fc432864f20060b04236847322170f740db50fda196202411f8d4b153a2cd42e3881f10062d7278cc86921fa35ca78ac8092196441411f8a9d1a962cd4074843b1e323c54594864722153c5640490cb1a962cd411f8a9d0b8e067c07491051e32200478a50f7956e43dc085864f21f93c5621d880915f22cd45a68887075a2fcc2fb8863136e188478a4f19833e20242e390ff1be22ca457c886910c218844358b4d075a2fcc2fb8f18a2172004884c88710c5441e2e38c36a20b20248658d4b166a08fc54e80e90fde1fa41f884250856106c57c810b1616193c1b39105219a2f1c5a683ad12ce30cc4968b29184e247c779cc35071e17cc779510590122c2c1b3810b0c9e2be4802885f0ab6424c5948c33220720045a64c33875a259c619892c9a9703a431e8d4b10e2217c87fc78b0f12042a6a5c23f1012432c54e8b4b1a96172c58d86fd22062024865823f01d2352c2e590ff0c7a43dc87e810aa1ff2c6c5a58a9d08362c2c37e8daa9a9743fc73a8809219618f4801842b1a9621a287fc80921962d2c11f8a9d16361bf487f9003085643dc881cab722030da46b750ff8c7a43fc2d6855f10d143fe4048b4b0dfa08fc54e841b1b562c2a17bc25f04ba0a7417b50fd969243ee3c98868a1ef0dbc7d150cb8bf243dc36d84bd0b56432a87cc7e91fd620ca87bc0e9067a08747c2810aa1eb309c70150f38da6087404e50f186ce43aa877c29d05e943b638786d4a1d7170440f50cba196400a11fc0e3047d33762df881e8bf31e5c3cc9002847f337411f85f906e20d0c1a0821d043610b401e807d09724392874c88710bd439e51e811ca1cb3a2c2da4cdd901217e41b88eb3085a10ac3d4864f08362c2c0718ced047e3af42da85b70b9e12dc58d803d041a337455b423f8bf243941b8801701b6030c63a8343068210b403e90e91ff6193c0598ebd0b6a17342a8855f21ce091c11d823f064a057c400885f110e0fac84c87e0a1d30dc406d8343068217e4216895580fa10ac4aa50e7823604540ad81b90cee217a4aaccf90c9e16d22fcd0e506e220244038b4f16023acc67680e3043a085410d801f007a030c77d80b3147a063408a8c05086a14660d68140803f201c4048b4f042a2afc10e80e314962a1c3f687eb0fd211dc25d8efb0b6216d459185b70b9a18840ca8703167a01f460285611cde2cc436884870bea167c4a7895517fa24d45d4896b1ec617e46bb812516b21c145a384a50d3e146400f50e586e2202440390e7169e3acc67680e3043a08542118cf921ca2afc77d85b1164616dc6d350e786e2109475950e586922afc7598365081e2c4a871cad721c3200c5a350758c7241d286fc78121bb0b9c3f050db85820bd286cc37518d5435e2e890d69f77201c40c88171afa0d242db85bf16662c647dd8ab506a60d945718b0921af33b40718eb31ba6330c03e4fbb8692201c0228fbb16120d445718d6119da038c0d48211198601ea7ddc04519c606cc0708e3f018e3eec17282eb200601b4258863b0ae613ac29c867a9f77011467180dd036638fc06390d71d8e2b8c068825704063eec23583c920be2bda86bc1f303d601b44b88579095a12542754fbb808a338c070881500f93cc640c8d7d069e0d845998ae311d73e0454d45df8bf6177a3ebc7d70f920aa2114c3dd07b601b2104c5ed0bd204cc284806c838f0eec0e3844306260a2c114820911d6079a032c82107fa203c35f868b00c90a361dd8821125e26cc4e08fbb088a39ac686828d1dce054c7984e2f87ae38ba86ac86d1891434e404880b15c943468688a9306a2))))) (q (q (q (ReplayFast.packedGroup 6 0x201c3f787e9125e24b4484891f1a4e0c541c7838d03aa02d409082630166074c4cf48cd897a376c2108423012d032e050880715ae007c5898809169e032c06880e301d62a944668abf042a3d2a466c5b706b6201c71485b7100e1fbc2e58b3d0fe60d645ad88cd120e342476c40cb8b6e02844038ad7003e2c4c1ad8809169e16d40658f7b16463d4438790ca9ef7201c2db80cb1ef62d1a78ccf151e31432e10a8d3d0daa3c641a34f7b8142201c56b801f16260d6c65840cb900e16dc0508ad7003e2c4c1ad8809169e2db455f80cb1df638a66d38b2283e335cc36b40cb900e20245a78b6d157e16d42db80a115ae007c589835b019630dc5ac41138e121b5a065c70519f61b5c36882151ae60e1c82a401f8226201c4048b4f1c52085455f801f01961b743858b2303e216dc2e485b101c62a920f8c0a1100e440456b41138142201c56b8809169e38a410a8abf06be086c10e801f019633ec76f807b1ba603ac20c8aa5008e16c42da83410b6e38c40c78649167a2cc408980b3133e07c473e8d3483e3174c24b848509da15ec28b41138b6e2b5c3f787ed022605a42fa83a118022c040f0898f03e138a600f80cb100e20245a7810b1a9638a418e87870db538a64038809169e032c3c286da9a971b6c3c287870025042e0758419068d032e4038809169e12f425d85191a362afc065834720ca03ac085899f01fa0ba4139c2d304e62d5228cc4bd0832105c86540cb900e20245a784b516461c0c0508ad706be087467c8dd31ade2a9200fc80716b2032c28c880710122d3c00f80e301d62a946a58abf042a346c20b810b097a1e763ce86da9a971bfc6a5401f900e20245a790a5157e1bfc6a58aa506ea43641a18eb3003e2c026a5c0a1100e2b5c602c35f21d5146640380a115ae20245a780e9214a2afc1af86ff0a3243ac552451981d2429487f80b30032005c77d837521b2374c51e8e29022a301428c40cb900e2d640508ad710122d3c6a58b3d0b76032c07490a5157e0d7c61b40cb900e20245a780a101963bec59186fd100e16ec0508ad710122d3c7bd8abf22030d7c40f4f7b86ea343a767c4bb0db5352e4038b5910122d3c0508d4b0196038c7674d4b95ae03a47bd90a5154a2afc1b08d4aa1ff087420b9064a14b0dcc6125083881e0e827bdc0e91d9f3bec1ba8ec7184a28f24a8c21506e61c344a84e29868603a44cf4dab8ef62d52536c9f9109125466bd8d1a8f3b03ac707401f803e420a11fc2c30fc507c676c8b5a81432024403823f01422a945a78dab03e216ac62e8ece83e3201c05081f11b5618844048b4f047e2a943f690a507ea2afc536899f01d241942d88c1d043a38c42db8b13167a067c880879d0022063c32480b3166202d42fa89510b411e762b08e1f1cfa1e72536c0a1100e20245a790a507ea2afc11f8aa51c5236ac87f8193100e20240508b4f14da18ec00a821d1e9529b66d58807014243fc0c98809169e08fc55290a507ea2afc1b48b3d0b8e29b400a821d0dae1c1c7bd4a6d900e20245a785611e1e387c5ac8a6d168d43fe403880901422d3c0f890a507ea2afc6d58621047e2a943f687e9068e16c460e821d0b6e2c4c7188b3d033e43fc3688561002a192459891010bea1e7432d8e7d12d6125c4ad848509ea176a880ce29154943fe55283d587aa2cf2852c807047e02846d58195214a01f44048b4f042a07c478c86d1100e2a9431d8b3d0b8e2afc1b48e7ea14b201c0508dab03e23c6440486db169d3c660ca856105a20c760088015133d07c66d58807101202845a7821b03e231741fa85ab1e2a1b6a0f8c807101202845a7821b1b563c640f884bd0b560d1c1a18195063907c610d8d3d0db6158478a84330326400c07e8e7b03e21c8278cc807014220245a7821b1b5612d436d8f150866064c7074f158ac2065416880129b57201c40480a1169e08fc78a90ff097a12d45918f19214a2afc38180a1100e20245a790ff096a2c8c11f8aa51e2a12f487b8dab16250c7600982c9063a074a852c21b06de31740f5819120060b0c8524f19900e08fc0508aa51e2a20245a790ff097a43dc5898367096a2c8c25d899f01d2317478c8abea1ff3c54403880901422d3c2da8191067a3d2a87ec0e90b6943de20c807d06da105c8018342a19b12f4865c01312cd420e10d899e9e2b201c40480a1169e08fc55283f5157e0da478a88030b5a16dc7bdc3f51ea339f440f4f4b9c1e1b6a78cc7031add3c561fa8ecf957e12d4714cb230e064402707cb551b0b1e443c7900281fb1e143c390028143202407e842d01d6194463a834701423d4458540a181fa10b4075834106de0d241a38651047e2024050886917fe2a7455b8b4b1a971bfc8754c3391ce22ba5ffc65101d62ffa050c0fd085a1944075834106de20240508c33156d028607e842d214203f421686511012352c0508c331669352e07e842d0ca203ac1a0836f068e021c7ba878304420c6c70240a181fa10b4328823f101202846198a9c8143202407e842d1b0a02846a54d859be21e0c3be8b489a9710b43288c331651028607e842d0ca23f140758341069220246a58809101630cc0504d4b969a30ce3c1886897ab1e0c4398864919f144484143f586de379207ec3f501fa10ac2128d4b18ea08fc31e88cf12aa16d44b3c4bb097a004401f49558436) (q (ReplayFast.packedGroup 6 0x3c941b1892e86bb20240eb8b3503360284567809f156e0d7c00f87ef0fd20d745a586ff103e16dc27b8a9d01c60ebc43a8b0b0776343416c89b3137223c448488a3062a110c22480b507e206641a381170406010411a44f7959e301455b435d833602844048acf013e2adc00f87ef0fd221c47e78b0b077634344d98909075e0d7454e43af81c617342d98c4910be10b45e6436392120d720ebc19b01422024567809f156e0d7c00f819f09ee075c585841b103e1bfc1d78b4a83af20240cd819f01422b3c04f8ab706be1fbc3f483bb1a1a26cc4dc890911460c4c40f822f06c6075c54e44f79012007c0cd819f01422b3c04f8ab706be2d3427c842b1f8a13da27cc8090336007c5a6819f01422b3c04f8ab706be077427bcc3716950ebe439886283bb3f145e3842d0f51075e55b87031e8e2c6a0cfc5b70b8e3cda0cdc0a110122b3c04f8ab706be007c3f787ed0fd2188431e86510c9e191c59a87a916520aac2158697169a17dc469892d12d6067c54e80e31d6a2c2c1dd8d0d136626b4484893503ba0c5418985dd0bb6028c0a481d70242066c57c888f074d066e53b8a3b13f6066c27c84fb09ee0eba27cca77147627ec45d8c5909f222420cfc5c70cb6196440f819f0aca1b7437f8b0b16961e2c43982e90fc9234e3f687e9184e256c4198d990bba0ea457c812118cd231e07183750689223e16383468fe71e2c50246979012007c31e8b3501422b3c04f8ab706be16ec40f87ff216d188e1088cd6899310ac216801486b308441a240d78c823eb204fc0a1013e20247c98ace813f007c04f834906b60d8406b82151a3a2e7454940d7813e0d841ad801f10122c2c54e841b2145027e00f88090fde223c04f80d101c603ac54e85c106b2035c5a684c9166a1fcc585841b06e6188a264c809003e223c04f80e3153a170406880eb06b2035c5a680bb01d21fbc3f687e91f9e2c2c1dd8315129a243439a88a111a216842d183b901f6207c2f984870d2e2ca436e84c9167e17a458d86b50b9607b42d684830075188e05d85c110121fbc3f686030b4230044ac81d511a603ec40f80410dba2d24434825d21f635ca1acc0bb0fde1fb431e864f0c8e2cd43d48b29042217d42d08c0112b20754469835901f62c2c020837301f30b9412b40d79012038c54e80bb0b8203ac068801f0fde1fb46cf8b0b01ae2be41d58315121a228446885a106b203e42f98b35033243547d6886d085619fc2aa900281af007c2e084251f8a207c3ff8b5c813f2024447801f013e2c6c2df80d700323d2c24584bf0c46193c5a68bc7203a2d2a245d0fd0ca2122a311c809111e007c04f8b1b0b7e035c3118b350c0600643f787ed0fd212fc2a0864f0abe16bc7ba85d315f2428c1d98d9907e2106c4d989ad13722c2c48c8909123a228c6ab8eeb05160e340cd8443055a3162311c0190c7a43f42d784bf143a17342af8a9d1f5a3dd45a68af9131e2ca42f4866f10bd035e404888f013e2c6c2df801f0fde1fa406b842d0ca2188c4c585b508fe16bc0658341214608e41b98245153a174c58580bb21aa2d341dd894d0e6a1ad46588b3e8c47083406540d79012223c04f8b1b0b7e007c06b863d118e262c1068c17068e2c2c212842b15f2188c00948c7803e229c45ac42b0b7b08441a340d79012007c3f68b3501ae262c453842b042229541a28b0b06ee2a742e985af0c42191c2de85f51651229e00a84b721c9035e1068c17068e0d0c58583f1084a0ddc57c8c571539027e404888f003e1fbc3f68ed9013e262c1068c1701960d1c1a18b0b084a10ac1bb8af900262a741d5864f0962170405d83150b662fd448685cb165222847588b34813f2024447801f1e963d4432885af0b962cd42168809111e007c3288171013e089c40587ef0fda428c5188a9d06e61704585819f0fe62d347e28b4b01ae17cc2fa8ff11651035e05d8d1912b22ff4469896b01f222d406b88c7114d3d4600884b109153d2e215821120c93b66404801f0fda12b42d885b521ca2fd42e785cb0c4229545948a9d166a2c2c2fa85bc9c531e5c8574e0f842a2fa26d3c0df068924a63c18928911f007c44782150196255421587990db60d1c2d5903e9a1312ec01f48cd81d617e2447c215003e032c1ea842b12ce297424586db0f2e1e7600a899c891743f4327801087ab032c1a390650bf23b3c01d42738b8216fc54a40cb885a3f5200fc80710122d3c00f8b130196122c07180eb154a09cc10e8cf900f616b42b0863b07aa1b42139c80710122d3c1398b23096a1e72139c48b100e20245a780e901c62a9407580a115ae007c58985c9111e1e7425e84bb2006267c19f838704e6383c36942738d9a094c139479d900e20245a7879d0915223e1ad833b1cfe35ea245c0cb0142201c56b801f16260d6c4048b4f0b6216bc25a8b2309160d1c78c8cdd0dba1b4a245c80710122d3c06585b1096a2c8c2d780a115ae007c589835b043a085410d8e31157e2cf4381819d8b86207a065c0a1100e2b5c00f8b1306b620245a785b7019612d4591819d1b4e2afa0cec80710122d3c06584b5164612ec2d485b701422b5c00f8b1306b62a1c50587ef0fda1fa41138215184a0d1c1bb83f1154a233458083ab1a12110c222819d01760c54482890d123a22841c685a3103e0a0c156848b0dfa223a684c3ab06b6) (ReplayFast.packedGroup 6 0x67c574812315521bfc1558a1f14b61fb43f48e03136a26b44db8995126a25bc03c85db1aee13d456e8ae7096a2974163873280f306042a28079124e10320ecc80b003e0d8c4038aed21a61e64224412386c6201c405801f15da434c3cc819d15b6048c31e887510c9048e405801f100e2bb4869819d15b63f9c575879906c637c456f8ae10246054e70f8add003e202c4038aed21a61e641b18df115be17dc0cf8ae90fda1fa443486211aee25ac613895b105e176c7ab8ae68247202c00f880715da434c7f38aeb033e2ba455486ff0fd62b8c39b8e031366245434e815303be0764560801f10162b8c3f5819f15d2201c57690d31fce2bac39b8e031366245434e81d5135a24743f485f72016287c52d89e10fde16ec24884891fee207c05a8349064a0ea41e48ad902460e3a0cec8071016007c57690d3033e2ba455486ff06ca13dc265886d15c2067456e8ae70f3212d436d82c710721cb2265c4cb09ef202c00f8363100e2bb48698fdd15cd132e405801f033e10ec1b1880715da434c3cc8887089318f44344363900e202c00f8aed21a61e640cf83f1059a107421382c915b62b641b18aa9099613dc22487ff15d51126405801f033e2ba41d684fb125a309c22444f78e421b4a265c4b514ba2b9a1b1c2cd100e202c00f8aed21a61e641b1801f1016201c57690d30f3213dc42d82cd083a109c56c859d15c61a5c5758fad15c2067c57482c90ace170c247880b003e067c57486f321a613e44bd89471966132a27cc80b003e067c57486f30fd613e234bc80b003e067c57486f315b6434c3f587371b5a26cc48a869b17d2123c56e459d8e121b4a091c1231d4513de405801f100e2bb420e82c9059a434c3cc86d30db613dc570863d07a913ee1b28eb689ef202c00f90d3096a2b7425386dd15b6067c57487eb0ace170c27b836515521c24571848f0996250c4ba84f989f61a6a27bc80b003e434c25a8add0b8639fa224c4fb1b590d8e56e81d7896a43b20cfc80b003e201c57690d3033e2b6c43983d51016007c4038aed21a6067c56d88730ca2193c7ad841d1fba007c224419f900e202c00f8aed21a61e0c0eb84f9033e18f45708f0f033a2b720cfc4f71016007c869880715da0d8c3c1819f043e0b34434419f803e434c0cf84f906c6075c10c8013097a2efc40f419f803e202c27b90d3100e2bb464b8aeb06c6067c57187830fd6021c5e2821f15b207447878add09f636b44d989151a2d13ee39a872d15cd13de405801f21a6201c57684f906c6075c3c1870d041e13dc27d80e705b113ee68486d089ef0d8c00f90d3041e084c386880b12ce13da27cc01f1016067c57190d30dba1be456e84b509ef3b7c57342318ca208c2224c80b15cd0d8e00f90d3100e202c576878303ae067c1b18ae10c7a21c41eacccf15cd0d8e00f90d30db6007c4058ae321a612d456e86f903390d766b78a8e85b332dc2d741d7900e202c00f8aed21a61e0c1b28aa90e1a1b4c00f880b06ca2aa4869820f04261c341ad8ac108764344409819f15c6201c57687830fda3c3c3688add12ce34243288bc501c2030c64b8ad90b5e02cc57583ad0b9a04dc7f590f9091e254a0cfc80b003e067c1ad81d683bb18f464b41d790062b020cfc01f100e202c57690d30f06387c0cf8cdd15b9067e00f90d3100e202c57687830e0a33ec70f8add0e062aa45388f5b0ca2200c560819f1f6e2b820cfc80b003e201c57690d30f061c1467d8a711eb62f1456c8651192e2bac1d686d109761b4c10789a50fd2067c48489b310663c5c2f98fef15bd067e405801f100e2bb486987830e0a33ec5388f5b178a2b643288c9715d60eb436884bb0da6083c4d287ef062a02d443480e7031a02ca0a9c7eb03c21a72050c42d0c8621a204fc18f074e38d414c827a803f054c04f801f0142202c0bac1750c9e067c42d88571aa6068e10e834707aa16ac73c419f82ea193c328819f01d20044215909e833f05d43278651033e21842158096833f05d432887990f1a3a2c4aa899c82eb068c0cf885f0f0605d20d1c01721fa068c215842d12cd068e87e88690d9e41920cfc19f10d223342198d090b69067e215842d10b225544b38097010a229c0cdc33d0db505d66328ce510c6217c2648e93085610b44668bcd12aa00442d98965003a16dc61b41538336075c404801f03ba2d340a98b4b169217cc3be886910be10ac21688710f522cd42fb8b911651054e404819b01422b3c04f8ab706be007c37f815316163f3c0cf41539012007c0508acf013e2adc1af81dd169a0d743d381d7033629dc4fd87e908760eec16c8363125e26cc221844917121cec0ba8153169214a487d88ad10d2218c46f8795110e1ea432980eb03460d04077838686c702844048acf03ba2d341dd809f156e1bfc0eb835f0fde0d8a1aec7ef0fd20fc4212842b083610b457c8b0b0f520ecc756892d184e247c5c4838d16921cd413187930e5907760eb819b01422024567809f156e0d7c00f87ef1b3e2c2c0ee8b4b0dfe0d741f8842515f20eac756892f06c7242418a859d103d0d76404819b003e027c55b81dd16961bfc0508acf06be43540cfcb35033e207a0eecfc5085607720ebc80903ae2cd40cd80a1159e027c55b835f003e1fbc1ae8b4d21aa21b46cf83f1084a10ac1d78b0b15f2077454e83ab1696))) (q (ReplayFast.packedGroup 6 0x7246fc6450029112e355844b07d22e7449985e88897112c1f48c8b07e20b441668411084e0b0c21085e911be200408886db16ca301661b8cbc96cb2d7c5b248df9d46322c24386dd180a32c4738444b8896237a7abca210bdd237e1f48b9d1eae237c5104f5787d217ba7a5cc5f15e9288600a80111442128a499c645002a114e008899c88973a8c64583e90d56021c16882cd058617bc75684e309ca114c499841712b21b6c38d8f4b10022124853844b04ad3d2e22a8f4a92b321e43f14933810e0fa435585ef08a617a449984311d5a138c16182d11d46322c4ac8633110a16c4424815f200d313e5aa882915f525667a887e30e2e21dc2d8833b200e019c0af81fb064a2562499c087083a216c424880107ca057c49984a288a70fa42f785e908a6191c627841718020b341688c8b07e2121c36e8e709ea302bc4c74e718c422d4c51c86330db6251c61b8e7110a2270448a869b1d1539c65a38b590d2e3a02627c3e90bd2191c04382c3059a0b442188c0107d217bc75684e509c6322c1f884870db61c6c6278804980339c45a94453810e3ab427284e305860b447518c8b0fc6300420b84531e97116c2d88f3781623cdc4dd4c0190b6300279bc98f023d3c9651c8830989f1b7400f894706de255c12b81d50b5a313c40b863301c628d278bc01f1afa2cea76cc8171d9b16fc58e4eb7803e3ac674988189d5b1284252801914413a8e270853309493a2e6be8b329b7701a403583ea9917135423f84a0986f322c5768811169d254e0f782a8921b007c68b46ab921a006c4a98c370d5635bc6c18013027206542f58db30a1209dc24e872d0e0e1c443d14d83859a35de13881d29adf109c2148012986f254c486801b090e128c1f484a100d614cc27284d50bd2065478a80131cf230da686ca3916a530de0ca80130586109c208827100fa30dc40081d304021c5c6864d17a1a22062686c6330bde22141cc8848986f3fe44a383f10dba32c400f8c37103235f41a482570c6607546278b32986f3c5461b4cb1924e32c2670cabf1b522c4a4a9c6a712a5336e522882915fd32ce16882c90e59254e00d84a307d201a44a94cb1929a2d6a645c80d101e2b9262bc87d0fc5313e00f86210d3e205c4b98bf910a21a5a61bc71b180b1f8c600c6331105254e4a98b9d832a06342f54953802e254a502c42d0856004a4c7c15d0279256600f895893170bec6454163823604740b180cc92f72bf45878ad31672315c5504977883643a24acc47d15f5255627184d50b59254e09e85ee929b20845a9445388aa114c3f149479b762d02447c915111d249e4108b54921b1a9c1f488de91e3056459a48df8c8a17a2469c6031665229e1ad8c84911f1a6c5a0481f87b201b2409c5330939202e1a4834f06863d6a404cfd312e1201e0368509174d199e7fa86668fdf06440c583a68fdb203c82f47eb80d201ac1f646f590fa420234ec01f1d991a5e2dd86331679189e1a485f9803e20622b3c1f706f20c922a2c01f06c2313a18ec013063913e643e8f7c89ef14cc29c86828893007c40b43d5882e11ca1aec2f10e1a097a03cc06b0b0215542a7872b16a9007e00f880b00f10aae295848483bf07ac825419f8afe33820cec305117901e603c880715da067432786511eb5067603c90d303be12f47ad880715da0aac20f819d15c2067c574835d096a2b742df86fd0b5e1734868881e8557434c40382ab15d90d7603c90d303be12f47ad880715da06441ae8aeb21aa3f9c0ce8ae086bb01e486981df097a3d6c0708a8f01ce12ec2d48ba5031612d456e85bf033e2ba437e880715da1fb43f4844912ee2b8c69a8aa9041e189c2ce41df8b5a067c574880715da434c0ef8fe715d61fac3f4835d15c613dc1ea85b489ef17342e78ae10dea2b721eac19f15d2201c57690d303be3f9c575835d15c61bcc2db87ed0fd226ec224897715ba207c1ea8e82889317cc2fd85ed15bd0d764038aed21a6077c03c85b5089213dc20f86271c3e0d744324113841e044a27bc0ed0bf2005c265c6d10db61c2410f4449a1a616dc0cf8ae9100e2bb407085cf0bf22b7436886fd0e12200c206ce91103d0d7643a85d283bf16b40cf8ae9033a2b842e58add0dfa1734868835c833b202c00f880715da434c0ce8add03be0f563878ae706c71e3463041df9016007c0cf8ae915521bfc56d85bb19b5067600f880b033a2b8c0cf865300f2201c57690d303be12f47ad86510ffe221c1ea41df8ca6077c7ad86510b6a0644155c62710d1077e3cb864f10d216d481187ff1b25067600f880b15b6067c57487eb0fd206741ad8ac10dea200457541d983e60c920cec5c31016007c0cf901d15d1054e2d685af097a048e070900280f3202c00f819f15d2201c57690d30f3201e4109859d15c61bcc0eb8add0246076457085c302a62bac40f8adb06b6200456041539016007c869880715da1e6403c821303ae2b740ec8ae1033e2ba42ce8ae30de60d8c6f88adf0fd61fa42fb904c8247202c00f819f15d2434c4038aed0f3201e4109859d15c63f9c575873703ae2b741b18df115be21a47b5862115c217dc7018d831aed01e6403880b003e2bb48698799033e2ba40ec8ae1033a2b6c7f38aeb00f21cdc0a98ae280f3007c405880715da434c3cc83631be22b7c0ec8ae1033a2b6c7f38aeb0bee) (q (ReplayFast.packedGroup 6 0x46a4806871b236607ac88e85e90c5219148d751b380762fd48d351b1a35246528d7cd77041620226bbcd77002546b67fc808523571cac8b087a2a3531a9c1f451a7810602140408808a34b087419f51a38ed61b226c5d1611f36362a8d0cb0b07e62b928cfcb370c062d4a8cecb570c062ce2895c6a722551b3688e86cd1be140ee81d8c34a33729144195199986a32846db48a5902e2064520834916c2038c75e88a5023143ee522883321f62c045618f9715dd45be87d916f1585465e06f90029fef007c7fb51958c6617a28c9c6210cf9464603d90030689463e3198954a31b0d8454f518b95fa23945695189816200ea8c3c47d15e93c067808b00a30b2be41fc8b0aa3070ff45774f579eae266a129cfcd04a611c27cdc50f1f354606134917f85c20aa28bed0c921c945ee86481d2985b00ec01e8c2c9f33143c7cc517995ae0d6c5894e639cc62c3a8a7c089229e19242f651778a1e18d42f450e58e5a35cc87287a2a2eb17b42f7864b1b6545ce1c6917182f6049a78fc3931e3e0e3a89cc825227145360088131229945be1dd8aeea2db1df4432402d82d200b28b5c0670262020c13c516988da11c41bf8d8ca2cf2c3c1f98ae8a2cb02b401d51639c22095a8b0c72b05961cc28afc34f06c22a3a8aecaf717162b8a8a6d14d00d9456e8ac876b15d2293457e515995f229345724f3b96c22062404c0111011366e5a38f3b1b3520264d187a90026202418e515784d2020c10581d2a2ab2ba4569834f0629454e00889a30f52004c4b8801d0e6e42aa8a8c1e903a5453e04387a3226545363ca914b84d21cb28a4c1370101450643491410bd1451e571815915d145160ac8b0e96cb2d94568514380ba2b2a478cb53003e2d546be8b3311e22ce28a0c55b1b6544fe38b84a0a27b2bbc1fe8ad8a2770d7c641513987660e4a89bd0c90e5944d61368730a26704b409b913300d944be2f4912f0bdd44ce7768080a063371c818513186820cfc01d8217200544be0c78f50a25b20641a483251d2544ae25084e309aa33c425183e90bde01a480385b0a237446c428512995fe1004575449f9e8a127c29c85e8a2432bfc1fc8b10a2372bec1fc8b0ca20f0ba43f14f318c9619342294a75802204f24bdccf10cf1017e02f8b36911f2bdc6568af889cb0fcc58441fd8d4e07f2225c2c905860aa20fec97b223607f4240873119662dec1ce85f1032a29d20fec44b0a7212942718ea303fa446c23f848112f63cc4272888f223a1e6c8839121082200543228562a24327d41eb8437059216b42f183a4a20f1084890488fa20e16b2272c97b22363cc42258539094a13942718ea308fe121c2d6888f084e192c00a512790324496571834f159907f688d848112f6112c89289f503fa1f0e137873083fb44944bd844b13ea0f5c3078539094a1c5c751911b08fe120400d8f31224e10447168015100215840fe85f1073a1f0a893c6dd003e2d0440b8b0d1b5216ec5595125889614e4252911b08fe138c89285ac8f871f5c154823f0f86158c00a512592f6446c240847f1d4644942258539094a13942718487032a223c6598b7b0efe0052447c195196219144478014a24b109c21480150c961e242b14d9b968e2d646cd8b5aa2471c4c38b849e9e6306547985121884616b432280131ef9447e323911d179a217a88ec6470b59446e22591198d4e33c288bccb304de1cb4398850f0f4544560c89002a2270e1423a497b8d4e25ea888c5e10e5615843d1510f86a6321287fc0190a2243fa886c61100d9441e0ca864500fa005416886daa1a70224869510385a2217a872c1d30105420643a908094eb158400a497b92f6112c88185e121ca0654678801b14ea005272dc26d1cb6004a882c191031a02cc04050fb87660eb4562423f85a208fa869c08b0871114e00a801308a53cc6044818d1b6617c24bdc44b0a72121c1f48c8b1d4633c4252801909c6139486990fb0be2191c0ca897b11bd38b6177895892f7185430789f50dba0b4416682c30db6441438d862105a20b3436d801f128e0b0c1648c4f07e225ec21889f9055207540f98b5510a2270448a869f1e622b324bdc62105a20b340ca86db003e251c1618c4f07e2105c0dc85b11ac20cec12b880103aa25ec5aa8e2d102e270448a869f1469441641d87e2a1f7112c29c84a509ca138c6788ea319160fa424390fb2206065446f8c01111f2d4c16182cd05a217cc36e86330db6187c00f816b02ce223c40c8a3906921c5c3f1811f1106105c7415103889633c41f4801921ff434c2f8488f928e20bc44789b2a1f7006486986470be1434e0b0818d0279112e353844a8d570d4440c444b8d56112c1f48731073a17ba355c6a70d553d5e008801f21a51aae3558f57089543e65a790ed96e62d62874cae306aa2a6a7abc3e9173a43947ab8a750bd13d5e1f48f56a1cb0b44395444b8d4e112a869c085102e170c31984c29fa72ee47e985e8a19700442ac900ca15f40344ce41bf837e071a82fc01f1f6e2062826cb490ed62d42825c52d09021272811caff16b6239456a501d85f60eac1c74ff79fde3fc656888e515f53fbe23e8b00901b2d6c4068b4c9fcf2b5c7b88aa49fab022c2174fd39b6612040424fb795da0d3c56b4f93869e2b9a7bec645174b00540088ba49ef716b4738d00301d212dc01f49338022) (ReplayFast.packedGroup 6 0x229c56a467185460fba133cd3710061834308806d0e221c4c33885ad143a099c3548b648ce31834308806d05de21f48628ead0ce2173420791129a6f200c36e87131d6d099e2f8813b04d6099c01f84b710af005409c85f089c716b42e68d3680bf017c29c86a710ae12942718ecb0b5923c647882209c17382c7804ead8c2219c43378f6f00d9334e624866f223931c633a8470980b00fc01d85b296cb0bbc86282a8944343141d148f1858e448a42bc8570dba18cc46fc01f114b35f459b48858b7e2c6a42bc88500be17848b08856910b446402f48578c8a192400a483d8ac21e823eac6350c720052272c60315c113861cf82bf08d90b8e86290b900d909fe174847080bf0b8c240805f0bd10916178837308d507f63ea867a80bf0b8c240801b003207f441e805f0bde18a424f8c7105fa019c0ad884904fe1a9c40086470c5217bc75684e10c662214122870f1fed09163cd871b048a191451044e18dba21e438b8eb680bf191c02f425389ca2bda02fc2e3090217bc41e801918e2056c034849f0c5207f436e86a710ae094c44084a509c61384341805f0e1e23c2129c01918e2056c03382fd08fe094c38d8721231e21fc2388faf21b61b6a129c63310fe094a42bc1fd05c620f424086a70bde0064638815b00ce18a417e912f00361b7442b88a50e2e007c0fd912c914b0b8c41e84810bde006463886a700d2129242bc8571f9a1b74313485790fa18d423882e900290916172846b048a0b4a41ec64705c6120487286a71002127c23f801b03fa237c0358495107a1c6442b83cf0e421c6436e801f114a38446f248a5803e2d9440c4857873e09ec16382cb0db520f617188df00d6120487286a71d46127c314847f003607f4452870d180a215c3c386db058220f43f14857879e20f442b4c0590921efc66986da91bf0b8c24085ef0266439431481fd00da0f5c46f48a585c612042f7813321ca1a9c4008629003207f436e912b092a1c740668c05079e191400a8633003e128445285bc980b0b8c8958495090217bc09990e50d4e20040fe884910ee21e400c80cd0e3a007c36e8c05202e22962d388a4980b21e45b08c04a257007c17184810bde04cc87286a710021b7403683d7109221e425287171d61448e16082a8a1cb0b8c24085ef026618a436e90e5092a007c8ca9026a1cb1a9c322801503fa01b413388051fea0e7a85cc26722fd237e46f839ea15f08441694ed9803e3b62813c8171afa3f4e2df8b1691bf099c46f4f939f262b425b1cb631e630d441a98aac90af005417984d48d9b0a541cf45e7803e1b7476c44d58aa615843f144a1803e3cea24fc6291f36458400a42e385c644ac36681fd0dba127c2508ee50a5a2672250c4a10d4e3cc438c84d503fa44ac171849f0bce3e6c7e9900d23561cac42b884923653f4e0fe912b204e127a798d12b05c63cc47e991230a5a3b927e9cf3103fa44ac171849f0d9a1b747e945e79ff2179c4b84fd39dca14b477285e7003e0e9c137806d079a3ac2798c2e322561b340fe86dd1bee3cc4891852d201a3f4a798c2e322561b340fe86dd003e3cc429690b2933b3b942f38971074e09bc13a806d02d23f4c4ce90ca9fa7007c4cc834510313d1681391aa9e63403431490b923722662772c5ef07361cc24cec1930165127e17184a1225607f42f485ed041214b4287826f0d4e127c76584e3133a448c1cf826f02722ee4151911d21c9267636682e32256082413781fd0dba007c1cf83cb1d610b8e17186a7227e267489582e3003e1b3436e8ee5109221e47584ee5803e0f3c758499d8d4e1b3440242e389421a9c8958fd30d9a07f44ce8ee50c520b8c1cf8e05135619146bb42e3a25607f436684a10d4e3f4c171899d1dca17bc09980170e3218a479880cd079e0e6c26a84e30e3618cc0dc8f450c8a16c400989bb041638fc1288d769e8b083419f825103a53cc6310801f19622d4c7988f2507520e7c138864500253cc64d68bf916aa4134426499da15e09ac1cf83cb0e36007c36e9151041a3cea171cfd30d4e44ac0fe9175027246fc17187171e8a2e3c009878b04e2082c17382d285c746fc895917502723f4c35384a10d9a07f436e871d09c2450432582e30fe6004a171d17502663cc43c58271073e441c1f782e305a6085c4ce51078f1621cc883514183fa45028dfc6a709421c6427184d5223942be2f485ed0a5a04cc0364fd3a2563f4c77290ae868b00ec01e8349069e0d144d244a1a25607f42508e4700c646fc13b8013238704e41d351bf89421a9c89580631c8e1b3436e91bf0e1e3d148068629133200f401d801f2383202c40c51bf8d4e44ac36686dd237e0fa480651bf933225948dec01f23730d7c40c499d95a237f457344a18d4e44ac36684a309420fa4035870f201a18a42f48201133a19148dacd770432004a8d8c26b03a546a658583fd15c925c613b83a68d9b446436684e30d4e1282366c6a71916128489581fd235240348da870b23621b344b88ff9237a16b432291b8a37b022404381390f420e9c0e886da92e325c400e89a12377007c7df46cda36a07f436651b9802608641388d7706420e7a8dac6a7225612840fe91a9201a1b748d891b50e2e46e47fc85e90c5219140098271073e0f2402fcb0d15720d9402f51b9934246de00f8d7ca36b1a9c89588011916)))) (q (q (ReplayFast.packedGroup 6 0x1efc00f86dd114a1c5c81347bf92c2099c452801f0f7e20120f4c1e904da0aa23dfc62119a20bb436e81f32176484c40b8eed0b6e1efc3e08678a17717b48bb8137002242ec8a55213807200f48b1496184ce17cc4b08804a40706ac33a90bb18ad45f61bf81b308e925869018621114a1c5c00f86dd12c226b45fc88170b6e4754139917d235a2e2c3b48eed1492353628889cc9493301406e85ae92c31b7400f88a50e2e480c66d921303e60bb403386211a9a2584154851104d20ae452485f1174e00543e081831bf61a02909cc93164125860f982ed00ce336c310801f1a9a0aa4136826912c2484c2f8850f143a004440b85b701ce16ca90bcaf9186a2c2a90ac87d03563242909c137057229d24b0c9610102021401c803d186a095c1bc85c4a40718844528717003e1b7490187492226409a908c5091ff1483e284920d82d601b2901c6dd003e229438b9203204d419e8a090670021482e28882b91fee215a904c16b0649481e3b48e68a40b04cc2f846678cce01b2901c62104ce2294901880493370aa480a81e91926266a901d201222547ce2be91f2a4030f44176826f03e60aa28ffcff91bee47ee28490c4a3d70db419f495384da254a8e7c511231d448e7c88ac29d1743148594de38122024c223498d8022378a2a1c5430d85207e8598e2f103d2296133801f0dba22947458ab50dba18cc8f548a584ce229438e801f0dba47ec8e786dd0afe47dc8918aad102e16dc2e086331319448e21d88191e620d9c8918aa8a3f736a48fd82670e3a007c36e8cbd06920d4c1af83691afa2c1c5658ae1153245d4759864521ed15ae4a5856a9b53007c6d451fd8b7629ba8fdc267114a1c7400f8cbd06ca0d4c1b486330afe47dc36e8817225a16dc4c64cbd803e32f28fcc78105d210448288470898b20a426251f78e8e017c8f951cf9afa2aca8bacae11e8e2a627a9c36d096212b487b91ce931b15fc43e8f530dea1a043bf878103562632896d17515b53d4e2bf887d225a1d247a9512d80da06c489651f58452103c800839f04de01b28f9c7470a12183429f473d984e25d439e90ab0a4a35628f8c037006a1b1a8f7c9f5041147b63a2860f10ee15fc42484e70cf205942e885ed0bd2060c28489f9036947ae40b88190b6e17041a98a9b1d7a2b8a6d0c5090a7d0f0e1e18da0914b007c36e88a49ae31b742438d7100bd22964528ab8935f0a5c4d748a5902e206445285b70b820d4c54f8ebd15cd47a6248873d0d35479e43e91e58366067a8f1c3cf109147860c1815b0369477e2bf85cb0cf14776207839ea3b712b401f48a58c6622928ecd0f70681475e43e85b722fe19f433c81b10afa01b28eac5bf15e1474e1b28367151513ee5748aa909f62b6a8dccafd17162ba27b9c6390bd9099e00f8f7304ce46e438a8b231b7e2d628dcc267003e1b744018abf23722b5a8e8c60b0c1222aa8e7ca31226147362f881611131472606d803a84cf200c1334fed9afa18ba133c2671ee61a9400f86dd1fda472438a8ec3239a11f431986a30d5246fc7cc51cd8dba1c5455591b915853e667cc84dd8b6a13742d751c984ce007c36e91c8a2fb18cc8e54f9981d203ac01d917d0a1e3e6480c4fed84ce3dcc00f86dd1fda1c548e4d1c90dba205c8e586331a6d472e2db85ad1d7a16bc50e8a410bd217c43089006a393205c40c85bf1fe32b1c1a78adc9fdb007c7f84f739ee6200c3888713003e1b747f651918dea2a927f6cabf15ae0d7c7f68b229ee7200c7b949a78102269c041836d2321471e09885ec9ed3055c7b44f7384ce1c4c36e8f72a2770ecc17d838c9ee746cc00f913b08fa3e048e38f73154d471e64191c586be0da4546513b955644ec56151b3803e3b0a8d6c5bf15b944fe555835315b11a96352805ea2473e0454542678d46099a88cc3cb05360e7a865c603162d41ce8658bb89eaf192c8394f458f121f8a4cec78910c9099e3ff82669333108c210801284cf200c89f8267003e1b744cc8f9923561784288899d19660654865801322461c547ab499d9f3246ac28885e10a1226747a2499984ce007c36e8819227e017c8df91190d5246b428791b313320204041803b007a202a88cc13b22822ee42f8911719661424287806d223200428dfc511090a1cac2af91aaa3673fe413b81d30a1e1cb416787a29947328c427513f900644fa69ac13b1a6a2ee28c7c4ad090945fe8868d36a2eb3e0454951518bda17a4099850500d944fe89f87150bcd450609d8bb90f8e0e842f8910d02da14bc30f513f8dba007c40c912f95a20d7c55c512da21a139a895c3cb1c0a46c285cc67908ce19ea273c67f09ce19f25c2cb850109099e85c82670e261b74401801f0c920ae47fb80152247004c008858d2372259288cc19102d602ca85cc267003e42e2889d10d041142e638883390b6e444c1378209221a42e2889c2b9173612fc2d6510d8c1a4432872c5cd0de942e615c8ff71fa604e42f88a1d0b5a16d407085d29fef32cc7fb5009943a16d27fbc7811f393f4e00a90031fb509fe208827e84cf099c388801f1f9b1b747d7c633204d099e36e801f04ce1c448134ecb8a160052756c06b201134de2dd8fd29a6b17c42978ff507420e94164827a96cb17340d981fc84cf099c3889195143a1c4c36e85ad0b6e173455c8d35153d229e5a68abd1622) (q (ReplayFast.packedGroup 6 0x5643428a6d04ce1c6438d801f0dba205c40c85b70b820d2455081b3008a3e04671811f15d20344070834f15a60ed419589731ae20edc4e084079ab626046d786c316a20ca425391cf117e13ac8b2898f0b2615cc0f58e7b22a50ede5748621148629fc32985d51cd246e41f88181080e0f24235862f05d60b942a0910d22a22022195cbf917b639a41958dae876b056436e88170b822a8440c83490b6e01140d9811f1f022ba41a78ad30c42338c07080d11486280c53f88210d0a17543b4904d0eea1ddc7f6817d226a45944c781bd03d6244c8288c27123e1cf457e83b514ca0bfc1db8d2f12b944d64aa91cea25b0d3c695498f8b960de40d9804521ae338c08f8ae901ba45940f5905115fa263c3f68c31040645ea828cbd30a1e46ba7d7c27703a529b6133801f00f229b47d78fbf96962cfc7df8b349f5f3bb45a18d6d16653bb636e8f1702b238b66be8b38976f0a8c7f94a6d8c6629b25afcacf176e2c2a536ca6d0dba007c40b88190b822d7c5b0912d1f02386e1ad8a8c99d72a747c08ae494db29b403c888104ce1c6438d801f0dba205c2db88a51c92338426e85ad0c22443480384d9095a07cc2f886810a2a06140da900301ba455a670c5cb175319e45b2c4d90b5929b603c888104ce1c6438d801f0dba29b440b4a7582660322536c6dd0b6e20641a488a51fea242c19285ad1c92137426c84ad22ca1a040c291ae921707cc0f5910d22a22ee48d348a58c1a15e433c47d7879e10442f3d169074101e62f3801f0dba229438b8b2300f2386c59e40798c6601e23e0cb3d0b2f007c6bf44e7803e338203cc5e7169e414427388790b2e1f0438b87d700f229b45aa488b90f2212423a81ad13f901e64008ad716460bc459e85bb10f227d442288410a8a01e45528e2d06fe03c423a823f034e0c745e6855b19d51f5e1e787d68f83179c2738597167a16ec4008ad7003e1b7455f835f1039165e2f384e720a221e43078faf16a9139e2f3801f0dba44d43e085e720a2007c2738b651fcd139e2f3826720a23bb43e084e70e2e2c8c2df801f0dba20742cb822923962d522cbd05106f20bc443e85e7242a484c8be846d03622a941aa8aed082e0c742bb917722fe2ea403644e790fa007c36e871d157e139c2bf81b30b2e47b23e0c5e71dda2c045ad8a4520a2099c5a38b4f0d0a007c36e888b15ae0ecc17d890b157e1c5c59185bf0a8a2a9481382f110fa44348be8299054e1f045aa488b8bce007c36e8a75226906762c5819d111529d62f38eed20a221f4306910d04520bbc8c8871722fa012453a8b54a323414488682ef0c1a08a443e85e704ce007c36e871d157e15fc2cb9191036647b655283691039464631384749ddb179c8288eed16aa2ee48f68cd1218a267c3a392109ddb179c828801f0dba3bb41e5910d22693bb62f3801f0dba3bb489acd7d16793bb67768b548b2f16dc2e09190860b12242cb895d060a0c0c44547d7a26a2d52135c26b03de1f5a89ac74523da482c4fa8fdb0bca04ec89a899ea3db2ee4668899f04ee37dc1d2818d02662e4c90c505184ce179c5a3801f0dba338440b87170b7e2c8a7edc26f07493bb6308910d17263bb4137877f0f020c7409c83a49ddb09bc9058eed202a267a7d7cfdb23d93ba60ca8ee89dcb0b241d04e9f85d21e048284ba98bd2156c62b90991ea217b253ad10d05e218445c981e91f5e484c3df90ff240600f2485c1e106be0c4c4858905175222f474f881c94db1d1415c8a6d109217bc3148ee522c20f8c53a4a6d8e8a142453651eda3961d14036884902be17b27edc75d10920f5c03385ed200e33448f682b91fb545fe178837908da45fc2989194a2ff15f402f853f18ae08fc28087a49f9b431420884708f83173437a87c10e59266e00b80c88f7f0de40f982568bcf179c452801f0f7e1c5c7e647bf8f7e229438b8267003e1b748bf86dd0e2e266c8134c2d86e640bc5188c2ca4030eac1ad8442a3af2bd417d8aca93371d1438b860f10ee472c42482b9133617b40af806d0532277c3e087810cfe060c53a499b8e8a482c8f783d705da09bc4cd47bf8f7e179e45287170bcd3df652a8f7ca177103c74547bf84ce201413388a50e2e007c36e90bb0f7e48027d7d1cb23ed1efe3df86dd1b7b007c6de496185da48723dfc6851f5e336c3df8267114a1c5c00f86dd204e258431991d6a3ef0bc41bc887d045211b28e5c57d23ed258603584a505da1d240338af1243e27044c0881704e6258431988170b6e472c8d68a490d5607a41ed8b02a43f0bb4542885116060fc490ec37907b621f423652019b7a2c6a8bfcdbd16313ebe4528717003e1b747d788a522fe1cfe3a49200876b1cfc1da8e14a3e72bec6d68b0c8f7f099c3df8621114a1c5c00f86dd23e6475e40b8d3704e6475c7c091ad0d56486e2df8b02a2ff1c5c00f86dd102e16dc69b917f232a28742d651f3803e409c40282ed00d6188400f88170b6e09cc75e91ad0d562c3443e822922f91f2e04285148f7f1efc5c987490f961f244528717003e1b743109027221a19fc0ad85ec8f7f1efc02f8621114a1c5c00f86dd102e16dc69b827322fe07f48f981af00d9486615c92190025233e00d88cea4331e0489b521390fa32423dfc267114a007c3df90bb8e2e2c6436e8dbc8c1318244c349618a2212146a18ba68f7f) (ReplayFast.packedGroup 6 0x1ecc69c4305803e01e405683b700c20c144ed881f0dba229469c8819215216dc1b08a930c6633f2452c6dd1aba2a8240fca8d0dba2842404c60f10110c1603083b7060a1e8e00f87a28f6717043d947a395a23dc454f430580c20edc00f86dd060a2b3c305cd5d15390c163058061076e02b413380790e32007c3d1805f060a1b74404ce9910320d843d9cd7d15310c1643d83050b96212486089208f4701841db801f0dba1e8c40c836106b62a4a3d1cac5151a0d9c40c460b815a183c03083b7003e1b7469c881909860d842b6c5bb1531130e56585c715190ef6561836115210946137901483d32f7c4de406184ce01e438c80ad04a2007c03082df1afe2cd2030c01f00f2099c38c80ad04a2018416f8d7f166d018600f86dd1bf6099c03c8719015a09441de826700f21c6c38c80ad04a20b7c1bf804503d2130c3a889db035a047c08e815d186216142f785ed07d20182261c1e904ce01e438d8719015a094416f83b7003e1b7402f91bf1b163e6c284914f1a7220641bf85bb0ada2b2c261834f19663cd484841e984ce01e438d80ad04a227d43a982eb03d2017c13380790e361c64056825105be0edc00f86dd239e34e440c856d86fe011407785bb13422b2c06e834f023a42448ba81a71ef90f1609d8084877b27e402d86130a12017c29f856d23550b7e43d81b30ba23d3a128c251169201e41db825116a22c348548ad084a3094416f801f0dba37ec13380790e321c6c02283b7003e1b7440c834916c23acc0718d61206a06ea16fc3b7003e1b7440c8f8116c109461db80ad04ce01e438c871b003e1b744fa860f0ea6094416f83d705320a7c5cd8e111c5a011412b8203077a27044c08de716bd0efe585835b159d0ef61df83bd161636dc57c43bd808a32b45b0820d102e00f42db80db023a28c40c381ba85bf094403c80ad13ea1d4c30a82670e321c6c022801f0dba0b7c0f482a922c601e405683bd13ea1d4c02f91bf04ce1c64163822522223e6216fc75313520b7c84b87310ab61e8a1dfce631e220d6c64143bd93ea1d4c3099117103d094603c80ad13ea1d4c30a83b704ce1c6c00f86dd135608f412890970e62156c3d18cb3067e3cea1dbc80101590cae2e8837d018e06bc71f43058af236820e1d0a915ad02b605687c1015a007c36e881903862b5c147d05f06c20c120e1c01f015a1b7440b81c30b822a920e1c01f00f2099c38c80ad0dba205c1958819069216dc5ad871b0366011434b811f023a030c14780e112fe070c522890b0b5a392425691af007d070e1a490d715da2d645a38b5b0e6e2d3c3428a4b1416130436e83b7136624546cd8c3b0b26122445f81c306520c043628c6d111a24ea1dbc1b307790cae36e881916261aac1b38aed060b3e04552428f84ce01e438c85cb0c6602b45ad8b47169e2d644ba8c3b03aa1a146b886dd1b36309c39b8a4b14162a1c38d801f06120edc21d91e9077e0a3c522832b08261044724831c851f309c418882f051e182c1e2830511550efe1bc86330b9606cc022811d01c20ef46588a45239e292472491ae877b172c41785f316ca19ea1dbc30904ce01e438c85cb0c6602b45a38b4f0d0a25d46b88b5b16b230ec613873714162a1c38d82270dba2c4c4408dad114a2c047fa8ce123d217cc886897d077a20bc1df8cb1115e473c13788e70b5a40540f281bd007d02b60568267076e165c599473d9676171c55143b7803e099c03c80ad1dda3efa0c0c159167102b60568267003e01e438d871914da2d144108b3f16861dac36e8181151220644e08d5b102e0edc566912506c223aa1dbc6dd1f760ed20c0c6dd03022b341db84079aba2a6a1dbcf81224d060636e81811382356c7dd8817076b170454d418186f2172c3198b3f16861dac5a2843b1cd20fc40c0832b22ba16b451884b1095a40bc4d3432b86f218cc1e4890b0742450453a8324830339a40c083f106f2172c51b8a730ca617540d980451f020474571915d01c240441e483a10c5e0cac2a09002815b02b400f826700f21c6c38c8a6d169a2d2c39b83b70dba0ed4567840710310ed62e58633169a20845a586dd06f2205c2e08a9d03663e041da8ae51b0e2a242f989c30cf626542b287ae876f2d345a587370dba205c40c8349076e2b3c203c361069e33aa1dbc5cb0c422d344108b4b0dba170454e81b3008a3e0408e8ae501c20ed41db89bf1386309c4ca882f0f5e17cc2b2867a876f28ec53b86530baa40447348b8b07e2060457c862f079215045c6832b0f510ed602285cb036604740708769209a172c0d98045023e047406180c7226a45940f59051200e30c42f687a922ae4432195c2e50366011408f846b08223d42056ca6d00f2099c38c871b003e1b741958817103216dc05685c1154502b6319834916ae1dac34286dd036601147c0811f023a2bac05680e1069e2b541db89c1138624544c089951ae226f46f384a704060ed21dbcb8b1c822bfc25884ad007e242c80180f9841603e21dac5d106f206cc022811f09d6031c2b285790f6601b416a87be865720840ac868514da01e413387190e36007c36e83b5102e20642db85c106922a840d980451f02047c08e8ae901a203841a78ad3076e0cac4268973138235c420343b78c6603840688f810ed2413489a9165131e07ac6ad90511382456a1dac0791042))) (q (q (ReplayFast.packedGroup 6 0xd6c34e42b98e860ae2374c6eb0de21ba455d46eb963e1bac5574d71a2c200bc3984d3b8ede21a2250c011002a406425080690a5e3f420c0cb3b16662cd40c08b3c82bb22fc14640c99d4a0a32057c0af02ba0322675c685091e33aa697c53d0a6a1f9a68bc47d15f133ae791859e9807123c6014ce1a3162d6261fc2cd04492f7e5ab876b16b5286629e8766942345745a34933802624ca4bec2ff15b525de0e6803c91d743dc89848a58b5e16b450e871890b3217c4318a751ced20668ca8a110e3317a483185f08d5321bc43140a196be286202fc05f0ffe0282250c55b0a29070e7d6860f10da17a42ad8e7710c5028613380a109421c6403081c30bd2156c2f485ed003e1b7426e900700d2338428a41c38942099c38c805f00c220ec0e144a180be018436e880110be21bc250806100be217c41d82670e320f9c00f86dd0d5237ec73a47a3961a0d44573476f81123f521f3c42b10d1088e1b38a8c8143017c13380a10ffe1c6a050c05f003e018436e80a110de23aa050c06101421e543c9805f1002088c2f685e90e460f9c4be46a989ba2f7c80143e787ce35cc008900305fa0d1c42c884887cf40d40c590168447017c030801f0dba20ec47540a180be018442f8869107620e478285ed19a22e4481a872d0a12453489b876e80bf017c11180a1003e018436e88031d621b7400f85471d85028636e806104ce088c050805f0e2a1a8c3548803103229d473b879f1ed60b2c16283e7055244342f48a1d223a17343d14819803e217c43a8817103216dc1398ebd16c11c7e04480870f3d151e43a8ce481cf173407640a18446017c352826700c2151c38f88a50d5202843ca80e6920321d47f248a58f26143c26f910d0bd1151e050806100be1a8c36e82230e2a200c4bb87950a8e22946248901143a17c42f4818b142319bc62649018b6a334c4804547803e35cc80191c10b190286030805f0d4625dc401822310d21cac65985470a22018442f8875003e099c36e8a1101423cea508c7a9226e171400890a9003925de3c98e508447017c133806112ee088c3548c3f0e3e29d43cf8e7b003e1b7426e8a11007633862568dfb223930fe02f801f0dba1c548134a758abe4252508c0b11a7617c429785ec844725dc02f86a500c21e4c3ca893b0e2a1aa4073d1cf09ba400c0c580e701d600ec2f882230e52074a4e6cead0a2233448e688ce92ef018413383eb00be1b7449d8715003e200c76146ab8962447226fc50f13990fae4bb88688387070c431405f80be007c03086dd11d5070e16888a509ba2f3484a900280bf007c03086dd00be21d40e18b11102e357c35585b715463af457541c380be284400f86dd0386300440b86dd003e0184133871b0e3221d440c83490b6e251c61f83eb10d21da43cf82c5059e447436e84a709be1b0c12b897f03aa25d46138b5118763c9457b83ad16110fae2db806110ea1b7400f881906920184452911d0b5e0fac03e84df09b20b0c2158a7504ae2d840f9910c987f007c5858cb515ca357c7c08a9c8387018402f88751422007c36e81c30f2a205c2db83ea9753007c7ad86ab0b890fae00f85af200603ac0708d168533277c14c83ea96cb2c2465a8ae28387018402f88751422070c4344955830e064408e41c384ce1c6438d801f00c21b744aa85cb239e229426e911d00fa400c26f82c30856206468b834916c2070c0f5825694eb17b433d9007035e26ea02fcb6516a6099c5b2875f00be251c50887190e36007c36e8a751f7e1da46008d0d1f922ea44d9919f105d2ea600f89810d86205c16f84a70b6e3c4a5b2c26714221c640308b650f2a2ea25efc5ed031613725d4c6dd05be048c26e4b8186f207ac1924b6584ce284453a4b5f8a122e0253ac8870e320184434841d083e400c26e4a6d831a21a24d1c41d083e268a50ac2eb08d528461338719003e1b742588dfb0b59282e2149141010126f629785f09353209489d426b87a209aa305c86b0c15269e5c982b892430eb44128c27123e36b41c687351ddd099e030826710e624824d0c3f110c9263e1af8a1484cf018413389209277007c36e90269243191c49d8920865b1b1c19688bc84cf099c030497d803e1b7479d4339803e0ce249dc40709ba3d5c500878b2229248632384071eae28043c588a51fa523ae4758816921710ac43048eb8b6e447432390050b5d22963238191031a22942f8426790e2007c36e88171a6e170438b8266914b1374804481f836219fa404c37f08e51f062138bf101051ece0938c3f05b91dbe8b5813c8c171df442f449f8a22127a203c64710bd0b7e00f87b3102d0abe06e803a84cf007c40c8d7d1e62191c8ba425190b642f42f841c38c8e173c60280dd09b9058e022837f0b9e058a03cc983132a1dbc6d782af0f61018603080790f8102b613782511736267a03cc26700c201e40568719003e070c16f8801154a2b5c36e8d5c8387018403c81c301590ede8bc90f883872d645898b4f1002070a030c01f04ce01e438c80ad00c20edc6bf8b32876f1b744008acd080e2d0c59f8801159a0b7c8548b08860b1a145eb80290d35018636e801f076e0c1456780610c150c1636e801f00c2207c36e801f00f2099c38c80ad076e0184404830515a22d4469c8819215216dc1b08a9310f618cc5d443058dba007c0308305103f) (ReplayFast.packedGroup 6 0x3ada939cb49195a2d02857c2e7215d49c637d8abaa4df2af439b8aba98df2d146378b4ca4db02242879018a45348a4434438387060962837d15f20de2a32935c1f504b149a62ab8483204d39761bf8e5c8a3f149428f8658a4cf11249319265a2be206a931cad30de62b32930c04709d9497e20e879510c944ce66885e90bda14240968b932265497637c8448a4b737c442f841f110d496666885ed097e062c5fa5241a4822b928b8d1710725495e37e8448a4ab0afc3965253877e206a928c3710681493e37386ed163d29b638f8a6ca49b0d2440d524b85da07cc1304d458aca3512924c6e10dda2c6287ec6e721f9491e5ae8448a48b0d6c2fc524385da098415287e0a483365c585523f96c2206a87ec6fd16353676323808b097a34ec87e8d9ca47b2d1456a8e8f157948ee58e92398df22d0291bc5ad246b16dc2245233a1a2206a918c7a3103548be37e8b18a45b2d5c3798b4485530bac2358239055148ae3cc903f2453217c20e8886a44f2ad41a98ae29fd31e647f45143a2862bd28bfd17f002937060d38dc0a44b16043f051178df21bec5574ecb8426167228ac7190a2a409c03490069a771e5c69d4d9da0323b2c6ce87caa0170eec88b4fef8dee402a380c7011ae63fba911c735047d192e3258c62a4431e447f4521f8a22406290ec7910e65480e09c84292405485621390c6a417109c81f5205897a1b424fac9f51cc1480e0438fbe9a0334040094d899042362442651ed8a7212928e7c29504f5473658883fd15d5472e2ae85610da13efe7df83a6a3830b1416086d28ccf0b1c16586d283df07bc33351bf84de1d2439649bd827626f45dc51b98d9e1f8272fc0691cbd46be287878f17a536762ad85571a7d26f64de8d9ca34f342436d519fa2ba01f45e686d2a32305ac7728f048f430b443d05183807a00fc36b517f89722e0a8bdc0bb154945d600a80131ad545ae04580891d9617a28b1cacd05f22b8a8aec6d71ae61b428adc55b0aae1b428abc6d30abe1b5a8a9c5510d0145463b4901e841301ac3068208a29f44c4551514d936620c28a3ce170ead451641088511942385280fc821203d44ee3a18ff6a27309bc44c8730a26b2084651448d85f21232898ca9d1542056454d4f659eca2c2a896c1770889449e5768f7d15c9445e17c834b1e45215e42b8139228225c40404857810e022442b5111882a218a87fcb590e6e2d1a82bcacf15ae2b5482b8acca1f302ec18c4f2f85d2105c79750d78d962d2245cc9ff147e29ec45c509593ee28dc53988b89ad700fc01d85b4869b0d346b5509385ce084412f5077a0c62b9a772cee5074941c60759002a0d7467c419506785ce097a831c2f907760ff41a58f03184e241c4ae8f27106541460ff8f56a09b16b42d78a1d2019161627884ef0a661612816c3311bf6460a380c07b05ed1ba63748b4b156e1c0458d50278be240b42f64fa388423e8a695c34b1a5540460fa86b4a01b26ec2f850018b5a28742f44fef858a097a7f6c2a707dd33260718cc89fab14ec2524fd3807600f41a14f2f88e611b40b281b69acb35944274f239e5e20ca68ccf231a31399e73389ae9fa31da47ff4fc9818603640594a0b8f82004c6b78a0a97971d9c50c8bca933f40344cf4bbd977a10da128c2510e653efe3e3827a9e770be41a58f3b02b91936326842910c52ec62148a0a8f831f0409d8bb0941704e44b880870c9a282c42bc51110ad1f063ca82750f8214443994fbb8c9627442878793171e17c47568a19073a1cba7d6c4270f2a3e720aec82105f20ff41a5815c934f143c90289a69f33144413b80809efb451c5754f71904a20a45ad4f65a28a2c227abc26104ba0b041124f4f90fa0ba43a187810fbd3d261bb83589e7701945404f3795f63a5c83f4dd18fca37443ef4c7398e620ba74bc41d1d2d3cc66508a4c9e4f166418a4f198e8632ca789c2eb03ea35fa722c5d10afe391263cc57b18f11ce652c87389017400c405445f90f6117a0d1c42b03453b0e3298ec2813f065404f4f11803e3d22610c01f1841177e2c485de9e130f4c8004c658f1a101c7ee8c6510be194403e86db012e0b243998cb30a6241e232fc65f1e4d152641385489e07203c7814739904a1ce234cc01f0d313c1609d906680cb00d40324ee781263b9a3ebc2e50fad202e03d880a88bf200422f404b9096012a475c36d11d501e636f807889c712ec2714eef803e409a270c41109c13bb60c58f369d8b007c7f741a38f32068a761c01f0179027e043809e97571c9c5d54eb190fa41c26a9c64f1aa533ce1848cf29d3f19b474f4cff883233fa6b3c8111acd15162e485449843209c6104eab86e2435a2efc8230bbd36fe00f8dbe9d4b191c8494e9990fa41aa6bac01f1ae9324e00f8c929d1f007c7624ca5803e32926c0c01f1b01357600f8d5c9a9f007c6a74e51803e44b23e0c7950f81240632189008f7f0bac3df4e4185f644e2716d0ff19a1262e412898a9c23007c7b84e0b8b9a3d921d7c63d075d332e2e78cca9bf7203c7554ca9803e32a26f0c01f1e1133e610e8cf89b5f007c7474d5f803e357a64dc01f1935207600f881c9037007c40d4b6b803e2daa6d0c3891c15366e31b8fac9b17022c83b4cdb9096336a4ebc85d1e31120624089d68b230a9c2c84d7f86fe37826becb6915a51bc669c8b088dd7)) (q (ReplayFast.packedGroup 6 0x20145c18469002e03b478d810d020e07bc28085e90a6a0e642b141ef9fea0c9473381ee87331e2495b426b84d605d400f84b11a6e2d24924881684d7066c3238fc302ea02245dd8f85097a1e5c325917f082a2fd42d68d9308d2005c6a581cd01da1b44402810d020e09ac1928399001511a65dd8647010a2ee4756827b1a6a27d480a419b8ffe066a203ca750ede37c20cdc1750c8e2f1c0cd850f09be3a941ebc4b1097a0f5a0cdc1750c8e2f1c0cd8b5d080e21648f68557246d101e323840702ea10947ba88630ab647b2203c19b02ea191c5e380891776101c53a8859204237c2203c19b02ea022432384690a0a12c45fa8f1b13762ee42f8883b0ab6101a282c5d3209911a60ba84690b9e1aaa234c64702ea2f1c0cd83d796ba3bba0cdc1751f0a12f43cb8bf50336191c0ba84bd17ea192c4378089177634ec1eb80ed10762ee21ebc4bd0b5a2fd43cb8bc7011203742e7916b0e421b420bacbbb0c8e1d4c0ba83d71762141402f860b085a03ac43189cb18ea2fd42d78805139a233c2698341068e0dcc2348221032e073409688990d69182e28283d702ea191c5dd87530d5227342b6864717761d4c0ba85050d52182c20f8a58982f200c95c4c11969a366456749cd976203845c78bf524b2273425f46a98a0a0f5c0ba864717761d4c305841f22da1aa4608856d8b8215b2608c1750c8e2eec3a985050c16107c96248cf8ba62292354cbb101c22e3c5fa9259097e3ab450c88ce8c1714140ba864717761d4c1eb8bb1139638b40c88bf50b5e12fc2db8b8f246514160ba864717761d4c1eb8dff0f1a06440c3818d24b63c3c5fa85af0be217b42e985090c3e05ac8248d090a0a34dc51e924d02291416107892887af191c5dd875302ea0f5c3058e2d0a0a06445fa84bf171e16bc2db842d083e48ca305c7ff0c8e05d4282860b17761d4c5ae86a901d648d42d749bd81c22432354c50502ea191c3058b5d0d522eec3a989bd121a2e3e0708faa937b14140ba864710c62eec3a9883b24b114163238bbb02ea1d4c6ff8b8f18c905d63238bbb0ea605d40759027137a4474926834082eb191c5dd8753204e218c6f881750f3e21cc4de911d256249049618b0c82eb191c5dd8753204e35bc6f88fd30a0a0c9c4668bff18ea305c0ba4505a55226f4323911d17761d4c8138d6f1fa62f5495b84b51d4a30440c280e1031614542f685050c3e05b40b5881b24ce0d24741832508d608dc5f45027832206349348bf49adf191c5dd87531be23f143cf8d6f119a2ffc5fa843320ca34226b7c64710c621bc4de911d100248fa3a9c01122e90f5e8f7875304de0f5c80a8b9b1ade37dc6b549bd9776191c4de91750272480c00d90269adf10a46b780151ad549b6287879324da17c40988ba6a3a3049c0e0839294b345b494e909122da3ee494d84488e7329648e88738a58f2da45ab49cb90d2272c43152c5a48e45b6439916ca587206c1a88d3915c5025e6ff878d085a025a5c7c83b206920fe4008ac289bf1e4c42f850f171e47bc41f826f0e5d09466ff878d0852217c04b850f235e137c12852a9966e2b9c7dc92a8a58335fc0e68224a573206c22492b921214afe574834f15a54af60938392a5031e0c9404fd390d2218c3c18886899310b426480111fa54aee40d92b5961a0d6c56852b3966a34e459952a990062b4293cc29704f549c610a859ca4a3037c928425384a62b8a917c6fd0dfe2aba8b5c85f22d6021410786db0aae47b641d85e8a2d745ac8f6917e8f3b35bc3ce4f799ef249c45a14f798dfe3de2914d22f16861be458f51c780324aca5ddc647238e1e541f38bbb10ce37c442f92291e3249e4950c5bb166a2b845838b33252f1b8465a4ef385fe3bca941c5bb15e949e68e38bbb0f2a191c1f388671be23c6442f922924f148ae613891f1de548a694187c919652eee32391c70f2a2eec91451c7a56a022c323911d238e1e2c43383e724564ac494b4ef3875a3bca94bc6470116447493cd2a9248148ae32392b5238e1e2c6f8808b223a021c22486dd233d487e045851524f2020a8e3cb51256a2eec323922b011644745b48b489777191c95a8bbb252e1e5442f91c7010e022c41c9136a38f487c3ca886910be0b248e38cb2a43f021c90f8082a52f2d449509296a23b16dc69b911d0b5e12b428a52a1a56a021c0458647207e1e6416692a10a2a2fd42d784b50b6e1ffc95bcb51089248be379922ea56b109c95a878b1be14ad63e08b51256e35b495a52b9869e2d9a95bc7c1166d4ad6323920b0f822d22959c4ad1e354ac640d92af90062d82956c34f2557200c56a52a99a72206c57192a786a22c22952c6e116814a8e59a86e716712eee3c58bbaa54300644c686daa53f0d4434e51c7a12e20fc8e3498d890640624abc58d12ae263294ecb3516d22ce294dc80316cd4a6657e8d6d15f10d661a483591d2505962368473218a08a4153816507d94a5e59b8d6d16914a5659a86ed162d4a4e401929188924a3e9248b1b251b1be459f49d38e1e274a945c35b10354a266cb8ae6a50f1124942d24f16361bf45a55283810e022c8cf8dfea4ab1f4492a402b805611c2940c87310bd49fe40d83bf24fe34e45664e29842a38a2934d2690be149fe69c8c9b153549f6022825aa4f742dc2fc52798856085c1a3527786ee01148495275a16e) (ReplayFast.packedGroup 6 0x6b429981d984520764036440783d6083412e43e781b2069c70443d79bca08546bd43c58aaa1584340426b81ba469a128c5af01c21d4a124c3bb07fa3e5c14689b91212356c45183131f7a2a02083cd5b0519039e2dd8b36812f2d5402fc0e7020e18dc02f8ec1012d08ee3a48a250fbd025e073805f020e18dc66781070c6e312419d8753032206346268bf50be2172c50e405f81ce017c2878097020e18dc40c40978a1e1e4c083863717a6444c2f88d4d0789017e073809700bd06e600a8932812f041c31b80b1012e08ec07587528337400c03d895682eb200c52b4137824e3c7a058c79507cd025e6ff842b012d017e083886d10ea21c40738137033606e4083887110ea21b409b863700be08ec38c851102ea2bac56d8ad915ca0eb437389bd20061e546f883f100fa0b0c1248c27186a36b42f987350bda44dc05889a4849324b412484fa82eb041c31b887110ea21b409b805f04761c64288817516161b9c4de90030f2a37c403e82c3221e2ab4124cb7306922d84868825f04b203740f5803882eb041c436823b01a2007c1a8824904a2209417f83f31a6205d44894251820e21c443a886d026e0d445b98af884930d445b98b4c8477041c31b8c4d17ea172c3378cd1097d066e073810710e221d44368137033606e657e8b57104a09220cdc0e7020e18dc75c819b1b7e2b720cdc10710e221d443681370c6e3ae40cd8dbf1605066e08386371d72066c17f823a83370d440dc81070c6e37fc1f8878d003e066c08386371d7208ee8ea8d968373041c31b8eb910da36fc590419b924232d448986dd194e377a09bc1070c6e1f041288a0b1762005400887a9003a1b9c5d440e7820e18dc0738137033629d442f419b81ce066c08386371892409c3a94175820e18dc915413781ce066c08386370c9a04dc624885f0ea62f3488f855b17ea17348064137884a218a073c1750336041c31b887110ea08ec5a880e7026e29b43a98c0f080d04de58681070c6e3ae41358ecd0ea6365c813818b026e2b9c5fa84331a11039e083887116a208ec43a8637027604e43a980e707ae06e2203c1070c6e1aac45243d7820e18dc1eb40e7897a3e1421280e687d72ab41b48a928387200c571417582ea2d4c203819b020e18dc1f581c31f1a114a1f5c407020e366c0cd86370c960fac2504407820e18dc431860f20690fae08386370c96218c307819b0c9a41cc3ce43d7884a3dd42ad855f19a646521ccc3651949066e083863703360cee8818c4884fb1e6442f423b820e18dc2f692690cde16b20cdc10710da21d443880870c6e08ec21583e7207e0b3c832819b243e26345a88b53020e18dc60785ac8337041c4388b51020e08ec31b842b207e0f9c1678d1f0692066a11dc10710da21d4438823b18022d4c13e81b90493007c0838afd161e2ba417f83510492244c6988d9701a20bf62db8c4c84932bf48b38c27123e092213ec0870116041c31b84e30a2a31342db85cd24650926083863715fa2c3c7798ae88477041c43a88710c6e482c5a881b98f46066e5b98b4881cf041c31b8bf501ce16b20bac10710da2d4a09ec1a7101104363c5890a81972ffc06541079776191c0ba819b020e29d46f8810d07d6106c936826b00be04f40dc8bf51d4a122c071833d0a02153c28587cb119e08ec0e9827d052a1d643f0423b8d6607b493041b98c8e29d46f8841b24da09ac02f8089177612c42ab84b70aa240642f485f10e323ab467b81310eae1f8435a82f3049208dc1a1413d820e191c0ba8a751be2043420d819b07d649b4135805f01122eec7e181b917ea16b4752848b01c60cec2db85010a9e233c2768047027a17b4756909b0c3e1d940b5823a827b011c7a882fd027a1fe411dc7e104960c9493f41b994ea37c420d83eb24da09ac04484b10aae233c80c85e90be21c6400b8ead21363d440988805037233b41b88325022a08ec712426b811212f46ce85011d490436086864702ea041c53a885f080e21cc13585ad0b6e305c323826b0b5a16dc083810d02ea29d45dd84cb0da2200c08986dd081909ae083810d0c8e05d453a885f080e21cc6f8845908b611540448bbb0962155c25e8d3700be233c80c85f10e32005c7a88225022a28f45fd92b8821b191c0ba810714ea217c2038873033604342878b911d5a2864395410d8c8e05d40838a7510be101c439810d0b5a16dc9238175020e191c53a885f080e21cc0868ea50a1614042d685b717ea37c422884550336022413585cf1e3626ec84780170bda3ab493383251a4a07ea135c5ad17ea174c06e86db0f961b441078720821b0f5c0ba4107833605d43238107084a3dd48a08f850f12156c2af85e90be22fd42d6813301c616dc30f85d30a72491c4018b85021a099e5508e1115a50436212881b16d20d248e2902f156d041e0cd81750c8e041c08687930572364a086c107021a05d43238267082a37c43c48f850b5a16dc60b42678c8e041c08685ad0b6e4ac20f7c7050da104360cd81751776191c258855f0aae12f425b85511be2364c2f485f1082a099c7568cf7026611a43ab86b50fc207b41794107833605d408387930a1e30c44e88fbb17a604cc09d839d010a2e4c5cd4107833605d4044864704d616b42db8107082a37c48a087891e364ada083c64704d616b42db8bf503363f0c0ba80891776)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x74899879c85cf21f43ed87d1141219b433b82e70e1a1dec395915b003a06142d74a098ef61c3436982ed0ef6282403682e713a22bb45898351041e1cac297881b0b6e38c433d4a0985da1c343bd8069141628243954a0b85ce007472380690e1a1e720d2c70d14160b9c0d28a2599f600720d2c77b0e1a1b4c4e88a0b05e20b9c176870d041e2bb45898d970ef6069439587dd0a5628220d2c5b717261f4c0d28e310d01282e386877b0fbe38643f2857714e2007450587490ef61ccc504ca091dbd282e386877b0fca15dc3ef8b930afe1d0c5a38a71003a2c8c3a48e1913a22bb436981a50df2083c5058cb51625282e0438279218a104c2384a09a0ea41e24fac1b30ba239724e8c2150e1a3e0a4e6c7870f0a00724dece310b69269643d89f908dd267e04580890f1e430a4c6c4b31ce52626386821e92ef122c6c48b3b169a40cc5a2496590ea3f824abc9d300390e0e93e838292730a5417a493386e23aca490c7831e1d23ae438863d10c90d762e8804506b9233e2c49028807f12b401f48c5885610b4714801c83772a4c4018361158906260228ebd01c635840c481ba914b06545c74859a4e20aa410a8b6d179a06441a148558df2214e2e184488ca31944327801c907700cc01a8333143d0af642682bd10a120661bf8c38902f00743208ec08f5310b400e45c58ede21842b08862878f21543f48852867718f419d4317862e0c4c0aa8293078d147e28f859e840b007c1a982051a45163660e847c850f007c1ad828c802301ec008807b10350996532828704c90d762bf871709e106e617887171bd9007603d801c81930bec504408d87fa0d2c17c80c880f716dc0098ba4807315fc275401d9036004440b85c48023112436e8349002a004c008803900f600743d48b690dde06e46038964803b1b741a480150026004401c900300f620644b2835d04ba0074046858d069e30944d24819802a004c0088daf06a6163447589a4902f005400980111036365c1b2835b03362692404c06704de425a250c5cb188d00fe2e7804506fa038406e84a1007d1f2e3018b5a8f8f192c79f8b2e8f8b038406e8d0100751d062d5819322b91a4e2d691cb22ba064c2d845a19a5a3a1a186d08d0dad03f663d8f0f01c203f2154cb6d09760854384915724e241948c18433208e41c20dac5c70b1217d440d90130b4102fe33c868102ce06d2052c49f133d0166535805f150d001e6138bfd104616244f6882f0b3e0a4c0aa85271156225c02c88c5127226243a08007017e0c34154895c800f001c05286928e832ff42c4859f0a4e123c3a047c190462bb402f8ade8f7f2d6c3128b2e8f3b3b7c3bd90790e551c662fd8b2a8d570e941cf818d1f0d1aa61f8839f0cdf3c046d0913c8c9b0ee42d1864b9642123c5a2464795be0ff458246378bf62c42305cda11bbd14ce8e08cee8a0b42245ad8bdf109913be3e38f770741052e0a590b489af312c89e884e89173fac59785f51675115675e8343068218fc31d807c881b0d3c155c6f919b90aa67ac874081930eec064429798d22db420c8bcc83ff01141bf846901b20bc41ae8d7f00f6069c0ff8067054a0a5c15181f5055211d44aa8191022a033484582ab0d9e135c92142ab89da1f1473941ff808a0364178837f06ba35fc10782ab034e3414234806d03fe0f9c4bb84af092e13b4206813d08ea06440b48114881b1f1426543e786fe03041f342ab80d201ac2bd81ff09361d5c8dc84ec81b3173c06c410186fe0114960825e81b303641bf80450236397406181a70556103408085b3095a3012206c2ab01b23302155c80101b2011467182ab1d121b7438a87170e1e193c22a42ab81b239740d3804506fe046c061810123b603642d8410183d603e400940d99002040415580e101ba036420680610b9e122c09f80e306fe0114277850505ca0b3412b87bf03d601b401d84950a0e463a282d003087212c41e483a504de09dc036803b092a3962277c41d1cea400a155c1010b9e103406c871501c2037438b86dd06fe01143af82ab007613bc0f58ea319160fa407c90031cea1e6c2b1863b08a9138e32785ac8557173c24580e301b210340308715008a006c25682ab09d61254114806d03e61efc225822489170dfc06381ad1c7d0aae75184850a56153c28b410181c203742e7837f008a138c27784ad09d60aac2e7837f020238fc0d681d882030dfc0638101091513be01d81eb01f2400c25884eb0aa63922271c0e101ba036420687170e2a1b742e7837f008a138c0d98101035a13bc80181d9092a00ec0f580f889f71efc03644ef9cea1152271c40d0e2a322c06c80e10e2e1b742e7837f008a38fc063848b092a45940f580f9200639d422a863b09c5018602f806089c715e427584df99e219ea22ad1b70301103607085cf08aa103426f84b12005137e2e7840d05ca35fc0f580dd095a16ac6b5445581b2173c1bf8045018e0404250916508aa12b427744a1803607ac4018ccd002612c46f94455a2ca1254114806d05d6115206cc5cf06fe0114387846901b2400c25984f10aaa318206cc70f06fe01140ef85cf01b206440d380811c7e12bc06384f109de14cc245c229142a01b2234c21305ca097a22dcb451aea2d5a22ac45304be11ac19e822488a7022c04382e504be01f4235440d86fe011471f84f109de) (q (ReplayFast.packedGroup 6 0x2a2c0d98b9d173e038c5084c018f123dd25cfcc010c31284654581b307aa284400e8577173a17cc553801f157a2e7c23783f10836103c55f8aab19b636644d68bf910a218848724b9f957a2a2c0d983d5142200742bb8b9d0be6007c1d48591173e0fc420d844d157e454462b4b9f82da2a2c0d98b9f08e528465458b9d0366106406f8a1108de11cc0b68b9f853e301a5cec1b307aa2e745cf801d0832037c2378473053e30142e88a3d022a05a4603d0d907d930160d98e8521cd2e7e0d985770b9a1a0a5cec1b307aa284400e85770cfe15642b08b9f134a1d6c5ce4c0187c240e25cfcdcd1092113426a4b9d8e562ae2508c1b30832269430b857d20aa19fa1eac2e907a9190667289010c8125de0d985d10d050c3618686d0922321ec42446418c820072481cf071e5a371400e489f960e2cf46db8af49027240c2ed480d85e61f82062c0c50101134626888128f6f19043db47bf88de11d416182f48f73098c39747b78c8600720c9c19300391db61bb8da68e4b27445aa46e58efe1e0400e46dfa0ea18a22a1cf5d105d0e0e36f876d0a861eba182c717070508163a18b930e8a1cd43b487810e4a1dfc3bd87b70f721ef43dd87230efa00740c681870f7e203461b8a1116b62d145a6820512ee061c209847519b60fc45a28b4d15d62b541a486e5157a0dfc55189111ca2034c44f86e1148e2a0c0a2830492232d345a286e11226245c4ba8983215631bc2a2881d090e129c59085b709d11b9617c8c9d12222e82102c68515d62d6c1d2843115fe324455e86e51ace260c48b820494231df43bd87450e861c8c3c0877f003a1efc4068c37030e06343de87b90e4a1da439a83f1173a2d1c5a78aed0d0a30041a48c0508622c0417f8a1119222afc3728b9e94232c041f88ad7148a284402e4c058e8a1d0c3c087250ef61df43bf801d031a1c8c3df83a4980311d44bb4b9d8efa1dec3a287430e461e043bf801d101a30dc5ce4bd78be61e725cec8210ed21cd41f88ca3030e06542f98b9d17de122a4bbc3a50861203600f83f10e6a1da43db87bd0832108c4068bd718022d3c4bb8b4697af108c6008b0092ef1a1421183f10e6a1da43db87bd083220346008b131b5a1b844d9891513022f5c36285f909ce075410189769803108c5228187032a1da439a83f1194617cc5ce8bef1fd520365ad8b45169a203466d868516222d6c42786e1138224544c08bd70d8a36a42fc81d504062af44bbc34904b11efe0c381950ed21cd41f883a90b222e745f79089003e30044188b5b16761efc4bb4c01803e26b45fc884f168e2cf45a786e1236d284661b89ad17f2213c5088b4f0dc2417a5fdc72d0ab61cc25fac78f1ca92f960ca801c8f8f0dcc63547ad88421eb22dcc089011610d20a5c5890b72421c4b6896b1232309c4ad87c71a8e2f946ab8d5913da1774539814a97772c7c5908b1902b22c6a5dcc3a5073e063421b4bb18852109c00e4b918e8a2caa505c3a122320584036434d85f20d324fbccd117720202282c5051699255668a8f28903f09dc1d2480785721d0c89d91bf0e561cb400e88071f322ee48f7816b1e091e863bb8403179d1e7643e881e8e831a2c75d4701883e107400e46db85ee021c38042d3803a0864864879105a51a8610c8e7b0da516a625d85678b5a18ec191c5b10e8216b212ac5c1154109062b68273048216dc2d885ad032618ec31e8255003a03b41238f390dba1c2c3c887a10c4e469212ac27304aa1c3c2db82410b6203a47418cbc84d7361439580630a06007212ac5b704821a4a126c707048f472c8ae4241896a09ca11eca0b164d08de29890790f39043e58b86251645037635089f6807b0de406e80c3007a08dc040820f03d6074c39286d30dba12f4864923501c2069c2d7811d032a09540874237897600f606e80c301b220042b388991faa08dc3c786db041e37bc01e423790020de411b86d10db6084c1208247172200744aa81a7083e11d42e6887e846f037406c88010ace22647ea87230e4a030c19184850102083c0e940dd86f20c9406e81a7046e08f4125c78f0f22007211bc0dd034e06cc1bc88010ace07642989099097a2e041bc801d17621e441728213243a09d4236887f00be0504684826b016503761bc88010ace076429883251132426406c8fd501ba093411b824b0dae04542d4811e81bb0de45c0846b17762fd45d8878f0e6642f406e80b2847b1b4411e86da97632ec490e801c97eb06347e44bbb970202046848484976341f41648ba9882600725d2cdbf1645159e034806707ba031c2b38766973748a4224410f88d6043c12b4b91842609046e0801c970b093423a4b83954a0d545764a8195d229d61aa8aa08fb728d43ed4a598b6a16bc25a85d294171bcc5964a099d021f6e874881a810b1c341788258810743dc1fa408181020214041801c8f3b1c8c3684673831a11aa0d2c6730e862d1c0d2879c8ce71dec38686730fba06943958f0f1e4119ce0d28b3d13a22bb43398879253e2c4a339c1a5110619cc3a18b470f3b2cf47708855164519ce38682f105ce06943bd87e10da21544787858085cf1dec3a387e10a561caa0d2c70d0ef6069417386730e8e15f43f04673834a0b9c4e88aed10fa2c4c386877b14e219cc3a18b47196a1be47878b228cef04b42f746738ef61f8433986690aee) (ReplayFast.packedGroup 6 0x14162e68d6301c63aac86c804520450f9e0d88b57169a1b9c00f83e7211216145b485c115462d341f38bdf16b606c45ab87350b9a195c33e86830c4215946c785048caf0fc42c8816102d611c42378ec906fe44a417a8275144116165ef8b5b16ae1b9c39a92c7179e17042df89c315462c844ca8c830f5e1ec41a4856505aa28444bb43e79ed63c1c4d1436b808a2de217bd1cd16b506ee796842d102d066e23a8d6f08dd058e4018012828b0a5c154409da4420272009c65700be1d2c3a180130016074c44c81450e9e1d3439a801f02c62b4c56b8ad515962b0c50d8a5708fa406c30185bb18be3b6c4d689b717f225bc8db8dbf1eaa388453e8ac7116e246c0cd8a8d008a06ec5608d97171623843d5866083770d241138327042a0dac910843b05ed066e1138d5f06aa2b14560899f042a488467f819a82c7017c00986570016058c5808af525064a2c62f91b71b5e2bbc1a4834f0dba2aac4408ad882c71d2c02f8013003e195c3a7874d08fa3b6c42781630ada206c2248c9b22be0d6c37e821503762a549108cff0139058e3a6874f0e96195c00f805f002611f476d874302c616dc69b80451c3e12d43c7858482c7195c00f805f0e96004c23e884f0e9a1d3c76d87431132206c2248349069e0d6c37e816315b62c0c6348215008a455c36d4163869222047f8899f008a11a400e83e701c2058a440c2971bc9213e3a6874f0e963b6c0098743167237847dc85bb25162a845748b0f052e08548ab92210eda007232bc05f0e961d0c009800b11321d3400f865716722d2c5698ce11f7216ec94591b71c222ba4587924f154206b442746578cae15b45b48a9d19362b3a32bc01f0cae2cd45678d170b763ee48db925315ca1bf40d68b1b109f01142e78d628caf1b9c32b87cba36e2cf232bc7cb0dce21fc00f81d30e6a195c42783f111020d241bf847d1e95213e3b5801f109e26fc6138b690b76450a32bc76b0dce007c8b788311bd226b45fc8b69109a195c44f48818e6a06b40b2846f05aa0ea46f547cb8dce3c5a393cb351bc22a7236fca31205e0202351d10d0dbd004e3a7910d1132465431980130bda1444098c131010108664018ad683a73dc45228afe802708643a7910d0016017c44c874d0e961d0c8ca863322ee41d439385ed0026056c81b888103a618cc2f6801b00be007c40186771376173480085ad0cf6136c776834906fe33843518b73169d1a8e3518ca515551a8e4728ac1154e443c56746778b5e16d42e584be83a7085c35781d2843319dc3e5850f0e46311400982190d461b4a622c7cb0e9e41d23e5c74f221a465233bc74f221a19dc0408cd10faa144490e86a30ccd19de3a7910d113204c47b3400b801618cc33b805f0e86200c005862111321cd400f87cb188a45145ac8697167a46dc37386ff10362d3c55f8fb7001e45e2622c133188a06541d48ee5106f30c400e47cb913204cc1f88c450e86200c00586210e96017c33b801f0e6a1f2c4d689b717f225bc6c98ad315ae2b2c41086030b7646dc6cd884c8f9720c470a88370f962dda6c9c7430e9a2264401800b0c421d2c02f8677028a1cd46c98d9d16b22cf46b68b4e9b3b007c4108e15135a2fe44268d9d1906317c9514d9d86b60d3c73190bb2121364e1f8801f0c4236744108e15135a26dc5fc896f109a1da46c94d9d80be1a5c40d8daf06923edc6f28abe9b27384400f8821109a0af46c98a43167246742dd928b0cb63a540bb88e09b2736fc6c986030b7646dc6cdc7ab0cb1364e70f8b168cef200c3a5800b11322cec56a81331f722bac61881330f5a007471a842302da0e9c393867680172264099874f1b26002c40f4d93913204cc604874f0e9627dc6c980810b2246426c9c9f70a1e17c40b0813b00da331c0404d858366174433d409d803a1e3c04e4cc38b96330a320c33f05821902265c53d08de11b40b382a100d9044e08984ca9adf0b0c877445581c611526b5cb571046421402f8b2c820f041c6884d6796b2358600f918a98fb0be40f08efe862731f41894d5789760c8a6a5c195233d34ee25d86d084fb218c631827d1a6b10a400e4d319cca2d4a696c63d10bd092617c8357101e0922692c40116fd345604481ab0c7e4272684cf65162133be0c3909c99b7453c552483d8f261e5400e4231846220f2669c61713f128161748958899328142644ccf8b122ac2660c94719162572653c089010e1e923f9cf8d0fe604343d44ca3960a0fe457940b3816602023f9c7f30f6e3f1264ec861032a217a072cb0105f62b5a01dc0e50075322e57d882b165531be25184e898970b3c16087de988f15841914c3990c6107c00e4c37836621f423a4c17810e3cba607c53d054a2e4c3ab8764980b04343204a118b2211d22b7c2e9083a11ca06dc0db154e0d845458e931d220d2400f856f155611f4505c41b1d6515be553836115163a4c74883491f110d163f084650fb909ae29e85911415036e00f8aa71d260d247488361142221f443a8abf11ca2aac6028a8b03661b341e590c5079a374c86c833f01b609ac09f8ab9221a45dc19f801d1ae63e72135c3a703a20b1c1108fbf068a00746c284b90a0615bc13585630a7639ba366c46b0d9a301e86d833e94232a2c0d98aa7003e2844602847308de0a7c86d801f067e301620d840f157e2e764728aaa9423))) (q (ReplayFast.packedGroup 6 0x39ce3ef8e4b0f4939be2b8927a9ccf1b7477a90b69cc721f44e68fc71c592f5620f8bd49cb3273469d80e89cab21f431d863f1c5b273400e82e90fbd38a625d84bd01d63404074408583d60212687c3771a1d091e2d885ad01c2091a70ac5350b011f1625d84bd0f8937a64e687e09bbf2cdc42a8b408ae32ae41a98ae71bbe44bc4998ddf15720d4c5738de90ae2038c28c85b118f616dc58e8703089115c68978ab906a62b9c6f48ddf0692343439a90b71bd615c443e8ccb1ddd15c667689331c4a07346f580e31c2a0bbc2268325018e332c036871d0ae238f43ee4e159c9613543d5871c9c2742dc2244e098ba23a126f8c417083200726f5d0f7126537a655c83651619377e54f83691571377643e822908de11b40d882ef00d937363db88649b8b21cc3c187dd0aa64a026d1c8730f06368a635cf0906da103c6358b8d1b4f369c0c580169b4f46240c5813e9b4312f42d64d8f8dea441c3db4c9f85da41b2645cd7b067d31862e68d9295fb1c24030406580ca2bc42df8afd1586200c92e8af695fb01945788afd0dba1bb43818af91556019457885bf10364a2c1a78aef1a4a2b6257ec0651b7a2bc2421c34f05f210223aac77b1f0608ec52844ed8e1a0bc47ff87e110fa3c8221ec01f1f410a1e1fe828680cb019436e85f908920d246b285b70b82322c54843bd8c5a0ffc42840b190861d52032c4ed18c22be405881bb0b960ef421e8aef00ca4a5c57b406596022bbc193801f13ca297c40187ff15862bfc64f806520c510f61de8d65064e172c6308af901622c046c788030ffe2b0c8188aff087a309c64186e70dde2bf4555887d0afe0bc43f387350eae35640d885f31d0910f66b285cb037602c45808f030bf2384421e83f10dde2a4457e8aab1b3b06cc43e88189b371b846414d8f98c22be405883bd15ee1b846b28d9a877b172c6308af91b1e0d246458a91077a200c57b86e10cad363e6308af915b2363c57b86e10162366e6418b009b1f172c6308af91006363c5614d9386ea11526c7c5f91c221bbc5488aab18bf0ddc22a4afb877627b2058cd8f1cea13b431e85ad0b5e40144388afd0dce317c56c80eb20fe02c457d4c5f90ea32d457744ed89da317c6b2c3511aca2bba6c7c5b70b96173c27688c1152135be380865110c531866b78c4798c212d46238b869adf35bc57e89c309da173c5488355087935be4e184ed15ea03f454885c71181270e25a89c29acb0c9c1a78355227e2b0c06c8a909a4b085468d83731af533fe1b3881a99a312d47094c9f96022b644f28a5f14462bbc337810699172b6422a84ec989f06cc1ba847296f31c5c6e441bb8e9606ec41fcc4f19151d2e57f81d300be28b20ddc1bb15de20043ff8ac315ee0d6c64f85f8837706ec43d874b16023a343079177109227e41f085090d46458483f474b90f624045bc41bb99a206ec5808e8d0e962bdc64f883f1aba3e045484cd195b233443a58af70e8a33fa5dac7f30efa1d145da8cb3193a10ba64fc6dd0de61b8437c8afd15f22bc443b8745193d33fe5b58afc99a30d3c41f454d8a9a0acc45b443d90362dcc6688af8861f33b47a682111c6105560aa843d061e42d2670c6fb089132561788873083631d45b88c95030a442a5b8c41b06e611b23aac2f10afe1c5c0dc87e70e8a1d543ae89fd16e21e740d8856100233ba423882d10021334657d92830b822a445ef84b51d7218ec123807b0dba1c3c3c88f39227e17e25efc63f01c21282405c0b50165165e1fa82150e1a35ea276cbdf15ea2b642dd8cd109da165c57c880b100634e457b480b8b76202a2cbc4ed0b76165c405cc9b1585165e10a836f07ea165c6bd44ed99c22a44416830909da2012357c709028913b62dd881b08920d6c36e8aef1ba6051457c92990dda0bc45788d7f24ee011435786b3101615d46ee84ec99c32a441bb85bb1586200c57b84491a721b741eb8af899a32bd45558c5f06be2b0c4018af718d31bec8db400797fa001c1dc4bdf95ea2b6457f87ff10022bdc56185bb17be31a455586fb2201313e02f8c4e98d32bf457f8af50b76200456187ff15ee317c1ad8aef12a234e457c4c5f8d3a2bd2622c3771857173c0c44bdf95fe2bd43ff91bb15ed06ee43681bb1e5a2e863db886296f33cdc3c980d694fb0d7c6524a6d992e1c3461585c51a9528c657186f315d128460d5867e9387172c2b34129825202ca32fc8210cbd20464088f3a820f0d2c083432d90220cb24a6c94d20d50e0e3428382811b203c04640a580be02924d1c80f1ac902b602f80ac933f203c816460b864e182a48dc18f14d923964078d248f4320a43d0489f90222e821acc35916c1220616292548d2f1dec5d3413b80be1a5a097c78d0e5502060978080825304a40404135826a0202074c0e90101030606080808187030c04040cd8276020200cc019019904fe00c813e828700640a14017802e04fa076c01701d9213e54b89ed1545205e2fd8ab08c6f18dc58247ab8962173c2d9474f83da095c12c871500911d360cc867a8db72dcc2fc86ef15750f9e3a5874316ae2d3437383e70a0b2c4428285f88b0b18f4443450586b64aaa1f3c7430e962d5c5a686e71e2e1d2c3a18b57169a1b9c00f81630e9e22643a681b107ce21d45ad92c70b8216fc5518b210a0a161464146578b8211222c2d2ad15d5) (q (ReplayFast.packedGroup 6 0x2ee66218dce825341a409445138e5a1cc42ad85128d570e7c3558bb9059a1b4a716c39f0846108400e48c5918a0fd2714c0c30165377e430904310bd37165ae85f88ab3038c7598ffb04ee26643d58f150ab21cca6b1c77b0e5933d63478e7d0dc206945a747258876112469c8d9709ce1bcc5a78aed0e4a2d625e0cbc11dca17b42f7855900392f0609c8bc08b37022c1058d7687830f0467a859a9a6b1c3c6814c0788360dd40d9829f989e11bc14f8c0692431304191c5bf173507c633390530fc103b625a87070dae0c340e881f106463ae42da89bb01da064469a89210ffe442269ac01f08fa0e9c032432383e21c1c8e583230b6e48ca0f8cc7b0b9e07c2677cc7b0b9e12d40f8ce1f0e0e03842d6856103e1109e42f8861084e194213ec86d04f933363db815c997f2a346af8ac4993b33241874c2b8bfe22ba51cc63d0b5a454c84e485d811233ba36cc2d1222919b6430885f084e1eda06bc0d7193a242c00e4571835611bc23983db05e913268638ba084fb09f490a87b689572b345698aa70dee212c82b801f190646cc75b847d238a101e0718ec718f628f20aecd3510c5052e0a5882d02ba39ba003c5fb000d05763368b370b76101c6158571161a05745aa866d166e4a2c568885d153e0df436c8b1d008a28e438b84ab24ee13242ba84b109e112ae2b89230880f30ac2b88b0d0cda2cdc9458ad110ba2a7c36c8b1d14724a241be80450e2e49dc2039251003a0d042ba91c9095613c2615c66d166e217454f86d90b9e2c7242ec5711a9e2c32336c6d9163a15c4586885d0ba219b242ec15d16aa28e436c8b1d0e2e21c42bf8dc90f6e1cd43ee8789003a15c45868681035219b66af8a9e82bb1b6458e814b147220b47378717185616ec59b8571161a357c54f801f10ba052c4a389ff1ac617e43708a3714e619b41bb837d15ce2b440ae8595011919b636c8b1d147230ac2dd8b370afe16dc2b88b0d1abe2a7c02284f31c8a12b4251806b00d21cd40a5884b197e01ec5688ccd02360474815866d1e9a4142666cc2b0b6e15c45868d5f153e208400f814b128e038c83b407b895a12c402285b7007e046c08e80c3035207ac666807a9ac71b6458e8571161a28e41a4835106b62b9c6aa8ad0985715c45868d5f153e1b6458e814b1472112440d8d970dba42dc1a4835b15ce2b446158d55808a101c2bf85d11c8a13cc23f80c32392046a65fc5b70fba1f9c2788ca70abe0b1403d4caf8c7e355236cc4c10db10aee36382bb0d850ffe1ff912c98ff40142d64c0da01e20ca2b8c85d254a15c246fc5cf008a49dc6b181a71d7a3a2400e45718ae2237a5eac87d05e227122b8c14b105a39bc51c887d10ba1cd417889c5163a49242b849c58afe41b22b8c571153e1724224485d82962d222b8c1b3147221f40a58735138a15c436e90b71cce20647ff855505a221743d24571938a18840d98a3910fa1cd441686331a622cac36c857f0ba2363c5aa8bd5135a27b464183a9069230342b84bd5803e28e44168bf9109a1da40dc8eec938b28e443e814b23ca2c747568dbc8db32c742df814b1d5a1122367c8711b96137e3db885e8297271459b814b161a1b3c5738a390e6a365c65a86d90b6e1b7458e84df096a32fa36cc14b161a1b3c57392391969137e2bf85a9096a390c26f863f139a1b6400e44df8afe3c3c25089cd030a137a4e2c14b161a1b3c94f8ae68297271459b85bb105a28e40a580891c521b3c573881b17aa15c41aa8b1d03fe2a7a5eacddf138b28e40a58e290d9e2b9c39a887d0356396417887e70afe15f458e89c510360d241a7847504522b424e2c5b70b922a7c31f8fa88c87190c5ea48e5882638ea0a5c14b003a28e47148cfa829728e44e687351c52398c59b8caf105a27145aa88e51db62cac31285f708761b3c57382e90fc2159463f881b069215c41aa834f04262a7c644814b163932be51c85c31e1e2c724e2c8731b8a38b2472c6cf15ce0bfc39a8a391c52398c59b8edb1656273400f8625080223945268ad1138227146ad896f195e2cdc51c8735105a15c41aa82f1153e1f8406c85651a6e31fa76dce291dfe017c5aa8b1d1db628e44e686d1097a3c06538801c9dff28e44e68f0e9de715d400e4eed8ae217e2714ca39105a1c342b88cbc9a7b15742ab85e88d9f1b3c7768d3d16aa21a419381a31aa534f67768ef31a7a28e477f8cf9068e0cfc71483490e1a3dfc55c4eff9dda03ac1a3821515720d041a48f7f1a793bb677984bd1dfe00742168b551dda3bcc41684bd1dfe00740ca8f01042a15c407585af1e0b16dc40d4f018d9e1b4a77fc6cf043a10ac5aa86d31ddb28e43868eec9deb18ec31f801c9d9334fc69d80e91d913bce4168a390d9e1b542b88ab91e2234f236ac70d042a1b52776cd3d1db720b477946cf947227340758edb166e18fc2da8a39139a03ac69e86cf06860d2491c85f89db720b451c878316aa27340758d3d1dda2c3476d8ad118ba3bce55c85711efd3bb669e85c314722734075878316aa429455c870319313b6e69e85c325153b2636a821d137926363c2898c9a7b34f458e4ec195a23a3c5a04e59905a15c455c85f90df62d0269eca390e1612d469e8ec101d63962760c82d1c1e12d42b885b10b963aee34e8b369d5b49249464ea58b863262751c8731e8939d632486450039) (ReplayFast.packedGroup 6 0x14a4011804b123e0bec16d82b1112e22cc46d88fd1e3e17ec24542b583ce0ecc4838d9106c22a841a78ae91a4e2c3c17d8319184e20944168833016a382c8ce41e79ec2149c012801f184e017439b8825076620cc294873b0096247c48382fb07861ce445988d511ea23a415a848b062a0d7c0f38005038245ca245cc27104a0f0c1d9883300ba247c17d859901722574093817b0915149e00f8c27104a0ecc131883300ba14a439d804b123e241c17d83091b220c641a4835f0046055c06d8897116622bc46d88fd0b3202e44ae848b07e2072c5258fb71bca3e945a741cb880610140e592bc891726a44c5875903950fde6138825076620cc2ff805d0a52012c48f82fb11ce1c62131c04b123e241c6138825076620b417d805f04c6122c02e88330a52007c4d08bed17ba0c541d88291112e22cc46d88e911fa18dc4e782b501460fdc293812687ef01dc1fb8a0f9df226a24e7c9ed1659149e2eb895d194a149a15ac82507660bec1c78e41056a3be24d0c825076620cc416835b0c6d1c6646c895c891b18f443a925f1341122e245848d0e32268643a8f071202007238cc3b3104a309c02f8718891b0ecc4128c2700be123438cc7191065123624588751d2d098e613805d0e6a123413148358ade1eda131c263106a309c41283b31066017429487a70096241c17d801f06b625745f683b1078235444c34263984e20941d9805d0e6a122c438891f05f6273c586872d04c6283c4d0838c941f122c4388c2700ba273c3db88610e6a32cc58649cf8efa2c3241acc27104a0ecc419805f105a18dc6138825076620cc48382fb06b63c9a2fec46d0fd6059228ec86110be10743db448d8916017c025891f120e309c41283b305f60e2424689cf02962cac51f89ff1682147400f898f106a2f7455c85fd0bfe078c45788e719821c343218e62939f122c47dc8710d511476438851d06c206cc54f45258efa1cb228ec30906be0d3c1b080db15ce2a7c20d8818891b1a3c24588710f4e017c025895b120e309c5fe882507661aa46028719165627fc5738835069e1624775848d17ba2a7c14881b3130e149428e859f0bb63b34310819e91f31c4c7ff48e78bae163c0e08e408917309c412805f105a0ecc245883291b30a4461985269137472c6a5475980ee049a354c9010dca3a5c26f46878e1a3ffa025cc271b3217ec535860314de241c1d982fb1c22293c02585990d51012e02582fb076617ec7088a4f14d6180c53789070d0e02e4354c315069e3e0452d4687803e209417d895d184e0174038806f009a247c34388d911f2049c0e58e408d0f007c41282fb12ba294c50789cf009e241c1d988e70a4e3644693834f14c6296c34388910d1a0ac434a46878d0e1a2c34aca730d5e29da293c6951ed9012e61385fb00b2017400f807100de013448f8907104a0ecc17d835f00960c544d4898b01721664093895d11b623ec0e545258a4e149441a46a585d221f40d98c3708e6164411f461f80d6019c30e45e199da389475941678b7e3aac59140ed80be051402f8b4f00262d1c3708061221a03b42e085bf154a2c8c7c0905f008a16dc0f9837d00f63d5c00d8df281db017c0098d39168d004e076801302ce017c7c08aa50433170440d40ed80be187a009c05f002601847a0805f00262d3c0b390ed00be086402f80ed0bc2187e59e81670d3917860b3805f221a21f417787590fce15fc59185158b7e206a076c05f15da004c5a781670be62c4c1dd8e110d3a2a9459e910d0eb203b40ea86b50c6617342d68c4d08fe0abc0708cf72432392400e85150bf2166c3778abe81db1d6417c805f113a0c4c6fe8b01124e302c3768ff7057246fc09d8b23003a2294713401380be059c00980978d3a2cf2009c05f0026059c4018097157e3c440768b22812f017c4018ad71c222a94306910d0e1207d404b86b5138617342d4849c812f017c4018ad700262bb43078b5b221a007c58985f302c6164414d8cb10d524a2c44d85bf027603442508b228027200c02f8013154a384456b401380be187c55f86a51d5a2e94762809700261dec40385e10e552e9602f910d10fa0bbc3ac8dab0fbd1a9602f8167194a2d6230fc70900be187c5ac8145221a3c4c5d2461f80be069404b416780be200c56b8eed06921ffc57e91791f6e0d845528dd31cb21a941788eff1e2a1f8429a861f02da059c0b0846b1be2153c2a985f09e2b200c02f917915ae1a947db8361154a374c37280969dff0bc4886887d24d63ffc7258d728d4b396402f880315ae0d845528fb722f23bb457e87ff0692051488686a52021396602f8e589ddb0d7c55f4edb95da3b5e1a98abe8d4b1a947c0853900be051430f82f102da059c2358df101c6237c3228ed719ed3ab638280609cdf0ae489d801d082638d442b4e678e1a01820a2cb59028a1bcc3e54725882245842848e8a828b2d1c3928b59167a46dc34e8d6d0dba1bfc5a78abf100605147db4e5982c62d52392cb131c861c9440d835b21c51c9672187251625390e2dd8b3c9c771a2469ec303117932868d29197068125262e68cae8a27006c28942a3854605a403645a586e629541a08e751be234f42da44fd8e6e35644d68bf9136624644268851057a1dc40bd8b7d1292169428d848909f916967f785a501463bf2621cca11e51126e2bc849b09e5)))) (q (q (ReplayFast.packedGroup 6 0x14243a385ef028a1f5406640ad815200140b18b47105a104c18e850f015a1ccc1cb839d0be2076c09d80a4815b143c2098005040a275c0a285f12226098c06640a9800a09dc0548bd3015a0c7437291af0ac215545ac8145169e02f42078aed1f6a2afc0769176817b00140b18b4704d60e7c85c85b71ae902b620991c281531c8c2878ba917e1001600291ff1ff21c94209850f063900160028b3d017a0512002c0ad029a4434066800523f62f0203bc82d148a249c84480a900ee055c09b8ff9000a02b48864157905a291449380a900ee42240ab81c102c62d1c5c98b590de608246fb840f08222bb418e9177235e079a104d0c504120a0609d8448838320b4844892702c629146fa882d2112249c0b18a45015201dc5c981570382098c88987d504ea10441cf42638a222d640358d4d223242ec20889d715da0c742f4878f03cf03b45a78fb5157d076e0b18fdb1795070606683a505362f2a03bd0890c2201da056c3cb0159055e31c841310ad0536288849f0f864432054c82d2112249c5228b3d028a02a405ec0bd168e33d48db41378a124314036872511ca396c05640bd80260ae489d8005063a14242098e8a815316ec0b18b47014b33d4224407782660f345e0407585d601b2002cff90149000e2e58cd08003098c0008003120e0ecc17d8eed062a055c55f8ed3131e00940f3804b184e209402e8f691065000e13180010612089c03b8003015245e4293400380ee089c1318001003e055c012804b123e309c41283b305f60e2459e8bf300ba20cc1488529112e236446d895d00ea000c00281c122e102a613181e700022d64178807702ae012c48f882505f60c2443e80bd06920d847db8aa5051237c41f882b51352262c73381c1050a2cc409280a8817b098c000890707660bec18a917b04c6079c0008b59017a2d1c38983b302ae075448382fb062a02d443e82f103660dfc6ce82b504b201f40c885cd023102f61318001076620940ab81d503ce2d6448382fb062a04dc59180bd014602d443e82f100ee012c0f181db0df202a40a68aa503660dfc6ce82b504b201f40c88cb70231053617d826302ae00040f38b59120e0ecc18a81d5026e2f9c591413785e21c5c6bf917a817b241c1d982fb062a098c0f3800116b2247c412838f07e236748bd40a9844e007c525802512ea1b7473387130e2e1c345988b4716462d3c44487411a662e6203bc26303ce00045ac891f120e309c41283b305f60c244198a79029a0ec459e838f06c245e47db83f105122a92000cc27104a000411383c300ed0006613882507660004419890706123a4c245859880ef007c613800100ba20941d988330a52055c14880250096247c17d889711b2236c4ae8075080a0fe45138319000600148e84075984e20941d9883302ae247c4d4898b0382175c0014001850210ec48f8907184e20941d982fb10660b6c0008607029a0ec41c7834907e23acc1584001984e017441283b3106614a40ab8291003e0094025891f05f6225c45988db11fa0c4405e822711b225740008319000600140e0838d07261014093400382ae309c02e8291104a0ecc41985290096009445988fd112e236c48f82fb1e3e02a4093807702f6283a000c8250712000403a800314662fcc09b431182ae0094613805d104a0ecc41985290522012c44b88db11560b6c00f8281123e0bec184887d0366122c46c852712ba036c40c83f11352262c0e080a90bae049c03a858a85b7309c41283b3003e0a040ab81e7120e0bec1848a4319e60c6459682db16720f0c29383111f02455216dc1e7105a309c41283b31066194c8ce428183ce0a047088aa08503309c41283b3050220cc3018e1115310a061fb82db120e309c41283b3105a0e24419848b050216661d88526850321f4184834922be0a0406d4527803e209417d804b02ae009461383b31066017429488d912ba241c793448b82ae309c02e8291104a0ecc4198529004a079c025890709150fde0ab802503ce012c4838c27104a0ecc02e88330a520a441fb848b931e0d7c1d8898687ef007c2458a1315160c647338a968633055c613805d052220941d988330a52009402583f718550b6e16d8157004a079c0258c27104a0ecc00f805d106614a414883190916284c54b85ff130e22bc0f083f689171b741b08c8286331cd475680611c8e052a16dc577011221f40ab81d5184e20941d9838900ba20cc39a85f31c961f74177877f0ac2156c2af814b0f3a19e435a806d0b6e126416d85eb0cc646242da42db984e0ecc4168c9b109d045608a81190ba228f215ac1b3039630da140c2f11be211cc2fe81ab17aa00740249092839715dc72587e51c9a16445f74157920e0bec1d983190046079c0258c27104a0174419852902ae072c3478987120e0bec1d98c27104a20cc48f8cdf21f2180c1f8828103960ad46c8882d06120d7c69380db0e260ac416d8a99153e213c54982b91e9e1a8c00e42db87e2428a158c30906be036c1a78ae115b636748af428985e221f462741cb920e0bec1d98319184e2094419801f0b32209417d895d184e01740a5890707660c6441981570a520ad40118d9103ce098c025891f06120ac451b8b47130e0d7c892828919be036c4e88393167e028c346868b1126225446d88fd13da072a158cc27104a0ecc419815700ba) (q (ReplayFast.packedGroup 6 0x13c676821516d2316202cc05914fe012c537805d14ae0d3c52d8157236d017602c8a7f009629bc2dd8d7500b901660258a6f015a295c1b08a4f069e296c02c8a8302ce001452982f1069201cc038806f00a20134027809514ce011469a8c591a723bc204aca6f10aa3bc202cc0ad14ae0d3c52d8361149e012c537834900b22a1c4108f890c06297c1d9809482cf001452985c302ce1c5c5334167800a294c2e188df14cd02560488095106626dc4b785bb0cc101660028a5305e2024404a884b10e633945b880590c420ea42fb88230cba20ca056c00514a60bc41a480ad149e0d5452d816714ee0854041870d1a0642c40244167809629bc2dd814d9a720172056c04b14de001452980d914ce01cc038806f00a20134027880310aa4252025c349003e0014529804b015a296c1a7835506a2295c5278a6303660534178887d1b3a02f41f883a904520f7c1e4857d1506059c54381e70cfe18840ca9145244610e20f3c5f30a7a369480f41678afa21f42b7841f0f6e007433f853d1d4505360028a5301b2299c92b8a7e815b012c0568a4f06c20d9c52b8a6302ce0014529807300e201bc028804d009e053422481db18b21b8402e41db8f0a020a0e0c71318ed05360028a5305e206e4533804908921b743768d0514ed02b60258349015a295c1ad8a63029a059e53f844902af001452986f30dce1a520a6c349009602b452b835b14c6001452982f110fa36746f88339056902b60028c9d14a5012e1a4800514a6012c531836706a20d6c5278a5b193a295a025c04b0b7e299a025c00514a6012c52d834f06aa295c06c8a4e8097001452985c1149e0114763400580de01c40278073009a01440028c590dde11240568369149e0d94531835314b60d7c0258a56815b01bc038804f00e601340288005190a3162002c07300e201bc028804d009e001445c408f97be273470f404b8b7629bc2df8eab14cd0016002804b011e02b42df89c314cd02b60258448811f46dc537404b80961bec02ec80314e5012e025815714fd012e0e0814d000a089c3bd804b00ba023c53987430d6a3f0476f86670e562dec0e8852d09a241e43f081f11cde0bbc13c408f9d1e295a02ec04b0382295c002822700e601c40378051009a013c02e877b0e861ad476f8b7b09a20d140f8404b8ef6295c0a68a83000a01cc038806f00a201340278167212a076c02580ad011d012e1d48093012223bc479804b1262297c3b089df07e20f3453183570881076e027805100de01c4039804d000a059c84a877b14ae053454181db0406023c477804b14be0e945e8872d172604cc11b408f83c2024c047835f0465076e0028f828383295c11381f9038208041528a7d1ac629fa0e0c22703f2055c53f81678e86358a0abca7d14ad0536778814d14fe1bdc2fc835f1002295a0a6c005044e1bec03b887914c60d942fc40ad84063e0a03bc77b0e8a1cb439587df0fba08ec15f854f0a560bcc00e89f900da21240b08baf0ea90016027805100de01c4039804d000a425436e8077089209046548efb06a6296a03bc6dd1b7a299a02ece8f212900ee049809107e61102002c70714ce1b740ba835f19b9000e001805d00ee001456b803b015a2d1c05285f920be0d247cd8df1205d02b60f68afd0d6a3e6c0a68e110c522a948258d7f1e260bc435181448077001456b803b00ba01dc24f82af000a2b5c00185a515da3edc7dc881b05fa2cf2052ccf50de62d6201dce1115490016001805d00ee127c0028157007607dc0f98d71168e1424114806d018a04c42f6816f027606c40528144807701dc02e81571f36000c1bc849f015a051401d831d22c2142411483252302031403640ad815a000a0abc00300ba01dc0ab80ad834a200c5a78b470dc202b20abc1eb028a055c8bb814c82af055c1ed86a282af1a8c1758952829b44dc73d831c80072afc0a68b590dfe46f456b90e1000605340a28abf16b21bfc8de8ad7169e2dac6ba8fb506d22bb40b38aa48007017403b8abf029a051472380030f22007431c85ed031606345ac86ff237a2b5c60e8aed06a617e201dd1491ee5000e01d8abf029a2d6437f91bd15ae051440180030e4100ee02e872d1c8e2afc0a68b590dfe46f456b8077093e1b4c33381d1003a087c81a803b1839053655f805d000a2c0400f814d0ef61cb40ab8ad708fa46f443e86dd0ea9055e05688031cf9053655f8b4f0dde02b203bc013168e01dc67a80ad815a112209bc1ab0cea1b9462b40bd86f630da056c13b0b7616fc2e08b3d1646479c552407780262d1c5ac8145015a2daa02ec163168e0174054807716b20514056cd750b6e04ec2df85c116462a9475e800315da03b476b407782c62d1c5c98cf50c221f2a02ec163168e1cd40028b0100ee007c0568cf5017a2b5c072805d1d1e26cc4d68abf089224540d28b4f0d0a42ac2c988bc817b02b45c98163168e33d405e87230a1e04dc18e8281226504de1ee82e9236e17e459e834910fa394a05ec0ad02c62d1c67a82810bd102b60a28f6702c620b40a280ad0ece14248ca40ad800a02b40b18b4716b2051405e834916d502f615083db21323d440d58672815b058c5a38b590de6051456b828f0bf102a65b585f919ea2d62002c005015209d420883a70ec209ac5d58781232a0512054c005015202b41358e8b13ee) (ReplayFast.packedGroup 6 0x17e436e86e70dde290c93b8a1683ef16fc51540718692038c0568cc300e206a431f811d0d02136c2d9407181c602b400e807112660d6446382c1189d01c66f8807d144e33b40384167942605360a681539c22286a0a6c5c11a72054a056c0ad1436054c0fb814d03ee059c43d8875148e056452541f78402059c521887d03ed08060568a1b0dc2054a0b3ca27015a286c0b386e1195a0d241b3836506a2284c50b8a1f193a07de8db8a3282cf02b450d8153900628da056c0ad1496054c3738a4310e221cc51986eb144d054e0a99245144d054e0568a4b10e6290c43a814d9ada28ca056c0ad0bf211241a4835b06c20d3c2db8a271426287c7598ebd02ce2dd2056c0ad130a35a4425801f0dba1b9c37686ef0dc2290c5158a17146e1ffc708814d142621f42e58a2706b6317c41d40ad9096007c01a89c9006e02b451f8a4302a6309c48382010dba1bb437786e11456285c51b87ff148e00045118279144e220c1dd81f713da1b2c51787690c66201a13cca43109621f40a64201800a054c4838c2717fa02b45218037006a007c4e48c6d23e228dc3f887f70ffe291c1e181f7144e21f451985bb0c06406c419859f052639b20fbc0050fe20f0c1ad8f9717120f043044153815a290c00f8035006e054c2fc844918da0d6c1b0834f06be16dc51b8a271426287c50b87131b26237c69b4153922602b45218a3f1096007c36e86ed0dde1b845158a17146e1d0c3ff8e111426173c0a6887d1c8a15fc51384b121be0d6c00e8caf107505367088a131466220c34e88df069e287a056c01f006a00dc37391a28127277c13b82988123200c50d40739006289c038c35b143501be2db8c1904e50166516882b165d014613b826f026a04ac283806c809f1c5c7ff404d9ba215443f2404b88ca010e12f8261041e429a01dc65102a5008600280211152010a002c14d009e0144037807100e60134056909504f21bcc53f86e114ee1be4533804b000a294c2bf803b14c621f40dc89cd0356080440d403b80762a0c027805100de01c4039804d015a425413c86f914ce1bcc53f857f0dba016452d804b01260a140488a8710e208cc3ee8a5f0e6a1682048c03b1506013c028806f00e201cc02680ad212a09e43708a770df2299c0fb820300b2296c025801f01220ff4410892f1256356c5fc833512f2034431084a08077013c028806f00e201cc02680ad212a09e437c8a670de629fc2bf81f7000a294c3708a77041e084c36e805910ee02c453182850fba1d143ad8e2b00760a246ef86aa8513013c028806f00e201cc02680ad212a09e43798a7f10ee001452986f914ce02c453186e114ee07dc101805914b6012c00f8a5f14da373c5438d5b125e024201dc1f70406016452d804b003e0ea4860803a850b013c028806f00e201cc02680ad212a09e43798a7f0dc229dc3bd88b88077297c5dc803a82eb1bf42fc40ad8096206c0ba8a7f04f21bf453380ad14ee17046778a4e84f3012c2fc40ad82ea02b2135cf050d0505d60a6800514a61c4c0fb8059009601cc038806f00a20134027881b0b7e17045338a4f1c8a12d462c817504c70bc40dc82cf020107de0fb8a670096145211dc5c91035082643a8a388123016452d804b012602441fe844683ef001452981f717d229da102c0d1094108062db863f0d0107de102814d02eb001452982010e2e298c2bf8175150607dc3708ef082eb012c0028a53041224bc496892b1ab6309c5fc881b0bf216dc0ba8a8710e2372411987b714be320433c41758dc229cc02c8a5b003e0ff473486bd1a2205d2119c8710d9e372c3c48ccc8413016452d804b012602442238e8707e20ff452f8a8710e2372c5d0420194fe1b9c1004205809608145b98a7e840b001452981f1149e012c10c41f185e207c2056c0ad14fd08060fb8a62816302c45ea41f780b232d452d41f186fe3222056c04b16e50206040806c80bb0dfc68540598096206c02e80ad00b2298c025801f000a294c0718f8114d625247a686210c7a18ec543801d104e3d241f88eaf1bc502b602c800514a629bc05685b70b8e170c5278a6706ee06220abc1b306e6174438a89f5008a38fc78980df093601b40b4816b08a600742b98e891b09016602c814d83e229ba02cc06f00e2013c039804d00a205340028a5306e6216462c8157000a294c817805914ae0d0419f90a301d203ac1088e31149e007425b85ad0b9615145334157829a012c0028a531be22dcc53f871305e221f4725874314f50536027805100de01c4039804d212a07c453781f702ae08040a68a7e84030014529828900b9055e027805100de01c4039804d212a012c20d8a8702ae366c62c415788362a1c025800514a6254453f8157190507de027805100de01c4039804d212a012c0028a53103a35040ab86f914ee29fc53382151a3642c46f841f180961a720b3c55d1be105360258b6a80b30164056c04b1035016602c805d8b82293a02cc00514a60dbc64e91fc809700145298349009629bc02c8a6306ce0d445278a5b00ba16dc2e1818914cd025610a892880bb017453f805914c60d4452d807300e201bc028804d009e02b404a8c58815b0014529807300e201bc028804d009e274445c409580b2298c1ad814d14ad017602c8a6306b6295c1a88a5b06ce293c0028a5300e601c40378051009a))) (q (q (ReplayFast.packedGroup 6 0x2720a9c1b30b9e054a02cc0590e9502462e7809101b2200c93d8cbd188d01ce4398f5f00e507ee81281fa8523030c1578118851f0afc49c41c390421f02048c09106a60a3c57085bb19c2070a147c09106a60a44147887d10020a244018eb9224d0a460488353051e21f4574880115d60a2457689e1003e18843198adf0386001401885fb0b12208439b8543105e26b449a84fd0bb90a3e04883530ba20dec0d9828f15d2054e0a98e84851f02443d3828f0c420d4c1448aed06f617444008aeb0366036400f8291075208a41e483db0af21a0c2f9853d0a5e36243b4876b15ca2b9c3978a511e150a46100819b0f7e11bc22581951eb6154c31a861f0d050a3e2e881b301b20dec34091e50af215cc114820103361efc237844b114a0072144c5d1100206cc06c837b00be21d4144863d21020a4c33e428990ea06cc41a91e4840311d415087be8123036404885b70b762acc0d98801157a0a247428abb052e2afc14880d9012216dc2dd8ab303660a2414b8abf1d0a2004100828f15762af40ac8eb9156d080606c8ab1012216dc55485bb156606cc1448297157e200455e86210402007c06c80910b6e16ec5598801157a06cc1448e8515760a5c55f8ab1199e205c310863f0c76007414c837b08d60b0416282bf1572007c00e829910462aa414d87351b0e1dac7858ab685370e7c3978aab09ea204c526429990460fc416882c910a226fc613895b105e176c55c873509ea1cba14bc8750c7a19f2144c0910b6e03642dd8ab3100206cc1bd815305122afc02f8be110ea0a4e30f857904521efa144c0d906f602442db85bb1566054c55d8801157a0a24148ccd1156e0564147428981b202442db85bb1566200455e882106f6054c2f98289135a20bc937828f90062ad2144c0d9155202442db85bb1566200455e837b02a62aec558828f0c3e06cc1448bf9052644fc06c8801157a20841bd815303660a445e783f108d60bd416282bf0ec22ae2148c0d906f6054c1488aba85272fe45548b8b05231dac5c38ab6851f20842f983a904520f242c889ed0a5e2aac4d682ff0802341c48e838d0ed21ee455c4289957a188431986651562187c3df820187520f244f68f311555054e2bf86f50d4a3bd2048c80301b22ad46ba8abb089203f485b408383663822039c867003900c60398a130b8200c467f8a26806300c40a98a36806300c45218073142617046ba403180e6284c2e08091142e00c451d8153146e08045198e111036215450d83551456287c10a90b10105054e0398153142508060398a130b82024450b8031147628dc70884491036286c37c83551456287c0ed81b883ef18fc4e640738122285c0188a3b00e6290c6df80ad145501ce0488a17040228ac2df881b08921be451b8073006228ec0fb870d042a283414b876d139908060188a3b012202b450b40918512284c2e082010df628dc048881a851308043818a2b0dfe290c01880fd147509e66e98235939a43ca048c35f012108060188a3b0bf20d4c1b4835f06ca287c5098a1b144e038c6f58ced011612f410d89bd1df63bba0b3c4b51c3e1c1c3cb86d717fe457201dc5cd1fd200ea056c70f096a173c123403790ea3014603403390c2217c6598650806302b40188a4b006e059c019414d86ea282a019c14d142600c452580ad144e00cc1a88365143e285c1d78a33188a28ac01ac6ed10a500ce019869d146500ce513814d142600dc0188a4b015a18f41d78233143e288c1f98033148e2ed451f40338066007c01a83351ab624bc4898c27144e30d46cb83ad0be616dc65c844482cf059c51f41898c9e26720b3c77d040100de0188a4b14861b9c01b8a1300e2289c2fc8b6906aa171c50f8fcf146501c61b38b72806f00c45258037142e1b6c1af836506a6286c5138c55143d00de521803714561b9c2e78031149602b42fc834900e2287c07183af0b5e062452a865080e317e465a834f144e036450d4037948600c452580ad1b0228cc1d78a1f16e60d2452186e70062292c00f80ad006a00dc1a783511436289c0388a2305fe059c3648a3f0ed20806783870110c1059e52180311496007c0568035006626146b4833707e236046248a3280e30f2488884e10ca100c60388a1f0062290c5b9834f06a20d4c1aa8a1b144e285c50980d91b7e28aa018c071143e00c450983551b3628dc0a9c80302a500c60388a1f006228cc34e834f06a20d4c50d8a27142e03644018a2b10aa28da018c071143e007c05680350066059c01886dd0dde1b8450b8a3703ee080419a8d5b138228fc3a187ff0fba481c523420187e20ff46ce8a2683ef287c1a78090806302b401a80330062245c3f68a2319060d241a7835106a6286c5138a1707923352018c01f015a00d4018803711e6260c63686c9147e28dc3b487430fc61f7416a8713142e0d4c11a416780e202b42b2857d0afe28ac3768167143e00d401989170fda288c65a85f9144e0d3c1a981b3218a286c6488a1682cf1bb40188037128a16fc266407180e228ac37681f7089101c60fb816701c6173c13c8cc300e2304c50b836b0352080400e428586ee332213cc1670b9e2dd42588279142e0ddc8518df1031109e60fb816718260d241b28eb31be2289a0fbc1f70b7628ca0fbc16703ee16dc0718cc304f232bc00e427982ce16dc0fb80710403) (ReplayFast.packedGroup 6 0x3bd22d0ceb1172221220edc2f11562115c22c80bd15921a042db8dae817b2cac3a58b2d10fa02f43548b30817b0cf43b68adf190616843a58b2d05e202f40ed87788edb0cf4193876d1035201e59387f78dc22ca23edc2f106f211b22d0cab10df6168205ec6dd0e962cb443e87e51c3237b41148b15017a1c0c02484fb15611d2e19e874b1662320c3d3880304791f5643a8965120214743cb801c8fa30c0c0ce47c1867a206a3b8cccb1bd5163e2bc8976867b1d5419e8adf06a20d545828a9701221db458a880324ba2c9a19ec33d0eaa163c3e087710b411f062df85c1162a08bc54b47718b1e0cf43aa877106d22ac46ba8b2d10fa0bc434a84490dba1b843f281db16511dc63b88ce115611dc654b833d0eaa0d2464e458f867a1d5458283670ee22a5a19ecb25067a2ac42c78c69164d163e4018754867b1d542d087550692163c36e86f90dc22c5459487c115be0fd419e8c5c8f830d441aa8b0501b22a5a122cd8d04891d565648361152e0d3c56f835f15620d6c58280e314aa1d543d9cef51e991d5659285bb236e1b746878b2916d21bb459688df16291bae1788c368bfb08cc598414988761bcc2248cb51b522b7c558875502910ab63db8886845f3aac04841938c0e0e7a0b9c561042a1e440c9834682932c942e18b15164a171c6228a96824f1ffc11e403b80760d6c85485f9194a2ca437e8ab1162a38440568a968077007c01d8b31071217f421d8ca3029e36dc1d5835b150a30f40518443056611140bb86eb07e5028e1d582fb125e24b4484891f062a0e3480e82b702fa028c0a48126829f0eac17d835b138226fc4e38909123e228c69383150bf20e3480e84450516110c117814f055a05cc05187b2807700ec375863d16491ee63778b2880772cb43dc819906b6206c2fc85b70dd61b7459288710d0215fc58a86ed0e0617245948ab100762a5a3dcc35b0f72384434e8a97164a1efe43883ae8f730d6c2fc8adf1a5224b40008b2f192e2ca43708ed48f533f145e3842a8b17162c51642638b9a20b44f7881b0bf216fc36e8b15008a02b459486e70dc22cb4593857f1c8a126c25887a916621ee400e927715be0f04582826303e10f0600289091ab6265c2ca83c08f73173431f80e1035219ec08b816b0c391ea62bf88710c7a2de40cf81a90039023e3b885f9011e2ac405687799652200c3708b26811f17e46d48ca50dde2c9c596808f16511dc61a4836506a22ac464e8ade8edb16fc2e08b1501222a5a3acc05f0eab32d456f85f906920d6c1b38ac9193a2a5a3a5c48d16551d06593805f168d026e383889b1c3e026c0c88f0c8e77384454746678cce09ea19ec33d1af5148e3bd87e0872709d400e42bb8d0a31b415d8206863b2b94401846482a320844b689b31382054432c882f10660c7429183928e732bac4608aa287d7474c1f547259562017c55f458b905a422473288710efa162a27dc5770afa21f48fb82291922061c0d8807d09f51c661b28c848d9b06cc1b883c9081e11bc43e86cc8def2cd42e385c30deb2a746228b1a889b1e54328441f883a107c00e844d0b223a8a365c41d083e007443887890a391a8e1bf8e4e8d2b0db42be85771be2377233ac46b0fa211ba0dac95f12b624644b581b48ce721f438982f1228e3ffa314c6290e5d144e13b8df71cbe144a336c01d0c7602fa332c01d0aee18ec872466380320aba1a5c2f907fa0d2c781465f926a3d8a0aecdcb1ebe19440ae43db8efa00ca0d1c1a30ca10bf61ed82fd10d10f6e3cb87990196007217ed07b085502663128bf9126a214415e80990bba05ec1ed4127824e235c17e40078176001a32ecbf9126a248a31bc135074118be1068fae8c53143c00e456b98a60b6c2b541e99d7a2dd431084a703d2213230fc55d068618260ca807c8a5b14e429685e88c0f057c6d3404d85e21c3402686d08bff2c3c1a88ae88bfb3a747468b008bd712dc6f7415b822e056c05945b396d62ce2259c4b30aea13c22d2c1830316047214ec25d053a097a2d0c803164d16664018ac88b271c5c6aa458fa36e2c922c5c66d211115be0af87ac8aa71dc417e454d88261b922a4c4830a91041e40781068a9312dc8d5420785ea23b410345438352417408b452f93f22442294c75b1091149e0ca90408a0f03a47fd44fd81161e2440644db855e045a215c42b0f51134667d89cd208a0072266c08b06e637c4647448b9fea3b92232cd390fb5112e0a5882e815302a45a344478232045c121838088832d1c205ccad169d0fde37d8ab8851b03342f7428790e6106c432403186960a346ad83c0800b00c40028286800f00c4002800687e700c40028f2a82ab00140aa43df800a00c42a643db80620014205410780620014083424980620014124408d806200140464317800a0c5a1e1c0311d410f06018800510210676018819c87630014018862e873b00140188778851b0014018828c8727001485a436b806200142a443598062163a1abc0311dcd00a6018800500510cde0188efc866b00c4470431d8062197a18cc031000a3a6a004c03100110c46018888c860f00c444842fd806200145be42f58062001445d42db800a00c445b42c98062001445842b9800a22b215ac6e5174d056655b8ab502b22aea14dc031060d0a6688b8ebf15690a5e8ac8b4e85271c5c274409d8e1e)) (q (ReplayFast.packedGroup 6 0x2fa008c03b1592004458283511036004458285c10b7e2a5c0478b14807700445828351165a00ec57980bd165e08cc59881491a422c520a4c011160a00ec5798351103615fc43b807f0b6e17046dc8679152e06bc0d48845102a16bc3a98da71dc902f60088b0500762bcc1a88b2d00fe007c4f780bd0b7e2c542fe83fd000a0f046ad8b29040a34aa05ec0111b2e2c1203fcef50c7a2cc403f8b2d067a320c6528b730a3a1d2a03fc149165e0cf431e8b31210e00445828ef500fe188411d86dd017a2b7c3238979137e271c61388a303ae0eec56481db03ee2c520edc33d0dda3dfc5948a711561075e41884430e6a0b54093c7df0cd21f8205ec33d00222c1409380bd15e600ec5648933068a206a05ec23b1dea049c05e85bd068e2ac410e87b8817b08ec36e863b1dea049c03f85ab0b4e06fc05e8ec904e22c9c59480e90dda1bbc58a8ab10afe125c14941bf9c5a05ce30383a6829300445828ef5024e01fc4008ac900762bcc7ce8b2a824f00445828ef5059a05cc0a48b310e96049c56f8351190505260b98b2d1dea01fc0df8ab103ae052459341d780222c147658b290dce1d620a4c01102922c120dfc011160a0e6459641738c7a3bd4166807f00222c140df81d7164e05cc579803b0b31075e37d86e10df22ac459481d7162905ce0088b051662188477a81bf03b62cbc2108adf003e0fc484388511382271c4518909047a2c543768172847b007c1f88b3100222c143108ef5037e076c8438851137e309c59786dd058601fc2bf87e10e6a39ac56481f79abe023c54b41db8dba01fc3ff9043100d06fe0088b05024e32d456f412780222c14166842115e600ec5648ced21e22a5a05ec6fb0dc22ac436a8b2880ff1584313807f0ce62cc203fc07f1562004458283650bf21bfc3778b2d03ee2ca203fc011160a01fc56f864706a2049c59581bf165e1ffc05e8b270ef61fda0dfc6210ed2004458283c7138e228c4e0890903b62ca43bd823d0d6e05ce1a889ef0d1e1664083c3bb020e0be40df4127802232d4582407f9096158419e85f90dba206c2db8173024e01fc59487a50dc21bb45938b150b7a411c2bf85ab01d2125c274407f842a01fc4e6417383b605cc59441db867a2dcc59687811de9049e3cd82a9047902f609385f8802302f456481db00222cb42d0806f058a21ec597833d0bf21bfc5588e1104c62a5a313c2d117c90b163aa80110b42076c77a82cf058a1d2c31384728eab00440ed85a10ac202f456481b303562a5c6b983610bf21d2e59686ff0dfa1b9c5588b1517d22ca2339c7b70f2a2caa335c375194116860088b2d0476115e37e86e7162a3ae4594423b867a17e2037c2d1032a158400e4011867a076c03787bb0f7a21f42fc881b0b6e08ec34183c50d021644008423b80de076c0d881ab0eae2734403406f90fa076c05e8ac904762c545ea8ab106be115c3778b29139a06ac2d091e500de206a2d0c23b162a2f5455884570dde2ca436e8e5488af02f4564823b162a2f54558835f0afe320c40e8b310b6e363c1a2c5c1152d09ae43e8e330a5d08ee11d8b2a83830bc40e0423b83b61dec594833d1975076e0ed8457165a08ec1a2867315622cac3a185a116521bbc135461b8afe1c443ee45a183b6115c596823b068a19cc558887d017a2b2438287dd0afe1d2a1a2c1db08ae2cb4593834504d5162e028872a8a0721f443291f91b990d1622b8b2d0df21bec58a81b9156108ee22b8b2d03b608ec135c33d190623ac598423b817a2b2422b8b2d047615fc58a81db0e062ac46ce8a970b92326a11dc3a9067a115c596887d0a061cd42c8823b164e1d5c0d8826a8477115c596833d03b60d145588d9d03722a5c11d8b14868b115c5968345165e162c19e80bd15921bec0f0861b2299140e22b8b2d067a21f40ed87dd0fc61b741748dcd19062cc21a2c1db08ae2cb43aa887d068a1684281866b0fa611c22d0c34508ae2cb443e85a0868b115c596887d017a2b244fc86170afa1d6c1a287e30dba0bc42318ab10d060d7c65b475590fa1d544fc86170afa1d6c33f84630fc51d5643e80810a0627f43e98e168a0715f443e8e990a5e1f64638408190fa3ac4424879d13f9014613a826f00a200742818d8b0101115e22b8b31067a1de222bc1db10ea373419e87a716e6115c652851d9652084c558407590f627e44d2846d036201d20edc0bd0eaa0fc405e8ac90ca6007c22c8b310a3a2cbc84481db10222cb42bb8df10d522b7c5798dc70002244c4df8843087a0fca0edc81308b22cc40ed876c90271164598887d0edb1db459641db83b632f43f2451d83b614744088b2d1722315a408c45916621de63d3876d96e62ca464186fd0ef208f228ec51d165a15fc58a8b910b7e39fc74c46a988222ea228ec7ff0d51116643a851c88af2cb46528b730bf22ac4594859d0479076e22c851d1662076c3b68b2d08ae2dcc5948c830dfa1de670f8b148edb02f456482f10afe2ac43a5cb150e0646f222bc1db017a2b2422b82f10afe2ac414c91bc88af08f464141db83b62cb422b86a996d62c9a22bced108ae0b0c22c86a90f6e1d2a354c1db165a20b422b82c308b20fc405e8ac9166242243548b73165249c456f876d1382356c728881b01a216dc77a85ae8edb007c42886210e973c1434046a994522caa0edc1db0586) (ReplayFast.packedGroup 6 0x3dd40498f9d00dd024e001908900b200444118c6b247a188c3284013800600444118015245a01648448aeb00260284052801d012617e41a78ad51846063c4344093814a000c00888230125029600180591f5a4222050c015000600444118aeb00264224045865110d1024e00a8aeb00264224037c861055a21a2030cfdd055a37fa009c0030022208c91680592112105400940158e8e000c008882300b2422400a8327084a3dd403085131aa5018691e8ff5017d0056001801110462d1402c9089002a08cc5bb88551e1e2c8200ac0030022208c5a280030022208c5a686e115d62e4c02c9089221e2af40098873082a0f3417885030bcd004e65a8b10801721c433f400380be074c00a81390126033413b80030e661d845f18bab0a1e1aa44cc84368007017c0e980150126033413b800b0bca000c398400b80be074c00a81390dca35ac03085d501260334410800b014204cc05287230bd204ec6ba400b827204cc009800a80c3005402f81d30126033409c813300c201bc005c00b014901be00a806100be074c09c86e501260334099922d014a1c8c2f4806f089102969088f9b00da00745db8e7a8007058c02f81d3002a04e43728093019a17540308591143220846fb82a500060e447d7862f1626086c39283650881024e02f81d3002a17542d380a10152029406780930891033e02f80a90baa074c00a85a70142029414040a990420054030801b093d02865a288210e81024e02f81d3002a04e40498d4d0dca14442d385e900c220845a38145000616fc5918eb901da139a049c51100be074c00a8139026601b404985e90a5a14f45af84850dca12ec2a44093802a14442f1806f827620842d0401580be01bc00a88210a2217bc0098b47014a0a04604406f80be074c0378ee507420e9440f826f178220dc0ca81910be2483c059406f80de017c0e980a110420464049805f03a601bc050882115ae02a45f180f702c6070c5a380a51bf902a602f81d30142033c05489f7104204ec40d40a98142208406780a88233017c00140cf80be028441080cf000645e2067c05f00de074c1e480939fea0f4c284809316be0a32050c06f00be074c1168b1101420d9c1ad835115462b5457580f7023238a2050c05f045a01bc0e980cf07a23fd41e9850901260a34050881a845b01bc02f81d3079643142848bd3051a028428e40cf80de017c0e980cf0f5a03dc08c80b302d213bc7f68397084618a208cc05f03a601bc07480f797a625c42878998819f2c4472f8ad5075201bc02f81d305ee2bac06780f701262f8c033816d02c61d9c91e8b451cce04640e68dfd0dc23e0c5a6411980be074c4b88d83177903de08c87e9016603446958d5b125e111440d80f7055e2a8a08cc05f03a61fd43f485f9062a24144838b95125a0cbc7288443088a206c10180d1045a066407985b7157a2a8c08c8117049e3ebc05940cf82d213bc7f683970e5901be02f81d30542142428787290e460e9c1d28cb30d521b640378ff5003a061c21185ed02da39841ab8671056a02cc7c580ce8153017c00980a8856b017c0e9902b23620ad4410801310090ad65b08ad51c222a8c7828446854317c402f81d300de1662115c3671549005602f81d30a2230242f782b5014200546a640a1a21a16ec59d40158ac209bc3e182a707463e3c168801480c3017c0e981330bca116c06685a700c22e9c050406180be074c22d80cd0bca04e4030801505a2458429e85912165018602f81d308b603342d381390dca48b45ab8769168a17940998b5b0fe2007c3c7855f169a01844f884870a7201b43e182a1054a1cd434d897312ea2f6c4c886c519061ec410183490456096455e445b8bca017c0e9813902662d6c3f8827717a61cc43b486e50e6a14f42c8816316ae01b48598b45245a0a948d88bcd040601f48d78555169a01846f3897f130225d44c9869b08921ebc24385b7098e13a459042b58a22017c0e982b50a3a30243248e7504ea1eb48b087330b220e441d142b58a22017c0e981330272169c15a845a8b4f04e40998511001644e48b0806d198e007224fc05f03a60334099849f1726058c916844900be074c06685110b43017c5ad85bb232a131228ec05f03a6206c61886a9171a14742244599874e09d473a451d83a62b541ad8daf069e2c4406d8aeb001e14745a686e716ad14760e990890a3a1b94289801d1cea269a28ec087084639d442b451384ea1084857445796262c2c5878d09255e2dca111c81b08ae088c562445786b6326c549423d95de4a2c561423b847a08ea19fc41b10c610fc19f82cf0ca110fe42f890b0ca10bf60d182fc87df017c00841cf839e49e20cdcb8503350f1e87a89be878309d4031823724390d164b88df702be0d121ccc5610aaa19ea1c8c83d1f0d0d5e0b683ee868b3fb4289433d83a205cc70242b9978a3eb400e428387f20d5c21f88d705720a0c1c842c9926610ac071864f0f550b16258801c84c710546ff423d9fc6194211dc86f1fc6318c61c4205842a2fd46f88d1a83ef21bc7838e971add076e164896283af471c157401180220cf434e8b2480e721cc03986510f163f7a039c8731fca01ca0a4cc170ca102fe2a58f75017b09d4328407f82be005a008c23b002201fc22b408f90121862008c01115be01fc3e085c11e9a2a5a01dc57f0b96))))) (q (q (q (ReplayFast.packedGroup 6 0xbc530893b1f0501fe02f8749013e01fc63287c9046e3e0c5288bd080ff027c3a4874700fe00bc01980130efa033c02f80ed0b6e03dc07185b120f21ccc5288d37096210ac1a340f78b762ccc5709297166903b605f880501c6240c02f893319da216c528873320f216d2067c013005e00cc0678d4f153a2a6c2b68d38819f2ccc59a8a990dc243c2065c0c51009027e3a38b93006600bc009877d00be2f140ae809f0f921f3c05080bf01962f1432785b71a6e12c48e38c6e81971df415c40bf9b2e02f657180a99a722b92050c3c11449027e7ba80bf0ade194203fc74510d60f6a019c073006501665a68d39168900ce009802f00662c2c017801316122c1c42a8ee1160500ce58486e1236e2c1a017c77d10e234b2009c01310e21df40178f1909bd00be00988711765005605a811680271df43a1872b002600cc03f80591e420054440893b0fc100563be874300261cac00a805900be19440178869013e120400e86b503221c14804409f8efa21a43a180130e56005403985570ede038c2da4015978a2f8c13a801d0ca2005203fc073100615b411140598e22017c03985cf00b214ac2a7907909023aa435a880303f101662e787e1057e0a54179804509e213cc2588480802b14342ab82af0b69004e3a18524801b0034402805f084a016403f8015067a347c1a4800d00260dbc052407f80be0164212808b037e0b1c1658f75013e0034009863d110e335c635807e80270164006842500be02a400980bd011606fc16380a11a3d02f6212805f002a0cf468f831b18ce062c3288c010039004e02c800d002602f43c49070817b016400680bd002702a4119842500be022c04f81bf10e60b1c68f80e30692004c1c340a98f06068c7ba4059884a0d1c02c821d01521e0c05ec6511ee902a602c8425068e08541a08349001a02967bc85f880b310941a08349068e003402c820d24f50166052800d084a0d041a48347044201646e240a5801a10941a08349116a49ea050c34906de49ea04fc0870116109402f8d95213e0b2c0df407f9d822ae200acfbf002a064a02cc7c7046610941a08377068e08541a4800d0027206c2fc8a350dc21bda006c00d0a9610940098347058e073c7028e2b00fe027c10a901700b101fe401800d0a96109400983471c0a0b1c13d806700d6073c7158c670682017c03f891b11e204fc00e90170f8e090c35a806f093a157c2aa84f10b6e4aea03fc00d084a004c1a3854b058e01fc7c2801c80ff00340528c66801b10940098347001a0744163839b1f7d003603f8425074e004c1a3800d116a08543e3891b00de38f400e400d802601fc21283a7068e017c052800d0142022c7c28220814b246c0658bc4814310941a083471ae6427c7ba84610b0901fe21283a702be004c1a3805f0eae01fc050809f0ca2006c21981cd001a280435a80890b6a16bc26984be81432d4c009823302420ea42128347059e3dd4310805f0022000c7f588330cbe26b204fc2210f0607bc3828f750aba027c856407f82be1d5c2128341068e22d410a90170472016635a86510b5e3dd42da84d30f12321a009c42500be004c0b9839e8027004c212805f002a022c16582c7057e3dd46ca8d1f00b20e846eb807f0d9e03a440185ab01c6397c1c385170e26121424b86ad244901fe02f8425002600541658d95058e01641d08dd70b0a3dd202cc05f084a004c00a82cb1eea0afc163808b2312369c034851700b2068c2d580e3090a15b435984970d5a1a9c2c080490fc2096c374844880b3004c02f8425002a0b2c31e8f74802b3efc13d80671b4d004e212805f002a09c400940158fde0032009c803002608cc3db85471eea23343cf855f177e4aea009c05f084a0cf468f834901c615b440d400d873e01fc1d34003800634c402f8cb08007000c008908900b2208c009883d0f2a1e343be8429169a35ac0068b45002a006c050880315aa02941a3834104420dcc8548b10814b000c8448013107a03ac050c0030022208c0068b451006000c008882315aa4224009878d15d62d343be8d6b0dce37f200ac0030022208c844801300b220f4214800d168a00544b883a1014211344318197100602cc23384ee8143000c02c9089002620f4214801512e20044411800d168a417455188031c222b5200ac00300b24224009883d026a000c8448059002620f42148011104600345a2878d169a1df46b586e710060d144808f16801b000c00888232112004c3c68b4d00b220f421480a1002a00340c580a48143000c8448059002620f4214801110461e345a6877d1ad61b9c71a83a10316060c0508aeb05b20d241a88b1108de21d478b40a581422bac1a8834f16220f2456a401580060044411908900261e345a6877d16e635aa006c0030022208c844801300b220f42148349002a003457540a186820d2465640938b161cb200ac351069e2c446118ad48027004c001801110460164844872d0e5609d400a8b1101263dd45758351178a00742ab8f0509c5026e06080b28127000c8448059002602f4396401580060164009872d04ea422432880032112016420a88688027000c84480111046004c1f38059002a098c7d68650802b000c84480111046004c1f387431ad6016400a86dd0dfa0f04590809b00dd0056001801110461414009c00300b2422400a8013084a) (q (ReplayFast.packedGroup 6 0x174402281b3023e36140b580ad2056089212ec25d09b302b457242a3a0de2d8420e87b7210109762e880450366047c0cd82eb04be3df438a849b09e20974279806d03da11fc060425f90f61864341419b84be11cc38a887b1ef900662e883491d2201145b081b3023e338c0c880ad15ca13641518be109e213ac00c8fb70e2a18ec77a8f7d00fa0b9443d84f703350a8e7488b61069215e42b9801d0e020b947db807d0337097c12b871505463df443d819a803317440228d8509e213ac0b58715003233c226cce91008a17441a48b610366338c0c880ad15ca12b425885ab055e007403e870105ca03e47db825f03da13647be887b0d01149e8378e9116c2138c8f3835d0a4e07c2292c87905e23bdc3ad89fd13f21a8a28ec1330021145e184835f01b5144e2248b6719362a741b08b69154114461d281d08683469483883408a1f10ac86a419d9a7a0672035c9b3135a1f4445f406780d6019c220450b89761212268c70509a114261d183a700d914160d589cc838321f40e0450382720f0c21b45018afe36d227ec5b71f5209ca241c2290afa439221fc483179108c64378d9f083610fc11888c6861b0c348ae80eb050113a61f384e889df033405941d79d7a16bc5c781d6873f103c1cf90bf09c211b470291ce89d30f4403643d3827e005c06142e38b6e3af2084c87910020f3c2738fb307420f9c1e889ab02720f4c03682e322560bbc00e80cd08da11c425b81b7021216d2273c87923c50a1e1e58397003905260a6828706da21cc127814889bf48bc55d8703163d132643684c889a7137c03884d30f4e139c56684e90e1213bc568811100c3488403044ef89ce3b8a274c4d3154e3a4c65244e796d601c42698ac516c23a4c1b38d0f15190d8e26f84e7159a01c46c08ac70e0e0d8c56844e789a6194c0e18b6a821b21ac08687a880e313742738acb09a62b4c5b38acf0c7a2b1403885f9151a3d345b044e7959e134c32981c309af2dcc56944d389a62b2c2dd84d3159613745698d81158e135c40d8b6920de3a440568ace89af134c26b84de89c741bc6ce8e908413173410444df95a613760098ad0883b3a4443a841d05ca132a26bc41b0f4e135c931844909ba17e226bc4d7158e106c3d38167159e2d9c2248b7309bb130c1a48eb289af360456544d3891a2b42265c3491f2a41ba263c65101d63dea25fc589124a27b2259c70b1915127e10d8c8a892f088c00e42cd99da0b344994481958a070c5b08e9306c205cc5494465835e0e9c33d446186da190222dc5890c99115600f8d1681272f8c04941139d96044a223c067227111062ea861c802f175400b413f8baa04fa0a1c5d5028505062ea8140802317bc00844378bda0042219d149002103360668010826304c400844178a1600421f3c61500210f6e2f28010825b04b400843d38bc60042099c133002104e609c801087a3184c00843cb8c9200421e1c63900210f0631a8010877b18cc00843a78c2200421d2c60f00210e8e30680108737143c00843978c8a00421c8c50100210e1e288801086af142400841e78a6a079a018c3fd006101ee1be807a865b2f6c196404b88c2012a1a2c0870ae10cf6416894c863b20fc88d42798e1609e20b6c16d17850c6e00f84d6862b007c61742b186b60ac2187c3710bc10bde0ca885c85e7209c1de42d986e2164a165c71711bd05560118154822749c408942c7849e325215fc87b173d07fe38781fe804f009c1e142b9882e413a15acdf10cd50ab638584b285431c3c462429d8e1e349214ac80f1a450a36043859a85030db48ec42778b22132a12dc285061d08c61678230816321ec058424f90e63012121c7151e2507661bc81d88473173422a42378bea351a116c71724ed088e2e5881480a309dc02840d790da035a10ec86b0fe507e64fe8c0e834b004c0d241d3892e3aa20e7c9cd1419070e7498b610692070c1ad8361160e2a4c0e78b0b03a62c3c0c98d811605064e022870f0325074e5b08e9303860d6c0e78b0b13a22c3209dd0a30c1204ea086c10d0ca1073e0e1835b160e073c01a8b0283a317a400841cf83860d6c1b08a931d2631145b041c39d262d845628367151a044485141bf8be200420d1c4230681064e10a8d35053a30546f2418b8e2e1c5482b41739e9a3bd4108813a82c700d4563415f8b6a154467484be8277038c1bb8342826b20a4428412f9a6e2e6a08cc2af1759026e157809a81db17e440d86e10e4e130a067c46510360c741aa8a9c813f295420b858c80bf2b542fb8aca8067206c69c835b159900be5998cad1669004e009802f0066027c02f80cf01d903de42a8adc81db03dc05f40cf8876033c5998b3f236e49246a78c451535033e21d80a10892206c69c86f906ce1bd2050c56d188a34da02fc05f002600cc04f80cf01da24cc05040ed887649d2067c43b00ff2d8c93d405f80be01fc659405f813e004c3be865110d2033c076801d0322017c26e871c80bf1df4067807f006610ec02f811920f201ac295880c82331df403f872a81db027c03f80330876004c3be84b10aae154438e872f0fc20a5427e40cf8ca2027c0098bbf1c2502868e9927a813f01fc3be805f013e2f8c0318bc50ca2259c0508f751312297204fc07f025e1df4396805f013e294416381d100d641e476f870d043e19444f38868813f) (ReplayFast.packedGroup 6 0x31e47f888550ffe4492045c00b069e0a9456585bb1d22134c56b8b6105e2007c021906f069220843018833135a26dc5fc896f08921b741f0813d1fe203f41128101009e022c2338168827b3a44005834f09a62b5c22486dd105a010c8378b610982215401a9125159e04f4233845119f609721f0c84d1a8a196212ec6210c4a0f8209ec2f104ba3ffc1f8813d13990a96005834f16c20444271425d935a2fe42248e690dba3f42021d06f1d222d841a4825d224a010c17882a519263fc2234c2470f8a16ba00cc2f113fa21e400c42a5808a1c5c68982a504c1107631d8da084d7173c71f81cd1cb9016e43d89db00b61a8c67e82e51de9097e0d9825f0ebd010e12e800b1d220d3c269804304d602b482b426b883a3e4a12fc87b04d61d8c29b825e883b3a44005834f04ba498c5b083490ea2107420fd1b71595107608880748087010c95f43c18f8a091a12ece9120de09745b083491f261d0c44c92bf035a36fc7f8871502d3173c02283c107c6047c00e81cd02d2114a1f1c0e10783173c72e42d38f323b2a153c0450e2a1952135c2eb054e45f212ec2d304d64afc12e82d300160d3c837826b1d2216ec22482b1815a2d9a135c34916c23a44005834f159641bc0d982d3257e3e4c44c8113008505f61cd81d08227011438a85730ba238fc7448e1c81531c2425e824680330f8c351400b81522ba40be82b10ca600641e08e91001602a4574871316c20bc408987690fc23c843958f9282270f0400c8ff1056209ac5758e91001602a4574871316c20bc4560906f0692107420f83f11cd226fc000803515b22b943548413139a1f842a88112883b41bc5b081a700323fc415880a915d23a442348f01083911a6748800b01522ba4389846919f62b92234c0191fe20ac43768ea4883f2bac38982f108d611a420f8cfb083911a61d48653003e13946c4441f8c4218941f0841d806a2b921f0c71314e2007407081970b6a04e409684bb0fd601b424e9010878302a457482d300150ac61358aeb1d22002c0548ae916c20bc4560906f06922b84158887d186e07041f890c515b200044df8e690ed223e4169c7431f250a8e38485cd1a7616741078a4884d71ffc00541ff8a1207f61cd83c103a1072e33d85830a9e0e64397419b8b9a16a2005c00b01524afa0becaed00263e4a005c0191fe241bc1a4800b16c23a441788c3715c22154892404186ae0742005c0191fe2449437c8ac120de007c7488b61075201040548ae905e21c34572868503962b8415881b310fa0fc40058fb704d6000c575819b0be6079c419901f218a26b43bb903115b22fe448e88bd026a0e3c0be85d907e5066e43e81b31582066c310923503f9066e1f8801f089221440ff89bf0822066a135c87d13f20f8c1e789fd19a615f4869823f17ca09aa005d06f16c206cc20e87b70e0215dc20f800a83970a8c57240a98032010e6df8ff08083010c02092bf00323fc42df8b6915c90106892804315ca1a1400c8ff10df241bc00f8b6108763a441a487a705e202a4799852513f20f842b2857d1c32344c57087690082170c24784cf128625044ba8bdb17b2380436240a99d222d8417880191fe21be4560906f003e0d240018aeb05462b8415881b310fa072c1f887010d523edc56c80a9000226fc22488510b6e464a151c0191fe2170c69c4043a0de3a445b08349008606cc0d381ad08ce113c2318ae1054627343438e1913fa0592021d12500860b4c57043ed9b024afa169c01910aa3fc2021ce9116c20d2402182e50426096485383ed05a6132a1f6c0870116467a169cb611d220b94043808b08a20b4c7c9404380323fc45b0804310fa012e6df92be8087010c02080191fe2449437c8ac11d222d841a4804b09c60bc40e583f10d52007456c8643032a3edc2df80a90cfe15942be89f9091e2bac2678001128502a61d4801f0be60afc2c88aeb22a21f7a025c01920de2d8402585b7048e3454866404b80323fc492e912480873a445b0834908d2012c02182d505e2118c05442a3a57e006412ecd811fe102a695f80191fe202a46c08ae081532d8489283a9257e02a466981ff003249747f841ff8b6e3bd433e40a980323fc437c800315d61cdc41889b5132a112442a87b50b6e2b842b28ef50d0100668378e9109b202a495f906f003235b457041f18be607420e6d02b0cc505e61cd872a815341bc748804516c20d24178871703e209840e680a905461d5c35881ad04ba19d43518c3f0f9e05e40ff425da0de3a44054834916c20a8c3ab81ad04b90a8e12182250e2e07c402282f104c207343f085750af607fc0368c3f035a11ac12ec1690b9e38fa054cb611d2241bc112834900321c5c02282f103a644940548d12844b07c438b82f1059e04043c281fe8153011438b92430aea07fc05441d38b762b820cdc00115b1048e38b82f1011615d46f4810080333a440228b61069206cc2e88527044a047c00c857900ea048c5768875099611bc1758169218a0fb2091c2250ae6149c00c8e91008a2d842e88ce303660d244258123015a0384572801d05ca066a091ce9116c20d242938019044a15e403a8573008a174467181230426082c89381d3055d0896837852700323a440228b610ba2338c0d9834905463edc12e822505ca084c105847315ca0abc43d8f7d03a712b40e942259dea))) (q (ReplayFast.packedGroup 6 0x20041a583a5069600ca1ced18515f22b3c1ce8bcf056648021d2cb09161612046a040338ffe2004019434b86460324179880110ee274403b8e931cfd0bce3ff82f286632a74116c22d0f6504ee93a85f906b604ec56342f390024ad41799272865b42dc40e4033903600cc1df431b84e6206a179c3230192200429a80df86920ddc7498c2501be073a064c01f064614f4400800b0a6e0e943ff82f316262d3c56b8b470b120c6c580882b01920f9455f431b968e1b8440e82ab0b822c8c18d8aa485e70c8c29b83a5104e14f4400800b0e8a007c43b82f316122b6c5858ac50b121a1437082f9081a257458189130afe20742e08a93063619bc44f8aad0e2e327c86f86191dea477a18dc5cb0e8a3fdc111818a85e70c8c29b83a5104e14f4400800b0e8a007c43b87a7066219bc818831b05e62b8c57286851fad0c6e005892b24f617e46908d5f086a107c90082d5138a492458d42f3904e2fe45ca82f30636267c19786c10d7e1af42c4832c86632004005833115c632b457243318e8a3fdc77a83a5104e200400583fd0bf2206c6908d5f0b1210d42db82f9069616bc4ae80d10662356c4e08bcf0ed21ae45f18b1b03ae2a72179cbf9172a0bcc29643e5864621dc5a382ab1a822c8c2db85c10afe1c5c552835d008a12b403d84f3094633c41f2441f883e2bc21f2c3e50a5114f65aa832310021ffc29b83a50016007c29e8b0919562c2a29ecae7104e251c005801f103617e42db8589086a0be44ae834a886b2fac56643a590ee0e941de8435086e477c50e84eb0b6a17344dd4537864620043ff800b0a6b206c2fc85b70dba311c67d8273053229c40c5452d887a0e72295c35115d9149e1a88add0df22b8a191c7ff064504ee1bb80e31e9a330c09d4525959e384454e44db808a136a291c81b0b8209545b98a9c89ef428c21087b286470c8c27b88010a1914465558173152114361bb81731d25136626c8a9c89ef113c19144eb877a16b2272c3bd18a1138e1de85ae89b305cc55b44cf8ae613c2191c3230bf2132e2e586dd16ba12d42b3449d8e1e0f5a247c3570a7d11be12a881a88cf0d6c2fc445b803e0d446e7432386462c0c6df8b0e86471ffc1914453803a04e421b43238646114c6df8b1888a748a45cd8dbf196a36a41398451955e05cc56e444f9002002a088c9db02210c8e3ff8323163d10d61de851083b7076c318441f95ee2a4465486e1155602b457c43ed96661be458b437789020d9c70d419386ee064a1adc35b09010f8e31e83e2837720ac0dd42a19ef20a845ae42698dca2e9c84b850d04d200720a1c14302dd0f8e63f85ae84af07ac12b42c396260d9455f4257841a40bc1a1825703220b0c21a4141828202ca1c5c7fb071617721f0c4b50b961e1c385857f1a76274c73c84f10232011a1edc5fb18e6116a1c6c3a30a1208a41778749026e11d212cc25704b21c5c02443598bf6233a1a7c001080226fc09a433989da1caa183c3870e550b9e2098dc085b73b7c1738ea70a4508fe43c844f21a610e44248e15047d0ade00090608563069c1f142438e2a090c02281b30ba2126c0a3806c854b2fec0ff425d90f6097466989770af227e20ffc26f0f861aa41ed8a20839b0d64703830683434884369820f00d105e62e6818a82d307b4107825880d3173477a819b1491012e1cd844703fd010e3b985528017002c1a780691fe2012c565804307d904f64e686d082271e3c0bc411183421caa034ce91039a02b4837404b9d2207340258ff10e1e010c09e81128097012c021c1cd16c2002c837834f1d2201a41d482f100861c340b48f01022237020b4c7851cae1f8209ecb611d2201a41d4800b069e0d240b4813d15a505a63d3800b069e2d84748906f008601a41d4825d159605a48db425d90f645f442482eb0c31073603483a91d22002c1a784d3008641bc5b08349159e097495f82a5224a415c7408d6d1b7e16dc5658ff1036621ec4fa8e3f109205ac0e642a58ffe3a44005834f04ba4afc5678d6d1b7e2b2c7f8871502250976005834f159e01a41d4804320de3a445b0834905e2097436e86ed0dc23fc48928045044a090c08084530fc206b42bd806c84bb3a44005834f00d20ea41a4906f16c20bc461b841e84a31cac8df81a186ae01b20c5cef504a1048e09c86e50125022e112804e80d33a44005834f008641bc5b0834901164afc0918ad51b7e3fc40b491b708922b2c2db81b313ea38fc0e6816b00d214ba0b4c00b069e1ffc9314123824641bc005834f105a3a44269808b257e36fc7f880ad0315048e005834f02462b2c416808b022741bc5b08e9100160d3c95f83491b7e3fc40d985d11c7e27d426980ad039a05a40899056828f044c0b441239d22002c1a7808b257e41bc2dd8dbf08920ac47f8408b9d22002c1a784d315ae007c021906f01de2d8421d834905e2022c61b8acb0b7604f40018ad50c0620cc4d689b717f225bc2248e950dba051c561812308d637040cc86610aca1f8411289cd1fe200d456741239d22002c1a784d315ae2d84178801f008641bc1f886a90826407c09187691fe21f8401a85512079051e41989ad17f2388c4db896f123a100417f8d0714ca0e343b482b70fc20b6c2b288dd0cc2051c0d0413d822203c2045c00b069e2d841528acb0b76022c56a89f906722d8443c8e9105e2) (q (ReplayFast.packedGroup 6 0x50c05d8029016203ec0f1802b0eba00cc178871710f231e44fc802109d2013c5a0800b01d9013e1b982b908ea0a1c6c68436805700cc178871710f231e44fc804f1ce6212465382d1005500860a180fb03c600cc178871710f231e44fc84c1016215b44138029128e02c40a1803305e221e42c4802106e608dc23a80f103320fc409d86250bea316c610413b96662b2c8eb8a9917460d8434c40218b12209c4a38227001604ec21a802116662a6c8b181f680431b8459a8ae500422a720f1c03305e21c5c43c8c7913f21d140278ef70dca339c7748ce881f700a40a180bb01f6078a11dc74500661e048b08f21140903ee014928f016215b464c40b1828602c401981b300320dfc2e682bf09f214ba05dc073006502c60148143017600cc058827301f5087601983cf073d03ee01980b1251e097440e40bb828600cc058802901f602ea0f1cad716462a942a28b4e81f700cc3a282f110f20dcc15c80d30dca00742bb895881a706ac20c847281774a3c139813a80530bdc0a1870d00660bc443c821d015a12d463c89f9005227343f289d31de500a66738ee914b1008605d82f911861ff468c88a111a2243c30086050b460d340f180290042034c07d421d85ee050c69b803305e21c34162823b0016087406442f78066050c38680b1047629c467d8ef5003a13f410e8b4085c31aa423842c586e6343c0248d02847700cc43c877b0e8a1a1a118c5cb07c507de2c485f51a31050e400805b8ffe07dc019805b028608ec26982311ef2357454f423b80b6050c019886f06e60cfa0fbc05b03ee00ca0a1c14316ba002c2fc414380b608ec019405b8ffe050c5ac8b470de6016c3e541438ffe050a02ace950cb2196c2b58055066907fe6f8834083d307fc1cd8446828720040f48b4315a6050c55d85171951050e0f48b5103d2050c02d8b39006608145ae91b683d320040f442a58066103c7d941e983d22d048dd81e900b62cda0f4c03302860a941ba805b003e07a459982c515ee11f42dd833b248d0b1615282e102850ac607182f705622954162433b893a04ba0f4c6f3236e07a217bc5cf16e907a6152814300b6007c01984c505c22bd423e8d750b6e081459a8edd03d10b867c88032854b0a9454d8e1115990a9602d829f8ada35d212ed18d15a108de0198373079e103c4d88d8d1f66133450a902f04f5050e40081430016016c34e8b38828708dc0a1800b04b9050e02d81430066097e048812e84bb016c0644237889e2daa047c033079e023a100c5890bea19720bec449141205f440d41bb9aca2b620beca751461050e400805b01af15b4095408f811e035c7f98119850e05f4229410595ea2bdc11b8af081af023c019883913b61f5c06b851d07360072047c03307ce0f444ed806d04de0a9203acbf50d51016e3ff807505ee00cc2e08aa518c201d417b80330b822a942df8b23045e2b5c0d98b59168e1bcc2db887b003e2bb402d825d0446062c0478cd30c3221041708cb308e1023e01982230316021c0d9808f157e21ec2c7867d13f214bc1de873513b608040dd858918fa1a145a784b518f6092c73c81050286046212ec07516a9016e019825d00b6097a13ec5bf163d01d63ff827d006621ec03a833b03660dd476380e3147a330c6f8829e87c732bc24b433b84fa01d419d8801074a148a19dc24105ed01d617b85b707c601d47a6827280eb0f8c019837310f60cec33c861700ea39246f843e380660ae477a433b80660dcc2b9857906750e968e280da867737c403a408f806621ec19d863b078a023c33e427d9002002c13e8c82867700cc43d86a91c5e3ecc30c833a872709542df80ad163d0bde3ff82f68677035c1c942f7889209f62659228843b497458e41dd8572007209dc00b103904ae005881a81af00cc1e7841310920e8409589da80671ffc01940c98d3a2cca019c80101ae070c019813b002603242dd85b3166504ee06b80e70276035e019880109a60d6c0ee821d01ae2d741d2881c83bb07742db803310da0f8a0eec1dd100200cc269835b05ee004c13e42f783ba200401984d306b621b431e90d51a5a0cec17b85c5085e39dc0c3881d18364a3a17bc03303ba2004269835b085a09f65ae881c83bb00cc43684c904fa1dbc25185b70c7a34b419d81dd0db210bc25082f6894700cc13e880109921dbc269835b10da18f469681dd0db21284914881c885b21ac0ae442b8e3e2f121d2c5b7006621b486a83af0a1e0cec21682730ae619b21a5c6e11615035e06b84c90f2e10aa150cb9b05421122019c80109b20e941a58033094634dc77087ff014249d226cc7ff09b10c8e0e98351064513661a583a50066128c69b8ee12541128e019813a8903180428f441f8b1230842fa884687cb4a7c571434b869600cc1f243d987a201021d2c7ff074a2d740198801038617e2088c80902220f9c1ec8133086e3b94143440d869212721d2c033074a0f9640083bf83861a721d2c7ff00662ce459986f3160e357c0978da9196a2a64559819315c10bce5838b39166a4a8c65a8b690e320bcc570434b80662cda191c5bb160d0bce0508ab282772004064c1c3103500ce06480330b7e0bcc2e087ff100249d409d822706b617e426c81730dc22a6a09dc43502750bce19182f30ffe2004064887713a201dc3858ac716323a3c55740338ffe) (ReplayFast.packedGroup 6 0x1044227cecd103509d643e83bd23be09d41d38756889b2b3c225cac70dda320a208c075012e1d0c13a83bd08221b746414411821a0f3627e881a84eb21f41de91df0a020bbc28442258dde1bb4557410d8e86043204bc01f012d015602a89ac822334dc07e856c812f025c07dc075103634dc677856c812f025c34e8b35190a2aca04bc09701f61a7459a8acb10362c1c4f9821d01422b84041c083006103ee208869d166e1a7403a87130e8603ec40d4101811e25c4396872b04a20c1c13a839b079a044207dc38905e2170469b856d01f604041128f9e884f0dac0848c2d218a105c25b8499090904262078f910211104634e8b351596087457a85f910364a5414a80f115c104d6316813487433c1c2138bb1089a0e821edc2130f22104413a8fa6852b000448982b70d7a0a521b5c7c7057241c20bdcb9309d9015649a836b02f60aaa001c00300a90e76001839c80d7000c035438b80060e2a1acc00306b10676001819c802f005c00183da839b000c0e64067802e019a223c003097d110600b844080bf005c02f443d802e1cf2065c0170195016600b8058801b005c006406f802e01ba21ac01708ad10be00b8738885b000c2254429800638ea204c00308790ffe001884287e7000c60643e780060fca1f1c01709550c4e001831287bf005c66d43d9802e34221e8c01717750af600182bc879f005c3254165802e05921e0c01718210e8600b89ca873f000c79143958006402a1c7c00313450dce00b922c869b005c8934181802e06021a0c017114d0cfe00b8f168677005c6864335802e44a2196c0031e490c6600b9120862f005c6dd4315802e3ff2185c00320510bde0018a8885c7000c2044177800605da170c0170ff10b760018c3c85b7000c45f42d1800622f2162c00312b90afe00183148567000c42642ab80061772152c0030bb50a2e001838e8507005c43f4269802e220a12cc01715d5091600b8b10847f005c56a423b802e221a11bc0171545088600b8b56843f005c5a6421d802e2cea108c01716b507de00b8b2083c7000c1ca41e1802e1d920e7c01716890686001882e82ff005c55e416d802e2bfa04cc0030bee02620afc08f07423b943548287073606fa049c0170125053e2bf81b91a860a4a086c87d0dca1f743ef85770219018600b870f013a10a403041438f0621cc34340a38782138a02bcbf900060ff400f8979179e30f40bf831880a7005c0018b11140e007c57f912105f60eac0a78db7150a30f405192010216111415983df11fe0b74029805705163c74141410787fa041a09dd2290bf104de14c85f8826706945aa412b8e1a16a43bd8edf2442370c4b38ef520d216ba091c73505b6052a088c6370039013e0d8804e821b0ba400e410b80060ffa084c245210503ee54c8f9115e901363c18873009903c6165856c81db21f40d983d50f6502ee17881b910fa0dcc0698259042235cc77a8e488163038c52a87b28127004c5a9408f82662e4c09140838b2a0232040c3bd0b9615fc8ef867b086e21f48f040778ef61c340d04075802e2012031c3870a15016e1de8eb8809f0f341704033802e2d4a00cc87d05e20dcc06981ce8007000c00bc01f0ffe20040a18033002e21ec00c804f11f61d1402d807701022a9c03a8cd30c3235741778063151501d603a8016810300cc00b887b009e01dc47d805b0e8a32a4566808119a618646ae82ef1536018e09b84711966018a040c033002e21ec03b8075996e01d203bc0190dba01dc85b405b8032145c02d8ad680eb1d14019887b109214bc2be84f90cf206ac74f846309aa007202dc01900660d2428b845e809f006455c8b41009e1bec02d4063806606cc43d85cd02f23bd42bb83c50101016e19380192365013e5a080170066013c0d9801915a22b9c28b8375057e020c1558b1c80a30dd40a9404f80322ae400c83a516822a7c37d90ea802f200400b40298ada024469b40178ffe016c01483ef0032005c073804f08fa4a0a027c0330222153401983cf02120e8409989fc805300a42dd8017802e04aa014c05b017600cc00b8019159600a459a8b370e8a023c3bd8063079e2f8c049821f00ea0e82014c5891596005c57082f91666006455981e10df6016c05d852113e6002c019843b105a1a1445e8c7d011e25cc48283890d3e124418b401790021ffc019814310f20064028804f079e103c4d882a51f2200a46c689ab0ada0e9413f847105de09ec702810b1aee005c0b684e70f9a33ec1964051828600640198745009e0f3c20789b1054a139c6fb805104ea05845cb86970dca0884085408f8a2e023c5a38abf1c86278a047d1871d862bdc555928319c1013e0a1810d0032013a045c5b70ada0b8c5ba80e306ea187c75a404f88fa0192014c03310f20f3c20789b1043a04cc09c837513fa06dc273847105de13a2010c6f915b9006600f88010ffe050c05d804f16aa02c4019814310f2008400c808b1a6e00a49478c9881170ac4045404f804202c40148143017600cc0f18d37251e013c0478b3d15ae2d1c5918b4f0bea16243428c03103a002c1858f9119d620ac580408f828600a405881e3251e34dc64c404f83c600cc1bf801901760bc443c808f04760a1c1ec89f911161a8c23a80f109d2069c11f82690dca038c0af895880574a3c7774021828602ec07d81e316aa)))) (q (q (ReplayFast.packedGroup 6 0x15fc116835d096200740128b490066206c0418b0c804b1d0c86f4023804600540258097004a104c027831a800f2ff400383b8809f18fc0d5887d0b9a0384872867d032e15f40b08440804b008c00a809700ea0c6c43e81b30cca0ba47e68cbd18ed008e04b8075002a012c0b6871110fa0334011804f008e054c01290c508ba34ba027c0cd0b961c442bf887d09e2126c2588441003a0ba4027402590fa479c0d9827f1de9008e06685cb10fa070417881b9088206c41e2804e802b009402580970216008c5a7821115ae0394589916f0bf2206c38c86ed0b6e2afc5918fe70bf606a40708045002a0e7a011c023043e0bbc011823f0216087c01280971c2208dc31f85cb035203842fc86ef02fe3d340228431022e38340cb40238146042c025809722de008c5678ac508960fe403a857f0e2217ec4f6919913721da456888a30e863f2c22140238146042c01281710096206c8b787a70b82008c00089bf125a0e745854023800226fc17d8a690bf627b41cf89b3136e008c05540a38216012c04b81010146320a080c1011585042e012809702162d3c0b681f48217009404b810b159e05b411e410b804a025c08581cd043e05b417741cd903609bc0b6c1ab10fa05b2085c1ab10fa042c0b6c57f021b18fc2e58680804b0094182802504a200941c3802504e9028e57c86ed15e1009604b8075004a014614a8b54804b025c2e580750e22028c0258025047e087c0b682fb0b1201441228319075607a422284431c22066416a82370bf21bbc0bf835d008a12c4256849b003a11040b584db041607b493e40518e2204340194025812e028c2f9804b004a2b3c561858900a22b1487d85f9233226cc37786b905b62a9c6af9031045a2a32028c0750e220434568402580ea084c17d881b00020ecc6cc889d073e26fc2fc89b3136e07540128051052a0c7431685c10c562d24055c001137e1e8417a88cb07660bec79e80ab088e1a340e642958e2215fc3a186e50c361f8411188810039014600089bf052a14948f380510c42456214ac5cb0dde0a54153873b0176115a153c05102a60dfc5544213854e04060808212854f2be46418e110dde2a44555837f02a5028e05182a7089a2b5a153c0a3054e0e1e0fa8b4e854f028c1538305843e0bbe65d81f6854f028c13ac0970216206c137c273110a320c37686ef052a1142128cacf047b32ec56341f599762c8a085caf919762bc2051c09700ea15fc02585cb019a042c56b823f15862b148b785fb07f240ec05183f2821701d404b80cd0b96012c0858fe700ea084c17d81f522de1494641881b0bf617042238a930d724662109ca910b8208f2085c075012e0334025810b169e084458080e522de000422385f912261aec377860b157e08b4576410b80ea025c06685cb0096040408581f585f61c442bf821f048a0c641d5858903d2480422282d5033219ec01987430dca049a0f4c92f12560b6c5fc85f90d7236da085c097009601d4066810105f645bc00089bf1906042c3108a8505662c2c35c8446821703342e5857f0cf6066475e8001125a19bc2228b0b052a2b6a080c16d15f2279457785890bf200c43778ad9045a2aaa066c5cb0afe21f4742867903623bd43ab82e90a01028e310874c80a7084c833404b812e012c03a870500a6016c18d40538b9a028a025c053012e01d40258b4f019a2c4c56b809700ea0ef465d881b0bf2384438c8b230b6e1b745528abf0afe3d1c232835d008a1d5c258849b00da0bb40fa87e1060a0b3c0bc40cd82022d52025c0cd00a6025c03a804b15a103360f48b4903d200cc0f480cd19762c72066c075012e014c08581e91906206c70886ef019a2a7c1de8f47010727fc0418ae6819b172c388857f077a2a4c556846506ba011415384b1095a126c6d9806d037e07d409c80cd051a00720f4c053012e01d4025c7430096023c1de8437037e0e9c284838704a209bc37287ef0ced04063a1804b0d5204043728503074607a4284410b80a6025c03a827506360ef443e81b321ca173433e857d0aee142486286a91edd014e04b807500a62d3c1088ad7160200044898cbb164615fc388810b1fce2c4c38c85d1157e0ef47a3804508ca2bb424d806d1b9e07d4176820324f9042e65d8b2302162d52118c87d0e260bc4069810c821721f4388857f0e86043428081ab07860bbc284867e80a71e9c2088053021608c414bcd21158d08c63d380970822014c085916f077a08c414b85f908be348458d4297a3aa08f2118c65300ca00044df85f9103609cc0b9866f07ce0ffc14b4053847e014c1138340821710440858acf158a08c4568443f8be61d32118c09704621c64553423180ea1d0c2e587110afe437c6af8a8d06ba12c40c5410b8822025c1de810b046217e4229845f169108c6085841122de025c32985f900ca00044df831d04620ffe00089bf12260bec33783e715ca0b7420483ff076108c62e583bd045a020427585af07460e9c21f9007037d042e208916f012e0ef43d385f90462114c000892d137e117c585810b0739117e14a86ef15523d3422bce111515114e5778af90e322aaa118c4110bf201d48b780970ca61e9c0328001122624b44df82310cde0f9c5728b0b07fe0e721f3c001137e24b414a87a115b6042c1f342318afe1c443a190df0461104603a809704ea) (q (ReplayFast.packedGroup 6 0x88410f823f003208dc1b08b728033000c0008221047e006428b804a8033006400180010442087c058800b16e500060008019006a002c567851706c202c454e4001800200b400c86e7006a002c224805f074a3b1c0718a3d198637c475a405f82e636c2000c0350002145c01686e7006a002c207801906d630b431d84b7246d000601a800b0032000428b80b106c23f3c552400180be00d41b0835f005a002c00c876b0dce0c9c00f8511000225fc4df844905ee1e8453485b70c4218b42d684a7012d02661de8f4c80bf017c01a40978d921b0c0e4820680bf145c005801900060ef47a685130b6e13ac0498272806b00b401a804b994a2dcc55b403580ea00b400c8b730bf243f40258524805b000c5a58ad3006a00b202ac50303fa007201ac03500062b4c00c805500160d84550805f02ae4a1a02fc003006a491a02ac0351035012e1bf8242806b000c5a58ad3005a006403a800304aa0dfc0d9827d0e2a051c13540198032000c01a8acf098635f201ac003003200d41b08aa1153a15b45b44035806a00645b98726806b00640018b391bc22a82016c5170db5006600c802d1d2200d40258ca5156d012e74880030db500d674880030db62d2a016c14d0032007c23e802d0a2e448a016cf910006051400c8d6116e6115200cc0190016000c016800b0d3900b659a8b731671009e00184d7159d00962fd81a1135a24d415540198562000c9428eee802b000c10f8b730441000e00a80190016037c0014019804e000c00a800b0032036c8e280150016000c013802500e9009e00a81c30006005400589510a2e2b2c1b180150006002c4a8851715960e9400f834908fa2b0c15a90bf21b21e1410d91c9097209e40f78ac710aa2b32001c015000613741ad8003002a002c00984dd06c2053454f4003800600540058349000e03b41d2802700ea08c45684027802a0d240018007001603b41d28361153a01d40138a9504e63312013c57f0b962f5404980bb0d620a4a003c50d0015000e00f801500160c9c0e1843b00ea1a3c02a802d0006277456b823f15962b3c54684c300be18940a88035123206d42c483b9054a167c07a80b70a3611ec013865b09261a344b48937033a0262001c02d002a070c02a843b003e1e9c1b08aa5153208dc54e89d50c4a17dc2b68007006a25ac4df865b057a000a016c0150692002c03a8055074a070c178809f0e26007c01680490ba6424c14385ad0b5e03ac738402d802a002c0e183a5012e0d24178809f0126012c07580e9005a105c0ee409f841a1d3a025c04b050e16d204bc40f084d024e25684b11be230b202ac0150386002c00f8f9100aa2b2c567905b0596058a02ac015003e002c0e18f9101c6012c07780750692145c1658d370126015494a844880ab34dc02a821f198a07da02acd37002a070c21d801f0f4e17dc04b8b4f15f20f045bf86250b12015204bc5f7012e00044df803516461e840878001137e25ac7a1800382ee000a04bc03515e1024e14282f10e26038c14385b51d6637c42af84b70aa21f843ab81310135012e0e1800b14aa027c28b8ac2802b00540498015014621c431e804b012e206c139857f007604340c390a0812f0054051887102ba012c8b7863d09ba004c1f78075075e40c4227871123be067c2f98067035e0c4c0ea8096814700540098eba812f1d5c6fc806c810f2b6c0e9928a80a31b2c6ce404f8d3a2cd2025c073002900b62568e36802b007c00a4025803221f40d9837507aa009404482b4804b1c144e6801d0da607bc2bb821b09721f748e487570182045200ac075012e0054012804b005a18fc75c831a809701d43828cfb139a0074268915d1a02387c53891c1147a0e040258cbf04e64992025c7051a7617343e2811b0b5e03043ab8126804b025c00a8075004a05b431f83cc805b021c3828cfb02f1009643e870519f6273400e84d122ba467c6808e1f1a761b4c29982e914e2312c2be8a3d0eae059401683850b9a1f140ad402398860aca00ac04b012e01d40128015169e07d42bf87110bf208643778aa500a22afa00ac0a3052e028c01180151616221494540158146008c00a804b012e013c69081f6809f013c06640a3804a008c04b80a3159e02ac04140a3812e01d4388857f004a008c02580a3047e0d040288e11046d028e04b80250046028c0558cbe81cb357c54640a3812e01d401280230096039408080ab0bf20864051410b81d6068a055c63f015504062e587110afe01446578589043227540188a8e80a3172c31f81a901c2011433d806700a1039631f8219152602ae0708c5080a3126c9068116804b00945a781f5012e014403a4025804a113401280ab01ca2c6c7888ab681cb02ac0128023044a3ada066c225190502ae01280ab110a206a055c02500460054025809705de013e18d84f70b12206c2df89eb160600c456e4025812e01d4012829515a1009604b8075004a013a051c6ef1515020e5858a9d0b824a2a027c29504322a7a012c0970b9601d43888023002a012c012804f13f6087c5858ab70bf6162457d8249135a2b9449a80e31986007421085b1068e3af425682cf042e0b04310812705561d5c090809a809f01d404b8023004a0d0403a80970096008c01280150b12320c3778aad13b200c455480e3198600742108347059e3e7455c40258e22) (ReplayFast.packedGroup 6 0x72058c001042a0dbc25940ab800206e4282921281533ae41f08ef481470004385836d093e12d4707800119f60c3204bc27d089102365878d5f1541021e0d9820880770a2400040078002001c4018dc4800f001c009803b00650206438857f0e2e17441ae804516f213cc23f87b712f5013e16480008077002c00080070026052c040804f10e217e436e90b7251e15fc6e487b7010e1b8457c8b0b1b5a0eb44dc881b114616dc3408199088a00ec8d04087800215fc438801302962bdc5848dad075a26e440d88a30b6e1a040cc844504a600ee16c803b0b9632ba041cc2723e5013e2fc80c90dc2013a040c073000d01d600088730836352463a814901d606246b94071998601f2037c5c11539001e0008803000d016e00081b306f6173408e40198186046a005c8030001001e00c806f000e2cfc5848b730bf22d0c36e90b7251e002c59980011036357c0388a9a80170f9458440078816000400c800700de19bc4478d9b15ca2c2c2fc86dd16ba42dc947804f0b9615fc02d800b103601c603d835c80b7194c58583ad077a016c4d6892b242e10fc222406f803201bc000881b0bf2170494780911535016e20082ff003e2fe45ca805b149901be20580191b36206c00088850b82024454e405b88120b7402d4069800247542e080911521016e17183b080af026402b8081074e2e4a00cc0010032016c2fc90b704b6086454d405b803232b42fc8b5d216e4a3c10c833080af172c65784eb09c61b9425884ad226e03a2025cb5d216e4a3c15c816d092d00d639a814b0dca1f8a013c0010b9632bc7a984ea803349ec00c80a1103500662fc8b5d251e03c440d40158736158a005c3ad003e1b845728a9d05fe206c0058913125a37ec079844480170eb4613891f186a36b414586910bae0b12003c21f195a073a002cb0b16122c1c5b78a9280070c24000c0070002000c0058e931a1e0dda001c005000e000c0008ad30bf21bf456386ff154e2b1405680e4800b009c0018005044201d400380150dfe1bf40bf81f7015a01a401a4005803200041ad8075000e000c025800500ae005437e84df16460b4c10c8a952516035c69b4057800e00041ad80750e0e12d440d85b70d2500160258027003200041ad80750d1e007c00386b700ae005437e8add13d60be41fe800480af001c013801900020d6c03a87071c3e12d43b486d70406015c034808680af0be41fe838e809700041ad8075000e000c0558266804f00041ad8075000e000c025805b0bf21bfc013805709be059c55f4027809600041ad85f90dfe001c17e802680b7012c000835b00ea001c001884b002a1bfc013805709be3bec10c8a8a80af49c45b68ddb0551012e00c800106b6001c001821925162a8477d827c804f00041ad801f0096009c55f404b800e343c707831a804f000c5ce401980020d6c0038003161e005437f86fd155a2c0c10c80ad152500560008466800f005403880030032009c00c8001000e2d8400a807107de000c1dd805b16962b940418afb0bf60be44d985f9072a4a2c1898d5b0dba43f405a85b70b76075402582f3008a18f40eb806f15f20a3402b842b003a12c42674057802a01c417c8007003e00045b08faf04060cbc19983f101a2015c4b88117030620f2037c001000e2d8400a807100b62b9417c801907760fbc2fd8313003e111c0e28afb1372228c4d98d5b121201d434791a1038e116a02dc01500e200648548019002a01c41dd8007003e00045b083ef0006280c5748afb0bf6086417c89b30bf20e542238d5b01721a2c34686bb06220cbc19988c907f6035202bc001000600c67ce806e804f087c85482208033000400a807106b6000c5858b73161d00560018001076e001c00c80310032001c0008b61002a009c03a868f003e42a44fd8ae523520be4002c005011a38444848d5b0172041c6958057125500c60008b6116e62c2a00cc00700022d8400a8027003e000c5a58a03161e2ba4018808d0b2a206a003c0190002001c02d804b00b600640008b73161605cc6af8a9c80b700640018b4b103609540b986da8033000c00082f3077e0006000805b0faa006202dc05b047e028c00580970a2d028e02d80010032000c110807500d205d40fb409f880a04d202dc0030032000402d800b012e145c1d28ad71f22027c1f18ac2812f0004357807480b7016c058800100ea006403485f90dfa086454a40699d7212d431f824c80b702c4000807519de016c0ba8ac680b7000403a8cef00b602c404b806902ea2c8a034c0030002006403a8cef0146173400f80ad0e1202a40cd80bb0182033435485f90dfa01a44d68bf901ae3b2c05b8769055e307c17b40d78b9a02a40bc4069815a27b41d48b1d1bee0f6c03440cd82ea2bc2060c2b7069e1da431082a2817702b428a8adc80b700642e6800100ea000c02d84eb09c612ec25e82af0316028c05bc37f0e120b940b440b1800611bc001800100ea02ae40d8cef04f9025e000801900ea027c04b82190d5e329454540a389be17e204fc6af080d025e00080750d5e000c6b38f9108dd00d621e842e803300d400c80d680bf17ec0d040358032002c01a402d9a6e206a00cc00105fa007c016847d0032002c28b9123074900d60008075005a000c2fc8cef09bd00b600080190016343c102825c803303ec000c0030002))) (q (q (ReplayFast.packedGroup 6 0xd2404282f10e1a008c024812300a6174c67d801d002e355c83440178ba6290452c85b1050e12ec4b38017031e202a011c001000e028c0598005170600a400080071dc212d4044800b06920214178802301a2263405e8191030a32345f483a904060cf44d98d5b00ca03063f68ae68047008c52c408984b20d5411b40238c423b8425a870d003e052c04480bd0796008c3b48f0e817b27344ab40899dc2052c04487850aea0e5c69d87e112aa0b8405a81408167000400280a3000e0d2407a802902661c3405980bb81c21f1409e40b3800203640038349010a002c059821d066a0f3c20f80c100650216000820f010902ce000800b05e20364386812301763c0400f80b3097634ec2da87690c42008c1e540b38002036406180b3024206342198dc100be0ea44d989ad12322474082844914ca0fb407b8ae281771c3467d40a38002028c0028007069202ec1f5807d9d660b342dc8dd501c630a403e40bb800202c41fa8c5d01ca16e436c40a3800a001c1a480a3000207fc3c284bd0c7634fc05d80d701d213fc6ee40a3800a001c1a481ff011213440028951021e090405e80a30009043e4a8827901e334dc05ec299089100560bf8369046d001600a80050002200c00380bd021a02fc00380bd01e204368688b6300f6041e90d8351235901ee000835d0e2e01ea05ec00b017903fe122835104b102f6003832301e20d4405e40f18de22c2a02bc52b1625001600a80070692001402b823907d5015e0008005002a001c02b824506ce096c11b40578002200c0008007002a001412d805901e200040038015000a096c02c80570892001c0498227064e007c2db80f306ce2a4454d83f9075a1a142fd901f2336111c81d877513660c0c310862d130235e415d40f38b822a4a02bc0070892000412d827300ae433a078c6e101a72a6c1b38b08812708ac5894059953a0d9c585401b848a0d940bf4005802a0014000800707d60c3c1668933003616e46ea8fd8800b000400a88030142001c224928f188a00141b38093153100560038349002a016411b836906aa05fc12c810703ee172407f80011006087c0fb82f110fa034c34a81cf05723bd40788589006621f437287e30e6a2e4c5eb86e281e30ae407880f30065041e00a800700b208dc1b4817f06aa0964178834901fe21f406981b90dca00ca07fc001002a087c02c8803039e1b8421e844880b3000400a80ff03ee200c2df805881ff0004005822f0002036485b833e81df2ad41b48a9a80cf2a741aa8ae4802b000400a887d000e0d2400f80ef00ce3a0c76d80910b9a06cc51e80fb823a038433282e908ea11cc1d4822907e2079c27c406781de0054003834918c203fc00580fb0073000463080470b9605b47a98039020e019c29c8229088207ec90441078002172c0b68f5318c2011c01c887d23be336477a8df11e6a377424a850682032afc1b48aa481ff002c630802701f709cc70940ef800200540038349003e200c07780fb01ea2e0c01a8273252100d62fd82f110fa15fc0dc816d17aa00d43b48023226a18841f8827723bd03d600085cd0366367437580f5032a10e4114857d0d4a13e207dc0ef002a001c1a483bd01ea03ec0008273252503ee00083bd01ea21f4272816d23be2f5484790990a1103d600084830dd503ce000887d071a07f2077c001002a3184003834905e221f406982b9092e09cc401804b089103ae548835515b1022e559835315c1005600080150116200c07580cf819e0002076cae106aa2a62075c0011006005404580912521005600080150116200c70940158002022c032800710064a4400082b901e2200c17883490e2e0ac400a85fb01da4acc00f80eb128e052c21689ad17f224d40798c210c4a0e2c1ac40eb81de1cd41e380ea81e30004838828081df15d43bf87e081d7000439a8b931c060f744db896f01e6308431283f10cb6066433a4093953a2a948198a9a802b000415880930e2e130440182b906920a1c2da80eb003a15042ba80ed002a03bc3b4855b01e226b40f8842c81e32cdc4a380f101e72d3c5b78b4681e300045ed8bf9003e388473483f108061b7c8f582f508ee080c49e84a921ad03be000801505e21f842b182e10a62105c0ec899b22c900563bf801481db2a7469c8a9a8117022c014800081bf347406f40e580020dbc10a8c5d1a1e3b3c024825701d1021e043827281bf000443a80de800f00044018006809b1f5402640df86da106c6a4834501fd02ee000836d068630742da841919f1001e00380bb089d020e0a5808281b72c0c37c8b0881af14644f4402d91a61be48654007817604ec05d8137000e00b4782812a805b02ec01640d597ee0372062c00117261dec3868a7119f6370c69d801d018a04a2065c11301aa0ef40bc85cd036610dc02087910196072a06ac00107de0a0c2c3848f0452033435181ad018e0b940b7812d00390336000822900da076417589530185032e18380cb00da452c13684330039032e183812d226e04c203ec001126633b410d807d01864412064c77b067103063bd870d14e2370c76f8d3b050e259c8348433016606fc065817a8177001c25a881b0bf216dc12086dd048d02e6000857f0ba2200c1be8045249613cc29d81e0816f00042bf870b0ba20df4022835d03be0ab425780b70186150a05bc9cd21ba) (ReplayFast.packedGroup 6 0x4ba00bc017005228f414c80230891005e000800506f60f2406c86eb002e073c0fb88550439005e000800507920dec375801701b2007c777802d07da4a3c0158589007610b45aa865d135900ee0008589000a0f2400f81a50192197439a89ad1e5100ae000800507920bc417380d906f61bac777928f139a021436e80011a7602ec06184ee8047000400283c91a6e06cc43e805b04fe0384332401780020bc41e48c23082a21cc8b4400780020f240af40058002200c001803b000e005c01183eb044e00141f7801f01a600ac04686f30e6e112402f856d04e603cc12089b3136a26b432984c106ce016448a8981132a2754548868523d230ec62083830b121224214806b007900ee0118017000e09141b38236805700140098007002e433c011c0011006000400b8005000e008c5b1802b05422484027921b06ca2aba015c007002e008c5b180050f7e008c0788007002e008c002804f16c5008e00b8007004600ac01d8b9b008f486c1a8892115b900ee0038023002e001400987a28057001c00b802301fe089c00283ef003e130401580830bfe2d9439b803b0ca6174402f89b3136a26b448a8981132a0374056863d03ae16240de81bb008e2c2c1a88ae4808f000c39b8c3b0d0a31041c182d123d2122417f819d15b600f6471894b03ca15a416b403b800e005c01bc323089100ae0118005002602040568017000a0fbc00380ff02960c8c00f8947017e0d644be8aee8047000412d8023025e008c00b8005014202549484023809e001200bc001100600140158007002e3a0c01b82990046093c0264037800200140158007002e3a0c20d80470692008c43a824f01be0d142308f790e3611b411484490af216dc7a984f08047001c015801701de00147418075053e00f200bc001100600ac0028007002e00dc01d80430b7e01cc0118d75244d005e000802b000e005c048808b053246da015c001100600141f7800700d200ac04485fb0b12018c00f90e900fa01cc5408d750e6e068412085c1136612344a38a8f05fe0b6a039c073000901f60008007005601a4874800507de02242fd856d1aea2a04009887305e210b422489b30dba1b8448c80670772050c3c180b505c238640ec402b8002200c0154051992607da015c00101b200ac9148005025e013604384488057000406c8005009a0144401802a80d300044018001000a188c63a80070692106c81784c70b6e347400b82c7248d005e0008c55000b002c0008007002e01a45b182c307d600141a4807d00360f641b2815880d300044018001000e005c03490d1000a024c1fa8c5d0b721b640728007002e01a48688005081a024e04983d906ce0f7a034c001100601a2041c5ff14621bcc95340698106001c00b8069000a17fc056922916ca041c74040838002001c00b8069000a10d41a88803069901a668780011006000412d800500932d748db8180802f0004401801680872abc1a98adc80472ba41a98aba802f005c00280071ef2008c080801500830904224403d95420da455d40238002001400b804301221c8451e800700923b6c89f8349008200f40d985cd0336016c08f829101a203840118001003a467c8e086a1063e11aa011c721097a455c368820304960e642f980228087318401e4041800200f400b8005000e31841178edb12420f4201ec005002e3de416f8005025e00a600087710121005600a913106d2056200bc005007a020c00b8241001605f200bc001000a03640058017124207da00bc0011006000406c8005002e248459140178002001406c92290892000400280d9002e173401e800706920e4c02089bf184e010c1de84eb09c600a427e84bb097a0cb400e82af075207ac07c81031701010e79485bf0e6e2c62014c3bd0051010600080d91d9a000400f8005007a0e4c04180691eaa036400b85bf13d62c6456e873705fe10045c58a4d0c4200a404f83591e52010c3448337135a23dc092891d04ca078a014c00101b200a41d180408107000401e80051006020c120829d1735020e630801680c703ac003403d8016000401e8005000e014c06c892100af0f44591403d8002200c00b800516ba318432b83de802f00044018005002e04ba014c0010452129401e8063019603340b581611702026a00bc001002e0014048802902f9005e0008017000a200c14e922900ae290422440579a1e005a029c34d06aa0f7a00bc0011006005c0028b5d03020f7c2e38448802f00044018001000a036494281450302214c1e84005800e005c051800500ae020c02940b38a4e036a041c001000e2d8c868870d01fe173403b8803010626fc15f80a98c4211a2032c0010e1a0cac05b8b930171014e00380a3002e015c337800504d20004032800716c603fc86883231006001c1a480a90ed21dec0a58052815300043868d3b1b86030c05483171c3238e419240a98e1a02a43f287dd05da03140f040a9a40a1602032c00716c602b48684053803e44d40168448802f000405180070692007c00b8e831db6024451e804900a621f40d985cd01f5014e00088030002001c05180171d06024414c8029089101260bf835304b1008e21689b31ab6030200bc001000a001c1a4870d00160bc4059801710fa02a402484fb00a609843f287e71dea1dec4e682e103f2284200bc007014602cc04480050016)) (q (ReplayFast.packedGroup 6 0xc8748355004100560028001001e01340018241003e02ac00a85fb002e10b440d89ad1706080407640178bf616240008003000a0e2400f81a5103603b41008625129e26b44b4865b09020ee44f681551ab100560028001131a29c4354801d02720142008c00700062a6c37c8a948003002c00a80010022206a00ac007002e1b8400c4001800e42dc002804d251e2d7400a801b10fa000411186a88037000c2b680ce802b001c85b8037000a01345ae800300ae103c085804b036e0152008c0070006034c3708058800f002c003400986ce2a82003c0070006195c11b4007800601040038011000a00240068003004900460048007000600440114009800e00242fc8003002a0402004c449004e001c001856d0012006a013c0070892000c2b6827324f60fac0138e82804b3a0c93d402387d649ea00dc00700060fac2fc4019800601ba00bc00307690026001927b1c260d24741803904e5001e0018005000e005c004800d12190026003801700261124001800904aa17048688b6b1535005e0028003009a00dc0358415015e01b4031804f008600446ec845905bd0046001848d05bd001e0038003121a1124004c005005e3e8c08580030ada125c1394007806e000c00f8007089215b413985c1154a00d41ef4007800e17e4001800907be17049234009800a251c0a58003003e00248748067002206844d9891513021a6c22484870b6e15b40a782728023001401b804d000617cc30180ed10fa016c1de803d0a0613840d88437003a02bc1c88068801300dc026840f23ba04247d1902f00be09ea003c005001200dc0268003003e004400385fb0b1206842fc89ad00a62e0c32e844901da00d41394007800a000c00380530bf100460018735089217040089131154900462b68bd504e5002601b804d021601741b5840f00ae30b48418fa30bd604fc29c811880070044001800900160dca004c0030012005c07f85f88013002c00180170032000c00280170022002410881cf02e6343c6228c9307a1006600d85f8801300342128065107a00c2001c00b005a01c4001802d002e004405692290bf2011c224400380222d74016801708922484001921b196a2b72001c03b002e004401680230bf606844d9858912422d7448a802b136a26544c085f90bfe0064019863d0b9a007c0eb81bd00060d445848b0b0d0a42ac1c1830b09120c0419480090d8e24fc23c4003837a16240088b5d002e06844d98915005626b449a89b5132a26042fc85ff1096006432980050712007c5718ae50d0a01e485583830616122400180a70bbe009427a81db02e21e8c41e8bd280670044024402380222d740168017006600b40088b5d008a0cec39a80190b9a001401f863d004501160088017012e1cdc5b24023804601140eb8be30f2620f45d885a512e100fe00890ff002200b41a68b5d002e32d47b2402d805a006201dc0190b9a004400b800507de02641de80731d7216b4271841d0976038400e82af236a09c401d803f0e421aaa039c011003202641f78049869a2d7400b8cb50869006600580490032004409780ad00e3005c0088b630149012600c804900223bec26f8eee8093006400b80110016064c09740198016005c008823b000a01241d080188093004402440018fb60002036cfb10001000e001829a80d7308c000406983b20002032d2510001018e5c0800080bf2584000405da3ea000202dd2130001015e784800080ab32340004051971a0002027c325000101361e48000808707cc000403f83d6000201dc321000100de1bc8000805f0dbc000402386fa0002008c001100600440028233004600440098005001a005c07e803a804700440098017000a00660068019254200ba00cc0370bf100460058011002e008c14c801900672d8c2fc4019803200b600083710471008e008802300320014000837119da3acc071810b00e100a61fb8b408033004407880110032008e07e801700fd0066000800500461c2c00c4023a16e11240008371000a15640734019846a108c92840118022073c0288001000a008c008837d008a1c5c2e8857f06560d7492584f300da11fc01983e90a763fe401f80188047004410e802d039d00460088023008600a45a38c93164500a600b804d0dba036c9478029016617ec40d85b70b7e01dc56e814b01524162026c44902e6005c0868c828087008c021800100ca0b6400b807b005d010e03d8448805b005c01680ff0d3900b610e85bb005a34e410f40118046010c00280112476001476c801180021cfc0478509002201541ab848a80870004011837d008a1c5c2e8857f249613cc28483e9007b0ef40e8402d80020df42cb4023802e008c016803b9a6e1124059881a805b008c69b8449005300041be86dd07ae4a3a011c023002e00b401480ad005f02fc1a58b08805b008c00b8449005316ec0888323005d008e62280178002200c0028017004600a4000837b07920fbc61184151f6226bc147832508d6031c0d383d28053000400b80231ef2001401486cd0122025c5cd85bf00862dac58c402b81aa280a014c001002e008c002828304be00041bd83c9081e11b414791dc8047000400280d9002e0f240118415025e21d402e40238002005c06c8023173616fc58e8001000a036400b85b70b7e015c1ed841d02f1008e000801701b2) (ReplayFast.packedGroup 3 0x9000209140018d5f046d00060058005000200240038003062a003c120842e8013002c00480070052002400380011ef23b8414c4009801600440068001000e000c914824100260054004881a802b000400280070dba000c026803700d610543ea80af1b1a01b40318a150ccd004e000800500c202740268e3504c5004600580108013001c00180d30de600245874011801a001c91480010006383c120817c801b002c0008003000a00446d18013001a005a008c001000e000c1208015003202c406d8cff002100660018017800209049194015800600041208005001e005440d8011000e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h42 h53 h58 h60 h64 h106 h107 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2437894 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R u122 (R u121 Z2979 121) 122),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z897,(R Z3930 u53 53),Z897,Z897⟩,Z1547,(R u42 Z2340 42)⟩,⟨⟨(R u71 Z308 71),(R Z3312 u124 124),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1057,Z4008,Z1057,Z1057⟩,(R u65 Z1673 65),Z2486⟩,⟨⟨Z554,Z3546,Z554,Z554⟩,⟨(R u57 Z1232 57),Z4089,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1880,Z2666⟩,⟨⟨(R u7 Z706 7),Z3787,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1423 u124 124),Z2059,Z2836⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z3106 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z947,Z3950,Z947,Z947⟩,Z1571,Z2382⟩,⟨⟨(R u1 Z370 1),Z3337,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1099 70),Z4028,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1743 u106 106),(R Z2567 u58 58)⟩,⟨⟨Z580,Z3593,Z580,Z580⟩,⟨(R u122 Z1313 122),Z4111,(R u122 Z1313 122),(R u122 Z1313 122)⟩,(R u6 Z1920 6),(R Z2699 u124 124)⟩,⟨⟨Z760,Z3840,Z760,Z760⟩,(R (R Z1477 u89 89) u125 125),(R (R u42 Z2140 42) u58 58),Z2856⟩⟩,⟨⟨⟨Z141,(R u122 Z3201 122),Z141,Z141⟩,⟨Z984,(R Z3970 u53 53),Z984,Z984⟩,Z1608,Z2416⟩,⟨⟨Z448,Z3390,Z448,Z448⟩,⟨(R u71 Z1142 71),Z4048,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1799,Z2613⟩,⟨⟨(R Z630 u69 69),Z3652,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4148 u53 53),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1958,(R Z2776 u53 53)⟩,⟨⟨(R u1 Z798 1),Z3883,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1499,(R u60 (R u42 Z2239 42) 60),Z2891⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3259 u123 123) u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1003,Z3988,Z1003,Z1003⟩,Z1626,(R Z2461 u64 64)⟩,⟨⟨(R u107 Z507 107),Z3472,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1191,Z4069,Z1191,Z1191⟩,Z1837,(R u60 Z2649 60)⟩,⟨⟨(R u70 Z668 70),Z3739,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u60 Z1391 60),(R u71 Z2004 71),Z2801⟩,⟨⟨Z860,Z3909,Z860,Z860⟩,Z1522,Z2304,Z2908⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u60 (R u57 Z3001 57) 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,Z3936,Z921,Z921⟩,Z1553,(R u42 Z2346 42)⟩,⟨⟨(R u71 Z312 71),Z3317,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1067 6),Z4014,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u42 Z1701 42),(R u57 Z2497 57)⟩,⟨⟨Z559,Z3566,Z559,Z559⟩,⟨Z1269,Z4095,Z1269,Z1269⟩,Z1886,Z2677⟩,⟨⟨(R u71 Z721 71),Z3817,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1428,(R u57 (R u42 Z2070 42) 57),Z2840⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3118 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z952,Z3954,Z952,Z952⟩,Z1576,Z2392⟩,⟨⟨(R u1 Z386 1),Z3353,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1105,Z4033,Z1105,Z1105⟩,(R Z1768 u43 43),(R u122 Z2582 122)⟩,⟨⟨Z607,Z3613,Z607,Z607⟩,⟨Z1324,Z4134,Z1324,Z1324⟩,(R u6 Z1925 6),Z2742⟩,⟨⟨Z772,Z3866,Z772,Z772⟩,Z1481,(R u107 Z2205 107),Z2860⟩⟩,⟨⟨⟨Z189,(R Z3208 u125 125),Z189,Z189⟩,⟨Z988,Z3976,Z988,Z988⟩,(R Z1613 u64 64),(R u107 Z2421 107)⟩,⟨⟨(R Z469 u106 106),Z3424,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u71 Z1150 71),Z4054,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1815,Z2619⟩,⟨⟨(R u6 Z638 6),Z3663,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1375,(R Z4153 u53 53),Z1375,Z1375⟩,(R u7 Z1974 7),Z2783⟩,⟨⟨(R u1 Z808 1),Z3895,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1508,(R u60 Z2243 60),Z2896⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3263 u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,Z3992,Z1034,Z1034⟩,Z1632,Z2469⟩,⟨⟨(R u107 Z516 107),Z3495,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1198,Z4073,Z1198,Z1198⟩,Z1846,Z2653⟩,⟨⟨(R u70 Z676 70),Z3758,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u60 Z1395 60),Z2033,Z2806⟩,⟨⟨Z872,Z3914,Z872,Z872⟩,Z1530,(R (R Z2323 u105 105) u125 125),(R u57 Z2919 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3014 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,Z3942,Z929,Z929⟩,Z1562,Z2359⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3321,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1076 6),Z4018,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u42 Z1710 42),Z2542⟩,⟨⟨Z568,Z3572,Z568,Z568⟩,⟨Z1283,Z4100,Z1283,Z1283⟩,Z1895,Z2685⟩,⟨⟨(R u71 Z729 71),Z3827,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1452,(R u57 Z2083 57),Z2845⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3180 u58 58) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z970,Z3962,Z970,Z970⟩,Z1582,(R Z2407 u43 43)⟩,⟨⟨(R u65 Z405 65),Z3376,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z4039,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u107 Z1777 107),Z2586⟩,⟨⟨Z613,Z3617,Z613,Z613⟩,⟨Z1345,Z4139,Z1345,Z1345⟩,(R u70 Z1941 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z781,Z3875,Z781,Z781⟩,Z1487,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3234 u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z992,Z3980,Z992,Z992⟩,Z1617,(R u107 Z2427 107)⟩,⟨⟨Z474,Z3437,Z474,Z474⟩,⟨(R u71 Z1156 71),(R Z4058 u53 53),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1826,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z647 6),Z3708,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u60 Z1382 60),(R Z4158 u53 53),(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R u71 Z1991 71),Z2787⟩,⟨⟨(R u65 Z830 65),Z3901,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1512,Z2267,Z2900⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3298,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1041,Z4000,Z1041,Z1041⟩,Z1637,Z2474⟩,⟨⟨Z531,Z3510,Z531,Z531⟩,⟨Z1207,Z4078,Z1207,Z1207⟩,Z1850,Z2657⟩,⟨⟨Z686,Z3763,Z686,Z686⟩,Z1404,Z2040,Z2814⟩,⟨⟨Z880,Z3922,Z880,Z880⟩,Z1534,(R (R Z2328 u105 105) u125 125),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R u60 (R Z3074 u58 58) 60) u64 64) u188 188),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z937,Z3946,Z937,Z937⟩,Z1566,Z2371⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3328,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1091 70),Z4024,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1725,Z2557⟩,⟨⟨Z576,Z3579,Z576,Z576⟩,⟨(R Z1294 u58 58),Z4106,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1905,(R Z2694 u124 124)⟩,⟨⟨Z739,Z3833,Z739,Z739⟩,Z1457,(R u42 Z2124 42),Z2850⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u122 Z3195 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z979,Z3966,Z979,Z979⟩,Z1586,Z2412⟩,⟨⟨(R u42 Z431 42),Z3384,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u7 Z1127 7),(R Z4043 u53 53),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1784,Z2595⟩,⟨⟨Z622,Z3641,Z622,Z622⟩,⟨Z1353,Z4143,Z1353,Z1353⟩,(R u70 Z1949 70),Z2767⟩,⟨⟨Z789,Z3879,Z789,Z789⟩,Z1492,(R u42 Z2234 42),Z2887⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3246,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z999,Z3984,Z999,Z999⟩,Z1622,(R Z2456 u64 64)⟩,⟨⟨Z501,Z3445,Z501,Z501⟩,⟨Z1181,Z4063,Z1181,Z1181⟩,Z1831,(R Z2645 u123 123)⟩,⟨⟨(R u6 Z653 6),Z3715,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1387,Z4164,Z1387,Z1387⟩,(R u71 Z1999 71),Z2792⟩,⟨⟨Z849,Z3905,Z849,Z849⟩,Z1517,Z2289,Z2904⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3305,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1051 u69 69),Z4004,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1644 1),Z2482⟩,⟨⟨Z550,Z3521,Z550,Z550⟩,⟨(R u57 Z1220 57),Z4084,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1857,(R u60 Z2661 60)⟩,⟨⟨(R u7 Z697 7),Z3780,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1412,Z2048,(R Z2829 u53 53)⟩,⟨⟨Z892,Z3926,Z892,Z892⟩,Z1538,Z2333,(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u122 (R u121 Z2981 121) 122),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z898,Z3931,Z898,Z898⟩,Z1549,(R u42 Z2341 42)⟩,⟨⟨(R u71 Z309 71),(R Z3313 u124 124),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1060 6),Z4011,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1679 65),Z2487⟩,⟨⟨Z555,Z3559,Z555,Z555⟩,⟨(R u57 Z1234 57),Z4090,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1881,(R u60 Z2667 60)⟩,⟨⟨(R u71 Z714 71),Z3789,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1424 u124 124),Z2060,Z2837⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z3111 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z949,Z3951,Z949,Z949⟩,Z1572,Z2384⟩,⟨⟨(R u1 Z373 1),Z3339,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1100 70),Z4030,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1744 u106 106),(R u122 Z2578 122)⟩,⟨⟨Z590,Z3602,Z590,Z590⟩,⟨(R u122 Z1315 122),Z4112,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u6 Z1921 6),Z2729⟩,⟨⟨Z761,Z3841,Z761,Z761⟩,(R Z1478 u125 125),(R (R u42 Z2141 42) u58 58),Z2857⟩⟩,⟨⟨⟨Z164,(R u122 Z3202 122),Z164,Z164⟩,⟨Z985,Z3971,Z985,Z985⟩,(R Z1609 u64 64),Z2418⟩,⟨⟨Z450,Z3408,Z450,Z450⟩,⟨(R u71 Z1144 71),Z4049,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1800,Z2615⟩,⟨⟨(R Z632 u69 69),Z3653,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4149,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1965 7),Z2780⟩,⟨⟨(R u1 Z800 1),Z3884,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1500,(R u60 Z2240 60),Z2892⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3260 u123 123) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1004,Z3989,Z1004,Z1004⟩,Z1627,Z2462⟩,⟨⟨(R u107 Z510 107),Z3488,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨Z1193,Z4070,Z1193,Z1193⟩,Z1839,Z2650⟩,⟨⟨(R u70 Z670 70),Z3754,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1392,Z2005,Z2802⟩,⟨⟨Z863,Z3910,Z863,Z863⟩,Z1523,Z2306,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 (R u57 Z3003 57) 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,Z3937,Z925,Z925⟩,Z1555,(R u42 Z2348 42)⟩,⟨⟨(R u71 Z313 71),Z3318,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),Z4015,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u42 Z1704 42),(R u57 Z2502 57)⟩,⟨⟨Z561,Z3568,Z561,Z561⟩,⟨Z1271,Z4096,Z1271,Z1271⟩,Z1889,Z2679⟩,⟨⟨(R u71 Z723 71),Z3823,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1440,(R u57 (R u42 Z2072 42) 57),Z2841⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3124 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z956,Z3955,Z956,Z956⟩,Z1578,Z2396⟩,⟨⟨Z391,Z3372,Z391,Z391⟩,⟨Z1110,Z4034,Z1110,Z1110⟩,Z1773,Z2583⟩,⟨⟨Z609,Z3614,Z609,Z609⟩,⟨Z1327,(R Z4135 u53 53),Z1327,Z1327⟩,(R u70 Z1935 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z775,Z3868,Z775,Z775⟩,Z1482,(R u107 Z2214 107),Z2865⟩⟩,⟨⟨⟨Z190,Z3211,Z190,Z190⟩,⟨Z989,Z3977,Z989,Z989⟩,Z1614,Z2422⟩,⟨⟨(R Z471 u106 106),Z3425,(R Z471 u106 106),(R Z471 u106 106)⟩,⟨(R u71 Z1152 71),Z4055,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1820,Z2620⟩,⟨⟨(R u6 Z641 6),Z3689,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1376,Z4154,Z1376,Z1376⟩,(R u7 Z1976 7),Z2784⟩,⟨⟨(R u1 Z811 1),Z3897,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1509,(R u107 Z2254 107),Z2897⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3292,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,Z3997,Z1035,Z1035⟩,Z1634,Z2470⟩,⟨⟨(R u107 Z519 107),Z3498,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1200,Z4075,Z1200,Z1200⟩,Z1847,Z2654⟩,⟨⟨(R u70 Z677 70),Z3759,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1396,Z2034,Z2811⟩,⟨⟨Z873,Z3915,Z873,Z873⟩,Z1531,(R Z2324 u105 105),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u60 Z3062 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,Z3943,Z931,Z931⟩,Z1563,Z2363⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3323,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1077 6),Z4019,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1716,Z2547⟩,⟨⟨Z569,Z3574,Z569,Z569⟩,⟨(R Z1291 u58 58),Z4101,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1900 u69 69),Z2686⟩,⟨⟨(R u71 Z730 71),Z3828,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1453,(R u42 Z2119 42),Z2846⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3181 u58 58) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z972,Z3963,Z972,Z972⟩,Z1583,(R u107 Z2409 107)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3378,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1120 7),Z4040,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1778,(R u122 Z2587 122)⟩,⟨⟨Z616,Z3619,Z616,Z616⟩,⟨Z1346,Z4140,Z1346,Z1346⟩,(R u70 Z1944 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z784,Z3876,Z784,Z784⟩,Z1488,(R (R u107 Z2221 107) u123 123),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3235 u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z995,Z3981,Z995,Z995⟩,Z1618,Z2435⟩,⟨⟨Z477,Z3439,Z477,Z477⟩,⟨Z1158,Z4059,Z1158,Z1158⟩,Z1827,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z648 6),Z3710,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u60 Z1384 60),(R Z4160 u53 53),(R u60 Z1384 60),(R u60 Z1384 60)⟩,(R u71 Z1993 71),Z2788⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3902,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1513,(R (R Z2275 u106 106) u124 124),Z2901⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3299,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1043,Z4001,Z1043,Z1043⟩,Z1638,Z2475⟩,⟨⟨Z534,Z3512,Z534,Z534⟩,⟨Z1210,Z4081,Z1210,Z1210⟩,Z1851,(R u60 Z2658 60)⟩,⟨⟨(R u7 Z688 7),Z3775,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1406,Z2042,Z2815⟩,⟨⟨Z882,Z3923,Z882,Z882⟩,Z1535,Z2329,(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R u60 (R Z3075 u58 58) 60) u64 64) u188 188),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z939,Z3947,Z939,Z939⟩,Z1567,(R Z2377 u106 106)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3331,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1093 70),Z4025,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1731,(R Z2562 u58 58)⟩,⟨⟨Z577,Z3581,Z577,Z577⟩,⟨(R u122 Z1308 122),Z4107,(R u122 Z1308 122),(R u122 Z1308 122)⟩,(R u6 Z1912 6),(R Z2695 u124 124)⟩,⟨⟨Z749,Z3835,Z749,Z749⟩,Z1462,(R u42 Z2128 42),Z2853⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u122 Z3196 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z980,Z3967,Z980,Z980⟩,Z1587,(R u107 Z2413 107)⟩,⟨⟨(R u42 Z437 42),Z3385,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u7 Z1129 7),Z4044,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u107 Z1786 107),Z2598⟩,⟨⟨Z625,Z3644,Z625,Z625⟩,⟨Z1354,Z4145,Z1354,Z1354⟩,(R u70 Z1950 70),Z2768⟩,⟨⟨Z790,Z3880,Z790,Z790⟩,Z1494,(R u60 (R u42 Z2235 42) 60),Z2888⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3247,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1000,Z3985,Z1000,Z1000⟩,Z1623,(R Z2458 u64 64)⟩,⟨⟨Z503,Z3446,Z503,Z503⟩,⟨Z1184,Z4064,Z1184,Z1184⟩,Z1832,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z661 70),Z3733,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u60 Z1388 60),Z4167,(R u60 Z1388 60),(R u60 Z1388 60)⟩,(R u71 Z2000 71),Z2793⟩,⟨⟨Z854,Z3906,Z854,Z854⟩,Z1518,Z2297,Z2905⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3306,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1053 u69 69),(R Z4005 u53 53),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1647 1),Z2483⟩,⟨⟨Z551,Z3522,Z551,Z551⟩,⟨(R u57 Z1223 57),(R Z4085 u53 53),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1863,(R u60 Z2662 60)⟩,⟨⟨(R u7 Z700 7),Z3782,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1413,Z2049,Z2833⟩,⟨⟨Z894,Z3927,Z894,Z894⟩,Z1540,(R u42 Z2335 42),(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R u122 (R Z2998 u106 106) 122) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,Z3932,Z907,Z907⟩,Z1550,(R u42 Z2342 42)⟩,⟨⟨(R u71 Z310 71),(R Z3315 u124 124),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1063 6),Z4012,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2490 57)⟩,⟨⟨Z556,Z3563,Z556,Z556⟩,⟨(R u57 Z1235 57),Z4093,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1883,Z2674⟩,⟨⟨(R u71 Z717 71),Z3792,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1425 u124 124),Z2061,Z2838⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z3112 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z950,Z3952,Z950,Z950⟩,Z1573,Z2385⟩,⟨⟨(R u1 Z376 1),Z3341,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1102 70),Z4031,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1745 u106 106),Z2579⟩,⟨⟨Z599,Z3610,Z599,Z599⟩,⟨(R Z1316 u89 89),Z4132,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u6 Z1923 6),Z2730⟩,⟨⟨Z769,Z3854,Z769,Z769⟩,(R (R Z1479 u89 89) u125 125),(R (R u42 Z2142 42) u58 58),Z2858⟩⟩,⟨⟨⟨Z187,(R u122 Z3203 122),Z187,Z187⟩,⟨Z986,Z3972,Z986,Z986⟩,(R Z1610 u64 64),(R u107 Z2419 107)⟩,⟨⟨Z453,Z3417,Z453,Z453⟩,⟨(R u71 Z1146 71),Z4050,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1804,Z2616⟩,⟨⟨Z633,Z3656,Z633,Z633⟩,⟨(R Z1373 u123 123),Z4151,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1967 7),Z2781⟩,⟨⟨(R u1 Z802 1),Z3885,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1502,Z2241,Z2893⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3261 u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3990,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1628,Z2464⟩,⟨⟨Z512,Z3489,Z512,Z512⟩,⟨Z1194,Z4071,Z1194,Z1194⟩,Z1841,Z2651⟩,⟨⟨(R u70 Z673 70),Z3756,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u60 Z1393 60),Z2011,Z2804⟩,⟨⟨Z866,Z3911,Z866,Z866⟩,Z1528,Z2311,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3010 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z3938,Z926,Z926⟩,Z1559,Z2357⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3319,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1073 6),Z4016,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1705,(R u57 Z2503 57)⟩,⟨⟨Z563,Z3569,Z563,Z563⟩,⟨Z1275,(R Z4097 u53 53),Z1275,Z1275⟩,Z1890,Z2680⟩,⟨⟨(R u71 Z726 71),Z3824,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1450,(R u57 (R u42 Z2074 42) 57),Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3158,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z958,Z3956,Z958,Z958⟩,Z1579,Z2398⟩,⟨⟨(R u65 Z396 65),Z3373,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1113 7),Z4035,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u107 Z1774 107),(R u122 Z2584 122)⟩,⟨⟨Z610,Z3615,Z610,Z610⟩,⟨Z1336,Z4136,Z1336,Z1336⟩,(R u70 Z1938 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z777,Z3873,Z777,Z777⟩,Z1485,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z2872⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3232 u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z990,Z3978,Z990,Z990⟩,Z1615,Z2424⟩,⟨⟨(R Z472 u106 106),Z3433,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u71 Z1153 71),Z4056,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1824,Z2626⟩,⟨⟨(R u6 Z642 6),Z3696,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1378,Z4156,Z1378,Z1378⟩,(R u7 Z1978 7),Z2785⟩,⟨⟨(R u65 Z821 65),Z3898,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1510,(R u107 Z2256 107),Z2898⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3293,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1037,Z3998,Z1037,Z1037⟩,Z1635,Z2471⟩,⟨⟨Z521,Z3501,Z521,Z521⟩,⟨Z1202,Z4076,Z1202,Z1202⟩,Z1848,(R u60 Z2655 60)⟩,⟨⟨(R u70 Z679 70),Z3760,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1402,Z2038,Z2812⟩,⟨⟨Z875,Z3916,Z875,Z875⟩,Z1532,(R (R Z2325 u105 105) u125 125),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u60 Z3072 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,Z3944,Z933,Z933⟩,Z1564,Z2365⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3325,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1086 70),Z4020,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1720,Z2548⟩,⟨⟨Z574,Z3575,Z574,Z574⟩,⟨(R Z1292 u58 58),Z4104,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1901 u69 69),Z2689⟩,⟨⟨(R u71 Z732 71),Z3829,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1454,(R u42 Z2121 42),Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3183 u58 58),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,Z3964,Z976,Z976⟩,Z1584,Z2410⟩,⟨⟨Z421,Z3380,Z421,Z421⟩,⟨(R u7 Z1124 7),Z4041,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u107 Z1780 107),(R Z2590 u113 113)⟩,⟨⟨Z618,Z3620,Z618,Z618⟩,⟨Z1347,Z4141,Z1347,Z1347⟩,(R u70 Z1946 70),Z2753⟩,⟨⟨Z786,Z3877,Z786,Z786⟩,Z1490,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3236 u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z996,Z3982,Z996,Z996⟩,Z1620,Z2437⟩,⟨⟨(R Z496 u43 43),Z3441,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1163,Z4061,Z1163,Z1163⟩,Z1828,(R Z2643 u113 113)⟩,⟨⟨(R u6 Z650 6),Z3712,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u60 Z1385 60),(R Z4161 u53 53),(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R u71 Z1994 71),Z2790⟩,⟨⟨Z845,Z3903,Z845,Z845⟩,Z1514,Z2276,Z2902⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3300,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1045,Z4002,Z1045,Z1045⟩,Z1639,Z2476⟩,⟨⟨Z539,Z3517,Z539,Z539⟩,⟨Z1212,Z4082,Z1212,Z1212⟩,Z1852,Z2659⟩,⟨⟨(R u7 Z694 7),Z3776,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1407,Z2043,Z2823⟩,⟨⟨Z884,Z3924,Z884,Z884⟩,Z1536,(R u42 Z2330 42),(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u60 (R Z3076 u58 58) 60) u188 188),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z942,Z3948,Z942,Z942⟩,Z1569,(R Z2380 u106 106)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3333,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1095 70),Z4026,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1741 u106 106),(R Z2563 u58 58)⟩,⟨⟨Z578,Z3589,Z578,Z578⟩,⟨(R u122 Z1310 122),(R Z4108 u53 53),(R u122 Z1310 122),(R u122 Z1310 122)⟩,(R u6 Z1915 6),(R Z2697 u124 124)⟩,⟨⟨Z751,Z3837,Z751,Z751⟩,Z1468,(R u42 Z2130 42),Z2854⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u122 Z3197 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z981,Z3968,Z981,Z981⟩,Z1599,(R u107 Z2414 107)⟩,⟨⟨(R u42 Z440 42),Z3386,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u7 Z1130 7),Z4046,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u107 Z1789 107),Z2601⟩,⟨⟨(R Z627 u69 69),Z3645,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1365,Z4146,Z1365,Z1365⟩,(R u70 Z1951 70),Z2770⟩,⟨⟨Z792,Z3881,Z792,Z792⟩,Z1496,(R u42 Z2236 42),Z2889⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3257,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1001,Z3986,Z1001,Z1001⟩,Z1624,(R Z2459 u64 64)⟩,⟨⟨(R u107 Z504 107),Z3469,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨Z1186,Z4065,Z1186,Z1186⟩,Z1833,Z2647⟩,⟨⟨(R u70 Z664 70),Z3735,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1389,(R u71 Z2002 71),Z2794⟩,⟨⟨Z856,Z3907,Z856,Z856⟩,Z1519,Z2299,Z2906⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3310,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1054 u69 69),(R Z4006 u53 53),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1659 1),Z2484⟩,⟨⟨Z552,Z3524,Z552,Z552⟩,⟨(R u57 Z1225 57),Z4086,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R Z1875 u5 5) u53 53),(R u60 Z2664 60)⟩,⟨⟨(R u7 Z701 7),Z3784,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1415,Z2051,Z2834⟩,⟨⟨Z895,Z3928,Z895,Z895⟩,Z1541,Z2337,(R (R u57 Z2929 57) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u60 (R u57 Z3000 57) 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z919,Z3935,Z919,Z919⟩,Z1552,Z2345⟩,⟨⟨(R u71 Z311 71),(R Z3316 u124 124),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1065 6),Z4013,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1693,(R u57 Z2496 57)⟩,⟨⟨Z557,Z3564,Z557,Z557⟩,⟨Z1237,Z4094,Z1237,Z1237⟩,Z1884,Z2676⟩,⟨⟨(R u71 Z720 71),Z3816,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1427 u124 124),Z2062,Z2839⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z3117 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z951,Z3953,Z951,Z951⟩,Z1575,Z2390⟩,⟨⟨(R u1 Z385 1),Z3351,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1103 70),Z4032,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1746,(R u122 Z2581 122)⟩,⟨⟨(R Z602 u5 5),Z3611,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1322,Z4133,Z1322,Z1322⟩,(R u6 Z1924 6),Z2736⟩,⟨⟨Z771,Z3861,Z771,Z771⟩,(R (R Z1480 u89 89) u125 125),(R u107 Z2203 107),Z2859⟩⟩,⟨⟨⟨Z188,Z3204,Z188,Z188⟩,⟨Z987,Z3975,Z987,Z987⟩,(R Z1612 u64 64),(R u107 Z2420 107)⟩,⟨⟨Z459,Z3422,Z459,Z459⟩,⟨(R u71 Z1148 71),Z4051,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1810,Z2618⟩,⟨⟨(R u6 Z635 6),Z3658,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4152,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1968 7),Z2782⟩,⟨⟨(R u1 Z806 1),Z3886,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1505,(R u60 Z2242 60),Z2894⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3262 u123 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,Z3991,Z1032,Z1032⟩,Z1629,Z2465⟩,⟨⟨(R u107 Z513 107),Z3491,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1196,(R Z4072 u53 53),Z1196,Z1196⟩,Z1842,(R u60 Z2652 60)⟩,⟨⟨(R u70 Z674 70),Z3757,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u60 Z1394 60),Z2028,Z2805⟩,⟨⟨Z868,Z3912,Z868,Z868⟩,Z1529,Z2317,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3012 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z3939,Z928,Z928⟩,Z1561,Z2358⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3320,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),Z4017,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u42 Z1707 42),Z2541⟩,⟨⟨Z564,Z3570,Z564,Z564⟩,⟨Z1281,Z4098,Z1281,Z1281⟩,Z1892,Z2683⟩,⟨⟨(R u71 Z727 71),Z3826,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1451,(R u57 Z2081 57),Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3179 u58 58) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z964,Z3961,Z964,Z964⟩,Z1581,(R Z2404 u43 43)⟩,⟨⟨(R u65 Z399 65),Z3375,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),Z4036,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1775,(R u122 Z2585 122)⟩,⟨⟨Z612,Z3616,Z612,Z612⟩,⟨Z1344,Z4138,Z1344,Z1344⟩,(R u70 Z1940 70),(R Z2750 u125 125)⟩,⟨⟨Z778,Z3874,Z778,Z778⟩,Z1486,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3233 u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z991,Z3979,Z991,Z991⟩,Z1616,(R u107 Z2425 107)⟩,⟨⟨(R Z473 u106 106),Z3434,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u71 Z1155 71),Z4057,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1825,Z2639⟩,⟨⟨(R u6 Z644 6),Z3707,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u60 Z1379 60),Z4157,(R u60 Z1379 60),(R u60 Z1379 60)⟩,(R u71 Z1988 71),Z2786⟩,⟨⟨(R u65 Z824 65),Z3899,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1511,(R u107 Z2258 107),Z2899⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3294,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1039,Z3999,Z1039,Z1039⟩,Z1636,Z2473⟩,⟨⟨Z527,Z3509,Z527,Z527⟩,⟨Z1204,Z4077,Z1204,Z1204⟩,Z1849,(R u60 Z2656 60)⟩,⟨⟨Z682,Z3762,Z682,Z682⟩,Z1403,Z2039,Z2813⟩,⟨⟨Z876,Z3921,Z876,Z876⟩,Z1533,(R (R Z2327 u105 105) u125 125),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z3945,Z935,Z935⟩,Z1565,Z2369⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3327,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1089 70),Z4023,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1722,Z2553⟩,⟨⟨Z575,Z3577,Z575,Z575⟩,⟨(R Z1293 u58 58),Z4105,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1902 u69 69),Z2692⟩,⟨⟨Z735,Z3830,Z735,Z735⟩,Z1456,(R u42 Z2122 42),Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3184 u58 58) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z978,Z3965,Z978,Z978⟩,Z1585,Z2411⟩,⟨⟨(R u42 Z425 42),Z3382,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u7 Z1126 7),Z4042,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u107 Z1783 107),Z2594⟩,⟨⟨Z619,Z3632,Z619,Z619⟩,⟨Z1348,(R Z4142 u53 53),Z1348,Z1348⟩,(R u70 Z1947 70),Z2764⟩,⟨⟨Z787,Z3878,Z787,Z787⟩,Z1491,Z2223,Z2886⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3245,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z3983,Z998,Z998⟩,Z1621,Z2440⟩,⟨⟨(R Z500 u43 43),Z3443,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨Z1178,Z4062,Z1178,Z1178⟩,Z1830,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z651 6),Z3713,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1386,Z4163,Z1386,Z1386⟩,(R u71 Z1997 71),Z2791⟩,⟨⟨Z847,Z3904,Z847,Z847⟩,Z1516,Z2283,Z2903⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3304,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1048,Z4003,Z1048,Z1048⟩,Z1640,Z2480⟩,⟨⟨Z540,Z3519,Z540,Z540⟩,⟨Z1213,Z4083,Z1213,Z1213⟩,Z1854,Z2660⟩,⟨⟨(R u7 Z695 7),Z3778,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1409,Z2045,Z2824⟩,⟨⟨Z886,Z3925,Z886,Z886⟩,Z1537,Z2332,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R u60 (R Z3078 u58 58) 60) u64 64) u188 188),Z35,Z35⟩,⟨Z945,Z3949,Z945,Z945⟩,Z1570,(R Z2381 u106 106)⟩,⟨⟨Z368,Z3335,Z368,Z368⟩,⟨(R u70 Z1097 70),(R Z4027 u53 53),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1742,(R Z2565 u58 58)⟩,⟨⟨Z579,Z3591,Z579,Z579⟩,⟨Z1312,Z4109,Z1312,Z1312⟩,(R u6 Z1918 6),(R Z2698 u124 124)⟩,⟨⟨Z758,Z3839,Z758,Z758⟩,(R (R Z1476 u89 89) u125 125),(R (R u42 Z2138 42) u58 58),Z2855⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3198,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z983,(R Z3969 u53 53),Z983,Z983⟩,Z1601,(R u107 Z2415 107)⟩,⟨⟨Z442,Z3388,Z442,Z442⟩,⟨(R u71 Z1139 71),Z4047,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1795,Z2607⟩,⟨⟨(R Z628 u69 69),Z3651,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4147,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1952,Z2771⟩,⟨⟨(R u1 Z795 1),Z3882,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1497,(R u60 (R u42 Z2237 42) 60),Z2890⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3258 u123 123) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1002,Z3987,Z1002,Z1002⟩,Z1625,(R Z2460 u64 64)⟩,⟨⟨Z506,Z3470,Z506,Z506⟩,⟨Z1190,Z4068,Z1190,Z1190⟩,Z1835,Z2648⟩,⟨⟨(R u70 Z667 70),Z3737,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u60 Z1390 60),(R u71 Z2003 71),Z2800⟩,⟨⟨Z858,Z3908,Z858,Z858⟩,Z1520,Z2301,Z2907⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3311 u124 124),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1055 u69 69),Z4007,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1670 65),Z2485⟩,⟨⟨Z553,Z3545,Z553,Z553⟩,⟨(R u57 Z1229 57),Z4088,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1879,(R u60 Z2665 60)⟩,⟨⟨(R u7 Z704 7),Z3786,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1418,Z2054,Z2835⟩,⟨⟨Z896,(R Z3929 u53 53),Z896,Z896⟩,Z1544,Z2339,(R u122 (R u121 Z2977 121) 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437894 ok2437894)
