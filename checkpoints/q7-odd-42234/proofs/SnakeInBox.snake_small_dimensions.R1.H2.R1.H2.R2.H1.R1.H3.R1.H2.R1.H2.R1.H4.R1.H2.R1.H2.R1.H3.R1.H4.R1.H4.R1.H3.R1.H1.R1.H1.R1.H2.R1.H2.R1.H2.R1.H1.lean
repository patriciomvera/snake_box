import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2474032 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 128105521225897) (lf 15436824666) (lf 128105521225897) (lf 128105521225897)) (lf 13356277955) (lf 132506789388457)) (node (node (lf 927837191354318982) (lf 3539321) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 5302214727) (lf 9298226494919463764140)) (node (node (lf 10404368998033204142098) (lf 15301927012) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120639513) (lf 12765570287955625000986) (lf 139654621610198)) (node (node (lf 123705863954585) (lf 125355600674856) (lf 123705863954585) (lf 123705863954585)) (lf 106115557138605) (lf 9371954918371161129118) (lf 3482023))) (node (node (node (lf 172037) (lf 3277139) (lf 172037) (lf 172037)) (node (lf 129205167038635) (lf 136354743648356) (lf 129205167038635) (lf 129205167038635)) (lf 12027628456416746422278) (lf 13355929156955920744490)) (node (node (lf 5570256915) (lf 1105925) (lf 5570256915) (lf 5570256915)) (lf 132503030849709) (lf 62127843434569) (lf 132507192058031)) (node (node (lf 1946378261) (lf 12482723857) (lf 1946378261) (lf 1946378261)) (lf 106115288604825) (lf 68725718605901) (lf 140754468831452)) (node (node (lf 6644129827) (lf 131953475846196) (lf 6644129827) (lf 6644129827)) (lf 69823350956091) (lf 9445746397716005126304) (lf 3473683))) (node (node (node (lf 684626317392527492) (lf 3342691) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4094009381) (lf 139654620758136) (lf 4094009381) (lf 4094009381)) (lf 12175328513094859710530) (lf 59930565189677)) (node (node (lf 10537345173) (lf 15033171973) (lf 10537345173) (lf 10537345173)) (lf 417811) (lf 6107586579) (lf 13577312605488510992432)) (node (node (lf 12684861589) (lf 15704342545) (lf 12684861589) (lf 12684861589)) (lf 105015911211163) (lf 16980386013) (lf 1153061708313116862)) (node (node (lf 125906229436579) (lf 12885491776) (lf 125906229436579) (lf 125906229436579)) (lf 140200686117023) (lf 13134568224772871192612) (lf 3227941))) (node (node (node (lf 385041) (lf 3408241) (lf 385041) (lf 385041)) (lf 3288719399) (lf 6241755205) (lf 139104127639781)) (node (node (lf 1677910037) (lf 10200743943) (lf 1677910037) (lf 1677910037)) (lf 846777897163456660) (lf 6510272585) (lf 9445818464107210014928)) (node (node (lf 10805829783) (lf 119856968712216) (lf 10805829783) (lf 10805829783)) (lf 68723839311925) (lf 69825364418639) (lf 141303419248833)) (node (node (lf 127005338443943) (lf 15704342600) (lf 127005338443943) (lf 127005338443943)) (lf 106115691389089) (lf 62129454227529) (lf 3309873)))) (node (node (node (node (lf 286739) (lf 3522881) (lf 286739) (lf 286739)) (node (lf 8560118005452542083208) (lf 138553095848026) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1613893) (lf 1080992019110461608)) (node (node (lf 663569) (lf 3391869) (lf 663569) (lf 663569)) (lf 1450033) (lf 100949364644900102929465414) (lf 69826572574799)) (node (node (lf 120407060603027) (lf 16107044871) (lf 120407060603027) (lf 120407060603027)) (lf 31339638497305) (lf 122610379350219) (lf 17249018041)) (node (node (lf 123708011454621) (lf 136350717116456) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472861) (lf 6510338141) (lf 3195149))) (node (node (node (lf 1220741) (lf 3391835) (lf 1220741) (lf 1220741)) (node (lf 129205167022243) (lf 16108011632) (lf 129205167022243) (lf 129205167022243)) (lf 1035945575395639430) (lf 130857723322570)) (node (node (lf 10403111059) (lf 11275378728) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 62128917192777) (lf 131407411994799)) (node (node (lf 4093911069) (lf 589841) (lf 4093911069) (lf 4093911069)) (lf 1116998273120764072) (lf 12839366271999406604316) (lf 1153060608667254972)) (node (node (lf 93469629776035) (lf 105565599039546) (lf 93469629776035) (lf 93469629776035)) (lf 69823350956079) (lf 6778806339) (lf 3277077))) (node (node (node (lf 630801) (lf 3457381) (lf 630801) (lf 630801)) (lf 11611234469) (lf 129206375243971) (lf 62129722662989)) (node (node (lf 1237015) (lf 1884165) (lf 1237015) (lf 1237015)) (lf 33538930286613) (lf 14765555860) (lf 141303419363565)) (node (node (lf 1302559) (lf 16643981329) (lf 1302559) (lf 1302559)) (lf 103366643761306) (lf 16980353229) (lf 141304358904033)) (node (node (lf 125906229502117) (lf 125357211287616) (lf 125906229502117) (lf 125906229502117)) (lf 1144019871287689374) (lf 128108474179749) (lf 3227943))) (node (node (node (lf 647199) (lf 3359091) (lf 647199) (lf 647199)) (lf 4228243499) (lf 13758980293) (lf 139104127639725)) (node (node (lf 88520954929289) (lf 12080701492) (lf 88520954929289) (lf 88520954929289)) (lf 1396146674166186006) (lf 5839069209) (lf 9445818464106941382832)) (node (node (lf 14966579355) (lf 128653061865496) (lf 14966579355) (lf 14966579355)) (lf 68723570810909) (lf 123710025195727) (lf 9482770506746634698944)) (node (node (lf 1035923583082487942) (lf 17046683720) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 141300197728433) (lf 57731139051561) (lf 3473717)))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (node (lf 58827831894059) (lf 128657893703776) (lf 58827831894059) (lf 58827831894059)) (lf 11953832472922519257092) (lf 1925227)) (node (node (lf 1712273) (lf 3506557) (lf 1712273) (lf 1712273)) (lf 62125695672361) (lf 16040730831) (lf 13503521126143666798638)) (node (node (lf 120409073901723) (lf 16912449543) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023593) (lf 122060556427466) (lf 2072701)) (node (node (lf 8265006124671624773776) (lf 105565196386356) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9298023808194401697964) (lf 123710025212113) (lf 3326221))) (node (node (node (lf 188423) (lf 3342685) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 131957099724906) (lf 1417261) (lf 1417261)) (lf 44535120437257) (lf 130857655943338)) (node (node (lf 29139004465171) (lf 12483338298) (lf 29139004465171) (lf 29139004465171)) (lf 7084346957107568115856) (lf 132506252353741) (lf 9372026984762366017710)) (node (node (lf 6241624093) (lf 14630469649) (lf 6241624093) (lf 6241624093)) (lf 1531963) (lf 139103322218715) (lf 210015244632126)) (node (node (lf 29140078370853) (lf 123157785346106) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705567) (lf 13060772240729089523746) (lf 3162395))) (node (node (node (lf 1286289) (lf 3457387) (lf 1286289) (lf 1286289)) (lf 12685025453) (lf 129207314768067) (lf 68726792429645)) (node (node (lf 5838725143) (lf 16107217008) (lf 5838725143) (lf 5838725143)) (lf 11363464594523139899412) (lf 14765555860) (lf 132507192074417)) (node (node (lf 6375612447) (lf 17046683665) (lf 6375612447) (lf 6375612447)) (lf 68723839311931) (lf 53332690034775) (lf 141304224751841)) (node (node (lf 8412526040113556504708) (lf 136352327729216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1581121) (lf 1062977070777794724) (lf 3162411))) (node (node (node (lf 1433745) (lf 3539315) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 14832771277) (lf 139104396091597)) (node (node (lf 828746454143238280) (lf 589831) (lf 828746454143238280) (lf 828746454143238280)) (lf 3825639465) (lf 8120967193) (lf 679987)) (node (node (lf 8191210140627843104918) (lf 139648178307096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187757) (lf 123710025162911) (lf 3195139)) (node (node (lf 57727649128485) (lf 15436791894) (lf 57727649128485) (lf 57727649128485)) (lf 9445602264933595480224) (lf 66527500509225) (lf 3424567)))) (node (node (node (node (lf 1597587) (lf 3457359) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 139653010145376) (lf 102816082665643) (lf 102816082665643)) (lf 15369609413) (lf 61030076801067)) (node (node (lf 3422724115) (lf 3408255) (lf 3422724115) (lf 3422724115)) (lf 91882494649641645491191824) (lf 16040714439) (lf 132507192090831)) (node (node (lf 981886983952629915) (lf 10201735192) (lf 981886983952629915) (lf 981886983952629915)) (lf 136902151184565) (lf 122060489179290) (lf 208915598639164)) (node (node (lf 6644080675) (lf 123157382692916) (lf 6644080675) (lf 6644080675)) (lf 9298023808193998979228) (lf 123709890896033) (lf 3260687))) (node (node (node (lf 1237127) (lf 3490145) (lf 1237127) (lf 1237127)) (node (lf 7315234859) (lf 136355548954736) (lf 7315234859) (lf 7315234859)) (lf 50033081278531) (lf 62129722712141)) (node (node (lf 10268876947) (lf 14362001413) (lf 10268876947) (lf 10268876947)) (lf 3557187619) (lf 6107619411) (lf 62129856946281)) (node (node (lf 14832345243) (lf 15301640209) (lf 14832345243) (lf 14832345243)) (lf 11584825526706189451290) (lf 14832853149) (lf 17249067247)) (node (node (lf 88255274414894044026257412) (lf 131953878499386) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115691405487) (lf 59930430971941) (lf 3211553))) (node (node (node (lf 1679517) (lf 3285391) (lf 1679517) (lf 1679517)) (lf 15906349229) (lf 5167996997) (lf 132507057873125)) (node (node (lf 118208171548823) (lf 16912523388) (lf 118208171548823) (lf 118208171548823)) (lf 103366442524836) (lf 12617996332616565440534) (lf 141303419347153)) (node (node (lf 4228112407) (lf 102264782405656) (lf 4228112407) (lf 4228112407)) (lf 68723570860077) (lf 69825498701855) (lf 141304224555201)) (node (node (lf 3154452519) (lf 14630469704) (lf 3154452519) (lf 3154452519)) (lf 11806208974138999439392) (lf 15638257831) (lf 3309867))) (node (node (node (lf 1695879) (lf 3424633) (lf 1695879) (lf 1695879)) (lf 16040468655) (lf 15906611405) (lf 9298240007368016167116)) (node (node (lf 50031738724379) (lf 14630469639) (lf 50031738724379) (lf 50031738724379)) (lf 4362543129) (lf 52233044189211) (lf 2040023)) (node (node (lf 53330676293657) (lf 11274879016) (lf 53330676293657) (lf 53330676293657)) (lf 103916399665309) (lf 140202699612375) (lf 3293443)) (node (node (lf 128104447402149) (lf 138552827412566) (lf 128104447402149) (lf 128104447402149)) (lf 5033730115) (lf 136905372803303) (lf 3522875))))) (node (node (node (node (node (lf 155655) (lf 3375425) (lf 155655) (lf 155655)) (node (lf 6789194545579406164104) (lf 128657491050586) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 136904835899561)) (node (node (lf 139273) (lf 3187075) (lf 139273) (lf 139273)) (lf 16040452263) (lf 7449731147) (lf 9298240007367613317292)) (node (node (lf 102815008792731) (lf 1884167) (lf 102815008792731) (lf 102815008792731)) (lf 35737953542185) (lf 12765570287955624935450) (lf 2039929)) (node (node (lf 123708011454623) (lf 15436415016) (lf 123708011454623) (lf 123708011454623)) (lf 106115557138589) (lf 9371954918370892693662) (lf 3547567))) (node (node (node (lf 303109) (lf 3359063) (lf 303109) (lf 303109)) (node (lf 102816082649251) (lf 138553766936676) (lf 102816082649251) (lf 102816082649251)) (lf 118211393151171) (lf 131407546245323)) (node (node (lf 82814444134824463330082835) (lf 1089553) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751783081) (lf 62128917192783) (lf 140203907735759)) (node (node (lf 4093878299) (lf 12483436602) (lf 4093878299) (lf 4093878299)) (lf 136902151184553) (lf 68725718605853) (lf 140754468831420)) (node (node (lf 11208532131) (lf 136351522422836) (lf 11208532131) (lf 11208532131)) (lf 4362592303) (lf 1153045214564843680) (lf 3178773))) (node (node (node (lf 756683911430455428) (lf 3375461) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7315234853) (lf 139654889193596) (lf 7315234853) (lf 7315234853)) (lf 120410416455883) (lf 68726792478797)) (node (node (lf 12147957909) (lf 15033475168) (lf 12147957909) (lf 12147957909)) (lf 1482805) (lf 12470404365078690807826) (lf 13577312605488510795824)) (node (node (lf 14832345237) (lf 15704662122) (lf 14832345237) (lf 14832345237)) (lf 104466222637226) (lf 15101304989) (lf 141304359002353)) (node (node (lf 99517413531813) (lf 117660629778496) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866543) (lf 13134568226422339960868) (lf 3309861))) (node (node (node (lf 647185) (lf 3441009) (lf 647185) (lf 647185)) (lf 4228259887) (lf 7315497029) (lf 130307900350669)) (node (node (lf 2214797333) (lf 10201653272) (lf 2214797333) (lf 2214797333)) (lf 4228325399) (lf 8120967255) (lf 9445818464107210014896)) (node (node (lf 14966595743) (lf 123155503644696) (lf 14966595743) (lf 14966595743)) (lf 68723839311917) (lf 69825364418591) (lf 9482770506747171700960)) (node (node (lf 127005338427555) (lf 16107044936) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744825) (lf 62129454227497) (lf 3375413)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 8560118009301034107016) (lf 139652607492186) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530236715075) (lf 1117020816129425576)) (node (node (lf 1187977) (lf 3416479) (lf 1187977) (lf 1187977)) (lf 35737416622121) (lf 14027448523) (lf 69826572574767)) (node (node (lf 120409073885339) (lf 16107233392) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119913) (lf 122610379350171) (lf 16712016057)) (node (node (lf 123708011454617) (lf 138549740404776) (lf 123708011454617) (lf 123708011454617)) (lf 139100905971885) (lf 6510338081) (lf 3244301))) (node (node (node (lf 1351813) (lf 3440987) (lf 1351813) (lf 1351813)) (node (lf 837765199746654370) (lf 16644882552) (lf 837765199746654370) (lf 837765199746654370)) (lf 4899528773) (lf 130857723322538)) (node (node (lf 84672462880915) (lf 12080021509) (lf 84672462880915) (lf 84672462880915)) (lf 132503030833321) (lf 101553310987325458780586000) (lf 140203773485263)) (node (node (lf 6241394717) (lf 1187912) (lf 6241394717) (lf 6241394717)) (lf 1116998273120764056) (lf 12839492374438441746460) (lf 2089087)) (node (node (lf 1351717) (lf 12482838586) (lf 1351717) (lf 1351717)) (lf 69823350956063) (lf 6778806307) (lf 3293461))) (node (node (node (lf 368669) (lf 3539301) (lf 368669) (lf 368669)) (lf 12684992683) (lf 129207314784459) (lf 62129722662957)) (node (node (lf 1677910035) (lf 1884293) (lf 1677910035) (lf 1677910035)) (lf 11363464596172608782372) (lf 1802388) (lf 132507192107217)) (node (node (lf 2214846491) (lf 16644186232) (lf 2214846491) (lf 2214846491)) (lf 104466155389082) (lf 16980353181) (lf 141304358904001)) (node (node (lf 6641602578041397330052) (lf 15436611648) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9371810785588751483038) (lf 130307497435301) (lf 3309863))) (node (node (node (lf 647215) (lf 3391859) (lf 647215) (lf 647215)) (lf 7449468971) (lf 14832738507) (lf 139104396091621)) (node (node (lf 101715631349909) (lf 12483354682) (lf 101715631349909) (lf 101715631349909)) (lf 1396149972701069334) (lf 8120885273) (lf 9445818463007429755056)) (node (node (lf 12819095703) (lf 131951596797976) (lf 12819095703) (lf 12819095703)) (lf 95507501207548606221221916) (lf 140202833862875) (lf 9482770504547611443392)) (node (node (lf 1035923583015338118) (lf 119861129461846) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 7121298999747529801888) (lf 66528037642313) (lf 3522869)))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 1335431) (lf 1335431)) (node (lf 58827831861283) (lf 131956428636256) (lf 58827831861283) (lf 58827831861283)) (lf 13758931139) (lf 61030211084331)) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (lf 62126769446953) (lf 13893198023) (lf 13503584176538449985582)) (node (node (lf 120409073868947) (lf 16912539772) (lf 120409073868947) (lf 120409073868947)) (lf 66524279021593) (lf 999920078253801626) (lf 68726792364093)) (node (node (lf 1335331) (lf 12080185396) (lf 1335331) (lf 1335331)) (lf 9298023808194401697948) (lf 141302345490641) (lf 3162383))) (node (node (node (lf 319495) (lf 3318163) (lf 319495) (lf 319495)) (node (lf 3288703019) (lf 136355146301546) (lf 3288703019) (lf 3288703019)) (lf 7047094345) (lf 1941613)) (node (node (lf 29139004497941) (lf 12885991488) (lf 29139004497941) (lf 29139004497941)) (lf 8855234388183685070992) (lf 1008921229322190992) (lf 9372026984762097385646)) (node (node (lf 10805813403) (lf 14630920282) (lf 10805813403) (lf 10805813403)) (lf 33539064487979) (lf 123709890977949) (lf 210015244501054)) (node (node (lf 55528894308389) (lf 125356808634426) (lf 55528894308389) (lf 55528894308389)) (lf 8523341871) (lf 1876069) (lf 3195163))) (node (node (node (lf 1417361) (lf 3309933) (lf 1417361) (lf 1417361)) (lf 15906250925) (lf 981897982156300482) (lf 68726792429613)) (node (node (lf 84023517438318590189256710) (lf 16643981317) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11363464596172608667668) (lf 1761367) (lf 132507191877809)) (node (node (lf 2080595991) (lf 17046839422) (lf 2080595991) (lf 2080595991)) (lf 33539064504365) (lf 69825498701915) (lf 141304224751809)) (node (node (lf 8412526040113757855876) (lf 138551351017536) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 11806208975238779568176) (lf 127558718357668) (lf 3195179))) (node (node (node (lf 1695889) (lf 3252619) (lf 1695889) (lf 1695889)) (lf 11879702699) (lf 15906513101) (lf 139104396091565)) (node (node (lf 828750302635278472) (lf 1105992) (lf 828750302635278472) (lf 828750302635278472)) (lf 3825639449) (lf 8120770585) (lf 203416228479026)) (node (node (lf 1318945) (lf 98967321215016) (lf 1318945) (lf 1318945)) (lf 106115557187741) (lf 140202833862863) (lf 3219847)) (node (node (lf 89464347826477860678582308) (lf 128657222615126) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9445602264933327044768) (lf 132506789404901) (lf 3359035)))) (node (node (node (node (lf 1597603) (lf 3178833) (lf 1597603) (lf 1597603)) (node (lf 129204361732267) (lf 15436906596) (lf 129204361732267) (lf 129204361732267)) (lf 1026932878448541828) (lf 13355938164705535475786)) (node (node (lf 5570207763) (lf 3441023) (lf 5570207763) (lf 5570207763)) (lf 91882494649641645356941328) (lf 16040845519) (lf 132507192090799)) (node (node (lf 981886983818403986) (lf 11274616849) (lf 981886983818403986) (lf 981886983818403986)) (lf 101716973658265) (lf 1810525) (lf 1711436585126035516)) (node (node (lf 2886000675) (lf 125356405981236) (lf 2886000675) (lf 2886000675)) (lf 1564735) (lf 1153045214564942032) (lf 3293455))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 3288703013) (lf 138554572243056) (lf 3288703013) (lf 3288703013)) (lf 58829979639883) (lf 62129722712109)) (node (node (lf 10537312403) (lf 14362386518) (lf 10537312403) (lf 10537312403)) (lf 3557187603) (lf 5839151171) (lf 62129856946257)) (node (node (lf 10805813397) (lf 15302008932) (lf 10805813397) (lf 10805813397)) (lf 11584834533905444192282) (lf 139103053766861) (lf 17249067231)) (node (node (lf 99517145063587) (lf 136351925076026) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405471) (lf 13134568226422340206660) (lf 3277089))) (node (node (node (lf 1679533) (lf 3309935) (lf 1679533) (lf 1679533)) (lf 8707709976289488486564) (lf 6241755211) (lf 139104396091627)) (node (node (lf 711652314142883974) (lf 17046683653) (lf 711652314142883974) (lf 711652314142883974)) (lf 103366442524820) (lf 14967038151) (lf 141303419314385)) (node (node (lf 6375596055) (lf 105563317338136) (lf 6375596055) (lf 6375596055)) (lf 68723570860061) (lf 69825364451415) (lf 141303956250849)) (node (node (lf 10846892702916925472774) (lf 15033172040) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 106115691421881) (lf 1071984270166769830) (lf 3178801))) (node (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 1695823) (lf 9298240007368016167084)) (node (node (lf 50031738740763) (lf 15033171975) (lf 50031738740763) (lf 50031738740763)) (lf 8120705081) (lf 51133398278171) (lf 2089191)) (node (node (lf 87045020344130017658339344) (lf 117659019165736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139100906021045) (lf 122610245099679) (lf 3326211)) (node (node (lf 128104984289447) (lf 139652339056726) (lf 128104984289447) (lf 128104984289447)) (lf 5570601027) (lf 132506789404841) (lf 3277117))))) (node (node (node (node (node (lf 286727) (lf 3408193) (lf 286727) (lf 286727)) (node (lf 8560118009301034123428) (lf 131956025983066) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624729795) (lf 136905372803241)) (node (node (lf 270353) (lf 3219847) (lf 270353) (lf 270353)) (lf 16040583343) (lf 7449731143) (lf 1957999)) (node (node (lf 120407194837147) (lf 1884295) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542169) (lf 12765561280206010400794) (lf 206716307046456)) (node (node (lf 106113677893785) (lf 128654135607336) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472885) (lf 9371950412022486253726) (lf 3383707))) (node (node (node (lf 565253) (lf 3424599) (lf 565253) (lf 565253)) (node (lf 129204361715875) (lf 139653278580836) (lf 129204361715875) (lf 129204361715875)) (lf 963883583311200390) (lf 130307900137643)) (node (node (lf 10134659219) (lf 10201636888) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 62127843418185) (lf 140203907735727)) (node (node (lf 6241361947) (lf 12885426193) (lf 6241361947) (lf 6241361947)) (lf 136902151184537) (lf 68725987057741) (lf 140754468700348)) (node (node (lf 11476967587) (lf 138550545711156) (lf 11476967587) (lf 11476967587)) (lf 4362592287) (lf 1153045214430625952) (lf 3195157))) (node (node (node (lf 237585) (lf 3391845) (lf 237585) (lf 237585)) (lf 7315365933) (lf 129206509478091) (lf 68726792478765)) (node (node (lf 12147990677) (lf 15301640197) (lf 12147990677) (lf 12147990677)) (lf 33538661834789) (lf 14832672917) (lf 13577312605488242360368)) (node (node (lf 14832607389) (lf 16107044881) (lf 14832607389) (lf 14832607389)) (lf 104466222637210) (lf 139103322218701) (lf 141304359002337)) (node (node (lf 125905692598437) (lf 119859653066816) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866527) (lf 130307766132933) (lf 3162407))) (node (node (node (lf 253959) (lf 3457393) (lf 253959) (lf 253959)) (lf 7449485359) (lf 7315628109) (lf 130307900350637)) (node (node (lf 3825410069) (lf 11274616839) (lf 3825410069) (lf 3825410069)) (lf 1396149973103820838) (lf 6510272537) (lf 8892402629997261095088)) (node (node (lf 10671579287) (lf 125354526933016) (lf 10671579287) (lf 10671579287)) (lf 68723839311901) (lf 105784551419033653416149022) (lf 9482770506747171700928)) (node (node (lf 783718705347707014) (lf 16643981384) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197744817) (lf 66527500738633) (lf 3391797)))) (node (node (node (node (lf 548899) (lf 3227973) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 125359358771296) (lf 1400875) (lf 1400875)) (lf 55530505150531) (lf 1117024664621465768)) (node (node (lf 1319057) (lf 3441021) (lf 1319057) (lf 1319057)) (lf 62125695688745) (lf 14027448519) (lf 69826438324303)) (node (node (lf 102815008776339) (lf 16643981319) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 121510733373595) (lf 141303956185273)) (node (node (lf 7084274890716363292816) (lf 139649252048936) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100905971869) (lf 53332555735073) (lf 3260685))) (node (node (node (lf 1613957) (lf 3178845) (lf 1613957) (lf 1613957)) (node (lf 1053937981860438178) (lf 16913318012) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5436416071) (lf 1071986469458493610)) (node (node (lf 1220629) (lf 12080685108) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 101553901283135817486237712) (lf 140203773485231)) (node (node (lf 4093878293) (lf 14362001425) (lf 4093878293) (lf 4093878293)) (lf 1116994424494424216) (lf 15101305051) (lf 69826438225983)) (node (node (lf 29139809902627) (lf 117660227125306) (lf 29139809902627) (lf 29139809902627)) (lf 8523341883) (lf 7181459523) (lf 3211543))) (node (node (node (lf 630813) (lf 3359083) (lf 630813) (lf 630813)) (lf 15906218155) (lf 129206509461699) (lf 68727060930637)) (node (node (lf 5838675991) (lf 15704563818) (lf 5838675991) (lf 5838675991)) (lf 11363464596172608782356) (lf 1605780) (lf 141303419363561)) (node (node (lf 2214846487) (lf 16912449553) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 9298167940976811278492) (lf 141304358772929)) (node (node (lf 8412490009117514285188) (lf 128655746220096) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1144019871287591070) (lf 129757943210180) (lf 3408169))) (node (node (node (lf 9961593105864873607174) (lf 3424627) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 15906480331) (lf 132507057823949)) (node (node (lf 720660063086346376) (lf 12885426183) (lf 720660063086346376) (lf 720660063086346376)) (lf 1515577) (lf 8120967241) (lf 811091)) (node (node (lf 14966579351) (lf 136349643374616) (lf 14966579351) (lf 14966579351)) (lf 95509714830349899919622172) (lf 123710025195679) (lf 3162371)) (node (node (lf 1384489) (lf 123159664394326) (lf 1384489) (lf 1384489)) (lf 9445602264933595545776) (lf 66528037642281) (lf 3359031)))) (node (node (node (node (lf 1597575) (lf 3195211) (lf 1597575) (lf 1597575)) (node (lf 10994520702001000833058) (lf 136354475212896) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840311491) (lf 59930565173291)) (node (node (lf 1543675923) (lf 3359103) (lf 1543675923) (lf 1543675923)) (lf 91880723694654925561987088) (lf 14966972619) (lf 132507192090855)) (node (node (lf 837756402579759250) (lf 17046683655) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288703145) (lf 122060556427418) (lf 208915598770268)) (node (node (lf 2617548835) (lf 117659824472116) (lf 2617548835) (lf 2617548835)) (lf 9298023808194401632412) (lf 123710025113761) (lf 3211535))) (node (node (node (lf 581639) (lf 3342687) (lf 581639) (lf 581639)) (node (lf 3020251173) (lf 138554169589866) (lf 3020251173) (lf 3020251173)) (lf 1663051) (lf 62129722712165)) (node (node (lf 10182728842672787832836) (lf 589829) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 434227) (lf 1080978823360118928) (lf 9372022478413690945710)) (node (node (lf 10537361557) (lf 15033171985) (lf 10537361557) (lf 10537361557)) (lf 11584834534455804051498) (lf 14832853197) (lf 1720444884026638398)) (node (node (lf 55528894341157) (lf 15436562490) (lf 55528894341157) (lf 55528894341157)) (lf 8523341855) (lf 59930430972003) (lf 3244315))) (node (node (node (lf 1679505) (lf 3342701) (lf 1679505) (lf 1679505)) (lf 12684992677) (lf 1053955576194228418) (lf 110016382146554406048989228)) (node (node (lf 87421443301523) (lf 16644087928) (lf 87421443301523) (lf 87421443301523)) (lf 103916265447573) (lf 6376054807) (lf 141303419347177)) (node (node (lf 4228112411) (lf 92369177608216) (lf 4228112411) (lf 4228112411)) (lf 33539064504349) (lf 69825498701911) (lf 141304224686305)) (node (node (lf 1368103) (lf 139650862661696) (lf 1368103) (lf 1368103)) (lf 11806208975238779568160) (lf 129757741613220) (lf 3244331))) (node (node (node (lf 1302663) (lf 3375481) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 14832738501) (lf 139104127590605)) (node (node (lf 828750302635262088) (lf 14362001415) (lf 828750302635262088) (lf 828750302635262088)) (lf 8120639541) (lf 1794139) (lf 2089209)) (node (node (lf 53330676293663) (lf 102265856147496) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472891) (lf 140202833862815) (lf 3227907)) (node (node (lf 89464347826474012186542088) (lf 131955757547606) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9445602263833815416992) (lf 136904835916005) (lf 3391803)))) (node (node (node (node (lf 873787397950718084) (lf 3211601) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102815948431523) (lf 128658162139236) (lf 102815948431523) (lf 102815948431523)) (lf 47833655337027) (lf 13355938164705535475754)) (node (node (lf 1812127763) (lf 3473791) (lf 1812127763) (lf 1812127763)) (lf 97318524526761) (lf 8781650092566125297862) (lf 140203907735783)) (node (node (lf 1286173) (lf 11275477032) (lf 1286173) (lf 1286173)) (lf 136901614280873) (lf 68725987057755) (lf 141304224653533)) (node (node (lf 3422871587) (lf 15436513332) (lf 3422871587) (lf 3422871587)) (lf 4362592315) (lf 1013431976714698912) (lf 3326223))) (node (node (node (lf 1630343) (lf 3162467) (lf 1630343) (lf 1630343)) (node (lf 4094042157) (lf 139654083887216) (lf 4094042157) (lf 4094042157)) (lf 58829979607107) (lf 68726792478821)) (node (node (lf 12147925139) (lf 14630469637) (lf 12147925139) (lf 12147925139)) (lf 483379) (lf 5839151123) (lf 62129856946225)) (node (node (lf 12684894365) (lf 1884177) (lf 12684894365) (lf 12684894365)) (lf 105016045559963) (lf 139103053766813) (lf 17114718399)) (node (node (lf 125905424130211) (lf 138550948364346) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117051) (lf 13134568226422340206628) (lf 3293473))) (node (node (node (lf 918828892453732484) (lf 3342703) (lf 918828892453732484) (lf 918828892453732484)) (lf 1433647) (lf 7315497035) (lf 132507057873101)) (node (node (lf 963857191810515078) (lf 17046741118) (lf 963857191810515078) (lf 963857191810515078)) (lf 101167217803412) (lf 14967038103) (lf 141303419314353)) (node (node (lf 6375858207) (lf 10201137176) (lf 6375858207) (lf 6375858207)) (lf 35738221977645) (lf 69825364451407) (lf 141303956250817)) (node (node (lf 96218610196643) (lf 15301640264) (lf 96218610196643) (lf 96218610196643)) (lf 141300197744829) (lf 1908841) (lf 3211569))) (node (node (node (lf 1695903) (lf 3473785) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 6376005711) (lf 8855504637150434525356)) (node (node (lf 50031738707987) (lf 15033491552) (lf 50031738707987) (lf 50031738707987)) (lf 3825541145) (lf 52232909905947) (lf 2089175)) (node (node (lf 87046200935750735069642768) (lf 119858042454056) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100906021037) (lf 140202699612367) (lf 3350935)) (node (node (lf 128104984289445) (lf 123159932829786) (lf 128104984289445) (lf 128104984289445)) (lf 5033746499) (lf 136904835915945) (lf 3309885))))) (node (node (node (node (node (lf 548871) (lf 3440961) (lf 548871) (lf 548871)) (node (lf 8560081976655523119240) (lf 136354072559706) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 111063963566275) (lf 1117024664621465828)) (node (node (lf 401425) (lf 3375485) (lf 401425) (lf 401425)) (lf 8781505959783715651750) (lf 7449862223) (lf 69826572574827)) (node (node (lf 102814874558611) (lf 15704580202) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023605) (lf 12765570287405265141786) (lf 17249018089)) (node (node (lf 123705863938201) (lf 131952670539816) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472877) (lf 1843297) (lf 3178765))) (node (node (node (lf 1122437) (lf 3359067) (lf 1122437) (lf 1122437)) (node (lf 129205167055019) (lf 15705358442) (lf 129205167055019) (lf 129205167055019)) (lf 1035941177349128326) (lf 131407411765419)) (node (node (lf 10403094675) (lf 11274616837) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 62128917192781) (lf 131407411994831)) (node (node (lf 2214830101) (lf 12886089792) (lf 2214830101) (lf 2214830101)) (lf 136901614182553) (lf 68725987057693) (lf 139104060407996)) (node (node (lf 11476983971) (lf 139650057355316) (lf 11476983971) (lf 11476983971)) (lf 8523358271) (lf 7181475939) (lf 3227925))) (node (node (node (lf 368657) (lf 3424613) (lf 368657) (lf 368657)) (lf 11879686315) (lf 120410282221763) (lf 68727060930661)) (node (node (lf 6641530511650192507012) (lf 15301910628) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538930286629) (lf 1802436) (lf 13577312604388730732592)) (node (node (lf 8117414157133615939732) (lf 16107315312) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844155546) (lf 139103322218653) (lf 141304359002305)) (node (node (lf 125906229469349) (lf 123158187999296) (lf 125906229469349) (lf 125906229469349)) (lf 1144019871287689390) (lf 130307766132901) (lf 3211559))) (node (node (node (lf 385055) (lf 3482023) (lf 385055) (lf 385055)) (lf 3154468903) (lf 14027432139) (lf 139104127639757)) (node (node (lf 88520954929301) (lf 11275395112) (lf 88520954929301) (lf 88520954929301)) (lf 1396149973103820822) (lf 8120885321) (lf 9445818464107209818288)) (node (node (lf 12819095707) (lf 15436283928) (lf 12819095707) (lf 12819095707)) (lf 68723570810925) (lf 123710025195735) (lf 9482770506747171569856)) (node (node (lf 1035920284480454790) (lf 16912449608) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 141300197744801) (lf 66527500738601) (lf 3424565)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342661) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 58827831877675) (lf 15436873824) (lf 58827831877675) (lf 58827831877675)) (lf 55530505183301) (lf 1117024664621449384)) (node (node (lf 1450129) (lf 3473789) (lf 1450129) (lf 1450129)) (lf 62126769446959) (lf 14966989007) (lf 69826438324271)) (node (node (lf 120407194820755) (lf 16644104312) (lf 120407194820755) (lf 120407194820755)) (lf 35737953443865) (lf 122610245001371) (lf 140754200363192)) (node (node (lf 8264866511433774596240) (lf 102266661453876) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 7084401006900703232156) (lf 12986944728738600452128) (lf 3293453))) (node (node (node (lf 73735) (lf 3277149) (lf 73735) (lf 73735)) (node (lf 1053944579064422562) (lf 17047535742) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5436416069) (lf 129758144315562)) (node (node (lf 29138736029715) (lf 12482723845) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607913) (lf 132506252353743) (lf 9372026984762366017742)) (node (node (lf 6241361941) (lf 14362484822) (lf 6241361941) (lf 6241361941)) (lf 1116998273120665752) (lf 123709890977997) (lf 210015244632158)) (node (node (lf 55528894275619) (lf 119859250413626) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705583) (lf 7181459491) (lf 3227927))) (node (node (node (lf 9887797121271134814212) (lf 3391851) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879686309) (lf 129207314800843) (lf 68727060930605)) (node (node (lf 5838659603) (lf 16107044869) (lf 5838659603) (lf 5838659603)) (lf 11363446580124630417428) (lf 14765555860) (lf 132507192074449)) (node (node (lf 4228128799) (lf 16912621692) (lf 4228128799) (lf 4228128799)) (lf 35738222026805) (lf 1826911) (lf 141304224751857)) (node (node (lf 8412526037914533249156) (lf 131954281152576) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1144019321196232862) (lf 129757943210148) (lf 3457321))) (node (node (node (lf 1302673) (lf 3473779) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 14027432133) (lf 132507057823917)) (node (node (lf 828750302635278484) (lf 12886007872) (lf 828750302635278484) (lf 828750302635278484)) (lf 4362543157) (lf 6510157849) (lf 811059)) (node (node (lf 14966841503) (lf 138548666662936) (lf 14966841503) (lf 14966841503)) (lf 106115557187765) (lf 123710025162959) (lf 3187075)) (node (node (lf 26940786663461) (lf 125358687682646) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933595545760) (lf 62129453998121) (lf 3408183)))) (node (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (node (lf 10994736874783114616866) (lf 138553498501216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15369543875) (lf 61030076801099)) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (lf 91882494582086001678942224) (lf 16040714443) (lf 140203907735787)) (node (node (lf 981871590655615122) (lf 17046757502) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703129) (lf 120960977551514) (lf 208915598770236)) (node (node (lf 2885984291) (lf 119858847760436) (lf 2885984291) (lf 2885984291)) (lf 9298010295745849426076) (lf 141302345474257) (lf 3244303))) (node (node (node (lf 1122439) (lf 3375457) (lf 1122439) (lf 1122439)) (node (lf 4094009387) (lf 139653681234026) (lf 4094009387) (lf 4094009387)) (lf 58829979623499) (lf 68727060930667)) (node (node (lf 86321931657363) (lf 1089608) (lf 86321931657363) (lf 86321931657363)) (lf 3959857203) (lf 1080987069898653840) (lf 1974385)) (node (node (lf 12684861595) (lf 15033573472) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051482) (lf 16980353243) (lf 1720444884026638398)) (node (node (lf 88255274378863047984037892) (lf 128655343566906) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 96114251527134608856825886) (lf 59930162520101) (lf 3277083))) (node (node (node (lf 1417373) (lf 3211631) (lf 1417373) (lf 1417373)) (lf 15906218149) (lf 1679437) (lf 110016824881924623630434348)) (node (node (lf 118207768879251) (lf 16912449541) (lf 118207768879251) (lf 118207768879251)) (lf 103915996881045) (lf 52232641470487) (lf 132507057856689)) (node (node (lf 6375596059) (lf 98966247473176) (lf 6375596059) (lf 6375596059)) (lf 68723570860085) (lf 69825498701903) (lf 141304224686273)) (node (node (lf 2751782947) (lf 14362001480) (lf 2751782947) (lf 2751782947)) (lf 11806208975238511067168) (lf 16040927463) (lf 3260715))) (node (node (node (lf 1433735) (lf 3408249) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 15906480325) (lf 139104127590573)) (node (node (lf 1269787) (lf 14362402902) (lf 1269787) (lf 1269787)) (lf 4362543145) (lf 52233044189259) (lf 2040039)) (node (node (lf 53330676293661) (lf 105564391079976) (lf 53330676293661) (lf 53330676293661)) (lf 103916399665325) (lf 122610245099727) (lf 3260675)) (node (node (lf 89464347826477860678565896) (lf 136353804124246) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1597507) (lf 128108608659625) (lf 3440955)))) (node (node (node (node (lf 1089541) (lf 3227987) (lf 1089541) (lf 1089541)) (node (lf 129204227498147) (lf 131956697071716) (lf 129204227498147) (lf 129204227498147)) (lf 47834058006599) (lf 13355938164705535279146)) (node (node (lf 5570224147) (lf 3539327) (lf 5570224147) (lf 5570224147)) (lf 106114751783085) (lf 1712209) (lf 132507192058063)) (node (node (lf 2214830107) (lf 12080783412) (lf 2214830107) (lf 2214830107)) (lf 136901614280857) (lf 53332555816989) (lf 141304224522429)) (node (node (lf 6644097059) (lf 128654940913716) (lf 6644097059) (lf 6644097059)) (lf 35738356244511) (lf 1153045214564941984) (lf 3391763))) (node (node (node (lf 40134926082057) (lf 3260771) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315267629) (lf 138555109113976) (lf 7315267629) (lf 7315267629)) (lf 12175256455500821782594) (lf 59930565189709)) (node (node (lf 99516339658901) (lf 14630821978) (lf 99516339658901) (lf 99516339658901)) (lf 417827) (lf 6107586627) (lf 13577312605488510992464)) (node (node (lf 14832378013) (lf 1884305) (lf 14832378013) (lf 14832378013)) (lf 103916399583387) (lf 15101305037) (lf 17114587327)) (node (node (lf 125905692565667) (lf 139650460008506) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117039) (lf 13134550210374361710628) (lf 3178789))) (node (node (node (lf 253969) (lf 3375473) (lf 253969) (lf 253969)) (lf 3288719403) (lf 6241787981) (lf 132507057873069)) (node (node (lf 1253401) (lf 1105937) (lf 1253401) (lf 1253401)) (lf 103366241058964) (lf 122060220711062) (lf 132506789224625)) (node (node (lf 10805829787) (lf 117657945423896) (lf 10805829787) (lf 10805829787)) (lf 35738221977629) (lf 69825364451359) (lf 141303956119745)) (node (node (lf 127004935774371) (lf 1884232) (lf 127004935774371) (lf 127004935774371)) (lf 106115691389105) (lf 66528037642341) (lf 3244337))) (node (node (node (lf 1695919) (lf 3506553) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 7449747535) (lf 9298240007368015970476)) (node (node (lf 10404224882845128286226) (lf 15301640199) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8120639529) (lf 12765570287955625001034) (lf 1892567)) (node (node (lf 106113677910169) (lf 123156577386536) (lf 106113677910169) (lf 106113677910169)) (lf 139100906021021) (lf 140202699612319) (lf 3449251)) (node (node (lf 128104447385737) (lf 125358956118106) (lf 128104447385737) (lf 128104447385737)) (lf 6644392003) (lf 136905372803301) (lf 3162431))))))
set_option maxRecDepth 524288 in
private def p2474032 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x101a5eac1c710692f4e3608bd18e2e2f3e444886095c30d2c1a1813714e919ee3378ae08cf319e402d867a979b16f42e185a908212f2e15e83ad066d2f2602c80570cf92f1e29b8725079314542888259026e11ac02e43c7879201ec1e34bc5876a2f0e2b187329783248c5314bbf92fe284c50c89b105260e841e94499884a123424c86e4977b2a041654bbb8a96152402e4bb98a8a151c02e4bb780b2016c1c74bb5936e0d444e6486b90d61bca5d9c1bd0b9d2b5e01d8ad6976300a401684cc975f169c513479391061e4a5d6c40308a92eae014814115a52ea6014802d099d2e9e15b82ca972f18f438a4a5985261b1a038cb6f00e214b45cb48478b7629644234ba590f6211a5b7cb6f125d2e8e44687f105cd2e860e385d4973f1a143154b9d86420faa5c4caa30e5d2e0e5cd87329697023c0468b4a96771f3c559870480e32dbc0388b8912a5253e17d870480e324bc5bf8091011a014402a8b3b0a9a168c03889270ebe2e0a038c92f1266156c39584b91676253c28d8af51132222c414850101ee0f440384b9b95461c1259dc92b16762e6c2a08936973713b44a54b998d0e248c5b0486590ce21925cbc93709c224aa218c43103ed2e560e385f70ba52e4e1d08730972318d45c7c5a70b792e362fb85cc8f2f1e5c036483b8be6173241cc83b10712e2e31b871496af00640898b5697131bec49f4b878c66173a5c2c3570e312dfe5b7892f16fe2e0e4a58b8189ce24aa5bfc6f516de01cc03785830a5a16123b7ca530c8e1dba491c6bf112b225444b885e8f0b1acc314407192a601c40378927079a2bd444a8785110e1c641a6835112452df657f871896f71c545bccaff0e5d2dde3b7870496eb0ad41654b73817a0b7a5b8c32901860cba5b7c6ff127d2db637c894a96d70e9c57a8b6985ca2d9e44d87f190f61fc2491c34512452d960d982d296c70a4c3604b618d0e1cba574c5a70c6a1a1c57485bc96bf2b7c2de4b5d869a1c9a5adca830b792d66298872496af115428c480987422aba3c1c78310112d562aa872e96a703345a8c2bd05cd295e52b8846969f12a435f4b4d89521b1a5a5c39b075a0fc41ba89229693146c2674b4781860b7a5a2c4bb0ed92d0e066839d05cd2d063aa8728967f18cc3934b3d8c7a1c5a59dc6f7127d2ce63a78720966f1c5c1a682d8966b169c31a85df0b751dc6442877094e329c40364b33856a0b9a598c175074a0f5a597c0b305992cb61a783d496570c1c15b834f059521e62a785148f0f1e1c027476f94b221e23b6c76f0ed92ca61b08718902701b4348879b1066216a1c9c88310250e461c9805707212ade3ab8b27155219c455b4b278e4a1c8c2a58ad2964b1c644438b238f0a22545314add89622b72554c38915512c86239846f0b992c6e58d8b1f8a8a19d43904b1b95762c6a58ec1890a8e167a58dc7210e46151c5544b1988d6114a588cb11162b2c544bc85e313b92c562f785e113012c465888a1e96272c4c33a867716292c5e58986730ce22c5653b805d07121c92589c7210e460e1c53b4b1193c617a44c34b0f93be17a44c14b0d82c205ac1f84a778a7a29da585c38505b52c262a7873295db15bc2cd47eb8fd62bb43824b0783ba0822582c3ad15b12c0e12a805c96031c5457fcaa1110d2bf64698afb8dee232257cc785112a2b6257bc55515eb0e9c399482590f62092411c89710452bce339838b0e452bc60e386010cb2173a56ac47d15a92bbe26282de95db1e0c440483586de0b623cec8350efb01b43be879c95d70d5c19b4ae995be1cba573c401084d2b961bd872695c70dd43924ae18cda017256fcaa110852b7633686ea95a719c45694adb94ae1f9a56cc5550e652b5e140808095ab11fc39747e591161f92422c88b10892b4e339805c8eff1dfc43c47b191061ec2568c54f158d2b3e0b783cc959b1ccc24387308f2b01b408087950f6722143d94acb95461cca564c6890e5d2b1e3c288950e652b1615783f295870b5c2ea4ac1895e1b9a55fc41900b91f3e1a887188f031e043e74abd8826131a55dc67700b92ae63d988850f592ade2a48720956b1c64559c8771113222c4444ab195421f8a557c5530e652ab61678aab8f061faa554c38700b92a9e43b888b0fca0b3a552c731154721d4550c89711292a7e32388c4953b21e443d88629537147438c47c990e61f2254cc3350fe71e143f94a978e8e1c8254ac6610e452a4e3aa872095032a043f247d790b21f5a548c2b706ae0b2a547c0bd09952a161c0805c88d711ac5424a8d8ba6173c23b866f00b92a2e2d386350c392a262d3863d0c35213644b884c950f11b4126805c950b11b43904a83908a2a06445887694bb29740074a7f82060d1253ec34502de145253dc1130a2921263c0884894f303341734a778a76017253ac62b0c620964236805c94e70a040d44a718f2a1e2602787738ee61e223b6c76d001d29be228862e94db003c027876d11061e1a3f6c8970fd929ae2ef85bc94d309341a14a678cd2199c02e4a658afa1442531c3ad0e6129863238a5f86c21c5a52ec06d0ee222143ca4a5b8f2a01b252cc71514af1dfc4464a55880618a2529c5df0e09294606184cc949f29344f684ed13ad293627184e713b5292e17a82fb132129265158a1b0bbe28a2523c9ef09c62832522c029014e04d408a806f00b9) (ReplayFast.packedGroup 6 0x24fe632893f18e31bdc4ce4c6f97aa0af4210493f897200d4270893f090131b644c8bd4927f27a415b8c5d17aa226c40f893f18c71bdc4e5493f927e01c437b8bb118c531ae07e8a6c98d32d844c3493f8dee2ea449f8c6298cf1e9c3c54c658dee28b2631cbaf18c320442a5854914ce2aa43914c5f856e209a62dcc5b01fd204639087250712299a3d7c7af0f2d120637b89828843209c44c40358dee283a007c03509021084007881098bb0e8444b8ab10e65316e3d98a5a98b33164188830712e531664bb830b1321315e17f82f512e5225e1a788968aa3154462b89fd0ab627b262bc5530aaa27aa2a8ca1913f615445054c55857a0b92629ca150a3a281a628c22915c1129e3828a470bce25fc271897a8947129c2518a70989f03141c182da989b0c0417f8954989713142018516989325fc623c4ed12f10c4e189803f03ed31165ea89aa988728942f3898c9883058c0c74c3f8cf6017420c85d4987b09fc14181a8987730343144c3980fe12543188885045530b65ea8c2c986b30d451b863d144930de0b48114986b28dc6148a24986701cc037858298632ebc617c63d0b7530b657a89a8985721644148c298b4e16ea483c907146218f450f4bd5875a1cca58dc49b0d6626be03d8582922f01e403a858291d723ac489c91309da13cc4b1491393b613c44ae48eb942a25b427789e491c723ac471490f8bc617b451040438116010a485c2f705f22552483c6370c8e2872482c8d512960172480c0c1099523f650684f112c923ce066896091d723ac4f684eb12c521ee43d88f30e2923de2668143098d23ce38b8357133214744cb408f811e094c477c2470c5523ae27184f112bd23a6201841311b1228e00b88a291cf2e1438a86471335238e50a89f709ca25b246fc999132a138c4d148d98c52221434148cd8c5622c62ea8883834a220a456c5ed0e0922960d98a90914702f416e82db04aa0732450c4510896142420d84c690f721ec38a4897856e0c0c0d982ca91170e7417b83d2910b18a41268630910709240e5487b936214744d748738eb22c6a00ec8d1003921c645d888290df22cc43d486d91b221ca435c8c310e121a646a886e90cf23744364859919a21aa420c8b710d120fe4568866907b229442c483391962102414c8c7107d2006454883c810322c44194037914620a2013c027006d007e00f88008087009c0214041804e010200ac0150101004e009808080230044040401d92160072441c8f7003921ee477801c90e7244c00e487191fa0072437c90f003921b648b801c90d7241c00e486991e60072433c8e900392166471801c9083241400e483f9202007241ec8e7003920ce475801c9053237c00e407780ee007203ac075003900f601e801c807700ec00e4037806e0072400c8a1003901e603c801c807300e400e404f9002013a007c801001d01b6419806c8ef320cc3bc47bd90661ef23d5c8330f551e6e42c879a8f1b21643c6477b90b21dea3bbc8590eed1e6643987988eeb21cc3ba47c190e61f023d7c8730f5d1e9e43987a6902b221440a47d3910a1f4a3d2c8850f4916c644185b08fff220c3ff47d191061f423e2c8830f89207e43d881e904f222c43540a39116028a410c88b10511fd644587f49033225c40c480b912e209a3fcc80b0ff1122643384888de721c4379481f90da1bca40cc8690de51e8643786f28b6320f42d8479f908216c23cdc83f0b61130e41084c28f33207c261448990321222051c79f01451e463d080a280db1e6c036478d8f3201b2027c791009d1e2e3c5804e8ef71e34027400f8ef6003a3bcc779001d1dde3bb800e8eeb1dd40074499807a126258bc757162d2c763ac8b1c81a700c40694299810e0a6214bc087052d0a6e043829a82f702140bd417d810a05f205ac02101690a5604382948373008c0dc41b7804606da0edc03303b5108601a84208823009420844ab811212aa256c08909592b9e18a8bd4896f00f45734425807a1092214c03d0851109e01e8426808700dc02144b5812212da259c09109650ace04884b4818f00a4063408f811e0aca158c08f05610636046818c808300dc020418f811a063a06dc03901b507a601d81e883cb00ec0f240dd807203720e9c02b03a50646046819083cf00ec0f341eb807607aa20dc02d0835074601581d0839b00ac0e641cf8056073a0e5c02b039504ce0468132975b11a45d6430582f20c141ea4c27889e1442612c75d0c0a1c3a611c18b0b49308624d848f0dd1307e37184910dd5307622786a70c51306e1798a7890a3219c4284c198a9e167260bc2cb0fcf21ec3f34c15838a173a427c88b109d304e10c8286982305a41a24c0f89621682606c65d0cbe0172605ca670e45302611083428f271e4c0364c07849a08b2602c52718070da438c4c0184e209bc1724bff876a2ff62ac8732816702cc1b482cc97f704bc166478f809e20cc3c74bf98c6617525fbc6370e2d2fd637184730dd12fce254892316a92f465e886be97e32d8457f8b8a8ee31dc40074773852a013c3b987dc97df013c208878b101b21cc4064bed84c609841724beb844e0d0a5f4c0ad059911fe23f86c697cf069c1a14be5845a0d0a5f1c8950d812f8628e871497bf2bfc38b4bdd84920d0a5edc22906852f662a7872e97af0dbc1f7413382be04cc0c74407889a)) (q (ReplayFast.packedGroup 6 0x33d419b4d09856e0d5c347826b0d160cd432a87f70fce229254cc2b71531319e63380b49a0f02b41684d0594ae1c5a681ccbf05a1340630a821699ff2e1428d8cfd86ae0adc6604cfb929213b44944cf9974e0d4c536c1ad14d933de20b84c699eb0adc1a982cd0ef6025c3db81008987002400684c299e70adc1ab868b04d6284c50783350bf21fdc3fc87e711262e9c452871703562e1c5064a9986a608e454c87e29973186410b4051842e0ce201ac331006a014448f8cbb13490f2629b87210e4a32e41e44cf1933e1a1c4d04cef8e4a1c8c33b8a7699db1be44ca4ceb8b5616a43b84051806a0cc40288a17126e32ea674ca130d0e2842673c1a70455339640c88430b79020e041808703ed338e132826f03e533863bf87f68b17162c1ea47af85ce30043d780d299bf0d343924cdd8df227ca66dc0f70a2922ce4598ad314ce335266cc6f913e9335e50f8687143933564e68687139d22ee37c88ba99a71be44f74cd18dee28a2667c5ad103d33362aa8ccb8df225ea619ca6702eb087c3154055869e05d41ea4051806a014402a8c32998f058c1f8403b802a004401d4c69859a048419b4c33928628fa3d9c7b30fa6085c19c8bc7812e040258bc65912a52c4e33285d492a717cc2e7494389c6237651680738dfe27e202ac33100aa23744a9898d148214dc18587250e420f241a682590fd62894589866118660e3a02ac537175231a402a830b0606252c4e8893f07922c4c58b854f144228e40d9890f15d1015663485370e4a1c8412c834d17520cc466389430a9e2f1c28a851100aa01cc4a58a450fd6133c49d86611759250e63485370e4a0d343908ba90662332c66687eb199e2c4c330866b12862d844a34ccf8a6e2ea449d8c61162e28745b08a1e8fd706cc2f387eb174d333629b8ba9129624fc58b8b611471332e29b87250e4209641c78141099533260d985c2998f14dc392834d056e3316661889a98d314dc392834d0e422ea415b8331123a26241e48c691136330c62c8cb987122aa423584770a2e32e42674c698a6e2ea448e83c90a9e1ccc1d0897718c22c5c634898499871f9c660c2cd197f02b42654051806a01446324c77913e1e0c44c87f511361f9c15b83a1069e31da028c33100a2254c65d4cbd84d61e521e4c72507921c8263ac09718e9014615b833119761be40284c33826e050428b84cf169712545d640518a6e1c943908259069a0cc4028892f18660e3c28a8b4b01ee2b646598336997714dc392872104b22ea45e38cb70282017423585171973029c61b4cb78a6e132a65ac68714c532ce3fc889e99630c2c1a9c2b706a532be64d8827195b13043ba4b8387420c445c146578cae013c42a4cab8df226225ccc63509522e62654c6ff1305329e62b8ca58e0a2a8e5518bd4994712a434386be994324f44818a70993f17c44ee4c7b8b9e31ec4e34b23964621d264ec6ff1401326e2d684bf104d32665208c979432325627689e898f706ac5954035806a31ec645c6ff141d2e265c4870498f731ec645803499271bfc4ce4c918e5e226c3bf8c8f98ae1c12646c1ab0b9d320e1a78a2b1306320c18381f1965607c41e94c8b8dfe28ac644c4ed13bd321e4c48c7f1471321614983d2990728ac4c1830b0e093206263872908322aa21a9c35318fb06c41654c7b8df200d258cc66116322eec3904b198cee1c8c12a824b0baa18ac3178417092e2c62638c02100460b3a253c5f50bfe31ec2548a28806b129c01a8a0891731e0c44f4035806a28644fd84e113d100d6638803511721bdc4f848b989c2139463e8c6307422b6444d889f0fce1fc43c188b898ff0a4c18183d291730d3c15b8c7b0e1e0bb437b83d3174e22e44c14c7d98f61c3c19286f712cd31ee2fa89de98f30c943874c77859a0cdc18283d5023e025c0a58c75820202d43d387b498bb0eb41734af98bfe173a526ca411432138c4fd4a4785262d32504ca09149e27da504ca09149a2852504c4e309c22792253c4a711bf291c461c777144122e60f782e48eef1bdc50d44a78eee129c31fca17147e138c4fc44a78aa2230c4fb88bb13f625ec45c892f125a23d44ca830b0bce129c0d98c5d056e21dc43a89c3108a1f945508c6105961ccc39789f306aa0d4c1d883af0b4e1a342de8a5b0c7e1e22461c8df0aa20adc4618a0915f2282c45e88f9126222fc4be8933140e06cc62e830b0bce129c4e2887710ea318442287e51542280c2de82cb0e661cbc346863f0c820d54639c3b1075e29c257cc2b70972206443a8af91482129c4c64af995f2138c4c44af9856e12e441388990e660e8440c8875094e27444a588d5127e2d8455b8a38894f0c2c2534a099186154450484e3148128262d38a09123a22a44c4898518c231644bb84a707422be443a4a0998ba282427189d09413169c271893f91aa252c6308a3291870adc2a88a19118624dc4bf89fd142a317425c830b138e129c63088771422169c41347778aa21ddc45d89fb13f225ec45c892f11ea27ac4ca8c5d03660adc4e18c6113e6169c5ea889b0fce1fc440f84c1097e0eb417882e505ce2e9c16781d706aa1db43d180e101691dde49f8a0b117a23e445f897d1266265c5048c5d03660adc4e28c611406169c5ea889b0fce1fc440f84bb097a0eb417882e505ce2e9c16781d7019a0d5405a87770f51) (ReplayFast.packedGroup 6 0xb9416782cd03de0d3459f86c080a714dc00381f10ea613d415b83310d0a31ec029889b1a7a1f9c493895b05e2132c05680c1059a22cc5ae40538a6e2ea4399854f0a22145426584c708d2100c6a280c10172291408a805300fa01d46198bac98f7001c0f8875318c614dc27a8d3d1a861ccc07b8878989717bc4e04c459a9214423cdc6590b9907c63cd898903e20bc450a898918f634a4503479b83e231144bf830b0f36312c655479b861613d43ca83b10f35311662b8c4903e2311444c8889170a147464e4c45988a0eb456c8ca8988b07c46228553193b348463dc3ad18d20eb467d4c45866231120f8c007193a226c3f3877f03e2285c4bf8a1506161c142ee85e70bda2834509866b0eae31ea0f8c1f11aa535363e88216988f17cc33585ce8a3f147c6a649439466169c510430587420d3c18241f1928607c46234d3f8f561f82641c6ff12f507c664e889b0efe227c3c187e7000e0c2c38284e30bda07c437f8a29075a1d5c64189ca83e317b41858d3f075a0d3c0f84d539456279427086ff13ed34f61818c7699f30eb453c4c9d9a7a28545ea8cf912fe285c27a8a4f09a632726a8c4a50c721afa6a7cd450995353607c85009a970adc3f2882105a202d400580fd0882141a69ecd3d17a935260b4851682f705ec6a3c78d0f75351609a80a7018d34fe4e1875713e934f669e8d3e9a870adc1a78305066e35063fa88049a7f15544fb86ff145534f62aa88dd0aaa154c64e8ca9995225ea64ec54f061634fc38285ed075a327415b83310a6e34f45d485150a22131c26587e301ee11a409a87f3066e29141a680530e4e2b4c69d4d3f8a9e0adc19888770fca34f464ecc9d0aa134f629b8ba9098e132c28a8511015a04d40538115080611a4166807d00de0d3422a8a670e4d0d5615b83549a7727d437f8a2897f71984393435586aa2fea69cc4650f1134de52d8d358fa6085a699c21706752cbe15b8355165d324e19c820d0c55001e00389991a62324a11cc3590e2e08e419a4d318df22654697c4e11325317615e8c5c9a5b0e846914c93800e324c44d877f134625cc6968c8e9927001c4d3899919262f52696c5f11325324e2aa8c93132934ae23384b29a470d440bc83d4923f247c0088015002620fa003c007192900d66808a40800f001c01a8d2b05e2001c01a8d231a5725fc4be8d29875a346a691c007006a348c1d68caa9a4f1ccc68ec6f90aa132ae4fe82b706ae34745c28cff0fc61fcc6554d1d910e2a843998cf999161542661c87710ea1fd4655caa1066e13e43994c4b942a32ac50a8c4b06ae2e9c0d681ab056e0b341a98a150fd628344fe83af076224d446088fb066221ec5c2863308ca148c3c4878f14b61f64429855d1a3a330c67c8c9b0caa17b43448b889a3b21dc68e870499871fd46614d23800e00d41d68d1b1a42281c68d8d23110e2a8456c8d258df227aa691cd1b198934862718d1f993a27aa622c4ed188934762ee85ce9a3714742a98b8515fe1cca0a9c153013a040268cc2cd015a345e5c28d158a36132a003c007192b325450c4d018dee28ba64acc95148233d64f486f909c227ea679c15519e9330e04b809b0672209c1348d00800f13d401a800712fe0eb41788795926a230447d82b706ae330c50a8a99111a221c3f387f315420b3419b87310e662b34090809719e6055c3ca4d13859a1f9c3fb4cc3926a230415b83570f362a6444387f315420cdc0ab873295330adc1ab8b850e2e146c2328a99198632f43fb8125066d32f6294877b105d1e6e3cd8c4b911a1dfc625479b86ae1fac49a88c1056e2e1438b851b19861fdc3cd812f059a32ae555888118971c142f889da8f37119415b83570a5220b4418882f0f62013c1a982390c8a1f8c19c81010012002c050879b1031001e27a82b7006a0d5c1d68007197a32ac399889b11321f9c44487f5170a0cdc19a851b01ee083462b89891896344617989549897132c26386f70df2312c05680b90a2a145c4008d1105a1343e0098800995715544bd8c57195532f6453891b056e0d5c6348cbd0e66226c44c87e711121fd45d382cd170a0cdc19a8235032e025c292878b0f1e1dec3e087d90f6e06dc0808b3d00ce085a65ecc6911ca246c15b83570ab2155c687888d110e1f9c3f98aa1059a0cdc19a8731012e32f2003c2f1000d344624a81ab0b0606a403d81e88f33004c434400789ea0adc1ab8c6919f6331444688870fce1fcc5508c71174e0d4c1668337066a2b643988733035a025c135855902021ed43db87a70fae02d410b8619103e1e640038d111a15331615b8357170a146c6848cc50e653426381855515fa34442ac83570e2e2a645c2852518d20adc684877b000600c43db82e702021fbc3fa83369a231be44964c69856e0d5c6344cfb89ea0adc1ab8d1109ea0adc1ab8b850a4a33ec6878733113622643f387f10fea31c419b8cf502a60b9a688c88d110e1f9c3f98aa118e22e9c1a982cd066e0cd456c87310e6606b404b826b0ab204043da87b70f4e1f5c05a82170c32207c3cc80071a1613c44a44d0f8b122e12634cc05111a221c3f387f318d134366028adb0165342e2ab8559056e0d5c684888d110e1f9c3f98aa1059a0cdc19a8731015e32f2684c5570ab20adc1ab8b850e2e149454c87890f1e296c4298d090e62226c44c87e70fea))) (q (q (ReplayFast.packedGroup 6 0x6d40ab8d36870f0d3c15b889b1132227c3f3877f0fea1e0c59582cd14a60cd419b83d5032e08d4090814b01c606dc0be87bd0f8500ce01488a9123a262c3ca8759070e153c01943879312261c4bc85eb194d09be4088547070d07d659a8adf16c100a60148cf3056e2e0a048c8b3199900a613788d1005228fc67d88dc80531e5421d854f005223544a580338a82122458e859f0b36337c263818b018e11bc00c841a80530c2c45688751542024465a8029126500be017803311fe06cc0fa49338616150449d49058112021c36240298052153c5b78488875f0ebc45bc68b0e6112262448b1d079319d455d4091916e153c2ad809109ce156c19883c913b122de27388b68123023404889330a62168221dc795154627942f7843b0bde252c46a8a9514661a1c5b0889d10ca252c46a854119be122431986750cee1afc482849f127f04ec2d244898a82320221dca2103662ba4551893e883f128420f843b091100b65bf802918c100ae54a8661005600b42ea4aa386162a8c4564b7f96fe321a014c029005a15042684b7f811a02445bf85a491a328ec4688ca499bf150426548d191a234ea652ca390616278c2f88ca4870f204460583871771321e04680910b45251e2a0872483ef07dc0fa82610531234646889470662156c6434a95952a0e244394ccb8c6a16ea49dc93b19be1faa49dca1d118e24ec6304c8787922812137c2b70f2a09bc6798b83970633d4665890d129227441d08c86999722b44408783075a33344e089cb09ce332a67accf3056e28e448488cf128a273c4f183a1069e17c4382887710ea1f943fa8aa106a62cac1668337066a2b3439881ad02ae025c090826b00da1e3452d87710fb21edc10b8c9b02012e0e679833117062efc4e888ad10ea2a846164bbf8742333445c8732970728e44e789e30be22e0a137c2b70eb224444a68a3f14762efc4f3830b10ee21d43f287f50fda2a841a98cf509e633ec1d682e718aa298c0eb8acd02b609bc343806d0f5e1f6404e8d3299f7139c4f34cf595462efa679c30b06062742643cc87069e22ce403880510061f9c3fa8aa106a62e9c19b88b3066933361a78c8499971bfc4e14cc58d8a0d3414483ea990f27441a78c86977f28fc51d830b11591e563ca8bbf1a622662187c30f1a5932ae292864d0e2932a6293835b0e3132761ac8c7f8c9e1c5a63dc6ff132931de1ac871682f30c3c0bc83d698eb131c634c403186711a420d4bbf8f2a268c5b5c99909da264a3cac007192907c667a8a1880d702b4267405389e22862003c00703e2014c4bf8b6b142e01ac3ae8795138d2cbe6a3817c8f2b0c0c1d0879506060e841ab82b7165e1cca035c053000e07c45b58a1712fe284c1d682f100d61e563ca84f51a392ea615b851b09f2132c19b80ad1a2524d63f382cc80d70d5c49a88c1056e1ccc44d88990fce22243fa8b850e2e08e419b83350c66193431b8647024a32f43c5878f009e283427d87a70fb2205c40f81a1042e01ac50785f50b9e06ac54883091a9524963c787d906ae0adc4924b6b92fe24d447d82b706621d4c3a789c714260e841a78303177e201c40288030fce1fd45508353174e0cdc19a873311672b3439881ad02ae09ac3ebca5b0d0e34d2029c7d700a607c400383ad1a362dac4c38ba90eba22cc4bb4b6b9a362dac5d4cad919952dae453891b06ae0adc44d88990fce22243fa8b85180a1c5c19b83350472146c29286370c8e1e2c3bd878f0f821edc3ec8b6b0202002404b81b705a12dae03382170996065c6834adb95b62e1255ccadb059923d637f88f4924b2a446798b6a8faf014c1ab81f1056e1f5c55c85530ab20eb449282f118d2331444688870fce1fcc1668c75066d24962a98309198a0adc1848d0d0aa60d5c44688930fce1e0c6258d23124a23b46854ab9875a346c3998899111230ca3ebc1f100a6001c5d485550ab2154c1ab82b70fae0eb41788d0918d2223444387e70fe21fcc16682e7066e025c0698ab902a5312e010802305a11f5e2ac85530eba0d5c15b83091a1a312c1d68d09111a221c3f387f3059a2a441a98337066a02bc0d681010f6e1f5c55087310d161a1c10b4c4b8aaa33625d4c05306ae2f5444d88990fce22245c2851b175130ce1788cc492830834342868b042e1f643c7862b1281128e04484a297530adc26580ad05e20b325b5c339035a085a597c89b11321f9c4448d18948b02b468a405383e2014c6668053000e07c44c5875312ee0e8447288a70e66226c44c889f0fce1e0c1828a4512fa0adc1a783a10fea0cdc07e80f9066a0bbc5b58ba7059a099c0cd8235165d291627a88b385de31da145c6f913e1014e0f8805318ca07c400387530e9e22cc522889b1132227c3f3878305162ea41d0834f18fd2ea63a98c6285171fd415b8a051212233c4e783a1069e0c0c1ea83d3059a2e9c19b833506a605dc1458097035a2cbe05a87a30fa21db464d8216948b07c452283a11a4d291600381f10ea60cc44e285531859249e1d087329167001c0f887531166227c3c1830509de2702459c3090e9e1d4c1d682b70e661cc456685530ab223e449889c5140a0d3c1828d430d16201c3c687e70f6e2cbc16680af0201014e0f88c65075a13d40f882b7000e1d4c3a7853700a61cc444d889d1a7a1f9c3f88865139e312c26580ad05e2) (ReplayFast.packedGroup 6 0x222a5c8c819110d2e3e24a8516970706d45c74b598cca198c02e4b1d81860b6a581c38b071a017257dc7230e42173c0a28b0295db0df41bf8bbb00ba11dc3904ae9997614dc392872106fa0dfc23b805c957f27541ce89be95770d141a5824b07312a8e1a2824b06952a7635f8a9d0e092a66133819b04292a560e385ce950b0d8418181b314052a061d382b51746297a501cba50fce25362de89458dde0b2a4a0c02f0a5a351428a88a10a2d24ee0b1818c90d724dc009801110d524e61b386530e2d20d618b88349267059406d493182ba296a057c0af05760b32492c4cb099a051455f491d989e2a1248dc5e70e091fae18587ea922322243f28cfe920b17c438248f9895e2bb2472c4f309d227da46ec4eb13ad235620484c691a3106441d48cb8aba1cba463c55b13dd22fe25885a49177029406348b38ab601ca408c8770e09068615686e680531e540148031130e0eb40d047d795020b320d0c1a1090312044c44531832e08d410b41a191ca229c48d8357056e161c0d08733075e1cc456687d710ee14c444688870fce1fcc19a833702ae1e5c3e08c5714a60b2c0cb8235036d14c61ab87170d72323a0d0c357056e226c44c87e711121fd45c28717193a0cd419b864d0c8e04943bd878f197a1ea43e184fb103e06840db82cb05a20c342f14199833206da028c4e712f500c6014879500a214c440883ad05e200c23ebc357056e22243fa8b850e2e327445983370c9a049465e403195f600c41a9c6f7127900c61ab82b70b0e22ec3eb888d110e1f9c3f887f315422a441a98335066e0ebc39881ad02ae1a1c10b87d900da00c417348bb8aba2b3457f8a98902314c41d688108c271fdc44d861290230bc44a288cf12120d5c15b85871022223444387e70fe62a8454882cd06a60cd419b8731159a06b4056809702ae09ac3cb806d0eea00bc3ec8a05042e13f46674811928a233c3ebc357170a2ea454c453186ae0adc29883ad0e66226c44c87e711121fd46258b850e2e327419a83370c9a18dc092881105e21f5a408c05f00c2018c37b8ca08faf1f9c15b8357152206b40928c4b0fe21e3c3ec821704ce31522d6c19b03e514c61ab82b70b0e24244678945075a1ccc44d889911121fd45c2871704720cd419b82f1024a11943c788530f161f9c15b88a5152219540d68615195e32f2028c0290f2a14c417883ad0b5a01444a4890d11a60d5c15b88110aba157c459888d110e1f9c3f98aa115220d4c19a83af0e6206b43eb48b38abe15741ab82b7170a327427c85210a460cdc3c487f914b6227c1d748118b5a01441ab82b7140e204444687e711530b34056802e902316b4028894911a6161c54c47e98c8e1afa3bbc02f140d01461ab82b7061617b4456887710fa21d444487e50fea21945508b850e2e327462582cb075e0d54319864d0c6e06b4028833512821cc2028c355056e0d5c625872d120a1e1c49287d109f20142309c3350c261cc22d6ca39061625144678357056e161c1d685ad0fc62aac3f98893066e2e1427c8a988b5b28e41858357056e16b2298c0290a620bc43bb479d8a42148c63947778f3a1dda3dec887101613fa3d9c7f911251e761ab82b70fc62aac3f98aa111262204399872f16c22e1438b8c9d115a1a143448a330c661934469890d129231cc0928c928eef0d5c15b82cd015a0eb439988991112345a2f1c0fd01f202d2298ca3906160d5c15b85310b5b0b3405684cb0a362e144f1888d0be200aa298c30b1556220438280918be2278a015c77f0e0900a6014802b090100b60c5859e805700a415b8795005600b42988911129a28ec4e983a1069e0c0c04845318b5a1d442a783310a62178c37b828a8bc70adc2b185610ab6271447c893107420d3c1818ccd100e201440187e70fea2a845d382cd06a60cdc1d78731035a048452d86870f6516b63a8854f066214c4502855b19b114c6298859f0e421c9409e856584b20e3a016c02d18c91226200841a805f14b4265402d99a20bc43af802d0e0600bc2b2889b174a122466983878bc60e1a2b2c75f0e0600b40178a630d0e12263af8b7f19ba22ec13740838f3a1592017cb7f056e158c2b0855b075a2bf4017889b0fce1fc41738c550062135c06781d903ae207c04185a70b5a24e452e408389121ddc0d9834d174d00be1d6855b0ac2158c15b83af14c61a1c24481b30bc61ddc1a68ba70fd21f8c3c087ed010600bc1738a5b09ae033c67588188eef1ddc5ac8a028eef09bc3928531117d1226463826f143900b63af86f70a9e2c745bf88cb10e500ae014802b005910ee2028493084901c62a38724805b01c4016441f8b3e169424782b280e3318c1818bbe805b273c1d0834f06061ccc44d889f0fce1fc43c18ba707a607bc62a402b80521e546688c6500562c445ea889b174a00b40388777070f06cc5c840718dee289a016c75f005900ae3af8bd516fe1d7c1988cbb0dee0a2c44d8899113a1bdc3f8802b0e060adc5138687075a0bc41738c5515fa277c49e89031402033c06881d903ae326c20f8a5c80571d7c015866100e21c82019cb61144d00a615b87950b0e00a44c5891b11ca26244c3803312ee31641d0834f070e1ccc1d78731159a1a14343898508762604330862b12f208342f5833519c21c1221dc34f056e294c43b87e50fea2cac19a8337035e)) (q (ReplayFast.packedGroup 6 0x124e249840508a537c600d844d045937be037844b00ba14cc08285149b0f05946c346d98b3e1b642ce4ded827606326f5c16f02ce14526f4c2210c5535365508d1498ab1d846bc47c58f8a1efa0cdc8810f0621d43f688770fea22241a882bd0f9e362464e8c55066e0cd423281250c6e1e1c684819b1a99324e28284ff02ae324a6f3c16f0b4134ae2458d2a9bcb22645314de3875a0af417540d581aa01d26f0c71515fe2bd26efc247056137760ef82089bb70eb441388990e6d2de65bc8b969bb301bc228844b0216044c02e8a7300ed375e6c48dd595fe249a6e9caa110161ccc39784ff04e2120c4094c2f8b4e30ba6e8c2bd131d2e465c887149b9f26e432389b29b0f02a408a4d4180de004c00a801110d932863198629120d0a0e141803b80de00ea018c1ed006100a63958028800f0b0c0034c3185f2361a5c1c611186119063208b828d6301bc09a805c8d5f1abc03f86b080631cac0184b5b8c8e2f4a014c2c30051001e395800695030bbc540417b86162d6a042c08502f531f64648ca09873169c6a048d1860631f21fec66d11a1003e1fe800e9263126c61c43138be20c4a044c0891261373637a8d0099cf09ec6734b6f89262dba6a3c1a51a8d24ce05489329b9701bc0098011002a20ca437c06f0026004400a886e9b9302e40554ad780de2b5a01dc013007524ae1d68c5480df01bc4954dc786c22dd61778b749b2b2eb42884b6d91060d0a49bc5d70c5524be2aa8b6080df2db4497806f09c224da063c017018d2db66ca8b6c9b8b155c5644ca38bde328a6e1c357199937061a88ba29b7f030c6dec31b05b936ee1ab87169b730e9c5d84db78eba31e26dac88914bd36ce0d281cc9b63030c2674daf845218aa6d6c40900d52a161b08a851b57223438b4da9909221f43824b51873a2d424a6c8450fca25326d3c2b505d136962d581950b79368e18b8b1c98370ad460d4da18032031a6cfcb7d0e61367631e85a7167a16f41a681ab05b1366e28e8b969b330c4448d464b8c961e1a6cbc65b0e4d2dfe2a98af496df1014213494b8cb61c82037c06f1255246609583d480df2dfc5b7894b0df21c24037892f09d224625f4c4cb056a2fa25c0c2b505992dbe5c08b6e9b2b139c5b74d938a4614843c448e9882e23a2037c6f900dd36466708af49b1f1a2c1d987309b1b070416f4d8b91361cba6c4c3510e2d11f623e84870d7d361e1d38a789b0b0e845654d83847e0f4a6c0c7450e49211e31e85bc8843191c423408d8226145a045c4b908423452037c08d011601bc6bf473587661a2c39a4d7f81ea03cc05280dc9afb030c2654d7b8b7e1bbc1674d79855e1b8a6bbc38914cd35d61bd83429a8318d430d4c3394aa30ca445c39d057a222c6a083349ae708a43174d6f85ba0b640a08d6e9ae30b641bcc37706f201726b7c25900b929ce311825714e62b826b6c22706860a1431548b784c622da6b5c7150e3219341ad87869ad30d141a58145049601726b3c479028a0172656c4bf195935966b0854717722b4c6b1c37d0e45316e28384ff02aa049462d4d618e4a1c841bf8ad29abf299c1c687248b17133c2e582de8b13162c2c487188b17224c3c1858a9abb1cc4566814f04ca296a6adc0250046170a42ac04f10aa19526acc5b71289355e5298a8316692e3e5c78514907b24640098015002220f25d8c2b505de0b92574cbb115d12bb65d88aec923b2ec448e4b0397622c0a1e4cbb107912d665d88b5898172ec46054c619762318257dcbb115f524965d8892499df2ec4677403b976200ea61fcbb1187d2c665d88b1898a32ec46284077976201da48bcbb1122d30ee5d88c3a80eb2ec403a4039976200e203ccbb100f100f65d8803c97772ec45dd467b976219ea5dccbb117712b865d88ae0981b2ec46064b2797622c9a569cbb115a52ade5d88ab690e72ec44394aa997622aa253bcbb114ed2a1e5d88a86951b2ec4546405d9762017253acbb114e9299e5d88a6697df22244138715180a0fec2928bee9aab11dc20d4d538ab61cba6a5c46908a5352609b8114952715045494d47849208aa6a1c13b07e134f609f818e9a770bd415a8bbd977a1c12498c47d126109be5d8826e9a6f066c0ed4d358e8a1c82698c6950bb509be3ac826e9a5b06bc15c82ce95b72b6c5484c638d52318a694c55b16c1349e36585a09a47157c3994d2187de0fac36e87629a37102c2d485be9a2f12bc3704d158ab61cca689c51102a3126c314414f829e05443994d0d87a61c5c44488049a17060c2ce4d0984da34220cec19d032a0b2a684c26107a51f7e3e487de9a0f0dec16f4c7d86ba31f267fc35d059608ec1e94cfb8f8206da67ac7c903b533ce14283cc99c30d841d382b505de226c44f8cdd8fce1fc43c182cb05ca07bc536c36107a50e9615a82ef074a034417341b1836229b2596c2ef073a2cb266cc6870e61334e0b080dc999f1ccc5668082999b2ae438b4cbb8d1a1e4a657c4830a0d329e1da82e702b61cca652c6511992118438a4c93812e03fa63fc36718fd0f6e16e83db05bd1fee1f0859e86d71dec3fd836a873f15fc2884055873e01525fec3b117f904a61eb812907a5321e0f082a3050d32060da835d059531961d98c010e61318e113862a98970e9c1724b5b8bce06cc5ad8704977f16a42d5876c975301f42134ba38526) (ReplayFast.packedGroup 6 0x153c73a81ab149b28bc5268baf1cf32e942df8a1a9ceb17e4302807f1cf1293644d873291c72e94271ca1b08872ebc2df8b83133e06cc4c243df83f63a0c2bb856907be17ec5278a2a87bf2e3c19e87271d0612546b985dd03f6110c2bb8569149a123c24d854f0736138c1ef873311361dfc73a81ab1d1e238c58e8c8e9d2328cc5108c2f147d39d673a870087bf0f8c1ef86e689c71c9c03f801b09c6016c20d4e8f9466288451f89f7142a211c56f8ad895072a0c61a44438036110c53244e385621d9c37341fb80fe138c5c783410dee07ec2e48e8d8c0639da0fdc4e30dee2e3c19e872703f61024741854f0aee12542b48d730bba3a2e7448e7c9b270c746c94e7d9cfa279a744cbaf120e28a4517803311363a1e5d285bb14353a1618e82d89d07006c22185109d03290c4fc8555142d39fe507855513e124be51e89f50aaa284a0bcca2f1396283c4f88983144e259c49788b902f139f64fc84e1142d39ee4f389f909d225ba73cc517068239da5d7cbaf143539de0f481a889c707ec03e84e30b922e3c20c8341067a042c0d4805d0bb2037412d82a90c1939d628b85d9068206a2271c4e30036110e221841a9ce727dc2aa8a1489c72e3c19e8727068207ec1cd84091ae614442bb856909c52cd6399863f95be16ea271c5dd0c0e183c0ef81a9035618fc2718b3510862a845278e72966b241c61a8b350b8628744ee8a0d0d0e2fca739ca3319b22902271c9f51472138c5094e718e4e1c841ba876a9cdf28ec5218a3f146a07d45114b3593ee27bc4fa8b3513e507ee37a81fa9cd7388439341fb9cd617245c7841906820cf408586fb0c1a06a402e81fb04b539b627389929cd71bec3034e69934626844cf899b1496355a733c07700ea01e43cc86ff09ce21c2732c6c10d7e1c5c38a84a5026208f465e4e6388be32f2603c20d09ea00dc00f807900ee301c11688590462016c125868708aa1c9c2888d410a9e18dc39788991112213c30f87170e2a04c422d8cbc907b042c0a0834882cb042c37c85150ace15ec008886b0f32132c06084f11079037614083cc8153059405480dc9cc3016402d839690e7071c18a82e080e31d6403888729c8f004c72348bf8ec222fa72fc46f08ea169272ecb8f175a145a454ccef0a6e290417a86b7069a131c20c8aa913d21dac2f5870510ee1f944544cef8a6e33bc3908661079204dc0a08e5b971e145c5d684ce986730ec6068c329cb30d3438c4e5794a2030c265847517762c0c72ac1c305c131ae07c8c6a9ca70c4464247438e8619c2728c3571b761ecc19b4e4f86ae2fda726c36107a9392e13b86e69c9310d427f4e478022005443347418f821e2a34ec69d0e961d02722c0150022004c4384cdb8f9e0cdc28d8cda9c8737b42d14e4180ba10642634e3f80b204ec159859c9c7b27744f38b3d13c138ee4448be0891b12342124e399bf6132a71bc1c91ade17526f7c56d1bdd38d6190818b01dd32ee3478cba9a731b7436a825a87070e0c1c0805c8f8b1454288810b0896017211fc3611a120f4c1658cff03de076c3e281b682570d84403888d113629b41ea8a5f165208fc6ae812b1a7120d617a82ff05f626744c189cb038e20d2719c37d181136062a08d809c630c0417d895a9277169449d859a8ce32c9c3388e2f8e461c842a48b028ea71d4c6304179852605e26c9c1bb05b135ae39287210ce319c4581433391362264427881f066618723cec87710ea222455083af1b261e7434488ca8f3b0ec464e879d0f2635aa6c9c87515420ebc43b8889193a1ccc566855f0f26296c6c98d6a83370e740cd4225844a004a716c5411a6938ae1e487269c531b6c2cf4e278692059c08b4e25831a1672711c37306e20172710c37f1c3f0df402e4d838e4a1c841bf83c896e30b645b882de9acb1d546b248138e622b344094245848a360a70ec2f7057e075c6254e1b822e01740b3837d1c3308741a14e178172132a70aca1b0bce260a6bbca230bce262a037c06f1aed29ce0378a729acf01bc6b34d6980de35a26b7c06f1add35c60378d709acb01bc6b24d6180de3582137c06f04dd2ba60378ae895db01bc576491d80de2472581c06f16050f2603783c896b301bc5ac4c0b80de302a630c06f18c12bee0378afa924b01bc4924cef80de33ba61fc06f187d2c660378b1898a301bc6284c3b80de30ea009c06f002500460378010802b01bc00a4bbb80de2eea33dc06f0cf52ee60378bb895c301bc5704c0d80de30325d5c06f17552c9e0378b2695a701bc5694ab780de2ada439c06f10e52aa60378aa894ef01bc53b4a8780de2a1a546c06f15190106037804080bb01bc02e4a7580de29d2533c06f14cd384e122836a9c23196c3164e0f80de14e429a805c9c1b04f458e4e0181863802423c5a7108d382e12a81d09c13095c16f479980de00543cc4e0780de2eec33f4e0580de071c54a85d308ee35ba701ca3d074e273a0cdc2fb033511c62cf85a308e20aca0cdc19b0e090de603783789c0301bc58e82dd123a37fe12a87b9828a0e523d2c7a50f7137f60378a670c55349e3648d269a1f01bc00a8d0e81b72f3c35f40a5814a036a608c16f182137ee037853f0a8601726fcc5350a2d37de317862904fe08aa040c06f0026004400a80809beb1e943d64df384fa08aa6afc06f1abe1c82612c3231849)))) (q (q (q (ReplayFast.packedGroup 6 0x1bf437a81651e0314b45044873870621ca77fc6fd14110f861f083e30b4530d60d48076877b051416f41a182ca068477f816f0a120ef477b8a550a27126c00a43e786ae0d444c843dd815601d20ffc9b30f9e27220d0c1650a5a3c0477f816f1bd61be477f854f1e02059429b852d0a360e6c20485dd03fe068450441ff9d5639bc38a888d110e2e945508733186906862ee840907363c040b285371dfe153c296847502de15dc37f8e9105da28ac5d78ecb0796383c262841b0c160054142827d03420f741f38d390356070c0ff80f50a250f2e1e587671c970a147254f0987060b6a783c75d03413c1678184df175a05ac6134f0389be361c28c4f018e7e3bfe0b28ef71dfb006420181fa9def059477ac475083537ce03e8167175a14626f5c583184f01fc1e741fb83f6146213bcbaf0e2a3a1c44641fb8272059c08a416583f609dc6138ef50b923a7c20b8deb08323bdc77e8ef100f221046f985ff0bea0acc359862b0442017438381650b0624fc2654efd9dee3a7c53d87c50a2a01e4110833d0c56096c36885d70d653bde39f8ef69df711a43174ef986f20b7a77acc2704ee31a477a4ef78f8a088439e862a9deb18bc1a08516984f37ac13b8e9f184e0f3a6f9c0111d61309e6f5827703f61cfc74f8515184e045402b8df30c561cf41e74c27984e0042764cec70a293a6649a889a8a273a6444d87330a253a665d2877f0b7e1c1418089648a27289476d8e990b7d0ef6142862884ef07ec1de85c91d9209dc28984171cba3b7c08988411d623bce2fa88329d6301e443484e709da39142b3886a84ef01fc13e8277175a023428b8077067a042c20a8eb09de3004424a808c9ddf21a4438c87109ce210276fca7b1dbe1442727c19d047d385e4dd8a33147e28e472789a29227385c4894eed94823b6c3824ee78d0e3b9a5b9c38316e5247648e82d89ca30adc7284eeb991e3a72772c87710ea22245508733137e3b945214e9d9376290474e898899e333c44d347fb87c61fea774c9bd1486262c01889a49dcf21dc43a888915421cc44df8ee5946e28f472789a69dc70e0c16f4ee198b21c12761c9bb13460adc19b4eb184b60172745ca370c6e28f2565c9ad09d62562289c07d175a144a526c2b7069e0cda1dec1fb073610242ee8deb1d923974089833d02161c9c76f8511149a0ee41de8b35159639e42b486f71b9539e62a784090bba160c48b849b091e104c02e86f70e0e06847454acb8a9e1024504856915952cd62a785771597391c00a8b34949b3b240fd8e5d02263b7c288854f067a1c9c08583411bd60e6c2048eb1079a33cc03f827700ee104c02e825b1dc22b2c37b81ab0bba2932565c1ab0a9e177473c8acb0c1e070c7348eb71d212b2e2a785dd0bf62b2a73cce7914552b2e0d581cf1afa2b2c7618a3e9dc3159c37f8ecb0df21d9c37386069dbf2eb420180789dbb1bfc3034edb85ea269a59acd41105221642d3863d16693b662768a0c9daf132c3fc8e5c9dab1fe40174ed388021092768c9dd13de13a44b24ecf936e26cc4dd8d5713713b3618d82da9d9711bc2594ec99cba059c763c7f909953ade52582ef13a13a4674c8c350e66226c3bf87051d213a5609b8d868ff3029c74a46f38ff21bca665ca23146a332c51d4907920e1c5a61acc3514853ad623786e68887016402d839483f707ec6f580131d6e328474f84429943172475744439d6e07ec6f580130786397419e8727175a14442a783b904ee0a141cd840919421bdc75a8baf0bba110c3028ec71446290c51a8a3b0e6618d431f4ec7920e3b14399889b11322e9444485bb0e2e27241b0899a9d8b28944d38a3d13aa30d452b8a60888728b451787331436226c5d284429d6b1bdc00d87071d66364c3044eb38dce11bc20d4ca19d6e397419e872703f62eb4288854f1bd6004c1e183b904ee0a1400d839b081217746508a2b159635f430385dd1456153c20d846f0dce1d9c2b38ebb0e66226c3bf8ea794961c12565cea71596290a753ce311d523a6443a8ac71869328675b81fb1bd6004c75783c31cba0cf43938bad0a22153c1dc828500360e6c204841b00b611bc75981ab0bba183c75381bb1d6a1ccc7348ca1113622645d288890b86297c4e44eb38356153c1cd85dd0bf63acc0e985670996030c7618ebf147d3b0e7618a8315972b2c7544ec394422904519873315be211a75bc1fb1bd63adc0094ec193ca27dc274896c9d7f279c27389f89d6f3a7c75b4ebd89e225c273ccbaf1d761ccc73c889a9d7727a475cc4e713f53ade03d801709963a5472e4eab920e3aac5114eb5947e288c51a81f514753ace13b82850bf61b9c0e9876707ba368c4754eb18e7e1442757c2811d5b088c0d44eab946a18d451d4ea99c621c12753ca411d4b289451b89d5147a0bec6ab4a8394862894541898d1b322752751c795191e26ea750ce7f0e653a7e142827d0c553a7601889a29d371d843734e9990862124550887d0e661c14520451382de059c2894e978f2a26f274ac13502293a4e3018e8f8f2a26ac4d684e1136134be4ca8d2f13313a0e4f289f709c228520fdc1fb00fa005c5c78115026a132a575c2b715d539d63ca89ab135a13a44ac43df95521c9a0fdc07f03f62e3c1a083df0b9218042f98e7687bf07ec00d839b081217741ef85f9083611a46b98a650a22) (ReplayFast.packedGroup 6 0x1bf439c82b30b4228226cac57f00fa365234bc57f00fa0e7c28a8469175a1a5c6974f319dfe15ac76a85149e5f0d844d44f2d8f32004c0408d4110de007400f803703353cae63888aa9a8705046a14f2980ae0424115c07704553c9e1f683f1064204ca3ebc7d70e09228e45189fa9cf33c942258dd10c56086c73c4f258c5209fc3174ef58d523744315821b1cf2132a6fcca63136507ee77a81fb1bf2181a791cbd513693c864d082f505993c7e4de8a6314853b2603d86b31a5d3726288844f09963b246e48f1d80f61aca78dc10f00e93c663238dba9bf33074634841b09ba18a46fc80590d5205a419e4ef59dea09da78bc1c305b109de13b8e5d12be132a78ac3a713513c4e4df8a43134e3bde1ab83389dcf18ac2658df3089e374473c821b1b953746112862a83f73bd40fd4c3782da02aa0fdc1fb1ba23c3402c805b08d230dc26e4d2f820a043c697805c9ba337440fd4ea38af61c025aac9d513862d544e34e7980ba08ac05d80769be714444af85169ba331a430586950c5130de28b8c37002e37da6e4c5151d921ac40538d2f82ea01d2669c2b51ba107ee0fd8c2f8a6e2b7e13b8e5d196e257e0b487f8914713ac4b841fb89ba07ec29688a292bb257c273895c922726ec5108a33147e18f45ea8adf1851144e7488705126621dc4228512914715a45d6856d1daa145a0fdc4dd03f631a420d805908ea37e461b80a7114617ec4898a2a9147005c02d81cd11d630bc45182df062e110a617c79513762d5e4d584ed136124ce1d689bc8a270eb428940f181ea228c66980f0906f135c4134513936630bc4db44dd98d2106c23a8510894f06cc4d243db854e1b9a19ec011022909de2888ec900fa2eb20fdc6fb18d2106c305805908de11d46fc8a65073e144408a80110d4a0a9439d86e6834307fc38c8b971769009e0fd8417004d05965148687144d009e0d081fb0a26009c0b2851b081214b429b833d1d56177437b82770df239f219ec1a1004e07ec0b28e0f098a14b42898df30036181437a83db079a0dc419e81cf06320b6a19ec1651c1e068401381fb0a2637cc20184010dea14b41ed83cd0df214dc29c801b003239e419e43db8e0e3a8a0fdc0270342059423a834107b63bdc2fa8e0f0dea07ea1edc16508ea009c1a081a107363bdc2e485f50c0614b42628e0f1be63be437a84dd079a0dc41ed86f90a1a34bc1a48a2f043a3a84419889b01561fc40648a0f056a0b9c178897b09c225e21edc39b0bea1c2c3838e0f079a0dc429684b50a360f6c499854f0a160d2412383f502e628bc5638837141e129c2c749338d5e12745ab8013106513760d0802702ca11d477b86f5098a14b426e8ee687b71be421443418bfe106a013c027082e24ca19ec51906820cf412d86df07b532862bb8a0892670594499852d166b3c2c3034513880618bc74f8a55068214640b785129267009c20181a102ca383c5d4802702ca383c262852d0802100c00d8019034211d420485dd1be63bfc6e4860b055632843808e0f06e20ee41cd853714562ebc4998b350a320d0412d81ab143626742df884910fa0bd43824f11974a1dfc2df87051e1f0bd44cd4ca182ca14b429b8df31dfe32826e4c1651a7b14b47854ca18ece3a8c1e64ba9844218ba1edcd3904b6392c36883cf893a0052013c1a102ca11d429684c50a6e383c1e78ba91e1a1d8c77b85c90bee07ec50484dd07b60eec1b882a904b60d0410e81eb004e0c84475402787ea080c69e80e91b92009a26ec1a102ca11d403f8ca100ee044c05584dd16ad3c36300841a975305942968ba90c1a3c2e37f8a089be705bc6f94ee780fe01ec650858316ae01da49bc221126d2ea60b285370a5a0f3c7078231098a068423a851b0736177477b85c90be63be45d48371055a096c1108a2f1456323c43b887511122a8451687310e662b3438a8719133a0da45138ee70ab2283a773c6430d1e31f226dcb6f09b614625d4c1650a6e3bdc2f9852d079e1d9c7518a0907b70f6c5d483cc9d4701fc7658e4a9267383c1b88ef91b4609241a4850b126324cc26f43db879a05ac0b784de879f05941e5c52d1dfd0f1e4fc89a5183625ba0fdce9f044218ac317844f0d6506860b281a10b920f2c74f8f0b03f60f3c301852d098a0f1c37c83db1d1d07ee00d81fb126205bc00a43cf82ca3c2c1e58e9f0a5a3a8c0b783ce9d473c2c1e581a11d3e17240b2839b0bba13141e38c27079e05ac1ed8ea30bee109c26f8a089d471e5475189b1137e21d45508ad9136a1bfc4d64ee596aa26b2749c24b05bd07ee00c845103f537ae3ca89be8e7f14cc02e43cb9d2605bc0b2852d0e7e0f2c37c8dea879705942968a090e7e3b9c0b2852d0a6e383c26281a11d2605bc2a785c908ea146c1cd85dd0aee3b2c1e5860d078e0f3c43982a904fa28ac772825b1dda0d34399889911121c64782c9e71dfb13b450b43cb82de18041e583db1e1d3b9e39f81650a5a3a4c0b786ff1bd51cfe39f8e9382ca3bf474943bd82860ef2749c1a10b9205942968539098a3c2c7888ee70bea0f1c61383db084e3c147494ee78a5a14e47738c27084e3c32613c07d184d3b9e29b852d098a17241cd85dd0bee0f1c1ed87951d4626dc4de89b91dce26fa788cf0b02ca13140d0852d0b9218042f98f0f07b60f1a787c79513693c367828a089e17)) (q (ReplayFast.packedGroup 6 0x1741a18345044208740888edf0ad6219c603801d0be620ca758c01303c6088c756c5d7050d3a3e5c18a5716793a260098ded187a09d43734a839506290272cc899111228b45fb8a289bdb3ab40094de390ce3ab47234dd593be139c4f84d3d8c523c943594b0d97ee22343bf8a2b129e272a4d7c07f135d0c3e1878e7f185902060408c69083611d44a84adf945e39f473f8e8892a337cc265491d8e16225c12a82da861f28b444d889f174a1e0c1878b8314350e46383893a810302041c8870719dd0e7638387208723020430185c9073a0e44262852d112e1be474748978e160b721c8c3910102180c2fa85ff073a28bc4da8873805226723c2cdf31cba2eb426dc07d0ff10e4620c80810b920e4418c891c872302042fa85ff073a0e442218c451dad110e7928d130f090e46040839d0b9217fc2fa841907222eb403e8ed68723113c15986f90e0e1c2c2658d7d05b203141c88395127614541258b1b0c550e7637a808083f7286c4c189cb112e26720c7c9e3142613844fa40e9873a272a040c0810a6e03a469e808081d3110c040847503f617242ee80e90c0213140c78a2a840337543e7418f8a5a063c771879516ad063e28d818f0f2a3a9c4de887711120f9a0c7c51b05be0b741a682ed0e0a21dc4448719145903a65158443010211d428d81fb0b92009c2ee860d0a721314707852d0ec628244a882a910e6063c1a68f050c1a0aa42ee8719111a221c3f8877f15421fcc38288eb05da0fcc7768b5701d2153c79140e981d2137c26d80f7179503a606480e9040607546f1418f84020fb4190818f188201f4586842709bd25464a88ea710ee22241f38a2c92a3254416f8dbd04963aa43bf8ded111a226c3158e590d0a3c7a221c4431dfd0f9e38c83e7131e2ca44d448a987ce3cbc4c744438a5a02021cfc7190e2a2ed431b89b90f9e273a040c39f15be02021cfc1fb073e020439384430be617dc45489bb131228e4758826f070a1e52758ca4113761c9c1a689d105263ac2454c44303f617dc2f9839f01021c842ee88a90ed60f7c23489698bae18a2454c727069a1c843ac8419160625a44544eb19746222c401820d154218ac3428a6292d33164313870511021e0c758896912e93ac6014899112e60e8472948a9937e28f44d382b711513a8e43a888115421e0c5318975137225a64d483a71ca5110e0fd839f010225a43008419088532de4d584e71359110e390872715521dac689844292d31c8439385c90c1a1b34315824b187e050465b430f936e28d450889cd130a0c3c4b44e798dbe0fca4aec54f0b3d23764ae88e511b939ce4d583a1138121c600888708b1316243994ded82ca34be43a8aa11a431cc41d689b492a325445204b738ace14425aacdbb13392a3e31b86c0811f2f5404789b692a3254446d89bf147a3ce4521410f9bda167a040c081021e3b5a313c9b9005226822c4c9b50742272a087c081021d0cf67398a40845726fc52189d51d163622087c07d175a3112047cb61137102060fd80810be610640478d131dce1a6c6e5408f83f610641cf80810be618042e4808f1a5e08aa047c08f00f607a46228627021e14542bd8a0884573a8c28a410f821e06a403a421b96aa2e4c77289b0811f15b428a8d2f02be1b3436785a081030e7c0fd85c90bba08ac69085f7183a10641598589011e020437f85d70b0618ac6e8821b0a2902062c385dd183a0acc2c484f50bae18ac6e8820d16e6334c7758ee91d3a21dc43a8c5711121f943fa8aa11e56086c28a854f067a2f5477a8080867b334c4a889bf134e3c4c1ab8b85024a2a3a10dcf2900ba086c19e4b7396e63b8c062811500ee21047588514811f17740fd85c9073e08ac69085f7183a009c20c82b30b1239e43b185d700f634bc0474e798ada14542eb8d2e8b132dc47758ee91d3a21d455085891e7e153c764458998b21e5449089b1131e26fc4d48f3d06c20e9c2c44d21873e08ac0fd85c9004e177430684191a2639e479b8ed50ec608047638515099604ec02e8c4105520c841f642019a4208041f84ed59e6e3b5479a85149cf33cdc796801109963c9405d8e7900ba189c13c825a9e5b30d47964f41818238e279fc7650b353cde79b87009a27113c689421b84363cee14f825a811f023c1f881630a2930d61128c349d9330b44a88f3c82a3113c0a84d0b934e0c1c4ea43919d921fe2115c39f03f617741c8822b0bee342c20c83831d2b1e545ab8e9c9a17307420c838305663bac74e88751542342c28a854f1e76132a6e4c251072d342e60e8137072e092c31586a91a160cf2115c39f03f6172420c8e951b92282447584cb1e6e15dc05c822a9e77334c1a680ad02820e5c125862b0d0a3cec3978eda9e772e243eb89a69d2b3ccc221c42708852a3e38b871908ca32f432782431a762682221c7010ace3a521c8c44307222a3c79d8f0a9e7b30b446d89bf1e7228f279dc5d70c56092c6a4c05d018a38e2547c39f03f617241c884430e023cdc5478d489e73066c4ea4d499a922e3c1154f2d80ee3cb274ac5151d2a137a79bc07d1d9215ec28a4f358ace1c02799c44f0ad21442115cc35044a092c1154c358c560a0c61a86b29a1715b46854f318a2a145c2be8bac9b2b0cd439cc155020115fe19c833704d2085a1cfcf310afe1a5c6ca807d073e1454234815f1a5e) (ReplayFast.packedGroup 6 0x9c13f805d08de20a400a82a50dce1a14793803a84ff0aac111801504320d0a111c48f09361b9a0fec01d0806311420b854f0ad2159c00a801d0806007c28b810b004e10242ee860b054a074c1a1834d0afa2f740fa8be908de388a0facbdd0afa292c5eb8e9083bb2bd44e641d3843209fc75a805c807728ac5258b88803f31146898f250029007601d808103ea007c00e85110a2a3b7c49b8bad067e1bdc12a807f1d1a137200ec03b073a007201bc9e113e61384508401d80761bd401d801f03ea0d3437b854f0812177400e8037011b2ebc5ee81650e5e226c44c8ba51112241c66540378a9e0d342fa8a29145e00cc72c8a26803b07d404081bb0076007c00e8b4b0a2e0cfc0858c450bfe18142fc834100b611bc1cc81d310de1d74744401d8dea2d2c0ee801c803f07d401d80810376009c393801f1dbe386449b401f8dea2d2c28b810b188a10242ee81fd003a0d0c10e8223002615dc2b486f707ba2b7a00ecb4b011a10242ee84f510b2007c01b886d003a219c343863709c620cc61585fd109221144208801111e21846518e6489c7023477941fd881217742ff86050bf2132c0568983133a286c27181b310960ad41788aac83eb00ec04081f50a1e29ec28885150f8a044419f82550dea11a41a0844f010207f40f18c3483fb11a41a0844f00ee07f4315450f80760e740fa80810bae009c04081bb08d2143c71184cb0697050455d41f58102009c0fa8c090f8907f635985f518d107d6013808117b600ec34b808d0dee20ca0eec08d0bf220ca01dc03b03ea020401381dd069607d401380810076077435281fd004e020434b81dc8d4b35cc28783908697175c23485d70a1e0e441a58221044e01740a08833186e3bc22bcc5790ad6282234bc50f0689175e28b833f0c5d077601d80810f8a088428a81110a22113c0fa8027068629ec12a883318a230f4009403b8d2e175c040802714ca2d2c28b8c4500761cec3938aed067e359436686dd03ba328400941dd83ba0a1a01dc08114ca2d2c62285d7004e00ec1a182231052004a01dc6970e763c34237805b00761a940dd808114ca2d2c28b810b188a153c0fa85d7175e009c20485dd069a0cfc1cc82af17ba15f461f85770026077414386850d9a1cbc44d8f1103563a2261fcbdd14122fa63b08e9b0d0a2e2417683f3031623725eeca25146e3a3c5214a6580761372271c4e31459183e50d8a2d1d1e183a4b4c1650e5d1a962eb803b0102009c79881110d2e1cec6348a6500261a9411181dd054a0a1a39dc03b03ea182a34bc03b03ea181a2beca33147e3a3c510403b8102172401d857d0e4e0df41bf8c3e8afb07d42e485d7007618042be8081004e25a45a58517188a1a5c10e834306e21c045b985771d961d9c7444697821630fa2bec0810d2e25a42be856b0e762c367658e8892d3144449b8bad043a21be03f8e76807702042eb81f50376009c437803b1ce21c9c1be8f35126d00ee2e4860d107e24dc5a58c45007620a46f6403b83ba1c042bb803a926f144428a84690216017241fc5dd043a0d0c1a68371107e292c3828875154228bc0b28bd70e61247e1d389cc90df02042eb85c903ea06ec0138f31022221bc288857d1bda004c0ee860c90df3cc408585dd08d2017410e8343069a0df41b8883f14961c1443b87e517d2267241fca3314722c3451f45d783ea020476f8b4b03fb023441941f583ea07f4634896883fb07d4040802703fa175c62841fd83ea02040fe8bfb06fa0dfc1eec41900b907f60fa808118c61bec2fb8c1d0376009c2ee81fd0a9e20fc234850f068a0d2c125805d06e60504437816d07b921be2a78ef1123e391c6a08d0f1b2221ba41fc08d0c5221a44338685192107f60fa8081126e1f120facbdd010207d426e8c69188a17740dd85fb011a07f420d805b03a6078c414c5770ad22822307ca33143a267c4c281b31a7507f62048869107e20a442c88010b4e06cc1858da90b7d07d65ee8081004e397408881130df607d430784dd03fa3c2a620cb610d0e2f8a0fec1df0ad2004c0f1822303fa3ab20fac4091dbe153c0fa41e39bda078c00941f590d220a400e885903ea219a5eec081037617242f985f71cba106408881130216017437d85d917ba301e10e81a897bb01e476f854f0bba17646f68de310d2007442c8c570d0e2e220bcca2f14522f5c0bc41f983f20a1a253c4a713152f5e1d389ca922f0d845fb439184520d2a0ddc081004e06ec23a84c51c1e0b561bc8bdd1df106ee0dd86f7099602f41c8808103760b5426e86f50df2245c0dd840901022b9416a83911afa009c26584dd0a9e31a437a8d73180e0314620841b00b631142c1807f09361814383870b1d662f5c1584c07975e17745178eab02ca1be4397863f1da10e460dd86f7037600bc05e80c5004e35f404082d518d2106c26e8c4508de15a4419801304460d0c1b7839085ab172420c870b1ae1080e1b78da2837735f447584cb017a03146be8081004e301c10181bb18d2106c26e8c4516e611bc16a88dd10d10b562b48eb100261b74153893a8377009c04082030996301c05e8c690c1e137462285690376399c42041bb8376077c6f642038996301c05e8d7d1d8e31a4305804109ba31145b985691dde06ec009822303ba0a941a182d504053b1e3038c078b0e02f4062841906f2))) (q (q (ReplayFast.packedGroup 6 0x2afa00fc03b0dea00ec00f801d02661be4296803d0a6e14e428d84090bba009c04080190806146408a807d1a7a2ebc73e8a290842237a013c03b003a04cc37c852d007a14dc01384090bba068456f413380760074296803d1c1e131429c801f08ea009c2e48603082e010c25a808102c62a8c089850d02221be4054813303a60644076817882671abc214849d002621ac72284e1108100f601d801f003a11d42ff86f906820064302804318d214b429b8e0f098a14e428d80270812177428c803d0266361c08a807d00f6057c76586b501da3c1c18784dc826704cc16a8a2f143627c451688e303ba22342aa8b97142104ce3ae82ad1c460fc41f68325026500f601d85ff18d2007c28c801d08ea1be430283410a5a14dc70784c50a36009c52a8a6f1e4a2ea434286990da2092c124801502be054416f8e971bd60f9c57f821a807700ec1e5801c807700ec303803b003a14b429b8e0f003e009c20b80810376058c41f8aa3022600f4504403b803a14b429b8e0f098a14e400f84750a36009c2ee829d007612240e784030a323c0c5d4860b0222079c0fe81c31df107f65158ea710ee2224516871503ea18f476c89de83eb27842768a1083cf0aac7118f2706861b6c3668219079d073e14e801f003a11d401d85371c1e009c20485dd010206ec7868d690226143401e8ba9043a0d0c1a6860e80770a7400e852d0a6e383c00f8475004e172430084170102073c28c8113022200f410e81a9007607a43b3807f161900f601e803909bd073e2868d688343383c0b1c2211c1e18bc2868aa280770ab4711825a803f007c37c801f0dea007429b801f0dee00ea0a8c3f10e1a0faa01dc151003a383c0b1803b0a9e146c58d81a11cfa28bc01b816516f2237a0d0c01d0a12295431682210101058e00e850b004e105c7078aa301010546296801c8077007c37a86f9003a007c2ff84750a5a14dc70784c50682006c30285f90a16153c01384090bba26bc01d8d69045e24740fe81cf0f2a0ab412d8e97069a07d201dc01d003e11d42968e0f098a1814021834114de054411082490b0605b40b180ed112e39d200fc01f003a105c2968b3503ce007429685371c1e131400f84170076153c23a851b08120a7437e82a10bba3264489851305da06842fd82ff1891068630581c305c20d341c18589113222240d08efd1c790a862a784090bba326448985130dfe0bd44ce429d9e0200720f3c01d0a1611d40138d688077007c00e85091e4a02340f38a08803f00742858475004e35a4040401d803a100c01d839d0a22007c271801c84ef2ebc74341e78aee15ec00a408d8ad215b400a401f80761bd4046801d080631140f3801f007609dc2018c45002a15dc20485dd082e1bdc56f427780fe1be42c1408d803a100c6228569002a007c013803b0dea145c08581e70a9e02320fcc2771852267a046c4090bba105c209805d054217f414e86af03f20d3404642a18dee182213bcc29199226120e9ce2303a60172123c2a707e1079e00e8403003e079c13b41fd89ba28b4471889b0b1107d64db8e8f1365079e01d8b39003a100c28b810b0826017401d8c450dea007c0f385f9004e102437c81f5145e1cac2fc86050bfe153c2ee858303ba0de438381fc83bb286c51688e3113607741b7824683eb01743ae8e23055a1c2c1f641e780761d6c390801d03ce100c4a841e7803a15b42b480150076100c28b810b004e1bd479285f90bfe18142a785dd03ce16543ad84090826017415082190dce1a140fa818d1afa28b451788e31b15079e2018517021615b42b480150eb617e4302801b0826169402e81e70dbe1b3c609403b803a100c01d85108a1f38a42ce403b803a00ec271c403003e09da26ec9bf14862f741a889d4807700742018517021600ec1ccc7270826387a19fc70510ea2a84143cbd70e6507d67118342807715e400e8403003e145c622803b082e104c204854f1cde3aac2ee81f5069a0de471187171d8a221c55082238e6607745b08e0283a7086479d403b803a100c00f8c450a2e009c01d81d303ea088c20185170dba1b34085828700b60e643b08f0a850f100c28b833f188a388c3b38569050e00520fac10b004e0d0c20981f4882b0e9c4e841f580ba0864414801483a7042c0e9841704461774204834d03ea104c71141f58a9e07d20e9c6dd0d9a009c0e98829002a07e4209805c86df2674516827f86c2272a123ce8f145907e610c81f904b5074e30585c9082a20a402e8015043234e201dc01d0806007c28b810b188a153c01384090bba105c01d85fb04fe074c1a6836f15061bfc123898913a20e9c17b8e90848f2a0c12383db85f60bfc4bb42479d221c1443b88891c7a0e9c27389c283a70d0c123827303a5091e00d8247045909fe01d85fb003a100c28b8c45003e105c085802704fe20a400a86a109ba016c23783db0731137601d801d0806311428b810b003e105c2fd802704fe20a400a86a1067e017412882878bb20a1a13fc01b039e09fc02e846f09ba1a8437382730685137600d8be484ff091c15081d304b5091e0fe8014807700742018517188a105c085803b004e182c4148015054a074c1a1822388260de20fec223048e0d0a01dc1fd003a100c28b8c45003e105c2a785dd0076104c1a684091c4607d201dc5dd082e3264305810b0a9e) (ReplayFast.packedGroup 6 0x2892436c59b08cf122c23382b290d7093c12882de81b7036c38a40f181860c7c07848678eb618140218325031603cc2d18d7f02d639e242cc24f04aa0fc2420c2f11345096e0e2825a84330efc1e08218907f2b0c3934835826e017224ec461093920ce4e7834f134120a6490836a90371bf45274801869e1f5a1caca7504960e520ffc1ff0e2a1c646e7864706a2273a0e9c3151e11035e15483ea803f26e46c489ce803b28ac00e86fd01ae007c0e9460f88ee131a2b5c30b1149035e00e80d70ad614b430747f9939236244d940d79dfe007201cc0d7007105360a6817c8fef37cc26747c59a8a39723ccc76b0e411d7613d81a703d51cfe060802e8e7703040a3470d94ce1c9a383c8890e2e0b145f746dd9e2e017236dc49f0b391b5e17a8b328dab08a40d446d197561c8204dc09b01691b365a48b2887030e0478b46af9afa3af2352ca4109e627a2351c2730dcd1a5e0b78cc684fb09f41a2462d8a6e2c9c4a5872115a62eac09b8e5a8c1f31d428845fd869e0c1c1e945f593620adc4cc45d99db2277200eca2b13be13b4507801d1baa14b45b98c6902bd175e29286510e29171e0c087f88b2b0ddc78b45898ca631da2bec13518d2133a2bcc32103160fd229ece0f0a270314265450d84361ac4265450b96061c9a256c81b095912267118bea84db0d141a1810b0911098e671873104c609b40f945098ca60d8c38b449d88ca16ea244c22100b90cfe440878310ee22241b289190e310cce1248db2853b21144448d9c848f06cc42341a191320ccc123413380b638da00eca2f003e007409986610baa068414e81bd038a37dc53b844b17f60cfc02e42a18a6e131a14ec4890c1904ce51584890342007400f85dd053a0a840e38ba1079219d41c68133062a35ba150c29d0912068400e801f0bba12741e48677054104ce0b28d2111361dfc3828ea905da04ca24ec165093a1c9c1a683851d460f6c382449d837629da14ec4890342007400f85dd053a0f2433b853d093a023c2a784cf026a086a26eca6313710a7600e84890342137400f829d003e131a14ec29d14ed13760b285dd1a5e323a0d0c01d003e06841e4867705421372271c56d0a29137600e81a1079214f408584890cc2007c2ee8a2b09ba127644d877f0939137643c8968896b214444e4489803a19ac0d0401d945e00745154133817e0b8200ec4890266007400f85dd0c1a071c25a8b130baa0a845ac44b597f228b426e8165096a1c141768a631132222459b44dd935613cc528895889131374099801f0bba138c669849d075a2674516887711121dfc1ab8dbb0c661222271c13313691376099801d0bba007c4da849d096b0594591449d8e0a06e427684c70a5a0bd44cc41b985ea264a00ec133003e007432c81b9093a290c4df86010cb2007c4d382b706ae1754520898d134e0c2c2ee81ab177906e600e86590266007c0dc849d8baa07240e08df708960174150c0c5054106e60998601003e06e44dd815f0f2912263fb889b066a1cc41068b9e837304cc00e86590c02007c2ee81b880a301444bc43e786ae0adc19a43cf93260c4e27389948373323c43a8aa1136a298c34288cc803b28bc516801d0266180435b801f0b66177451581b90e0a294462642ff8a5a35f20dcc2c310ee21d43bf88890fea2a843f689b5130624f448189df144e0af417f83ad194e298c17282391976075c3df81b90626184c38b4313944e21d45508a63120624f415e898305fe1fb46538cbb0fb61a3c43b87f511120eb411c887d0f020d441ad8299079e0c4c1f3896708e3146c6be401f8b8a007a1e7c93d120623245138643057a329c5318cbb0f0d007630081330bba0f3c23885c5003911c62ee81330c020f3c263445589e625c21e7c51b145a0f3c6478a2a88430d5c59243cf90ee222438c89b506ae2672099c1a10b8e04cc3318b59079e042c1bc83bd08410f3e0d0813316b2199433185c51456042c2ee83cf1c46383c210c5170c4a0d221e7c6331496131c28d83e70e0904ce1e781330342171c2e2860d084219fc214c479098d1086573805b1c6e0ddc1268ef906360d0c1a48111079a01fc15984210a16131a210c7651c8623aa20ac1650e610f861b88a68879f28ac0d081330b8a18cc2ee84c70a5a32640b283cf13ce269451d8a1705ea12a454e43cf8a3614b438a888d0efe1c1441a88ea873b22644448a2d1396297c4ce41338342171c32c86010cde19b433d86d50dae04cc1ce83cf1c46042c1f0816f0772383c28b8b8f002a11521f3c87711121c5451643e187da0fc40c2832c826717741ce8133079f031477c41338a9e18cc099433f8282133a099c13307963164382833f10ee290c4ea8db5134d0f2e20a8a40873b042c10d4133945e04cc515436f8d461b9a19fcc59067d0d0673f8ac68397072c12a8b6c861f0de41a242ab96021cc2150ce0f099d0a760e285d4848f22245fb422f86e22f9c603421b9c1e145210cc0110f3107f6009801510e1079e297873e83bb0ee412341d382be293a0e7c1c91df106ee0e485d4834328ac0b1819193be13b450741798f261f6c14c41638102057e29684c682673164770877f026505461a2834904fa08b2099c9cb133a24f448188c9025628b208ac4af07c1020600f86f7003a14b4785801e807b27441b089a280771c1c2384027875a)) (q (ReplayFast.packedGroup 6 0x3ad6759896d13ca1bfc4724e419bf639020b0c1610b393ace37f88dc87bb173c2e681c907b93ac60628ead8a86132a753c2570399137626e8a3c9d47356c46243bb87760d0a74bc6a70d520042749c3bb0021379e3ac81831bce0fba748c68714713a3e2fd82af04093a3636e842988ee10a236ec315189e0e0c36e4e8988ee133a743ca4113d21bfc75c46a19c460eec1f8469f8d421a7c0084b7d947e2df45204d2d95421fb45ea84d718b924fe49f893a8347068c0f24c678186337a562c1af001234b4165812d18cd1fde70787f684e31cbc138873286ff0c84562437d86fa0f242a3837f0e49247653b8d7d018624746fd4afb8e42173423a8afa80f301fc1e64077898e132c23b86b080eb01e403b80750021389e1bd8e271ae939fe3238be09cbf19643154e1f8e8a34d470f87229bd30c1c0954d318bf634c26e5c541129521a61d382ef056a23320fec0c1030e03b200acaa91cbe131a008cdcb0026005400881fd0dee21a20fec6ff03f9225e49a875f112e3512598c057044237f21aec6651bd10a3e598828f06ba0f624b7c9f909ca25ba73ccad3018a337a433c0c50b1500ee37c89350316219c5f4807d00752ad655a87049cef11dc5544a899512057a73ac16d01e5295e52b8cc89b57280c6d54e6f93da27e428e89ea9ccf2a845bf4e6591361fc462e4e5b86920d0c0b38cf2957f0e6c1a18027957e009c78a4e59874e271272bc07f0561391e5928f2f1999384e38a871908ba048c7094c4995ea0e9c624889a9c8b38841a24e4394c63c54398464b8d2a30dc71c46498c92192a357c6af14310df6391872106fa2ee2466c361119938be5638e2e9c7f30ac43745839ad2160a0e9c0c3099a35f423a81d29c7b0e0c72a805c858b211442381af0c8222242d38b97167a12741628369104e1e2c6568cbc9c6f124424d85a29c1b031418f8e0d01e938a63a887230e42387e2a28b028fbf0654130823b03b61f7c14a4cdd86c20e9c594812b19ba224a70dc7f102552a960a083c8929f0e9c552894e9c1338245094e198dfe293a704c4ed13c5381e10a86208c7f169c31a863f16c10be617c896c91df197c47786e2965f04042bf4a958bee2a520a5c14b023e2cba702c6430c8a1e2a6fcc101032e0ce26f9c1a703c908b6124822c9be306ac1d14ded8bd617b44bc4cef99d228e450f85e513c533a66778ce913c9336e1a88cda99df177c6774de3951a071402e413d87da0fcc711838304b204f41cb4dd993be37262f28a1a8fd70d3c3f545658e4a15943904dc393be17ac5144dbd855a1b8a075c3f101d60fb26dace150e0936ce5638e0894972bfc52589a29b3b0bd418089569b230714102434b86960d1251aca350b4e288a6c5cd471d252c4e0e48b129b0f1d1c63047398e720ce26b5c6f1066d35a637e86fb0dea28ac37d8dd49acf19ec372824f151935760df85ce9a9f0e0c6d14d4b8792017439382550b9d350637e8d4085c3030c1704d418dea282269cc31b1c0934be1f78dc907e534862f589de8acb2f242b24aed95da1c92689ce230689343e51189a502f6262a677c5eb13b933a62f08a2099af31643eb4a898b8a02023fcceab1112213c66b8907176a2a243fc4cd7947628d461c8a22853f0dc414f83ea973b05fc5ce4ccb9466288431e8a3e998f17942f3897899670d843eb4ca182ee0f52648cef906ee09241a44c858436383c6a74c7998d218c20fdc1fb13692ba657482a098ef1aa43184c498fe22cca5becb7d0e5d30fe1d389d2986f088432f862a986b278c34389e09857335c5124c13843a0d22604c9d5190a263225ac6870c6a169c30d84b50e612fe615a899a97df33a450c4a6f8eb629ba587cb0f14352f7e5ef873297d7089c57041d184ae07425f4c325031635fa5f3c22116b218ba0a7c14f07a9174e2e982570b992f9602c80570d052f7623c867e84fb09f41a442798dd61b8413c82b0979b19ec2e64bbd9452260c2f789de96670bbc5994b6996d21cc255ccab90e312e861608774973f17844ef4b8f80b2015c33f4b7980ae0724546415186f20174085815089470de46b882db039202fc02e43a38baa02042e7435d86ba128a147c3a3051e0f5a5b9c7330e5e0e6c3428c5091bf0ad41d382ef11bd2db618e86031c0909d618a8e048413082c104827503d529be3028a6e968b09dc44d4b439a8e18aa2e8c2550ba11c1e0c0859e8343008c383411b8c6e068200bc01702352c7e18d8e56963333bc58c4af38eaa2bcc5dc8d6a80e31d640388b1f1551088e39582229673179c5424087810e3572457cd5b1799046e70d811a905322bc414486790ce24d20bcc08702f12cde0a18e3e966b18946ec4a73845229ca018c2c300610b5602d82d48f0b13143c24b25856e370a591c53912012c3615b8ef6960311e470340278662009a534c3d114d12bfe1618eb691bb1c0c46e4ae780fe37c256fc4031a952b1e12c8d66958719842e74abb812e15fa556c3a1172632cc5264aa388da19f2541c6eb183e12ca53dc4bd168929de18f870e94df0c9c3874a6991c60be44ab4a65838e36f252acf251a8e18ba49ac75f18f1248615e82f9168524663ad870e92271bd451748e385de0bcc4ad48df903e04aa466c935025522e612a805c912f0c64387430591720c12313c627147921e603e8f1c90e311e4341486f9bf2) (q (ReplayFast.packedGroup 6 0x824105855107d20f9473d8bdb1b9a3c8c44c888910f513be277863f93b6258c27489ec89df19840a282250c661bd447185511b9a0a1c44c88890e2a2f842778e6e87230e444ca89c3074e1fda1c8c3910ab613be479899687230a1c44c8889072213a44c98a5f13810e464ab8a5f12b502161c88b590cc6196420f8661145a1bd404281450c6628bc2778733113222245078be1140113be0a28d1c810b19643318b590722107c1e886f5028a047433086330109107e3af8543031f062420f4085945a28bc5de80850df2063a042ca0f13be021428e84e11a490216254871501b6221c448868b0d121cb455088391206163c5ff84ef01090e4633081450dea08943328b590cb218cc5de883d1c06009c40c873f121626344ea830314be0e4444788650b2a18fa485c6610dea18cc0a2822517ae20f651689cb145e26743fbc36117be1be477b473f987e290a312c98313962e8c4da45958a863b0229ec90b12b60bf44bb450d838206a21e3c55b074e270a112c6f916b23ac42ca4145828a199429e8b58828b0f1c41e8d690a1a08944d881450f2908965ac8b231ad220f432c850d028a37ac11284f11d3905163328e0f028a20f439f81bd03be06a431289508e7f199441e87f71c1e02ec5ac43c78dee05165ac8b230cc2143441e86650c6632142a788eb0df23734791889b11321fc4444814516aa24cc1e34145828a26aa286cb590d62143439f88dc83cf079c6f746ad875e0a345f14109821201d2286c66503ce198c2b3850c844b1ab44ab4013844a004a05dc0750176132a3fbc451082e1fda358cb590d622694062802e8d63199433186b1005d08961128c76934b19940f38b590a2a153c2b3873f005e2d6409d80ad0cca079c799883d1ad2198c33086590c660acc2d286f70ebe373458389a51322375c4c74b079e460ad4013862d1136391c3f883c6907b2d6408586651c1e145c3128349107a249257dc18b0b39050e0a18bbb0a6e02f41248e26827f11e41f783ed027e094c02e492f9ad224ba574ce8d152929c63a88ae880771be4192803a91730d34386403b83162fa473a803a81e3030c18f80431c1a294437c80f108322c7445c82dc91d331a44744a698a3a3b1a474c8e91aaa18a207dc0fb14e1282e70d8bb085170bdc15a828a92df1c942a58c0a8f8b13545ef42d780ce01a4348428b836602020a8c2b503663392040c12b06c2305a01bc0370c0a1d6c3878327063a1f1201bc6f7006e19e40a885dd010235a401b815f141e0a2c7558a2f02ca277c5f98a2882a30544193831d05ae1f16017815f0a5a1f1216bc0370dee054418e899d064e259c1918eab0df2238c4f880cd05ae272a0a8c6f702a224de37c859593e2283c17fc4e113bd0b5e5408a4682a30b5c017815f0a5a1c3c3c28e5d014e0bfc78b8d9302a2104c03a42ff82be14b401b86f71ad21d7c755899d145a31a4288854f145e09fe5eb827f17bd0b5e01b86f7145a00dc33c896f02be0204017852d0f0a397408880a714160bfc18e82d70b2a0de449b84130ad2010403a8b070021282e4b780370cf2057c040802f0a5a1bdc755834d015a397444b899d056a333417789ca92df0d346b486f7006e283c4b786f91415291e6b48a2e94173aac4f88717110e2a84517855512d125be37b80371459252e68285c2926b0bcc4b148e392de285a40cc991074e269a31fc9d51432263452389e8854301645e4850a83e3050412a82d7071d00de01b8c2f054100de37c81f115d21d4401b41f183e203a466841f183e214dc26384091cba042c40c86f718d214442a78a1b173e18fa0f8cae91ad21d440f8481988320f2473542819b062eec33b8d6283d30a040f4474f86063372356c02912b11aae35586ad002119c65068a110c6a284a316ca6911c626422fcc10318220d140b584de828b256427789b081d303a43a7867081d318b40a285f90df203a477b89128a8b1514554465b93f612e450540e9956e1be40a285f913e224d466981450bf218b43028afb0e9e26744da8a01139607ec07484b9069e1f8c3f9880b10320cd45d7820d1296196c317851b1c911b4659385410da2337a49ac74f126a2c9a339c07d00f61ad20a2c1450e9e19cc3928bab099502ae05580748ce705143398bba84a31bdc15a899c828b1d3c39085490e9e1c84391814500ba09442a08ef49def27c42ad8a00918f231c4ff4ef58e9e2a0a316c74f0c592bee33585ff0e9e2bea779c37b1a0e0d2405381351c4d3bc60c5876107e90efe15383bf07e53b1623c8ac71d893bbe4f189e11ce633625a0c54116813bb63438bc095df2bbc2ea4eeb8df628aa774c7590e513b9e24b8ade95df2bbc3934ee58e461c9433b8bb896432c8413c4ed58ae63b5276cc5ef16c5160e24d85829daf196457c4ed58aea0042604c5cd0b9e29544418adf092e18aa1c8c9d506c218cc32c8b59147a297c449878318120e6c5ed813707211a6e34c869b002137be6f78c448f7b1ef438a407980fa01e2479c8f315022712206c771081a1e22357c6af14813b4631584970c5d3b2e0b780109d9335141a24d618182051426549359c421d3c2a48d60879b24d40f843c586920d0c0b383cc87870f141e180109d8f154c5bd4ec5868a0f8409c805c9d8339042658cf71d7b02ec03a4eb984520d2275bc51d0f7a2f8246ec8dd1d81) (ReplayFast.packedGroup 6 0x272467b82670052180c2e7862d037a2cd2133c2c3152206ac2e78603132106b637b86991396086c37b83530fea1f941ab82b7184a20f411c8a91059a06ac056802f1306229417889ff04ce23fc5e583ad035a0f9a178c5ff1d5a2a32133cc9b14363b5c51341ad8fca309441e8239059a025c09081ad015a06ac638888903621dd429087d50e3618cc321853104ce09ac17287f111361cdc57c802f118d08e61618b9f1a21086e34c87e506ae086c11c89c70c7e283445e8ba705e225fc3028db7126922f60d98c2512fd18fe10d86990472271c2ff8db70df218fa11cc21b111236ec31982390bfe3234191c88906ae1c6428d87e5056e340a11cc88906ae1c646dd8465180a086c35b83530fea0adc50586110646231442a83ad04710c8e4448dbb141618441ab871908ca301454d821b0d320d4c49c8323117a27143c7877b0fb21ea44d781b3184a25f24d7c7f50fca0d5c15b8ba705a20bcc55d4323911236ec50583570e32146c3f282b71a0622246dd83570e32146c49c861108ca301454d83530fea0adc01181af0b6e1e3c3bd87d90f6e15fc07b85150a9e0eb463783e701420c8a450c2f31cca2f5210dc88904363c6466843238a62019c080421b91120d5c38c851b1b7618cc3f282b70436283400386030b9e06ac681421b8dee22241ab872b0e32146c6dd86330fca0adc1988a9b1436001c30186f9064631dc2678419082e228410d85cf163626bc5a148a191120d5c38c851b15361be419182b70fca36ec3198c77099e1fd45e580f71cb91a661d087f51112297c66e85b314161a6415b8cdb15d603dc594851b0a2e16cc450469991122ca452f86330fea0e841f3820d182233742d98a0b0a3618ac317869915be131a66ec88914be304435b82b70fea0e8411c8b2908ca0d4c57581250fca0bbc638878f10a6195454883e70c2a1f0c0cb81b703da013c4188cd791122ca43fa83a115d6049452f8465056e001c413858709f614a2608c88914be2ca423287f507422bac09282b704720d4c1ab87e507ce291416682d10606008c0cb8cd10f1e29846084353970a0d4c4a44c858bf635e263dc4cb18ef02b46f882d0970b2e1428d82f50fca33f2496c4e712592e164448b84833316dc0cc4c3f98c6004261ecd01131a0c2c5204c398be60072617c5fb0039305e01c80aa8437086c1d14c118f8606da59cc6471671302e00d849684ab09540a0805c843706f40e2805d0212086a604c3a71a290f1e3978731078e3962601c1bf00b90e6626584c70182299c1cc4be981860b725a9cd6d0d652cd605c84ca95df060c35044978c5618bc24b845295db30f43594abf8c6619e434189f100ae095c126825905be2afc57683431cb60f141a48eaf110a01ec0538b3500312bb64488a2d13962d4c6c445658a821d4424784c715da159253ec5410ea2131c4a38e2908ee2c0a404c07f1da50c16182880892271bdc0b28912927b272c481893d11922f5c145449594fa09f428a8517092a004253ec11114f9278e3438c38924b139c4f148cb92b61e4c65d88ca85bb0b740e4892505b52aee05a800915752b96344855d1711162e2c5883f97760e2c572458b907e0f24062838d0b1520fe5f48aef107d2fa62678aef8832142a572cbbb03920b7c5dd81c90a960f2426285d492af0a044ab8bbb0e3a0724577495795ca219c1e444eb933a2fa44d1895709d631ea5f4c957132613a46764be391361dfc7544bc3838a081a5d8c5230f152eae02e8dfb0b3611bc2634ba38c8e36225a9c351111a224c3f8878314520f4c1498b5312a92e7e17882fd12ad26460148990912b2d8c44a8d528c2f147425c8eb70c2e2e421d5cdfb1af9053e1d5814e964f148c6014a0b94162c9a5aacdfb00591a76257836e8aeb15d434e474b8d3e2b5c2ed436f8e960dba35ac6e3183e1ad2593ca1b0c7a289a582cb671609231e37c88c695930ab46fd4a0b8dfe2b2438886f71996139c5054b078ec21a7c68b8b068d3b0f0434e4b1d8ec215bc2b88b078d3e004415386e2959327cc31e89ee9417278431e89dc8c931e1c32481b50b8527b63aa8dca93d717dc00e49a5931e22444dd8cd305ea1f5a4cbc2f5056a329a4b7c5fb055e35e437287611a55258e1d38de892b7157c1d587329267062c3b0837e921722545b144d19bf61342479c5cf07ba07240e0859491c717bc52c48918dee26d22b0c561159102160428c0890f725bc7178d5e907b3094021803a891f1d442a084c70e4a39dc390410f856601f4247810e9033050453347998a6e0f7c3cc47f7890e09943c947b387562f0a3b4c68b0aa30ea439844ef860e294c5598a60888739fc4dc441f8f96076a206cceb0b7a16ec0d7840c87cb055c0ae8ec2879b36ec3d983e68723337c2a080c119ee0f247208d5d01710c9e2658cf7017108961778a0a84170b0c66b41179ad2110a05ec2bd19f101d605e8074820f041c03a410d821a01d205bc0b700e902e605c80748227044c03a40a7814e01d2049c09300e9006600c8116828b1be40428603028a19945ac86610cb2082c06083270dea132c71c870f0aa21da473e851b0c660f3438a888715423c8c750839b1d89082e112814516b2198c33086590c66082c20f8e7b07223732191c9d909c227aa105c0850082180c112814516b2198431988f70b9613bc19186f50e1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ce44480031b760d5c38c84650646090c01183530fea0adc3bd821b0f6e209c03283b1074223b423d8005001237e2032c88906ae1c6419187f507ce2bac0cb84fb0009007644481ad000636ec1ab871908ca0c8c121802301ca0d4c3fa82b713a20e841f38aeb032e04943c7877b10a620bc00e882709f600140f68cd6803b090c2db86150ca9001e2b88010800706b40728003121a0074191802306a61fd444483571b761c641218465000e0eb41f3819700ca07b40d980af90aa0c8c01188891b760d5c38c846504860d4c6b482c30472231c3ca4065911236ec1ab871908ca0c8c121802306a61e2c0d6890d056e086c1338005104d001e0d680e514721fd43f283570e220adc1618331023a149c0928355142a0cdc176876103160e6c69740038fca22241ab871900060bd41aa4003911236ec1ab871908ca0c8c121802306a61fd415b877b0f161e3c3db87c10fb202bc00381ed0436209c001847b000a00240cb833506720ec40804005864622246dd824306ae1c64232835300461e3c3ec878b0f821dec3db87f5056e06dc59e857f0142040403381550e81000e0018065000a23ec0db8a9b167a2cba057c323004622246dd83570e3211941218353015e00743fa82b70586161c3b0818b0332086c488882718ae0dfc1cd869915d502be0728909006211ec05780e5058622246dd83570e321194191824300460d4c3f282b7197a04bc79040af81ca00c4484847b035a0cc46b482c30c4e22246dd83570e3211941918243003a037c01183530fea1f9415b8c050ef61e3c3d487d9015e2cf455d8f20815f281431981ab143e27ac2e7401d81ca06b400e8a39121225ac018847b016500764448357003a02bc00381ed01f606c454d88fb08f506c64b084f113f903ee00e81ad000e22246dd8633064606ac61785cf111236ec505861109ea02bc1ab871908ca0c8c121802306a61fd43f282b705ea0b341aa877b0f1e1ea43ec8abb016722246dd83570e321194191824300460d4c3f282b7061a02cc2788cbc815f22240d6801d1b760d5c38c84650646008c6b48353056e25b46298a1509ea3014057821b104e0c8c01188891b760d5c38c846504860d4c3bd87b7035a1fd4161833117960284080815307ca2282057c2c303da1e5200ec1ad01f62e144b6801d035a0d5c4448323035606cc51087e5056e0c2416680ad015e02cc1a981b1005e281c2908b870e3506c60d98a21121a008c0d581b10eee326c5158b17146500760d68b8512da0bcc4448357056e0d4c0d68323003a03ec5c287e512da02cc05782cd0fea2f2c1d683e7032e08d425f8a450e3512fe4c482af121a1d840d586331af201041038283029212fc32885cf144112fe011877b0f16086c3db8775104e12fc0804199864622246dd824306ae1c64232802301ca0d4c3fa87e50ad60eb41858aeb06aa215434c819881f7161c191802301ca0d4c3f2888906ae0adc2ee80fb1b761c642328243117a15ac1d6830b06aa1c1442a877f0c2522f60d688d311c2255423d8c2f12c111ee19188891b76090c1ab871908ca008c1a98267176103ee0d680fb131217ec51540fb835a0c8c0d98a210be628aa00ec761095e22f42c388e7035a243423d807d0646008c072835311120d5c6dd87190c661194121801d140e148c63980fb1466215434d81b30dce0abc4c448e78646008c07281ad06a622241ab8dbb0e321194121801d11a623844b082390a4621543c581b304cd234e19188891b76090c1ab871908ca177401183530fca0adc18680b30e0a32f41d68cc2803b18cc61c801d183a282a45ec4af0ec222241ab8dbb0e3218cc28d86e10936166a3eac6951cbd18b60c5862d1de11a6627d8cbc8c5b12bc60f86e918422b1c6934199911236ec3fa82b7104e0eb430a83e681cb0d4c3fa87e511120d5c15b8dbb0e322fdc63f84650c5a148c0cc8ba705a200843bd878f0f521f640728aba833318b43fa888906ae35a435b8bf718fe1c646dd846506a6148c011878f0fb21a6427d87c30a361f9415b8827033207b40188c3d198118b644483571ad21c646dd846518fe0d4c3f282c3117a18b401187d503da0c2c3ca8355118f161c65e47d5917a18b44448dbb0c8e0d5c38c8c7f17ee1fd43ea48bd911206b46dd86330c8e0d5c38c851b0fca0adc5038c7b14411f5645e8125161a1a640cb8cfb0fa922f601188891b76191c1ab871908ca31fc5fb83530fea0adc3bd878f04361edc3e187d9104e06dc34c80a1032e3652316c88906ae1c646dd846518fe2fdc1a987f50fca0adc5d382d1061a0084097877b0f1e1ea43ec8aba84cf22241ab87190a4636ec23283530fea0adc133862c8e8314c41f3469986ae0adc19b8b0d04d214c231fc9c309ce2702316c21b104d08e61a9888906ae36ec38c85231c0a11941a987f506ae0adc11c8267104d08e62d78645047115d648688d314b90bc62ba8b0681f706b4469890d06a61fd41f38aeb042203e407d42398fea326c30a823884cf13ec6568197161908e663583388437090c3a08198835b37343f2888906ae0adc68c821b04ce1d7c0d687f511120d5c16182ed0e1e08e41d683e719a208344738dbb120e146c319862f0c56131c0b18ee684731d7c176870f0c06010c01d823884cf06b434c87e511120d5c16189cf1b761c6432386330a36) (ReplayFast.packedGroup 6 0x19466f87510a823b94552872080cb007401786f51a021be437b80f10c062db40328633028a244c1ce83c681e31be437b89f10dee007437a802f1a02123c192801d0dea00bc6808eb101e20b74720853d00b604cc0e48417063e35c416c80751122009c125850d057a125c0ea891316d1123e37b801d0df21c24385848f14ee090a247c6f70dea00bc6808325933a28b45eb89cb130628046708d14803b007437b86f913e20c94042c967007713a44ef401d807602142478eab0ebe1c3c2ee86f5005e1bdc37c8d011dee25a444d8ba51d462a8444c8baf0b0e18245168a1b144e0074162899c80771d7c38786f90dee180c01d4085810a07b437c86f70077010c01d824393be27c411cc4e912cd021637c808512f6010c4bc84e900762552042c75f0e1e177437a802f091e340437c86f70c0628b477b8a291436280432382390d0a21e43978b7b010a227428d88650b36127c3f442398dee1be437a89f1097234040178ef711d2131c28d8dfb0f7a10d444240b3848608e2022c045016515d602285748c27090c02289628c0b011473145b7808a19222d1c243008a333a2cac243008a232a206c045048610322c2c04504861fda145c04504860a2a112c243008a0892040c045048602022c1c045158915be02282431bd10a3e121828e8ad7090c02288688a4f090c02288cc89f7011470942c5808a090c162414b848601140a544e3848629ea25fc0450ee512560228656890f011412188de86d701141b541a1808a06820bcc24302f1020e0228243010511ee0228243102511e6121804518d504ae0228243025511261218bbe87cb090c0228cba833701140cd43c1808a090c3ce43bf848601146e943a38486011462d437f848632b2043c243010d0226121808886df090c675434b808a32f218ec243008a1eba13bc2430ef109b6121877083d3090c3ba41e784861db20d4c243008a296a0b1c243008a1e5a0afc04504861e4a09ac243008a1df2092c243008a1e32036c243008a01b208bc0450ef50376022878e809f0114027408d808a1e2a03ec0450f1100de0228786805f1bdc37a81e70a5a00bc0af807d1cba1e1408881170c6601dc12c8257049a0d0c01b8a8919ee225c05380dd035100de0af84091a0200dc0f48c0702263b7c046854f161e0ee45a28286822f1bdc0f3815f0a5a01f472e8409005e29c437a8d0102c6225c08b803718d22c3c288854f050e28b444d8a0b04ed045e09a8cf71c823574053407d8dee079c0af852d00fa04941368c69022d09b609281e700fa1bdc2968f3302be29c437a84770d06096418e86b30c460a141368950863b079c03e8a71024a23a40af43198dea1be437b847700ba096412b82d905da0c6455f412583ce01f437b852d1e66057c01786f51a021ac4544841900ca0e8c479888304aa18ac3598d6d10e6224203ec15f0a5a01f43588a8919ee106476b806511e6220c092407d80fa29bc3028919063a250203ec15f06962c8c03e8c328697057c296894118d23ac4622869b18750c7e20c85cb1add079e37b8936824b125c315852d0d3604946ae81e680fb1bdc03e869a83f717fc079c67b07b9021624d858480fb010c01d875b0df203a437a868500fa19cc0c0831f01e61c2c04285a30b3e1b2c29681fb1dae17344418adf0c5d07ee07486f51a021d6c2cf851b02db05b4022824313362fe446289c913021d3c511416d933a260c49e8a2c810b1c04021803b030234042a7856d02de05b40b480ed0696009c39b889b0fce02140fd40f383021d6c079836f0e1d0c7e0c0875b063e29dc079836f8d9e05b42d14355998e327c4c0435382d2160a19cc2bd13750c8e7918a2e846f05fc06c80ee82a7011412187f5057a298c5ea83ad18ba319465384870f5e01b404f809d0fb2209c5e5833b046e32e2091c3350676048c0a94267870a368a003c56f000d090e478824304ce2432186ca830e520ab45dd430991aa30a2133c90309ce23d2121c6f7120508e615f8ba0846b08a4110810d0206112402e421b80f60f120e1c76107e21ba40c181c2838b19ac5548b40838712bc00841b18a7e22fa0d6c83f099e106458182de8333146c3e74107820e0172031ce3900c30304720405f89621d841df83c11daa00442d0847906dd01260618dbf038638e2023c55312d1011602f8061008e018c022804918fa1bdc4a489290dfe24b20aac8b70529049678d84e28203000c185881081cb01d426540b38166148c290878e81671c6438a83650ca21e3a057c10b092901962e685cf083206f40e2859500b9007642188870b7a1c5c0d5834d1d09001633d866f1e81000e0d68d690006290400287e506ae0adc61e82cd06462634658856b122a008c0728353111236ec38c8465025e02ba002cd69035a000c52082c3000a02cc6858910800b00740f68d6900060c8c01183530fea22241ab82b714322a6c6dd8719048611943bd821b0f6e209c03280050012065c39c40b39ad2000c0d68a4105863b6c05940fb8a862a32059cd6900060d5c19181ab01ca28f43f282b7059a02b43b082af016603ec4b8818b064224cc316820515ae05ac07740fb835a35a400186a4816717ec517401d9ad2000c0d68a410fca22241ab82c30e323b6c1aa40038166007400182c318b22442059c88906ae06b400187190fca07b40598aff06a9)) (q (ReplayFast.packedGroup 6 0x89415a8e4e8deb000c6f246158ec2303c30a4445856a319211acca50649041e3148227044208d4008844515ce041a373c58706951b3e1dc8e928d9b194403e408388fa020a0a2c53f00b6051477d84c681cb2af407246cb831606c46a746bb8b7a1ace16387168d630abc77846ad99ea058a352cda5057e0b9234ccda503b519ce00e8a0713b2139c68f46558fb60a5a312c1bd0bee37722c7c0b901a9163620585ba8b03132c26380c10832352a295cd2b0c510c0e046819519f50a3e4cb815e81d30df40f682c307a2385407487e510ee3b82074c1ed1c2a03a43198a1b03660c0c28d891b0a5621dc51688450e4e0d34147452b8606246c43b87e5108a06cc28d8361051f25141698dad0b7d03a6147851b143606cc18181ed05860f442958a03111a16043f288770e2e3b84074458183660c0c4a2817b150a03a651580e9145914ae50d834d06c228b40748a2b02f6365c5d7437d803a28aa147c01d056a0c0c161851b14520a4c0f688c9145617b4647887710fa22043f288650f0623441be8a1b03662ce41858b75145a0d341478b3f14b10a3e097845f051e0f6602788310a550df61618a29145617b40f68c8f11021e0c28d837d07b2394c1d38a4686fb0b0c51485ed03da323c43e886505260df43628165148d0df61618a290bda07b464788771112289c48b8a2d11021e0c43e88650606146c14983d111920a3c507858116c60594517874506fa1c941a686248b0318cc35d8d35129e28ba1ecc34d06c22fec516428f8b1a0f64098828e8acb259c27989de895b0ab4350449780da1f82249c2af0af111a643a87ed154221dc49581d702a5113665f856a88470e9c112441f812a0b9a209c62b1bbe1b9a1f4c3e90b1d101e6d08d54821f24fc237810e821b04341a243e392b609c40d4417d87c605f20ecc68b03b22da21f4cad502be12b21f1c1250f750b865828c5c84f709ec6f94277979e1c620d3c7d3035105be13b841e82870c5c1704119823209bc1c28da30ea623aa057c3851b0e09bc6308753156e02bc0b78e71177608847198ef307c6050c585416f98c219845338667189e031436e83e31a0e0ccc6ba40af8a6e02bc386411984de1d4c55b88eb141203b66308d8704de1d4c2b281191776152429b871f02de03b474a416f84422ea45988497089a1bfc5a9411998c215946c3826f0ea61c9c2658e71069a02b433980ed0f2a2692076c32118c21d4c0768727098e132c1f48aa90826106423480b90c5e29540d38edd040903b619086991b0e09bc63087530a962eec2a486550e3e0aa408c84c50172101c07680110b023a7c79280d70926039c26f40ed81b22e740b784df0dfe03b2203c423080d04661548321099a08dc08c8c17082e100c3178a550dfe181c3ae82048d3314dc59189510e1a112c55446738ea617746778d8704de1d4c3308ac30b9a106420b8aa90f32125c5fd8249177504ce2a0814104b204ca32bca25146e355c51e40178a922eec29b8e21002e304a32ac549177614dc10f8c0a86170c2c0d98aa7123519261b082d3128a02b42df84090d99191634586ac8c873a6c25784b115de0042311c64705263432202c689035106065f684be81db10142118d3c81ab060406a80ec817b0bf405e8b67196918565548ee88c1339e45a0430d8cd61d5c1fe85f31552071418645278a4e1102301c635139117fe56987268b37030c5dd871f06370c6c72a45658e3a2404533453d81863b32293c815035112ce0618a6484f309e45418e57096513ee00e8a3e89d3094c5e1448f80ae359a0ddc0c5037601721e3c1f10ba90e763a38a970e46152455441cd8036073216cc91305b10cf61bc827c864b04c41a5431f94660bd44cf42ff9c2a2dda177ca0b0e290b667488a3284ff1914321803684a335a419e424398ae21044c4423995620b4a0fdc21f00b905b6199862a81e307a40b1401d8df21bdc4f8801d0dee283c37b82fe810b0d7c65040659056223444d850109fe2f5427d403b83ce00da017c15f006d0076032801d007617fc48c82ed0b661bd401780e91a021be437b8a2d13e23bdc4ef8251133a021441e8238810b23244e58bd715ea226c44f87e70fe21e0c6258081032a08fa032c03b003a3ac40fd403b8dee0074032875b123a259c37c803b13e1019637a801d01d2340437b80650a360214537883d02d9021637c86f70485019637c86f713e21bdc37a8d01003a132c0568065010a20f44e540858dee0212032c70315fa03a4516856b1339007601786f51a021be437b8703003a03c477b89cb050e0e9c44c888900ca267416c82b505de146c57e84cb015a149c51640658dee1be44f880651afa0212032c31f04fe007437a80f10dee340437c802f00ca3bdc14388991112272c28d8dfb098a28b401786f51a0207fc6f082d5141601e456f8ba8863f09fc00e86f501e21bdc68086f9005e019477b82871132222444d87f1139627c426384cd0a3637ec16c80c312ce24844488377145a3784505831984420b766b683c485b326745948a2c84ff007437a80f10dee340437c802f1dee18cc13f851b1a02272c6f08a2c84ff01940788be5028a096412b86330dee1be437a8d01005e3bdc00e84c704fe35f4742831884ff34044ce827f145905166fd81338c1e0172078c06519be1d4453e85410e421c9440c856480cb) (ReplayFast.packedGroup 6 0x6e2369c44f0c5116963ac8bb90b4917460858516888f28a431b8a2c884f1dac3924161800e109c159801102c2137a201c4470806174402e4697822614522cbc5970dc518ee297853300b918e6365874e8c5b308c3a745a18d9e0fba246c1110ada14521a2c4af0ad21682181c01105e304441a241cf8c021d84157818315ba1a820e2c39b126507061798772823f159c07b851481ab1754319831f023e03541be85f312a617345bc81c100ea38e20d1cd7d0186018c29f81ce81ab18cc2ea831f01aa047c54984fb0f0a1dd440981a31ad200d20d1c2b515fa18cc1d3808103560bc208fc31f0baa18cc2c184fb0a82131c20c850b063e18cc06a858309f617542a0877d1c5a00d43bd83cb19b2226c3f387850fe2131c20c889f0f0622643fa86390c7616cc3ba88131b72337c05687270eea2bf41a68e2107aa0f4c3d482d30526047c18140d5863e175406a858300e213ea06ac633063e035441d837c81ab0c7c2ea8633038a0df420c84170ec217cc4a98b070306068c2a18dfb098a0eec1ee82ad1aba010c1fa80d50659068e583818300f61d842cf85a50d2e2c7436982af091a068c2ed41c58baa0c7c31981c5083214b4265825505e3254c1be41c58c66071401a837d0be60bc20e2c419038a13ec1c187751c4610dc001889917aa0ef62ad832f8c6a1dda18fc5d50c661ebc549862c85b71d0401a413994a2105c5288d7d08ea13d41de813903820c7a0e3c2db05be071c197476d855e1db474742698c022eca0d3c269034d173620b85cc8bab0df41c2c6ff0ebd08e63c3855311861c9c1a6838515521dd420c85cd0baa17dc0d584cf015a1cbc1218238861b0c343bd84370e4e0d341c28aa90eea106426785cd0baa02b42fb81ab048608e465a48978bee3052448c4191df217240e482788e4710d428841a580f6069410d457b8dfe09422bbc57b0aee004229dc7230e4214ec55444db89b6132a3aac5370eaa136e44284db098d2216288895f0a2d136e5a58bad09b614523aac537099519ce3ba8813170118d637f837c8a3f1bfc3bb40f990421fd428f80f91ad5180e4e78603139902466f68091130d18b63be877b0c6a230a2c1c77d0c6e1dea17dc6fd132a39b43ba42f785f60bdc240429b8a5a14420aac1550535000615c8000826704cc71641079b5e041a2a6c05717cd13d627a854c803313d400c445389ea114a28bc5170ce5145628a86728227044c3394109821219ca29ac5350ce514e629c8672820b0414339410b821619ca088c1110ce514de29b8672888f111c339453b8a7619ca2bdc57b0ce515b62b686728ad315a433945678ace19ca299c5330ce514be29786728a5b14b4339444f889e19ca2bbc5770ce5114622886728897112c33940018002160a222c2f5088907661d981d8826704cc6c0440d9ab610320c7c7610c59016602c818e8da31d5436848838c6e3102439cd0f09f521a67528034877718046f141ad907e06b210dc3bb0435217602d8c90860f0c1c659413f958e04fa42ac3151c790a7e1dc829e90a735a43f541b983721de2420cf0f118507d60fa877c907b3b6c01a483196ae10da417cd7709f520ae6218034903323f4461481589da2702288c5110ce5146628c86728a7b05943b88b88863f00e429e401d803a0c7a409c01d1495090e00e824284a300741284811803a3baa19cc01d067115d600e85748fef00744a147eb803a3a1a3efc01d16f91f3e00e8cee8f83007475a46af803a1aba3ddc01d19d11ebe00e8cca8433007410c43cb803a0f2a01ec01d00791ea600e8ec28f3b007470b4799803a3b3a3cbc01d16e11e4e00e8e9c8f1f0074738478d803a39a23c5c01d121d1e2600e88ea865f00741974765803a1d923c3c01d14291e1600e89d08ed700743b5477d803a28ca195c01d06550ca600e8328865b0074196477b803a28e23b1c01d0ec51d9e00e87668ef300744f24777803a27da3bac01d13451dce00e896c8e030074380460d803a1832303c01d0c0d182e00e860a8ee30074524476d840e0c84020475f803a28223aec01d147e26f451187eb13151d6e25c8b908eaf36245f089b08ea703fc2814391872235f23a8c01d1baa28aa17cc01d1c620be44e8474f803a23723a0c6fd0e7300747414107820e18aa29ec0b7015504d609a885c8723294423a853d1b7e2c7c1bc8dfe845b290c116839114790f5e1bd8956872300d46b28c96845b00744b88a43006a0f5c4d382b51db608b45128c9919be0e442a080ad018217743eb83c916b90f5e00e8c67193108b600e89a7006a177c2d986b712e2290c15a822d0a823262116c0350996131c05680c108121f5c45c8656821f00743b2810e83df0074472417d83de1f7a094c807113604a41eb8acd12b605f20d2c1a50459069e0d382148e3b0ffc0f4449b9bea034a248c49b09221672355c6ab19e510b621684d88e37008401182d28e1f02d41684437912226ea01dc43d086e00ea32dc87709ea0af441386ff0cb5164e2c984ca8e170c1c64041ad899e06b420c85cb0a15107e04c841e82a72b3415e815300120c72384c2bb03d115662ac82d70e5d048e69b8122802f152c00b4431852633240d9843111c51c0e02c80c109920e6420d46f9986e37ea372cd811c5a04cc66f4593873202e2152c2a50c661b8c2c986e48def3614382422586c2))) (q (q (ReplayFast.packedGroup 6 0x363c0af816303521f6c3e4816b058e06bc0da871703b60554446888f17a62194363817f103e12ec25e857482ff1bb41b780cf05d61cb4216416b8ef615840af87db035213ec3e7877915fa18cc0b5894b0b860d9c1b4884502aa01f443084a50d8d05ae0af882d09f61f3c3bc86330812103c205817f009605ac270852882ff057c57e803706d21c5c4468ba50fce16f416885ab01632bf40af8575016200da0b5c63309f61c5444687e704620d9c43887ae82af210c443885f12721c5438b82c706d2170c207832500fa2fcc5a687dd02931a2c14a414789f60ad43bd8afd027e148429181471086221c42f89390e2e0b1c2e181490d1612fc21786c6829310bc3f441478ab612e455088231a2a2f142b0873505c6057c26c803708560d9c0da894a827f156c25c861109f61dec38a8b7b17221ef444386850d161a242d48435154223645e284570a4d04f62148aa8814703dc05140ef908a222435d40b782163ae40a380b708a2145a06cc18b0eb2233402ccbb90eb2169402c847300b902860dc80a105ea367407780d90cf5040e29c84ca81df090c05082f5020636740c7881305da03bc276899881df062c07786770cea0acc2d240ef83162e3c4ce85f71c820aa412c8d910ba60fac0ef841715ae05ac05c80ee8207028417a8d9d16b206e406cc4ed0c2e2662050c1030cd613ec3ba818f1026090c17987730cf6061417685b3056a1c1c41e866d0cb20abc45f801d023a1dcc31981ed01b21b3c21b800306ae36ec72883cd11322f7c4468157041e084c1088731159a1f9c0af86190f461efc40f81b701421c3a06cc185055e18cc1f583f312660d341b986c917be10dc2a78251079a03641068011190e0df2081c707107a1dd41798773056a063c319824310260bb43bd838909f6040c3c38763029205fc0c2801116b20a8c00e82d914d20e5c4438aa117fe2d8411b854f027a04fc2368510872f13ec38b879d069a1b3c1f6414987121c1c081876309f61dd40c7863310260bb40a488991112000c38b8437069a16820a4c3890e0e040c3b1878709f61dec41e8775056a063c319824310260bb45ff81490546004411b813f07de0e5c1d6843706e6388c5ac846d003a0b645b08a690a9e23421cbc78719b21ccc3be854f0aa61d045ac42378c660e6c3678cd90e661cc456684370efa154c345812503520d5c6dd8e51079a2d643db87d3111a14c408e87e7178e0b420a4c78707ea0fcc563825907361b3c39983970a9e154c09b851482070e2427d87070ef620f43ba82f30ee6063c319824310260bb40c5810300220a8c0b88899046e0fac1cd8cd902922d643be423785da204c319877507121c1c27d82f30ee6062c0c781030022090c1518171113220f412c8237086e0e5c1d68148846f1c1c1c4883d0c6613ec56382ed10261dd417987730316063c081801104860a8c0b888990ef60dcc7118b5908e608dc00e41719112000c38b8437069a0ee41f541498e661cc42a7868506fa17dc37f81e10eee176c2ad843b0a661442081c77505e61dcc409818b071213ec383877b107a0ad40c78633048607b40a4854702060d3438b888d110e1fc4550860f0cc62d647118137086e0eb41e68733075e2b342a7816302e21f240648d3705d5183e3838389107a18cc27d8103069a1c5c4438aa104b22b1c3ba82f30ee6204c0c5877b003a19fc5b084731831040e4098243031e1dd417987730e0e20f43bd838909f6151c0c582ed01ae040c5ac860e846f30645b0410390260bb43ba82f30ee6063c383883d0ef60e2427d854700f618cc08188990e9a001c59b82368e9b1ddc3a68a631aa60bc421b41038eea0bcc3b98813031622240018715086e146c081873a8e9b04740a48afd0d161a240d4874d113222240018c7f0e2a10dc03e852105e11d363bb874d075a29fc21b474d8e6634542a785330e83041428a454782920ad4319839b0d9e10dc00183571b7639441e6889917be223466c8acd075e1f9c3be812503520df45ac87b70fa61bfc08e85310eee0b442ad8bc687131dd41798773031e090c40982ed079219d41c485d50eb2151c2bc82a300220acc6f347079026063c10c877505e61dcc12182ed0e0e1d0206cc17f173a036412c883502e11c1e0c5874d07e604fc15180111daa1c1a2b9c4730565063e1218813031e0bec17a82f30ee6232c2b9874d16aa233615482590af1232e17d82f50e81063e0c788cb119923461cd813f0a2123362c385d491971ea40c7c18f118f0bd40dc899d06271bfc189461780ae3d020c7c7870c2e0df441e818f16b20b641e484fb10261dd41798773031618cc12182ed0bee231c02d82a91b2222fc0ef82ab0a360c9a463cb590792063c307c05d17ba183a30bc78700ae185a45ec44f0a21185e3ba82f300c61dca0c7c6330486204c17682af0c0219ac33d866d0cb235a430b88bd0eea1e1c179818f0ee522f61218813055e0bb46ce82f5031e266230bc83d003a090c40982af0f520bb43ba84fb056a0bcc3b981850c2e22fc31a88bc917f0e6c1d683eb1c4610da45ec58704a21ccc5ef8899069a0d5c44484370e2a042c28d873a8c2f154c534837d0c2e147a45cc63b1143113c2b4851090770dc41b98e408f5f01ac16846158aee112c28844b18ec22aa41c4837515a615142588c271c963b2c30a47a989da) (ReplayFast.packedGroup 6 0x17c258406f918e036403784371026090c0ab800905da1d7c0c586b10362388a037c8c701b21ddc409824302ae01643ba800900de20f405bc55b0113000c636406f855e1d7c34e8219126500762288628802b38dc3214009918e01640ab82431026002400e878703161d6410785450029004e108844b1bee145c288816900250076044806f107a002446387790ef601640ab88130b0e12a406d878f003a1c9c55480b70efa03b422586290a2e0d4c28840b7886e1844343830d01aa1eec5e0401d80de20f446385870012016406d878f086e1dec3bc84a90112055c40980b7003a035416c8eed0bc208e205bc587016d036e00488c70ef61de4037883d0b0e022402c81570486204c5dd8537112e154c42087bb17321df405bc0ed0ebd028622786ce8113231c1be406f801201641ce8812809713843c340099ad2231c3ba805902ae090c409883d04be002434282d906fa012c42084fb0ef6191c025806f0ef207b41e8862b041a1bfc3bb8147021a10dc1d683cc80df1f3c025c061112e37ea004c25f118e01640ab82430012146c02587cf06fa0186265889700c1012e004851b02ae204c12f818b107a231c27d87790ef61dd4025806f06ce31fc32781b880df055c409883d118e13ec3ba8059048601bc44c889d0006219421b808901b61afa044c8c709f61dd441e806f1132000c21b889d10ca226c3f8851b02ae204c0c5805904860bb424f84a1094a02240508cf70b3a02dc06dc0d504b6018a05bc54f15fa045c3db808d000620840c582b503da0f443608289097e05c403383b304c2001c1758777019212e4067808b1c6a03fc05c850703261c72050c8c715fa1b9a044c1ed07a20da4291808901b501be28d81571026062c46384fb0eea016412182ed1b1e1cbc3988a630a9e0ed421b86db073602dc2c38afd014201ba05bc18b08ae388c06b806281430da42918bd1011302dc06a406f80fa06a42ae834a809700240ab881304be062c2c3883d118e13ec3bc877b0eea0ad457e824303da0f44420864700962f4435f82c9058e0d9c1b4886310c2217c4328ba500de03bc5508d1b081e1bb42d5872f0e620c9404684f905c61e440f4404b89f6191c28d877915fa127c25084a50096036c1b4807d011210bc05040899b1e1cbc044873081b71c5c5e988871542363c3988155076a125a025c4fb18fe063c443400984be20f446384fb0ef21dec3ba82b515fa090c0f6881307a2036c25084a5001221043dd86470e2a0aac446888f07660ed45d287e710ca01b40af86c10fc20a54025823106ce08ec2db82d1081202b42684009918e1dec41e84fb0eea01640ab824310260bb41198bf100121df2119c8c70ef620f413b8232801316cc0044277918e0ef2119c4a1118e1dd427d8421086e055c409818b00b2090c0f683d105da02dc00e80d517162fc4155888f0a9e0ecc1da886510a201b43f08433151e0a2414a88bf046614bc391861e81b7231c3ba84fb107a108421b81571026097c0c587790ef6016412182ed01b617743e785e106fa002400e80d517162fc4155888f0a9e0e6c43286c305120fac45f8373040a09dc297851108061a5a102c1bd03be0812004c37d09f6108421b82b515fa184405b82770e5e1f7c5bd889b11320d9c1b4864d1042045c02787b7001101a60de81df0da9002640b837d04ee1bfc3bb84b909fe140440f83ff08821e7c034800901fd09de2ad851e81b7108421b818b15fa037c0f683d101b6035432388c3016e096c17a8277113222744448865198a1c6213bcd8f0e5e157c2ae827685eb036c06a8421086e193c32682b515fa0f441cd86cf0e62367c44d8899113a0da43f8882110ca01f408b86c50f5a1edc25f826100ce0bac768822905ea18a4353837c85eb10d4573809301fe034c28284d70a05096e15483710442096a05bc18b05461b3c05b837101ad02de0c5863b05e6112c71180b700b90bce79280110ada1442151c44f0a9a22e213bc0db0c9e193403681a90fc201f414a836904ee1b1212fc8c70ba904366318daf0c52113c228844b0d9e0044711810c846f1a2c20242118d4e1b4a107c7590af21ca41548bb8838318a461b844b00b9041e088869b020d06e65e88887093e063e5508bd90b3901660ab8243102601640dc82f50382063c4cc41c18f5206e62ea88130486055c02c818f8ec223340c581b10c2e01720b5c75b0eed055e6ce81c10ee9016602c80d9918e18d2037c84500dd028644d8899174a01be44486b30b85016640988c71ad220f41e8824303da028442087750eee055c3e787790ef618cc176816b02fe01645e2889d10ca063c16c8a6700de061406c86c705120fd43ac875e831f204c12180a11082231c3bd87cf1ad220f41e881ed0eea055c31980d90d7d05fe2508689124615820b5c6330d16363c44c889d109e21945a786c10f0e0a2412f8759151615e4037877c80b3204c4638d69107a0f4412181ed014221043ba877702ae1f3c15a877b15fa037c319815f03521e8c3ed80d900b205ac25d84bd04da06bc2de8843109621145508aab10c21b1c0aa823d0096026c168416b8f42207c4248865113616f436381b502a901663fb8a670cd2061402c875e81b3204c46387790ef6090c25480d90f0d055e3e78779056a1dec57e863309f619e40a3815715421fb44118bc50ac2)) (q (ReplayFast.packedGroup 6 0x5ce634862e82e3150426580ad001e00240b98cd302e2269c4ea89e9147a26fc2f5880082e302942a08173004e003c06384c70812132c0568009031a16042ee8b9b02e1063666980090f9e1e343cc87050fae21d41a78833154233644e641738a82029406384c70812037c00780090e22050411687cf0e0a21dc43a884515421bfc5d78415074e08620a6c567031d031e2a080a5018e05340a0800f0a822fec669834d0012337c2c080ad0bba1f5c1e7414d818e029406f800f0012161c3e7870510ea22043f6878302e6269c4ea82b5031a009c4df8b33069e2cb43eb8127029a1e94119418d8a821c0c386834d197e1f5a0b9c7cf001e002438288750fda2a8443b80c7014a037c2a08173004e30b4398854f031e34542af8153135905ce2a0870302c315043868e210b2605161148144818f02942a080c71d76003c00485810282177426d8b9b03d5050626385810832171473540c7801e00242a087cf0e0a21d455080c711aa21a2063c54103d6131c63485110a9e088a03fcc2d00fd029636880a50c6a1d3a052c54102e605843a78cdf098e02945fd866119ee10640a0805d049618bc7688452814b02b4020800f06561f3c754887710fa21d442288650f022a84052834d0282031c70586ff0c0e082427582b5041502963e7800f098e010419580090e1a1c9c3198d55003610040e886ff0c0e082427580a513aa28944f48a3d08622632052c2870052153c4da84df0bf202920b0c00f001215040c6874f19be02b4263841902c20d340a08e2119a6009c6a585dd1d521f5c43a89a7154205c20b0c541031a1d3c0078cdf1a8a05843938027001e334c2a0818d0e9e33dc66f80ad00820cac00483c91d7a07c45f18171134e275440089be83e302443128dc282c31504263841919ee391403c86ff04fa05820c6c00f001215043e78cdf015a131c0c684090f1a1c9c1a682b50fad06365e4840682e7003c0b9874e826f050409b8257099d05ce2a08cdf0ace351428a40e5834e2a2a00cca19074226c2007c019160615246be8789001e00645818549071a1d1470f84731275003e3c48019001e27b458186670a9206341c6837b0e9e337c0f880e480ff275403f8970801f1e24579800e80ff26fc49089fa801f00641bd8027160615240c6834d001e0a243e787c1175e131c204846f10d201fc20a854f1136227c2ce8ba50f0605cc1ea821884ef36a42e142578a2e2d2c28a420f8bfe109a0f5c20f03d6270a03dc1471929006603d80190a8235020d2c6f10a09006603d8bbb034a19a443d883f0a92152c29b85410ed6095c061801914a231a452a8b46803338cc110885d043601e400c8453059106960d286fd00f615043af41a580f620fc2a4854b177614dc2a0800f0512095c06f80c304ee0d543af84d314a2106c0d282a10e0a009c43a8aa1155e28dc51289bf145e169c32d42a19432271c506897f136211a46cc41a59df2069442e425780f615043c4407b857e01ec37e807b1b021d7a129c9b117de2e4a03fc7991736249c66a872e80f701fc03d82c6841f156c11141eb93e627d41d38cd880ff1c9c39282d10ed501ee007828905421824263840905b6195c0078d7d05b6131c66f80c50c120104144872708523554107801b04ae094c37f87970c0e081c0f5853d00fe01ec2a785731c490b6e66f80c51c550a866be8788835b153c391418d96060dec33a8419078e133a007c2db18ce1dcc007887b05b61d142a082a1035a1de466f80c50e1a299c1bd8b0303e207bc072c4c701ca31a431486ff15da21e40c6849085b70a84007887b10221daa15fc5130e190a86007887b054235f45dd854b0e3e166c1be86951bfa09243cb42a1801e27b43c3877309ca0cba007c1ad001e00d43a182bf0a8238b46c0874505422c0c23b84731b6224ea15fc2db001f1df40d688c30f0a0e9c175877b19b212d444d87f1104a0b8c6338541086a1dcc31a877718621bc416082bf001e153c2ad8510801f1ddc0668afd09b207bc00742eb95e60b8e3c283a7035a1fdc3c382e30a3614dc5dd8b7f0aa6226441086350eee139425c808b0ee6140419c80c301ee2172171c7870c6a1ddc2728d7d0ee50b462898ad2835b20fc0d683d7018a0f24285872708320f1a164c69b1c2106960d28018858f319c3a7428985f22c7c12f427787160c6a130c785102a271a12fc2f707b61e1212dc18b0361090e2a98b8884772e3444b841917760f7a11cc2b5059d08ce20f80b48433272430185ba841f19f40b4c05d1776132c0a0872682cb10dc19c8dda82af1f3c3824147955e14dc0a3815715521ccc3988ad90a9e144422581650dfe05a20abc1570e6506e628b8a87068d055e55785370a9e1554288851502ae05c40b4418f98ea14420b8c6ff082905a64978cd913e5055e29b870d17f615f20a3c5370e561dac58480ef8e421c9412c85110a2a11ac41a40db818a2a542fb8b950832105c02e807503be13a206cc6210c3a1a3421f406f98c61b3c181400981b200243af405992de18a2004c05f0a5a231c4098009048601643b0806f190a0df2037c8c710260024176824302ae1ac40c5805f1ad224cc25884fb0eea01bc7118437000622641cd8761107a1a144ae873680df1d842978e61068a1b3a02fc2431026002415788c702ae0bb403784fb04be062c35889331552) (ReplayFast.packedGroup 6 0x2a8441c878312b60134078819f013205dc0a38553028103c600789d30e7e0912026c04d08c6119422e85bf1af61bb42d585a9192614143da809703d10266007870510ea2a844ad88810f0621dc41087e5108a235c0c4819f06be35645b282cb0b7e026409081270de20ae40d283d50a020fe41d4855d01e1067e007895b11ae125401b818d87ca15442ca4189801e235c0a383d8830b04f41e883550e0a21dc43a88450fca2a843f6802502c211140b2817392f2139c64141658ca61c1443b8889164e194406e87e10532023403e863d10ea1fb4550887d0f0206cc0f98d3b132e075c38981a906fe15741df4161801e279c039c4e700e5051e097813105a5051624280788167187430d8a99087a02cc6254017895e062400b40f9875a329c07c414184e213b41f4413d8626264a09ac1310b7a1274120834a82670a9c00841198ed2053c0d4823715aa1fa2083c30b0882025c2af850681eb1bfc4f740ed86ce06d46d540bb86d22ad409787d6815f042c6068106811f003c01a84fb15fa0f2c145878480e3184c4e1401786e602ba007c0bb001e023c00b87770ef2005c27080710f0d003e00b837d011e1d7c00b800f0df600d43ac808f0eee05143fb82d9026a150425c855b15c60592047c08f01772adc00740af8d9e0fc2047c635002f005c0078747073a023c4a38541155211dc09984c8811f206c00b4047862e061405f80f4802f005c09e8c96802f011c2c58016808f011c29b80170232058426d85370281011e05780bb001203b4023813d0122023c12140bb8012011c00b811902c204f4007808f048617746e1823b0cee2c042c0408f8d0e07d2023c13d1916293a00bc0af008e058400b8267001d005e00b816101be04f40048cd314a621dc43a8aa10fda02ec076808f0aa61d5205dc9b1149e329c1d68a6309a6054a00bc017015f04f47044017802e011e09e85d8802f05840078203015e002409e833114a621dc422884f10fa219443a8aa1002e011c0078375027a14dc0a3872707362f240dc83e100ed011e5298877108a213c43e886510ea2a8400b8e19008d005e2ef8a1117de19c44cc8641151602ec0cb801682df15dc03d40af801e02bc076c13d02c2293c076800e8233046400741239256317415e83ad024501ee45e807a82d3144428a8b6f126105863c4813d8a82003c3ac8947027a1c82072c03101ca24aa0aecb61035a278a0a2c26f001d01c6038800e826b003c3ac854115c609bc29d8071128e09645518aa9110a3a2208fc33305b900960128021004635ec45540fd95421fb44ad80f998ca11ea077c5fb082503960cf81da8177169c53540b587961cc2042c6a7010a02962b68010810b1aa4353807b8022044428a4079826a1a42029ced90901005e5b08cd90d0e11f40ae80e4801f003c1be86ff02c1003e029800f1382003c05284ed138d003e00b800f1911006615c8708802f003c0528a0e801f003c052801900f619ac1fe85f30b9a005c4188795112e2ecc1dd8bbb0175005e00c85f30cd6173462383fd001e38843938bbb002e225c12782490dfe072c10d849900f21d2a03dc00f014a204c00c85b3192a1dac58c828101de0e8407c82b7069e00c4015807b1136226444f87e70fea1e0c59582cd19fe13c45268335010a065c0db80970f861eac05a402b84a6284c4ed889b0bd600aa07cc00f014a2daa077c9b1136e26e44d586870bd6090c5c485370a9e03ba029c6fd00a5017e684816e8033006437e816080ab02b41854053814a293a00cc0a5192a014c0b0800f02d2006402f800f09a602943c385530f0a10dc1d08775069e30b408f83051136226444f8c490fe203e43c180950466015424d4019801e02940298169102600640a28cd3004e30b444d8899113e1f9c3f8877f0fea1e0c13084f10e0a20c427687bb06aa264c4ee81ed0e160d3c52685fd059a178c5f68d3f052d00664098553118217d44e38a0d1362266400c8173069e1c1443b887511021fd45508783066e17f41ea80fd09fa021c1b78c5e828b271c4d881730ded014e0a280a50e22014a0a2c161028a18d20b9ca0d0bca276a0b8cdc90b1905160b0800f014a204c0b8814509da1bfc4ef4145941a276c2f2870510ea2a840a24171814a05c42a98c8b02c105c6052871102d2014e01a8053045905a60b08635001e029440981610a6e063c2a78b6b0f12132c06080ad041e0d3437f828711361f9c5c04161814a1d7a00cc019138d051657a89c6823f1e143398e670fc5031e22581070a2d02e62fd81df0bb5029637286d1014a003c0048541018e1e141e580350eea05840a2843701721ddc26584c701821c34533838f176e092c0b98cf70c563b44317868508a6047c55640b9801e031c3ba8785014a0f2c01a8541001205840a2843702e2003c2a08bfb176e198467b834f056a002466f8169015a02e410f862b0d0a3a6472141718eea10dc1a782b50a82337c26380ad18d20b344428d4d0fc505162a083990996131c0a080c10172051420d4161856a1dec57e877d05b233645b4889b1132227c3f3878302c2136c21b8c9b069e2ab4018819d1a1203f40b741618ef61df466c889b174a0354263814108121f3c61488c2818f02942a0800f018e132c26380c102e21c345338161176e0e3c125817319ee18bc76884530566159c2ce85c70a29)))) (q (q (q (ReplayFast.packedGroup 6 0x1a2c3448155194e125a028ce1902c20134000813d0b0e14b40ad800f0b0e2c543828877111231fc35b802900a223144d9848d1d2e00943198a5f16ee1c5c4e4832508ae05ca028c00f0b0e2c543828877111231fc42286b70052191c3b78d5b021a1c5c192845708be329454e89750d0a01440b9c8d90d06113c36783e082b7003c58a870510ee222463f88450d6e3aac48382ef1d460da4192860508c22a740fc8c2a820f003c4f3404d9c32013408381ed00021adc3e78161029204f43828877111231fc59388750fda2a8443e8865108a13bc3238d5b029701f43ee81550d82265c11b410782c2000435b87cf027a041c02641498c9a14845bb41078e0a21dc4448c7f164e211457285870c8e1dbc02a8d5b0a420b1401b84e7190602961c9870510ee21146ad8875154221f43c08821036605ec1318d1b0dda1bbc224810702bd01562ef870510ee222463f8b2710fa21944228ae509de191c3b78d5b0a42037403e808d0fc2207440684ab115e1fa436381b302910006429804d00aa000470c4085891a00961088c3e8003003c000852d004a273c4678a3b089a04f202ac0a5004a000404280551c31050629586e081c7271c1d3812a80ab17ec09e852d01c6123434f814100aa1bfc60685d1089e10ec008874b17d5050650586ff012b1d3c15a80df0c7e0d8452f8a81199a223444380950fe2040655083a715ea1cc4566815b09aa0c72071c5870bf604f445480e30d2a009c080854f0ada15a45ef82a500210406296818e81c7282c38b888d110e224c3bf8aa10f061c142f289ab138239cc4f08b251ca22e4c7268acd0d1e038c0a54085801e04f401289e70bca1c1443b887515421fb437f800f13a627e404287b30e7e169c222847a810b003c4e9808513f102960078025000204f405288c51446287c4e4810114be223444987e70f0604b61d382248203003c51181010ece0482080c00f1446282c31989810a5a01541aa8101136502960078025027a02945888a3b130e273c38281b310ee211444487e50c9102960128001014a3862090c63314161a5431586291a561a8c20940f58c5623bc37182730561029637f80a481cf039c28740a58b0e04f405280f5021a179c4bb897b06c20e9c3e28a80821b1c145bb8877108a22246ad8a5f12721c5c11a897681eb14b42c386331416194c32880551152334c1aa8ab5041602ec010834a814b003c296813d105e262c25389f9014a21cc13b803f8dde00fa052c00f13a620bc382887515421fb409e875d10ee14b43198055146a021639f82b515ea20dc36b40558d2a084400e8c631b5e029434b4025804a0132016c3ad12562b3435286ac804b0004012813d1c3200b40b0852d02ae21dc43a8aa10fda0ad463289970f9e003c44489390b0e233c00189b900aa1c5438b832508ae0d341628a3108f601441cd8be50d060bc45ed81b9049a3a5c089807388a218c2016c16100d61bfc29687610e9e01cc499802d110e0e6c5684025800204f40128a1f1c32003c4c08a230a5a1d844ee8355120a040443b89b31112015438b834d09e625940c5802d068a077405240558c66014450540258dfe293c000813d00aa1bfc0124055801e00042968587027a2c4451d88cf0c4e261c38281b310ee211444487e5058a24e46528a3100a218cc38a8147069501460868c6301090096296858706aa1c1443b884511121f940128071000624e402a87150e2e0c94652805080ab18cc50586950c5204346348975099e334c02a4071801e3afa000c04d0fd61bfc00080710e0a17940b0813d13ae22d44e084b90ab60d8407a83a717bd03d62da8486800301c40b080011c321c142f287cf00d61bfc03988871542275c3a781c51a2901ce3b08717069a124c3a7407182c204f443b877f00e61bfc03885e5116a03d2038c7e5108a009407a84e700e103d630989c080e705840008e1910ee222403986ff013324944fa4073855e1d840358717069a15e43e0406b8bf618cc505869518a90006000804d93ba139c07a4001801e04f40268a43131a20ac0d9800102f62ddc13b86ef0a3600fe204806b061500060078a43131a246c43b8889108a1f940d980010c922752000c00f1486263448d8877108a091c51b8a3d0d2a18cc31484351112329449c88db164e03743f0887d0f0206cc1e881f713d2246c43b88451112329449c8b27022e1edc04688210fca04040d98d1b007e0064000830b05960dfc3898c92809b04f4026807306aa0262078c95b031902660b9809796ee148c3828877108a356c2908889127200dc03e88750fda2a8443e878110421f940d9817b04c61bb42248997047206a404b855d195e2e22039c00f009a04f446b882f1316129c439870504ee1bb437785a70b5616a443b8409061621143f28821129a04b4090809913a61c2c046880d00e622ba04cc00f015a20bc3828875154221dc3fa83d101e20262090c00f08c2116445984fe81e3003c417870510ea1fb4550823109a2285c2a9899716920efa04cc00f025a235c06e80370fb21ff40f3836d012e0eb419d873104d6085a026c13d030a013404c85e70b6a25dc45386ff12f612e424340998e0a21dc3bf88450fca0094309870510ea1fb45508977088a0592026c00f030a04f446b882f1316129c4e987050eba21dc43a887f11020cc442287e51042) (ReplayFast.packedGroup 6 0x1f1c01f889b113a2e943f88865035900fe6a98bc5046d00c6296848d11423a5c00886cf17d500b600c814b11861dd401a81a5002e1dec3238437056e3c640018031111a1fbc44c8ba5075e329c01640178c2200643bb81b70eea230c0a586b703721a5401f855b00d6069c21b8c371bf6005c2408779013614842078a570e29026e25c8151056a052c0d98dab06d203b457e80370892033c04d88430fc633246d682ce813712e42ad8aa11046354c1388bc5028a136200bc6950ec20abc2fd8c850dd2005c606406b8d2a1d84461814b15fa18cc0358481013610dc6318c371b5e18a43218dfb087607942ed86df0c5900fe0db80190eea230c0a5803f086e000c1ab87ef028236ac0d581b3090217ec09f876c82831a54461814b0c6601ac3158481041a22941d687e30fe60f9a01fc52d007d026e0d9800315b60eb43e688990a461ccc3988acd0136157c67181a881df1a546318629028234ac07741b980320df20dbc019034a1ce20d6c7dd035a1b045f68294835b1a2c11b8699076a0b920d3c7750112052a0d2c0190c6904fe0ea892a801f003c09f41a1801e111a09cc00f0271067e00784f4821f003c087418d801e23a20c4c00f0e7d06160078a348303003c3fc417d801e2e3a0bdc00f0f7105de007839482e7003c7404171801e3aaa0b7c00f04550596007882e82c3003c700415b801e19fa0acc00f0ec9055e00787668297003c27d4147801e274a08ec00f1475045e0078a1681d3003c52140d9801e27e2069c00f0d01031e00786828143003c511409f801e262a04dc6530d99006600c800114350156296829b00f6112c244403f815e015405085168033006440d800f0032000401f8c950ee2283c4ce870510ee21d4444884f15421fb45168a290126000c49c8c050ede39fc6e289b50a360574513809b02de293a04dc25d012f265c63e40938ca214945bb4055815e344c026c5350cba031a01fc03f000228bc04b8055000200644ce8a4f141e376426986b70e0a21d455087ed088a222449c88c90bae301408b8821000601f442b80370f62024c261870510ea2a841c987d1109e21143768215009a156431e8b83108e03640b881a0809b222449c88c90bae301408b8821000601f442b80370f62024c26187c7011a1e9c02681db0e0a21d43f687ad0de20ba404f84f101a5024e38288751542154c1218d9b09821474138869109060b5c3a9404d8de201341854055800200644ce8a4f141e376446486b70e0a21dc43a888900062a843f685d7180a24e44da807d006e215c02a82b5104e2ebc2d38449015e15640498557088a31f2049cb8916e61a1404984510c621464113857680ab2a842a98d9b0a3a15641df404d89e2026a00ccd690002013401f8019133a003c2c387710e0a21dc42288c9058a000c4da8889127221d4550887d10ca07b45148a2f144e13bc323876f13961c5c0988055069604d430284570fd21b1c342815511b21f6c228844f08921b3c628809280ab28a43b787710e0a21dc44486470e2e04c451784ef1272232443a87ed154221f443281ed0292052a00cc055007e00045178097000226744e583611192161c4448003167a24e452f8b29136a289c31986510a3600641a5848d023a1a6c0e04019800226744e5888914be1f9435b80190b72371a00cc8891272232452f8651164e045c3db804510b6023403e87e506c2356459e800310422114382864910ea22043bf81af15421e0c2b7837f029e0ea44138c7d057600642ae8705171221d416b8aa101fe0f8c21c850680ab015443b803f000226740268003136a1594052c7610926096c71140558002015204bc87700ab37643824051801e28b2026c001145e00fc02680011b6a21dc4448e15108a23243f280510c22161c04b89391452260c323876f036632940a3834b006e2b940528054812f00046da88771112025c4e5898301d22ca2099c7610d361b8437184af0265025e3a883d10d6e38546da88c910ea2a8443e8781130606cc131814d02ca025a0a6c52d0299014601f80010b0e0144026410d806e00ec3e88e0680a3282c5d78e151b6a05ec43b88a7058a2612026c001133900fe0078a2d00031bec007813d000201345218a2509de177c323876f14a621dc43e8875108a222400188650fda31fc38b8369007e117c2308ca5093a1fa436385c30dde09940be82950fb60b946d387ff02b20eda01fc00f1486294c43b888918fe21d43f6887d10ca211446d85df192a161c162876f0a3613bc323803f056a01440c086c080a3037442d8c01097e11fc349403f999200fc0bd404d9c3200043dd815b118a055c026852d0b0e01440f68161000204f4382887710fa21d4444800310ca2a843f68c7f13661234012863316ee297c38b83690c0a2fe40868a9c82b701342c3805103da0584000813d09de177c323876f14a621dc43e8875108a22244328aa10fda3a8c63f871706d218143f486c70d161a240aa828f0fb5055e00086b702b6226c3bf815682b7003c09e8001009a0584028858702b61adc61586ff13de2874755852d16c233642b0854f0ac638fc1988511086a05cc43b8889109e186c30f85af18fe069a0b9c0010d6e055a0adc00f0d6e3aac0f684ef0bbe1dbc529887710fa21d4422888910ca2a843f68ea318fe241c09a83250dde117c3f4810d8d8e)) (q (ReplayFast.packedGroup 6 0x81415480628133001404c4061864e131c03081df037a301c20c815a81770ad438280bb10ee21d444487e515421fb463f80231b1e265c04140ed832a076a075c6fb0065039e52780d38dfe00ca04bcc7f180a37140d48cab00f9020e5728149005d00ce02880090066267202ac64f0d8208f438b403380661d4201dcbeb15c200e600882210c75008e0108023047100ce01c80330dfa28bc69082b50e0a052457280bb10ee21d44448aa10fda31fc6c780968067134c06980390322161c0028d690ace28bc15a803b01ce260c43e88750bda07644328aa10fda265c2d1839b00aa35a45178a2700660684041403b8322034c00c8117064200ea069c0d31339039e456898281a700e44da800310ee033e6908704802312344508010814b158c1d887328077159c0c5852d00c612342ce8511053e122c0084039800a28a2016c9b3088626c2002c0090009005628d8200800f0c1c5228ab4800b001437d87510dfa001601c802d000e0054047803b00860ca43a7800507fa17cc34f8d7f030e19ec546805d1aba093c2478597064d00ee016800707fa005404783bb0a8603d201cc02d011e001c00a80390e9e1d841fe8005092635841dd40058be6010c00280630b9a35742c74039811e00b400380150e9e1a7c3b085f300c600146de40158dfe001e1be8a2f133a023c0168007119201444e58bd702560ad42b5877f010202b438281ab01da132a003c0151d76033c04780e7002a00b404780cf13d2034c075883b1bf60ab40038454802b033c0478039002a00b40e780430e9e060c3b0825b095a00ea00ac039019e023c016874f0ec202940c5825b0086388c01d81dd0cde0ab400a80108073033c047803901cf15c40c187610362167c56486a08073033c0478761005a20ec06980eb0a8637ec01c867b055a177438288751542001c07385991d361a14398839b01f5001e3b0818b1de207741f88011000e0452075c83b0ec223e426580110d9e0a9c07580fb865a0fb2069c83b0ec21804052803911f2132c3678ec8819f0df45178051133a26d4067802d0b66000c40280271192272c09587e70259033e4ce80cf011e00b44da8051000621dc38285dd0ea2060c3b085710b3e146c07d40cf86fa034c02840399bf60ab42a1867b019e1bac3718c1f0d6a00e42cc8283050a01041f98859040e0cb2069c0d3133900e66fd803d1aba17343758c1f0072164425b84de81a7034c08c808e81f72b6c0d580fa8233146c01689b506ae2b6c55a81ab01db177407d40e7865a0fd2069c751133a28bc02880e71152034c26580ad19a6009c1668ab90fc62a843f98c2d09f22bac4da40e7933a28bc028808f0ec200b426584c711f202b425b8011054e039c07682b700060d5c59288990fae18cc2ee86e30d0a0a143978d430a9e22ec26f40ed92b213cc4d540e7800a018c1938d5d0bba039c38240d381da023c069802d0e9e0ff429680050996254c19380c1180503b637f80d281cf21dc00189b481a7023c01687010a5a132c2b3811701a61444076806316de357407384de822f14b42b3816881eb1d3c0028269064d03b633d813b0db1034e2968567064e05a2067c6590265023e1c2808e81631a5407a409b84fe00dc2908714811f06441be406b933e247c2b789cc80bf14e402e403f822e13b4083403d91ee2f32016c02d0df606e2016c1b9002e006401a81b70eea052c016803d15fa052c46180350f0a1adc01f843707960ad4035812b01aa1fdc40f8a8117be135c28f402d836e0064461805f005a10dc05287c0805b00640db8761005a147a02fc4810bd21de200bc019006a1dd4461814b002e1e1401e805f0ef6191c53080ed111a223c4438893174a1f9c3f8886515421e0c08c83cb0ce6107c72681270819017e00b8019029600f43c28035036e161c3ba88c315fa1adc01f843703720f2c04782b5084615ac0958081174a1fc40d7841f00d603543be87f70b760b14243880507f6017a035cafd029615ac056864a807f0adc00183a1100a22643998a6d0e6202040a7858504ca06cc0da8654807737ec0c5825b1c4601740fe80a90e7500b600c8775036e0ad42fd82af0296000c1d687ef05ca0b9c53c81d501921dcc3b6825b0af2095471a401787a2006401a81b70b0e1dd4461814b15fa06943bb801701aa1df407682c510c22264016877b05b234a45b085610d8214b42b188b702be1f6c0aa8387108621340ae402d80321dd457e81b70b0e230c0a5877d058a22643f780d501da1fdc016855b097234546a982710d0a0df434681a7086e00fc24081b3048e36ac672884306d20ae415d880b00760e8a016c1b70d6e00643ba8afd0b0e230c0a5877d058a22643f787cd01aa03b43fb83d10a5a0df40168437091a1a7c01f84810366091c6d58843109221344478b97064a116c30d86210d1e1a340a88bc5097612f40bc85ad0ae900fe0db876100321dd405282af0bf632143b98bf501a6306c711824d0736321c0e1402d8eea052c15b8dbb111a221c696881e802f00640d28777006a06dc3ba88c302962bf400b877b06fa191c076802d006212e40358481036636ac1b482b503b2054400785ab0b52148403e8037009e00fc224880f1136033c5d287e70fe222bc16782e702fe0ed4058406b8296230c3bd864701da0f4457e81ed056a003c290852300fa) (ReplayFast.packedGroup 6 0xf04565401380b614d4009407d9b9e191c1e08a2480f32de400040778212095a036c6fb000d01ae3ab8be1138d01a637f800680cb35f400040618e0a2acc483403393722cec4e7402d83fe00b428e8a13138e2e8c506402f8d960002014c0010c0234e2003cd69000d008e0248000800f28bc00389b50002277c27384f312ce12cc4c184691209008607980008033277c2f88982802f000418b8be880130004296829b08a2112c6a484cb0cbe05d403a40078e02014451780091c2a1c1443b88c910ea1fb4550800709a605344da83c10052260c1918469057a298c4958c5d0aba319403c81d7019606a464d826c801301446ec8a2f0e0a21dc46488751112001c4da80090782286c00b82bd075a0d4459e80fc802f00045508eb113960c8c51483150ec2153c1c08baa80130534003c051000e26d45178e151b6a21dc46488750fda2a8450d88890b12283c191809319522ff415e8c650aae00ba003c007136a3764000835107a2009c3828b3b10ee21d4440833f0a3622245508783119236241e983d5048a119403e80870d5d001e4e580071bb21c1443a8aa1192a283c2a98322800f3764000800b062a1c1443b80070dba016c29a844b0012145c03b8f24800f001c40c400b8002030c6be85390a6a2152004c5350c29001e000829d144d001616180018012001c00080330069000600b85b3000e01943bb872b000a1dec00087850eea2bf40a583cb0ad604ac3f387f1044a0e94402880311122a8452f8b2918fe15843b4800a802f001c03287770e5600143bd80010f0a1dd457e814b1186005c3c58a61111a221c3f38aa10f6615843b481630f92108c0768dc680171934097802e800f002c09e80068017002c03280011026001c002811d020e17ac38288751542006406c80050002051c39583a715ea056468a854f00c205ca00cc6fb01d1002e00386fb0016019475d400b80ca00044098019001601b401085dd0bd622d415a83a7010206ac2e7863301290086010806d00160d840008813000e1c1455a806910ee21d4440877f0a3622243f28aa10f06297c48b8023029e1da4319806b012e0214071402180da01940008813004217ac4d580950d721bd2037ca3d11b627a44df85eb033501b6395800b06c2000440980190b6600144678e0302560ad42b584230fce1fc40ce823f1666107c40180e10201008666980010e56009c005836110261c143eb877f004204aa034c00b06c200044098705156a21dc43a88810a4622243f28aa10f0631fc38d814f0ed2020a032c6ff000d00ce37d80068017000400386ff0c7d001e1be800700ca01c2003c0051b86002c17d82b500660d840008813000d00ce00586fd0065000e2908523006e11e400140658dfa002e1be8a2f001600044098051133a019446486130efe033a005c001102601444ce8005119e002c3bf8dc30e09019600089ca80c314b4436829a8067000431f400b80020014701812b139d000600480330df60002001c7d10afd00060018001006a03ac3bb855b00c2120403680e700ca00143bd877515fa052c3bc85ef00d2354c44d88990fe2222463f8b270016160c3be817f1882026c146815f056a03441da82e6801700040a587750eee354c44c8889164e00143bd8c7f1042226c41287790ab612e41988611056a07bc40f877300162dec27f8633086a15346b98dfb064d002e25c85b315fa052c28d8521064e00dc0c987b10b62002c20e83ff09b2141c06880fe80d301840738043000200d4075806d00ca001434282d901320d746fd874f064e36bc75c8b59015207f2030c06d0006039c0198065000a000401a877b029603ac3bb877900de354c44c888903de1dcc03080690a362e2c3be406f800a0b64034874e80db000c0198001006a1dd40a584370dfe02dc3bb4003800201bc240806501ce001401a800305b201b43be85870ef61dd457e814b0a5a1de415a80890a9e1454288810b08ce2bec6a284cf0832105c711805d0d2e08740df8c070686075406040898bde2d845f8888311322274148888910ca03ec5fb406f81d6019401980e701ea1d3a036c001017600d2001c0e70066019400180d71c4601b4151806e80db035c711866516b218ec0694003800203ac3bb8005006a1dec3ba814b0f2610dc0f682b700061fbc44c80a5075e158403681250f961edc0448c5d01ca048c26b86f281d71bfc01940e7800a1f3c00b40d78a5e198c22582a305e5034e085827d002103061cd8b6881771dd40a586f5086d02661b98e2314ea2d6420c88b080cb0e14019c37d000303ac069807100120002014c3b11a45000608a80d700660004069800507a200a404c88ab1342269c4ca89730972156c45685ed171221d43bf83c119e22a844c78b73064e146c03240998132034c75d40998052035c04c8005012202ea04cc0d3013100a606983cf01a63aec06b80d3000a024438288770fca010c01480e7031600cc000852d0996131c19380ad0182106411c805d035632dc246822f1afe078c2b487fa81af035c08ac0d30e9d03ee6a8832481af034c1e780d31d76034c04c80fb022a00cc00080e70642062c002883b00d2018428d8dfb112e035c319839b16ee0aac2f58c3480c30184034c069064e37ec3328896822b04542f580ba822b275c05b89aa81f700cc00080e701eb0c842fb852d064e))) (q (q (ReplayFast.packedGroup 6 0xf40b880870106059c355862a807b007400c83db0101006e29a853900fa00fc02e40019c32293c00d801d0032029c02f800109960f6c5de860d0a72146c5bb8633012d006e00e8019000e017c01584cb099a006c23a863302e201ac03e86fd023d00a637f805080330064003803d0052293a000c139000102a65788000814f12cc00040a59b1a0002050c1430001027e574800080eb01d4000409b8a1a000204cceb10001025e1ee800081272a54000409190ce0002044cdb30001021e42e8000800b00141b5408385aa000203fc203000101f677c800080df1e5c000406d87060002035c379000101a6062800080bf030c000405586ee000201fc1c9000100f60008749018635f471c8db305aa21ac1e1873d158100a637e801880370004061801d0056132c1ed851b05fd006600d802900d200640284029807e0066003801b00b6325c00d802900aa006403480010036001c01480550bba01e400e80130cf619b405f8ef90b9600f202ac01b00aa017c034c0010be62de41d5405f8002006c02a85f316f2001c014801d002618cc33684a305da017c5bb4055800e006c02a805b8346000202ac00100aa006c014801d07b61c1443a813913960e9c1a0405580ae007400d81570002001c014801d018629446be88910a7219ea019c30f0001009e31d80548037000400e805b0142009c019809f123621d45508877108a03a40b280070186006c0c4873109961a145288e390a7e102477c81ab186e06142df405b80020074013835507b61c1443b88890036001c0618d7d0002146c6fd82ef06ee36cc18c405780b6000202ac055000100e6057827d00720d2202ac0af00a9006e00d802700ad017e238800080af000406180070996294423a819f1df2106c02b81cc80370004013801d02ae030c000800700fa132c26685390a6a106c77c805d00363a9c43586ff0c162a0a02ac5170022112c19e4027805600760008203000f001c00e83db000e007417c802b003b00740038c4d0002001c1768d7d14a211d40b0401d804e00740118eb2804f00740038023004d007600e878880930d34016404180920002019c1470622027a015c3910001009e1808966803b074c0004007800e01a4038400980022a54746802a800f001c37d80088027055c59082788013017c00480070026015400e8027005602443828b7710ee146c444806a8057000454a8b95096605f423b804100ba036c12c81c6804f000400e80550026017c00480070c663a2c0138a950c6e024401989cf0a361474041802a803b017c308802700aa001c004801d01221c1443b888916ee146c009806b810601aa00ec01d0001009e00080550012001c3198a9501221c1443a87ed15421dfc43b801300be1f0406f802700de024c68a8e43185a2abc6c786bd0abe04a40a989a880ab00040098009000e17cc03c83fd00ba03143e08e39027200047588a4e80270004004800700aa004c446877f0e0a024400ec4b30f81004e009805500be001c1cf851b000235f43e040138002015402f8009004e01bc009808716b1004e00080070012015402f8a950026084404880470e0a105c43a8aa10dfe1cc461684250d0a153c315827b0bb617243cb801d049605ec28a40558002001c02a800880c3005c3e0405f8012005c3e08006808f000458981bb00be133a021c0610086011a030c0010be609d2023c001008e1f0202ac3fd0be601e4043805c803f17cc03c86950faa2c5c3cd8ce71a8e1bfc40485da801301b40048a0b00fe1f3c030870516ee04c443b887d10ea2114444886515423a8c044816f176a007c777868716c2060402a8b4f0d7e13dc3024089800201fc3e7800900c20d34034808880ff0004034807f06aa293c024c0490e9d01fe034809700fe0024505870516ee21dc43a8523108a22245508ea30e2e2ed404c8d890c7d02664df89a901e20d8c04d409780d201f204ac51b061101f60008a4f0e9e016e2968d7c805b368c000400980da01f43e7870510ee2224004805b005a07fc28d8083800235f4265810f098d01f602d800900d200046b486b70c22001c429802700fa221c31f874f196e06646be407d95421fb468a80831359016e00386fb000201a403f87cf0e0a21d43f68aa110ee222442280090c22024c04a807d0e2e0d3402d8da31145016e00087cf0e0a21dc4448845012a01f438b834d1b46016a04aca9f1d45024e51e8083137101fe00080690c72293a004c0091ad201fc03780090f9e1c1443b888900fe07fc28d8875154230b42a7818e80df01bc4ea407f800200243e7870510ee222403f863300d21c5c1a680899b461d3a03fc005000e0f446b480090f9e1c1443a8aa110fa219443b8889108a01fc042868510de13743b786470fd20154751871708be04c41a588290b0e298c64a407f8002001c00986dc803b000400e8629089618ac03f805d02ee087c05382de80ff00740828dd102110026000808901260d5438288750fda2a8400386951ad21bfc527852d001235f42a7807e8127001c00086950126303432f80c50a72133c6aa8c790802339c698409380021bfc34a86290c56007421d80b91a6201d40f08d8b19cd022600380010d2a01640428c0d010f031408140858002004c315801d06663b8c06281fb00e9016600086951d1a0162041c2bd01f102065888b7680b7) (ReplayFast.packedGroup 5 0x3c3c288951bc21a1428d818d098d003e019800f00271bfc03f874e8023003c04780010066001c01380310f0a004c1cd88c300161204296825f0022188c1a680330d5200cc0018c63044e09f403986310226112c53980c68027000c0008033000e009c005848105262c44461803b0d0a3a5c5ad834d05e1003e00380030002009c0148013086e00d4461864700162c44240861106720eb432280470eee156c0078d1501162f7c2918521113216a42d58359006e1fd423c87d11a65004e0198001004e10dc01a83390dfe004c3b9802d00ae01943c282510029004e00180330002009c00380290dfe1ddc461864700162c4424080cd05fa317417087ef0fe21e1c4228889113614b438a871714c62f545e284cb026a08dc2a780ad0dda0dbc0518514801700cc37f8038800f000c000877a8007000c01985f300f2001c0108e38800f00cc37d8001004e001c3c38785000600cc2f98079006a002c5bf88991c7618cc0498012801700cc00183fd0be601e402e80210a72133c20b800b00ee04dc052400b800e00cc001801d003d001e019800307fa17cc03c804300b9000e00180470e9d000e01986fb0002009c014800b0f0a230c01a802b0902001c02b800306620f2c12f80470eee302444d88990fe222244278e1d0a1201143ec802f0efa03543fb82ef0116148c29082c1011a00dc08680b300ce0f92017c003000e00cc34a803c800700040138029000e015c00580350f0a230c019843706a20e8419c86ff0eee156c0458c090402375c2d385a90b56226432987f50005001e0138001006a002c3c280330f0e055c01780070a3a154c6f0863301de0c7a003c001004e00bc00581570f0e00ac24080350f0a230c01986ff0242001c3bc877704a21df42f48af71bc2226c5d28094805f009c000802b001600d43c2843707420d440ab8033024215ec5ef402b8056002e01986fb0002009c03f8437005e1e1c01980350016010428e855317aa22644448e3b0e320bbc319834d0d2a05b405040418002009c005807f086e00d41d6802f0082011c128804917bd011e37f8032808300040198633063e1a54042400b8002009c017803300fe0ce43c3805901aa1fdc005851d0dfe05aa01ec6f900c900e6020875e806700041be402d805a019429a806c8053000457e40278002052a010c069004100762f980a90cb200740ab80b08037006c262804680470264720401d804e015401c401980f6145c567844b00650006000874f0dfe00042b24007809a02bc0358349066601ba000c007000200a2003c0710003001c000805b0002006400e800700be008c2658e390a3614fc044807d0666)) (q (ReplayFast.packedGroup 4 0x3c003803505b2004c05a889d10ca1e1400687790012014a009c0330026000421b80030016009c0198001002200a4003800f006a0b641d68cb5113222245fb835b193a227443282ab001a027c3bc8481194617bc3028bc0801b00040058003004e00a4008800f000e00d416c88c30fee006421b801b0f0a0f2c05a82ab096a226c44c845b174a22244278509120e2a2c1a68365041a037402783c50fb2203c12e8215001a065c5af85c10bc2104200dc0330002006400984368033002c0138029001e001c00080110066000c3fb88c3006a0b6465a83ad1132046c15584b51112213c22d89070b122a2c1ad80370426138c28f40159a52147a008c00b00021df2007c00b004e000c0008582801700cc37d8001000e00d400887850796002c12f84810526011c3bb80151812227c3c183d3069a003c0378779007e07bc3b980630095005600a800f0032198c5ac806b0a72024200cc033002a003c008802518c6044400c85350035005601986fb000e009c0008437001e002c240803506720eb4008878504be0d441498dc103b2222c4038805100608343f887f5154238745a88c4b17962b3465380c903aa03dc04e809b0aea0fdc03a80aa802300cc030800f80661bec0198001000e009c0018011006a230c323800b1622120437f87770ab6) (q (ReplayFast.packedGroup 2 0x17bc0028785121602d2002c011113222240024011800e00440008033006a005400940058006002c00780290022009c0038001001a00d416c801314d21e1c00b801906620f445fb8b8b02621484002823100450066001800b0022001c01980010ee600340048481006a10dc05e851e8027002c01980030002) (ReplayFast.packedGroup 0 0x1ad2002c01980030002003c003803505b200343bc80090902)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474032 : (runProg 6 (evenMask 217) (s2474032,get4 s2474032 0) p2474032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  intro h27 h44 h51 h58 h61 h64 h100 h106 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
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
  have good : Claims4 f s2474032 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z995,(R Z4134 u51 51),Z995,Z995⟩,(R u65 Z1670 65),Z2686⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3864,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1153 71),(R u7 Z1971 7),Z2804⟩,⟨⟨(R Z602 u5 5),Z3966,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1385 27),(R Z2299 u61 61),(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨Z772,Z4041,Z772,Z772⟩,Z1518,Z2432,Z3335⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3703,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1039,Z4150,Z1039,Z1039⟩,(R Z1769 u51 51),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z386 1),Z3896,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1193,Z2017,Z2839⟩,⟨⟨(R u6 Z638 6),Z3987,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1418,Z2337,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u1 Z811 1),Z4059,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1538,Z2485,Z3407⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3774,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u6 Z1074 6),Z4166,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1875 u5 5),Z2760⟩,⟨⟨(R u106 Z460 106),Z3923,(R u106 Z460 106),(R u106 Z460 106)⟩,(R u57 (R u27 Z1232 27) 57),(R u57 Z2083 57),(R Z2881 u64 64)⟩,⟨⟨(R u70 Z676 70),Z4005,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1468,(R u106 Z2367 106),(R Z3261 u125 125)⟩,⟨⟨Z880,(R Z4090 u100 100),Z880,Z880⟩,Z1570,(R Z2566 u58 58),Z3491⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3827,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1116 7),(R u6 Z1923 6),Z2784⟩,⟨⟨(R u44 Z531 44),Z3943,(R u44 Z531 44),(R u44 Z531 44)⟩,(R Z1321 u122 122),(R u44 Z2228 44),Z2906⟩,⟨⟨(R u71 Z717 71),Z4023,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1494,Z2399,Z3310⟩,⟨⟨Z931,(R Z4108 u100 100),Z931,Z931⟩,Z1619,Z2659,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1001,Z4138,Z1001,Z1001⟩,Z1693,(R Z2696 u100 100)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3874,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1163,Z1979,Z2814⟩,⟨⟨Z613,Z3971,Z613,Z613⟩,Z1389,Z2304,(R u123 Z3085 123)⟩,⟨⟨Z781,Z4045,Z781,Z781⟩,Z1523,(R u44 Z2436 44),Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3735,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1048,(R Z4154 u51 51),Z1048,Z1048⟩,(R Z1796 u100 100),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3906,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1200,Z2028,Z2845⟩,⟨⟨(R u6 Z647 6),(R Z3991 u100 100),(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1423 u91 91),(R Z2351 u42 42),(R Z3210 u122 122)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4077,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1543,(R u57 Z2496 57),Z3417⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3780,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1089 70),Z1884,Z2765⟩,⟨⟨Z474,(R Z3927 u51 51),Z474,Z474⟩,Z1281,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z2887⟩,⟨⟨Z686,Z4009,Z686,Z686⟩,(R (R Z1479 u89 89) u125 125),(R u106 Z2372 106),Z3298⟩,⟨⟨Z889,Z4095,Z889,Z889⟩,(R Z1583 u91 91),Z2583,Z3501⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3833,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1124 7),(R u70 Z1938 70),Z2788⟩,⟨⟨Z558,Z3948,Z558,Z558⟩,(R (R u27 Z1346 27) u59 59),(R u44 Z2232 44),Z2910⟩,⟨⟨(R u71 Z727 71),Z4027,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1500,Z2410,Z3314⟩,⟨⟨(R Z949 u91 91),(R Z4112 u100 100),(R Z949 u91 91),(R Z949 u91 91)⟩,Z1628,Z2663,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1019,Z4142,Z1019,Z1019⟩,(R Z1715 u42 42),Z2700⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3878,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1176,(R u71 Z1994 71),(R Z2829 u51 51)⟩,⟨⟨Z622,Z3975,Z622,Z622⟩,Z1393,(R (R Z2323 u105 105) u125 125),Z3158⟩,⟨⟨Z789,Z4050,Z789,Z789⟩,Z1529,Z2463,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3749,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1057,Z4158,Z1057,Z1057⟩,Z1812,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z427,Z3912,Z427,Z427⟩,Z1210,Z2051,Z2854⟩,⟨⟨(R u6 Z653 6),Z3997,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1428,Z2358,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z856,Z4082,Z856,Z856⟩,Z1550,(R Z2511 u51 51),Z3441⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3806,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1097 70),Z1895,Z2770⟩,⟨⟨(R u27 Z493 27),Z3932,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1294 u58 58),(R (R (R u106 Z2169 106) u108 108) u122 122),Z2892⟩,⟨⟨(R u7 Z695 7),Z4013,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1485,Z2383,Z3302⟩,⟨⟨Z896,Z4099,Z896,Z896⟩,Z1587,(R Z2590 u113 113),Z3517⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3841,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1130 7),(R u70 Z1946 70),Z2793⟩,⟨⟨(R Z577 u108 108),(R Z3955 u100 100),(R Z577 u108 108),(R Z577 u108 108)⟩,(R u27 Z1377 27),(R u44 Z2242 44),(R u57 Z2928 57)⟩,⟨⟨Z735,Z4031,Z735,Z735⟩,Z1509,Z2415,Z3319⟩,⟨⟨Z964,(R Z4126 u51 51),Z964,Z964⟩,Z1637,Z2667,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,Z4146,Z1032,Z1032⟩,(R u106 Z1736 106),Z2713⟩,⟨⟨(R u1 Z376 1),Z3882,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1187,(R u71 Z2003 71),Z2835⟩,⟨⟨(R Z630 u69 69),Z3980,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1414,(R (R Z2328 u105 105) u125 125),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4055,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1533,Z2476,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3762,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1067 6),Z4162,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1863,Z2756⟩,⟨⟨(R u106 Z451 106),Z3919,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u57 Z1225 57),(R u57 Z2076 57),Z2860⟩,⟨⟨(R u70 Z668 70),Z4001,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1453 u61 61),(R u106 Z2362 106),(R u123 Z3242 123)⟩,⟨⟨Z870,Z4086,Z870,Z870⟩,Z1562,Z2554,Z3470⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3823,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1103 70),(R u6 Z1912 6),Z2780⟩,⟨⟨Z507,Z3936,Z507,Z507⟩,(R (R Z1317 u89 89) u122 122),(R Z2196 u59 59),Z2899⟩,⟨⟨(R u7 Z703 7),Z4018,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1490,Z2392,Z3306⟩,⟨⟨(R u27 Z903 27),(R Z4104 u100 100),(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1613 u64 64),(R u123 Z2629 123),Z3524⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3860,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1146 71),(R u70 Z1951 70),Z2800⟩,⟨⟨Z590,Z3961,Z590,Z590⟩,(R u27 Z1381 27),Z2280,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z758,(R Z4036 u100 100),Z758,Z758⟩,Z1513,Z2420,Z3325⟩,⟨⟨Z981,Z4130,Z981,Z981⟩,(R u1 Z1647 1),Z2678,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z998,Z4135,Z998,Z998⟩,(R u65 Z1673 65),Z2688⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3866,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1155 71),(R u7 Z1974 7),Z2805⟩,⟨⟨Z609,(R Z3967 u51 51),Z609,Z609⟩,Z1386,(R Z2300 u61 61),Z3052⟩,⟨⟨Z775,(R Z4042 u51 51),Z775,Z775⟩,Z1519,Z2433,Z3339⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3716,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1041,Z4151,Z1041,Z1041⟩,Z1783,Z2729⟩,⟨⟨Z391,Z3901,Z391,Z391⟩,Z1194,Z2019,Z2840⟩,⟨⟨(R u6 Z641 6),Z3988,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1419,Z2339,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u65 Z821 65),Z4060,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1539 27),(R Z2486 u108 108),Z3412⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3775,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u6 Z1076 6),Z4167,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1880,Z2761⟩,⟨⟨(R u106 Z463 106),Z3924,(R u106 Z463 106),(R u106 Z463 106)⟩,Z1269,(R Z2086 u42 42),(R Z2883 u64 64)⟩,⟨⟨(R u70 Z677 70),Z4006,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1476 u89 89) u125 125),(R u106 Z2368 106),Z3292⟩,⟨⟨Z882,Z4092,Z882,Z882⟩,Z1575,(R Z2567 u58 58),Z3495⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3828,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1118 7),(R u6 Z1924 6),Z2785⟩,⟨⟨(R u44 Z540 44),Z3944,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u27 Z1328 27),(R u44 Z2229 44),Z2907⟩,⟨⟨(R u71 Z721 71),Z4024,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1496,Z2401,Z3311⟩,⟨⟨Z937,(R Z4109 u100 100),Z937,Z937⟩,Z1620,Z2660,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1003,Z4139,Z1003,Z1003⟩,Z1696,(R Z2697 u100 100)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3875,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1168,(R u71 Z1988 71),Z2815⟩,⟨⟨Z616,Z3972,Z616,Z616⟩,Z1390,Z2306,(R u123 Z3087 123)⟩,⟨⟨Z784,Z4046,Z784,Z784⟩,Z1525,(R u44 Z2442 44),Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3737,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1051 u69 69),(R Z4155 u51 51),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u44 Z1801 44),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3907,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1202,Z2033,Z2846⟩,⟨⟨(R u6 Z648 6),(R Z3992 u100 100),(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1424 u91 91),(R Z2355 u42 42),Z3211⟩,⟨⟨Z845,(R Z4078 u100 100),Z845,Z845⟩,Z1544,(R u57 Z2497 57),Z3418⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3783,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1091 70),Z1886,Z2766⟩,⟨⟨(R u27 Z477 27),(R Z3928 u51 51),(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1291 u58 58),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z2888⟩,⟨⟨(R u7 Z688 7),Z4010,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1480 u89 89) u125 125),(R u106 Z2374 106),Z3299⟩,⟨⟨Z892,(R Z4096 u51 51),Z892,Z892⟩,Z1584,Z2586,Z3505⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3835,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1126 7),(R u70 Z1940 70),Z2790⟩,⟨⟨Z565,Z3952,Z565,Z565⟩,(R (R u27 Z1348 27) u59 59),(R u44 Z2233 44),Z2911⟩,⟨⟨(R u71 Z729 71),Z4028,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1502,Z2411,Z3315⟩,⟨⟨(R Z950 u91 91),Z4123,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1634,Z2664,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1022,Z4143,Z1022,Z1022⟩,(R u106 Z1724 106),Z2704⟩,⟨⟨Z368,Z3879,Z368,Z368⟩,Z1181,(R u71 Z1997 71),(R Z2832 u51 51)⟩,⟨⟨Z625,Z3976,Z625,Z625⟩,Z1395,(R Z2324 u105 105),Z3178⟩,⟨⟨Z792,(R Z4051 u100 100),Z792,Z792⟩,Z1530,Z2469,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3756,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1060 6),Z4159,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u44 Z1816 44),Z2753⟩,⟨⟨Z433,Z3914,Z433,Z433⟩,Z1212,(R Z2059 u100 100),Z2857⟩,⟨⟨(R u70 Z661 70),Z3998,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1433,Z2359,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z860,Z4083,Z860,Z860⟩,(R u27 Z1552 27),Z2541,Z3443⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3816,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1099 70),(R Z1900 u69 69),Z2771⟩,⟨⟨Z496,Z3933,Z496,Z496⟩,(R Z1295 u58 58),Z2170,Z2895⟩,⟨⟨(R u7 Z697 7),Z4014,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1486,Z2385,Z3303⟩,⟨⟨Z897,Z4100,Z897,Z897⟩,(R Z1609 u64 64),(R (R Z2591 u113 113) u122 122),Z3519⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3854,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1139 71),(R u70 Z1947 70),Z2794⟩,⟨⟨(R Z578 u108 108),(R Z3956 u100 100),(R Z578 u108 108),(R Z578 u108 108)⟩,(R u27 Z1378 27),(R u44 Z2243 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z739,Z4032,Z739,Z739⟩,Z1510,Z2416,Z3320⟩,⟨⟨Z973,Z4127,Z973,Z973⟩,Z1638,Z2674,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3689,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1034,(R Z4147 u51 51),Z1034,Z1034⟩,(R Z1742 u100 100),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z377 1),Z3883,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1189,(R u71 Z2004 71),Z2836⟩,⟨⟨(R Z631 u69 69),Z3981,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1415,Z2329,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u1 Z804 1),Z4056,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1534,(R Z2482 u108 108),Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1069 6),Z4163,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1866,Z2757⟩,⟨⟨(R u106 Z454 106),Z3920,(R u106 Z454 106),(R u106 Z454 106)⟩,(R u57 Z1226 57),(R u57 Z2078 57),Z2862⟩,⟨⟨(R u70 Z670 70),Z4002,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1454 u61 61),Z2363,(R u123 Z3243 123)⟩,⟨⟨Z873,Z4087,Z873,Z873⟩,Z1563,(R Z2562 u58 58),Z3472⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3824,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1105,(R u6 Z1914 6),Z2781⟩,⟨⟨(R Z521 u91 91),Z3937,(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R Z1318 u89 89) u122 122),(R u123 Z2213 123),Z2902⟩,⟨⟨(R u7 Z704 7),Z4019,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1491,Z2394,Z3307⟩,⟨⟨(R Z921 u51 51),(R Z4105 u100 100),(R Z921 u51 51),(R Z921 u51 51)⟩,Z1614,(R Z2643 u113 113),Z3545⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3861,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1148 71),Z1958,Z2801⟩,⟨⟨Z596,Z3963,Z596,Z596⟩,(R u27 Z1382 27),Z2283,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z760,Z4038,Z760,Z760⟩,Z1514,Z2421,Z3327⟩,⟨⟨Z984,Z4131,Z984,Z984⟩,(R u1 Z1649 1),Z2680,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3615,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z999,Z4136,Z999,Z999⟩,(R u65 Z1679 65),Z2691⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3868,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1156 71),(R u7 Z1977 7),Z2806⟩,⟨⟨Z610,(R Z3968 u51 51),Z610,Z610⟩,Z1387,(R Z2301 u61 61),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z777,Z4043,Z777,Z777⟩,Z1520,Z2434,Z3341⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3719,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1043,Z4152,Z1043,Z1043⟩,(R Z1794 u100 100),Z2736⟩,⟨⟨(R u65 Z396 65),Z3904,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1196,Z2023,Z2841⟩,⟨⟨(R u6 Z642 6),Z3989,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1420,Z2343,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4061,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1540 27),(R Z2487 u108 108),Z3413⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3776,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1077 6),Z1881,Z2762⟩,⟨⟨(R u106 Z466 106),Z3925,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1274,(R u106 Z2161 106),(R Z2884 u64 64)⟩,⟨⟨(R u70 Z679 70),Z4007,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1477 u89 89) u125 125),Z2369,Z3293⟩,⟨⟨Z884,Z4093,Z884,Z884⟩,Z1576,Z2579,Z3498⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3829,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1120 7),(R u6 Z1925 6),Z2786⟩,⟨⟨(R u44 Z543 44),Z3945,(R u44 Z543 44),(R u44 Z543 44)⟩,(R (R u27 Z1344 27) u59 59),(R u44 Z2230 44),Z2908⟩,⟨⟨(R u71 Z723 71),Z4025,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1497,Z2404,Z3312⟩,⟨⟨(R Z945 u91 91),(R Z4110 u100 100),(R Z945 u91 91),(R Z945 u91 91)⟩,Z1622,Z2661,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3635,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1004,Z4140,Z1004,Z1004⟩,Z1699,(R Z2698 u100 100)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3876,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1170,(R u71 Z1991 71),Z2820⟩,⟨⟨Z618,Z3973,Z618,Z618⟩,Z1391,Z2311,Z3096⟩,⟨⟨Z786,Z4047,Z786,Z786⟩,Z1526,Z2450,Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3742,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1053 u69 69),(R Z4156 u51 51),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u44 Z1804 44),(R Z2750 u125 125)⟩,⟨⟨Z421,Z3908,Z421,Z421⟩,Z1204,Z2034,Z2847⟩,⟨⟨(R u6 Z650 6),Z3995,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1425 u91 91),(R u106 Z2356 106),Z3231⟩,⟨⟨Z847,Z4080,Z847,Z847⟩,(R u27 Z1547 27),(R u57 Z2505 57),Z3424⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3801,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1093 70),Z1890,Z2767⟩,⟨⟨(R u27 Z484 27),Z3930,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1292 u58 58),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z2890⟩,⟨⟨(R u7 Z691 7),Z4011,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,Z2379,Z3300⟩,⟨⟨Z894,Z4097,Z894,Z894⟩,(R Z1585 u91 91),(R (R Z2588 u113 113) u122 122),Z3509⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3837,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1127 7),(R u70 Z1941 70),Z2791⟩,⟨⟨(R Z575 u108 108),Z3953,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1375,(R u44 Z2240 44),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z730 71),Z4029,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1505,Z2412,Z3317⟩,⟨⟨Z951,Z4124,Z951,Z951⟩,Z1635,Z2665,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3663,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1025 u5 5),Z4144,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1725,Z2707⟩,⟨⟨(R u1 Z370 1),Z3880,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1184,(R u71 Z1999 71),Z2833⟩,⟨⟨(R Z627 u69 69),Z3977,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1412,(R (R Z2325 u105 105) u125 125),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z795 1),Z4053,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1531,Z2470,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3757,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1063 6),Z4160,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1852,Z2754⟩,⟨⟨(R Z443 u42 42),(R Z3915 u100 100),(R Z443 u42 42),(R Z443 u42 42)⟩,(R u57 (R u27 Z1220 27) 57),(R Z2060 u100 100),Z2858⟩,⟨⟨(R u70 Z664 70),Z3999,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1450 u61 61),(R u106 Z2360 106),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z863,(R Z4084 u51 51),Z863,Z863⟩,(R u27 Z1553 27),Z2542,Z3445⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3817,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1100 70),(R Z1901 u69 69),Z2776⟩,⟨⟨Z501,Z3934,Z501,Z501⟩,Z1307,(R u44 Z2177 44),Z2896⟩,⟨⟨(R u7 Z700 7),Z4015,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1487,Z2388,Z3304⟩,⟨⟨Z898,Z4101,Z898,Z898⟩,(R Z1610 u64 64),(R (R Z2592 u113 113) u122 122),Z3521⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3858,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1142 71),(R u70 Z1949 70),Z2796⟩,⟨⟨(R Z579 u108 108),Z3959,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u27 Z1379 27),Z2276,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z749,Z4034,Z749,Z749⟩,Z1511,Z2418,Z3321⟩,⟨⟨Z975,Z4128,Z975,Z975⟩,Z1639,Z2675,Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3690,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1035,Z4148,Z1035,Z1035⟩,Z1748,(R Z2722 u61 61)⟩,⟨⟨(R u1 Z379 1),Z3884,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1190,Z2005,Z2837⟩,⟨⟨Z633,Z3982,Z633,Z633⟩,Z1416,Z2332,Z3198⟩,⟨⟨(R u1 Z806 1),(R Z4057 u51 51),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u27 Z1535 27),(R Z2483 u108 108),Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3765,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1071 6),Z4164,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1869,Z2758⟩,⟨⟨(R u106 Z457 106),Z3921,(R u106 Z457 106),(R u106 Z457 106)⟩,(R u57 (R u27 Z1229 27) 57),(R u57 Z2080 57),Z2863⟩,⟨⟨(R u70 Z673 70),(R Z4003 u51 51),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1457,Z2365,(R u123 Z3255 123)⟩,⟨⟨Z875,Z4088,Z875,Z875⟩,Z1564,(R Z2563 u58 58),Z3473⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3825,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1110,(R u6 Z1915 6),Z2782⟩,⟨⟨(R Z526 u91 91),Z3938,(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R Z1319 u89 89) u122 122),(R u123 Z2215 123),Z2903⟩,⟨⟨(R u7 Z706 7),(R Z4020 u100 100),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1492,Z2396,Z3308⟩,⟨⟨Z925,(R Z4106 u100 100),Z925,Z925⟩,Z1617,Z2647,Z3546⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3862,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1150 71),(R u7 Z1967 7),Z2802⟩,⟨⟨Z599,Z3964,Z599,Z599⟩,(R u27 Z1383 27),Z2289,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z761,Z4039,Z761,Z761⟩,Z1516,Z2422,Z3328⟩,⟨⟨Z990,Z4132,Z990,Z990⟩,(R u1 Z1653 1),Z2682,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3616,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1000,Z4137,Z1000,Z1000⟩,(R (R Z1687 u105 105) u113 113),(R Z2694 u100 100)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3873,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1158,(R u7 Z1978 7),Z2808⟩,⟨⟨Z612,Z3970,Z612,Z612⟩,Z1388,(R Z2302 u61 61),(R u123 Z3083 123)⟩,⟨⟨Z778,Z4044,Z778,Z778⟩,Z1522,Z2435,Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3733,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1045,(R Z4153 u51 51),Z1045,Z1045⟩,(R Z1795 u100 100),Z2742⟩,⟨⟨(R u65 Z399 65),Z3905,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1198,Z2025,Z2844⟩,⟨⟨(R u6 Z644 6),Z3990,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1421,Z2345,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4062,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1541 27),(R u57 Z2493 57),Z3415⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3778,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1086 70),Z1883,Z2764⟩,⟨⟨Z468,Z3926,Z468,Z468⟩,Z1280,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),(R Z2885 u64 64)⟩,⟨⟨Z682,Z4008,Z682,Z682⟩,(R Z1478 u125 125),Z2371,Z3294⟩,⟨⟨Z886,Z4094,Z886,Z886⟩,(R Z1582 u91 91),Z2580,Z3500⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3830,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1122 7),(R u70 Z1935 70),Z2787⟩,⟨⟨Z554,Z3946,Z554,Z554⟩,(R (R u27 Z1345 27) u59 59),(R u44 Z2231 44),Z2909⟩,⟨⟨(R u71 Z726 71),(R Z4026 u51 51),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1499,Z2409,Z3313⟩,⟨⟨(R Z948 u91 91),(R Z4111 u100 100),(R Z948 u91 91),(R Z948 u91 91)⟩,Z1623,Z2662,Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3641,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1013,(R Z4141 u51 51),Z1013,Z1013⟩,Z1705,(R Z2699 u100 100)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3877,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1172,(R u71 Z1993 71),Z2821⟩,⟨⟨Z619,Z3974,Z619,Z619⟩,Z1392,Z2317,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z787,Z4049,Z787,Z787⟩,Z1528,(R Z2459 u64 64),Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3746,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1056 u69 69),(R Z4157 u51 51),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u44 Z1810 44),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z424,Z3911,Z424,Z424⟩,Z1207,Z2045,Z2853⟩,⟨⟨(R u6 Z651 6),Z3996,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1426 u91 91),Z2357,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z854,Z4081,Z854,Z854⟩,Z1549,(R u57 Z2506 57),Z3425⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3803,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1095 70),Z1892,Z2768⟩,⟨⟨(R u27 Z490 27),Z3931,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1293 u58 58),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2891⟩,⟨⟨(R u7 Z694 7),Z4012,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1482,Z2382,Z3301⟩,⟨⟨Z895,Z4098,Z895,Z895⟩,(R Z1586 u91 91),(R (R Z2589 u113 113) u122 122),Z3512⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3839,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1129 7),(R u70 Z1944 70),Z2792⟩,⟨⟨(R Z576 u108 108),Z3954,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u27 Z1376 27),(R u44 Z2241 44),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z732 71),Z4030,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1508,Z2413,Z3318⟩,⟨⟨Z952,Z4125,Z952,Z952⟩,Z1636,Z2666,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1027 u5 5),Z4145,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u106 Z1727 106),Z2712⟩,⟨⟨(R u1 Z373 1),Z3881,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1186,(R u71 Z2000 71),Z2834⟩,⟨⟨(R Z628 u69 69),Z3978,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1413,(R (R Z2327 u105 105) u125 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4054,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1532,Z2475,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3758,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1065 6),Z4161,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1860,Z2755⟩,⟨⟨Z448,(R Z3916 u100 100),Z448,Z448⟩,(R u57 Z1223 57),(R Z2063 u100 100),Z2859⟩,⟨⟨(R u70 Z667 70),Z4000,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1451 u61 61),(R u106 Z2361 106),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z868,Z4085,Z868,Z868⟩,Z1558,Z2548,Z3446⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3820,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1102 70),Z1905,Z2777⟩,⟨⟨Z504,Z3935,Z504,Z504⟩,Z1312,Z2183,Z2898⟩,⟨⟨(R u7 Z701 7),Z4016,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1488,Z2390,Z3305⟩,⟨⟨(R u27 Z900 27),(R Z4103 u100 100),(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1612 u64 64),(R u123 Z2625 123),Z3522⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3859,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1144 71),(R u70 Z1950 70),Z2797⟩,⟨⟨Z580,Z3960,Z580,Z580⟩,(R u27 Z1380 27),Z2278,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z755,Z4035,Z755,Z755⟩,Z1512,Z2419,Z3323⟩,⟨⟨Z977,Z4129,Z977,Z977⟩,Z1640,Z2677,Z3593⟩⟩⟩,⟨⟨⟨⟨Z35,Z3701,Z35,Z35⟩,⟨Z1037,Z4149,Z1037,Z1037⟩,Z1751,(R Z2724 u61 61)⟩,⟨⟨(R u1 Z383 1),Z3886,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1191,Z2011,Z2838⟩,⟨⟨(R u6 Z635 6),Z3984,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1417,Z2333,Z3200⟩,⟨⟨(R u1 Z808 1),Z4058,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1537,(R Z2484 u108 108),Z3403⟩⟩,⟨⟨⟨Z161,Z3771,Z161,Z161⟩,⟨(R u6 Z1073 6),Z4165,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1874 u5 5),Z2759⟩,⟨⟨Z459,Z3922,Z459,Z459⟩,(R u57 (R u27 Z1231 27) 57),(R u57 Z2081 57),(R Z2880 u64 64)⟩,⟨⟨(R u70 Z674 70),(R Z4004 u51 51),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1462,(R u106 Z2366 106),(R u123 Z3256 123)⟩,⟨⟨Z878,Z4089,Z878,Z878⟩,Z1569,(R Z2565 u58 58),Z3488⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3826,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1113 7),(R u6 Z1920 6),Z2783⟩,⟨⟨Z527,Z3941,Z527,Z527⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2218 u105 105) u108 108),Z2904⟩,⟨⟨(R u71 Z714 71),Z4022,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1493,Z2398,Z3309⟩,⟨⟨Z928,(R (R Z4107 u51 51) u100 100),Z928,Z928⟩,Z1618,Z2658,Z3547⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3863,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1152 71),(R u7 Z1968 7),Z2803⟩,⟨⟨(R Z601 u5 5),Z3965,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1384 27),(R Z2297 u61 61),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z771,Z4040,Z771,Z771⟩,Z1517,Z2424,Z3333⟩,⟨⟨Z993,Z4133,Z993,Z993⟩,(R u1 Z1659 1),Z2684,Z3606⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474032 ok2474032)
