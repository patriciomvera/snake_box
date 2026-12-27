import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2460512 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 1523766) (lf 1204357) (lf 1204357)) (lf 66524816023607) (lf 104576584816600607743361050) (lf 3383707)) (node (node (lf 1243039680132513813) (lf 131956697071716) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 105565935583406) (lf 1843297) (lf 3408201)) (node (lf 10805813403) (lf 57730333745223) (lf 66528037642313) (lf 3424633)) (node (lf 128104447385737) (lf 62128917192777) (lf 141303419347153) (lf 1523857))) (node (node (node (lf 1188972293469110281) (lf 15033909344) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 101716973658265) (lf 68725718605853) (lf 3227925)) (node (lf 152834129723415) (lf 106115691389089) (lf 123709890961617) (lf 3391829)) (node (lf 6375596055) (lf 113263389532354) (lf 7315693645) (lf 3441023)) (node (lf 12819243183) (lf 51132995624981) (lf 1693419987324829752) (lf 983057))) (node (node (node (lf 253969) (lf 12885934144) (lf 253969) (lf 253969)) (lf 1423172670715232284) (lf 121510733455517) (lf 3178801)) (node (lf 101715094462613) (lf 13624713411) (lf 195720318328900) (lf 3514795)) (node (lf 53330676293663) (lf 14027432133) (lf 1135039063399170220) (lf 15301910628)) (node (lf 132504104607919) (lf 118761551593620) (lf 141304224653501) (lf 10201382936))) (node (node (node (lf 270353) (lf 138552693194836) (lf 270353) (lf 270353)) (lf 139101174472861) (lf 69825498701915) (lf 3162431)) (node (lf 120409073885339) (lf 1026932878448541828) (lf 62129454243941) (lf 3441003)) (node (lf 99517413531813) (lf 7449862223) (lf 1974385) (lf 15033491552)) (node (lf 103366442524836) (lf 53332287234073) (lf 14093884496544365527102) (lf 11275272232)))) (node (node (node (node (lf 1597587) (lf 14630469686) (lf 1597587) (lf 1597587)) (lf 35737953542185) (lf 999920078253801626) (lf 3178765)) (node (node (lf 99516339626131) (lf 16107044966) (lf 99516339626131) (lf 99516339626131)) (lf 105015844126878) (lf 53332555800609) (lf 3195211)) (node (lf 10805813397) (lf 57730333745221) (lf 108807751488355205353373736) (lf 3539321)) (node (lf 8560118009301034123428) (lf 123709085573325) (lf 132506789224625) (lf 1187912))) (node (node (node (lf 756683911430455428) (lf 1523832) (lf 756683911430455428) (lf 756683911430455428)) (lf 105565532782744) (lf 68725987057741) (lf 3375385)) (node (lf 1253401) (lf 141300197744801) (lf 123709890896033) (lf 3359067)) (node (lf 12819112095) (lf 7315497035) (lf 68727060930637) (lf 1089553)) (node (lf 16040583343) (lf 48933972254741) (lf 8389615707) (lf 1032209))) (node (node (node (lf 1302673) (lf 15301640264) (lf 1302673) (lf 1302673)) (lf 106115557187757) (lf 139103322218709) (lf 3391797)) (node (lf 119307817394325) (lf 46734412161093) (lf 130307497435301) (lf 3457381)) (node (lf 53330676293657) (lf 15906480325) (lf 8523751535) (lf 16912523388)) (node (lf 132504104607913) (lf 1777863) (lf 140754468831420) (lf 10201579544))) (node (node (node (lf 1319057) (lf 14630568026) (lf 1319057) (lf 1319057)) (lf 9298023808194401632412) (lf 69825364451407) (lf 3350935)) (node (lf 120409073868947) (lf 1630279) (lf 66528037642343) (lf 3408241)) (node (lf 810742502202318980) (lf 13893198023) (lf 13577312605488510992432) (lf 1106040)) (node (lf 846777897163456660) (lf 14564368537) (lf 141303419248833) (lf 12483723316)))) (node (node (node (node (lf 1351813) (lf 16107044918) (lf 1351813) (lf 1351813)) (lf 66524279119913) (lf 1810525) (lf 3293453)) (node (node (lf 117108525703317) (lf 16107110512) (lf 117108525703317) (lf 117108525703317)) (lf 11806208975238779568176) (lf 12986944728738332016672) (lf 3178833)) (node (lf 14832345237) (lf 99135754527527676485861384) (lf 16108036264) (lf 3391869)) (node (lf 8560118009301034107016) (lf 1080978823360118928) (lf 9445818464107209818288) (lf 15033171985))) (node (node (node (lf 147339658625040) (lf 116561118134336) (lf 147339658625040) (lf 147339658625040)) (lf 104466222637210) (lf 105180088500219139439820828) (lf 3195163)) (node (lf 48929945346057) (lf 141300197695665) (lf 9445746397716005126304) (lf 3211615)) (node (lf 14966579355) (lf 6241755205) (lf 132507057823917) (lf 12080685108)) (node (lf 1369129474381381648) (lf 12544200348022960848916) (lf 2072701) (lf 10200989720))) (node (node (node (lf 1433735) (lf 16912449608) (lf 1433735) (lf 1433735)) (lf 103916399665309) (lf 139103053717709) (lf 3359031)) (node (lf 7969822190145161576596) (lf 1459212463857270853) (lf 129757741613220) (lf 3408231)) (node (lf 123708011454623) (lf 5436465223) (lf 8523735143) (lf 11275395112)) (node (lf 169328817668149) (lf 1777753) (lf 1153060608667254972) (lf 105564391079976))) (node (node (node (lf 10403111059) (lf 14630764634) (lf 10403111059) (lf 10403111059)) (lf 35738356211743) (lf 15101321435) (lf 3522881)) (node (lf 4093878299) (lf 13893165251) (lf 66527500754985) (lf 3359091)) (node (lf 11678310534) (lf 8781650092566125297862) (lf 141303419363565) (lf 10201735192)) (node (lf 1396149973103861782) (lf 1794139) (lf 141303352131776) (lf 119858847760436)))) (node (node (node (node (lf 1368199) (lf 12886425664) (lf 1368199) (lf 1368199)) (lf 66524816023577) (lf 53332555816989) (lf 3244303)) (node (node (lf 7822122132367603810436) (lf 1032312) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106115691421881) (lf 123710025212065) (lf 3227987)) (node (lf 6375612447) (lf 1486237360290627659) (lf 7584194661) (lf 3539325)) (node (lf 12684992677) (lf 1744981) (lf 24831279186) (lf 835601))) (node (node (node (lf 1417373) (lf 12885737536) (lf 1417373) (lf 1417373)) (lf 35738221977629) (lf 139103322218715) (lf 3277089)) (node (lf 84628054252200188107210760) (lf 9445602264933595480224) (lf 1603340847951945796) (lf 3375457)) (node (lf 8191210140627843104918) (lf 14027432139) (lf 139104127590573) (lf 1089608)) (node (lf 106114751783085) (lf 121510330671253) (lf 1711436586065559612) (lf 116558433779736))) (node (node (node (lf 1695919) (lf 125358553464916) (lf 1695919) (lf 1695919)) (lf 106115557138605) (lf 9298154428528259072156) (lf 3522871)) (node (lf 1269787) (lf 125907840311491) (lf 196819561537606) (lf 3539303)) (node (lf 123708011454617) (lf 6375989323) (lf 16108085454) (lf 12886007872)) (node (lf 1387141674337476628) (lf 66526426865737) (lf 1720444884832075838) (lf 123156577386536))) (node (node (node (lf 46731190542357) (lf 15033368672) (lf 46731190542357) (lf 46731190542357)) (lf 1432179870104207390) (lf 15101321375) (lf 3227973)) (node (lf 4093878293) (lf 57729259987013) (lf 62129454227497) (lf 3506547)) (node (lf 10920940896786848227336) (lf 62128917192783) (lf 132507192074417) (lf 12080783412)) (node (lf 31339772813337) (lf 52232909905995) (lf 3449251) (lf 131953475846196))))) (node (node (node (node (node (lf 1597573) (lf 12885426230) (lf 1597573) (lf 1597573)) (lf 31339772715033) (lf 122610379350171) (lf 3178761)) (node (node (lf 86321931657363) (lf 15301804132) (lf 86321931657363) (lf 86321931657363)) (lf 105565935583390) (lf 53332690051161) (lf 3424585)) (node (lf 10537361557) (lf 48933703852101) (lf 66528037642281) (lf 3449251)) (node (lf 128105521225897) (lf 101553310987325458780586000) (lf 141303419347121) (lf 12885426193))) (node (node (node (lf 1188989885655154697) (lf 15302344804) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 106115288604825) (lf 53332555767885) (lf 3211543)) (node (lf 10268893331) (lf 141300197744825) (lf 141302345474265) (lf 3424597)) (node (lf 6375858207) (lf 1679437) (lf 8389501005) (lf 3473791)) (node (lf 16040468655) (lf 46734814781461) (lf 1693419987324829752) (lf 1187960))) (node (node (node (lf 647185) (lf 14227767368) (lf 647185) (lf 647185)) (lf 1423205656265465884) (lf 139103053766861) (lf 3211569)) (node (lf 119307280507017) (lf 13624729795) (lf 130307766132933) (lf 3375461)) (node (lf 35736342732825) (lf 14832771277) (lf 1135037413527748780) (lf 1089638)) (node (lf 106114751766697) (lf 120960574849172) (lf 141304224522429) (lf 131951596797976))) (node (node (node (lf 401425) (lf 14228111444) (lf 401425) (lf 401425)) (lf 139100905971885) (lf 53332690034719) (lf 3211583)) (node (lf 102815008776339) (lf 1026937276495052932) (lf 66527500755045) (lf 3457387)) (node (lf 125905692598437) (lf 14027448523) (lf 62129856946281) (lf 15301927012)) (node (lf 103366442524820) (lf 66526963769369) (lf 141304224686305) (lf 138549740404776)))) (node (node (node (node (lf 106662426886276) (lf 15033172022) (lf 106662426886276) (lf 106662426886276)) (lf 35737953542169) (lf 122060556427418) (lf 3195149)) (node (node (lf 117108525670547) (lf 983142) (lf 117108525670547) (lf 117108525670547)) (lf 1581121) (lf 12986944728738600517712) (lf 3342667)) (node (lf 12684894365) (lf 57729796874249) (lf 132506789388457) (lf 3187075)) (node (lf 8560081976655523119240) (lf 132506252353743) (lf 9445818464107210014928) (lf 14227767313))) (node (node (node (lf 237585) (lf 16912957564) (lf 237585) (lf 237585)) (lf 105016045559963) (lf 68725987057693) (lf 3424537)) (node (lf 18143619768341) (lf 141300197728441) (lf 9445746397716005191888) (lf 3391835)) (node (lf 14966595743) (lf 5436448837) (lf 68726792429645) (lf 1187973)) (node (lf 1071961176731410598) (lf 12544200349672429731908) (lf 1040507) (lf 1187966))) (node (node (node (lf 1433745) (lf 835656) (lf 1433745) (lf 1433745)) (lf 106115557187741) (lf 123709890928797) (lf 3424565)) (node (lf 119309428007061) (lf 55530505183301) (lf 129757943210180) (lf 3506533)) (node (lf 87045020344130017658339344) (lf 15906611405) (lf 69826572574823) (lf 1089662)) (node (lf 7084346957107568115856) (lf 1826967) (lf 140754468700348) (lf 98967321215016))) (node (node (node (lf 1450129) (lf 131956025983066) (lf 1450129) (lf 1450129)) (lf 9298010295745849426076) (lf 69825364451359) (lf 3375425)) (node (lf 837756402579759250) (lf 56630151028807) (lf 62129454243913) (lf 3441009)) (node (lf 1026915284316102788) (lf 14966972619) (lf 13577312605488510795824) (lf 16912539772)) (node (lf 170428463513655) (lf 15101272217) (lf 141304157569248) (lf 105565196386356)))) (node (node (node (node (lf 1613957) (lf 983094) (lf 1613957) (lf 1613957)) (lf 66524279119897) (lf 53332555817045) (lf 3326221)) (node (node (lf 117110136316053) (lf 138554572243056) (lf 117110136316053) (lf 117110136316053)) (lf 11806208975238779568160) (lf 12986944727638820388896) (lf 3211601)) (node (lf 14832607389) (lf 1663051) (lf 7449976907) (lf 3416479)) (node (lf 11879686309) (lf 1080987069898653840) (lf 9445818464106941382832) (lf 15033573472))) (node (node (node (lf 1286289) (lf 119859653066816) (lf 1286289) (lf 1286289)) (lf 12617998490) (lf 105181121517887267174711324) (lf 3490077)) (node (lf 18143619751945) (lf 7121298999747529801888) (lf 9445746397715736690848) (lf 3277151)) (node (lf 12819095703) (lf 7315497029) (lf 139104396091597) (lf 1089590)) (node (lf 1369155862660448272) (lf 12544200349672429617172) (lf 68726792364093) (lf 12483493912))) (node (node (node (lf 1695879) (lf 1032264) (lf 1695879) (lf 1695879)) (lf 139100906021045) (lf 139103053717661) (lf 3408183)) (node (lf 7969822186296669536392) (lf 1459221259950293061) (lf 1062977070777794724) (lf 3424615)) (node (lf 106113677893785) (lf 6376005711) (lf 7449927759) (lf 12080701492)) (node (lf 1387141674337476628) (lf 53332287332425) (lf 69827243532351) (lf 11274879016))) (node (node (node (lf 84672462880915) (lf 125359358771296) (lf 84672462880915) (lf 84672462880915)) (lf 69823350956087) (lf 123710025195727) (lf 3547567)) (node (lf 2214830101) (lf 113263053914246) (lf 57731273269289) (lf 3391859)) (node (lf 1384489) (lf 1712209) (lf 132507192107217) (lf 11274616849)) (node (lf 1515577) (lf 52233044189267) (lf 3219847) (lf 123157382692916)))) (node (node (node (node (lf 1630343) (lf 1523784) (lf 1630343) (lf 1630343)) (lf 66524279021593) (lf 51133398294605) (lf 3260687)) (node (node (lf 7822230220957683957892) (lf 16912466044) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115691421873) (lf 141302345490649) (lf 3277139)) (node (lf 4228112411) (lf 120410416455883) (lf 8389533805) (lf 3359103)) (node (lf 15906218149) (lf 51133264076883) (lf 206716307046488) (lf 1187942))) (node (node (node (lf 1679517) (lf 131954281152576) (lf 1679517) (lf 1679517)) (lf 68723839311925) (lf 123709890977949) (lf 3293473)) (node (lf 84628054252200188107194376) (lf 9445602264933327044768) (lf 195720318353509) (lf 3408225)) (node (lf 1318945) (lf 13758980293) (lf 1135039063399366860) (lf 14228168788)) (node (lf 132503030849709) (lf 120960776315076) (lf 14020088513050138345532) (lf 119856968712216))) (node (node (node (lf 927837191354318982) (lf 14227914836) (lf 927837191354318982) (lf 927837191354318982)) (lf 106115557138589) (lf 9298167940976408625308) (lf 3178813)) (node (lf 155033153011739) (lf 125908377182403) (lf 1612349146718330950) (lf 3228009)) (node (lf 7084274890716363292816) (lf 7449731147) (lf 16108085422) (lf 1105992)) (node (lf 103916265447573) (lf 48933972287513) (lf 1720444884831944766) (lf 125355600674856))) (node (node (node (lf 46732801155093) (lf 138553498501216) (lf 46732801155093) (lf 46732801155093)) (lf 1432213955031851038) (lf 14967070927) (lf 3162439)) (node (lf 6241361941) (lf 48933703852103) (lf 66527500738633) (lf 3252619)) (node (lf 10920940896786848227336) (lf 53331750395977) (lf 141303419347177) (lf 442385)) (node (lf 66524279136309) (lf 52232909905947) (lf 3482023) (lf 12080578612))))) (node (node (node (node (node (lf 1204359) (lf 589878) (lf 1204359) (lf 1204359)) (lf 66524279136297) (lf 121510733373595) (lf 3211529)) (node (node (lf 99516071190675) (lf 138553766936676) (lf 99516071190675) (lf 99516071190675)) (lf 864796144299262110) (lf 53332690018385) (lf 3457353)) (node (lf 12684861595) (lf 57729796874309) (lf 62129453998121) (lf 3473785)) (node (lf 128105521160329) (lf 101553901283135817486237712) (lf 141303419314385) (lf 12886089792))) (node (node (node (lf 1188989886728896521) (lf 1523814) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 105565532881064) (lf 68725987057749) (lf 3227927)) (node (lf 10671562903) (lf 106115691323553) (lf 123709890961569) (lf 3473749)) (node (lf 10805829787) (lf 5167996997) (lf 68727060930661) (lf 3506559)) (node (lf 12819226791) (lf 51133264076869) (lf 8523849851) (lf 16912449553))) (node (node (node (lf 647199) (lf 14630469704) (lf 647199) (lf 647199)) (lf 1423205656064065564) (lf 139103053766813) (lf 3309873)) (node (lf 88520954912905) (lf 111063963566275) (lf 130307766132901) (lf 3391845)) (node (lf 53328528777241) (lf 15906513101) (lf 1957999) (lf 16107217008)) (node (lf 132503030833321) (lf 990910679573102740) (lf 139104127525053) (lf 10201530392))) (node (node (node (lf 663569) (lf 123159932829786) (lf 663569) (lf 663569)) (lf 139100905971869) (lf 69825498701903) (lf 3277119)) (node (lf 120407194820755) (lf 8412670172895966150788) (lf 57731273498697) (lf 3285391)) (node (lf 125906229469349) (lf 14966989007) (lf 62129856716849) (lf 1106022)) (node (lf 101167217803412) (lf 66526426767385) (lf 141304224686273) (lf 11275321384)))) (node (node (node (node (lf 1122437) (lf 15301640246) (lf 1122437) (lf 1122437)) (lf 66524816023605) (lf 120960977551514) (lf 3244301)) (node (node (lf 117110136283283) (lf 16912449638) (lf 117110136283283) (lf 117110136283283)) (lf 35738356260897) (lf 12986944728738600517664) (lf 3375437)) (node (lf 14832378013) (lf 99135754491495030974873608) (lf 16108036324) (lf 3219847)) (node (lf 8560118005452542083208) (lf 132506252353741) (lf 9445818464107210014896) (lf 14228267092))) (node (node (node (lf 630801) (lf 1523838) (lf 630801) (lf 630801)) (lf 12752224443) (lf 68725718556749) (lf 3473689)) (node (lf 13745439023113) (lf 106115557105825) (lf 8302034753247350751392) (lf 3440987)) (node (lf 10671579287) (lf 6241787981) (lf 139104396091621) (lf 10201636888)) (node (lf 1450033) (lf 12544200349672429731860) (lf 8523833435) (lf 92369177608216))) (node (node (node (lf 1695889) (lf 16107044936) (lf 1695889) (lf 1695889)) (lf 139101174472891) (lf 139103322218701) (lf 3473717)) (node (lf 6789122479188201341064) (lf 55531042054213) (lf 129757943210148) (lf 3539301)) (node (lf 87046201075363972919820304) (lf 8707854109071898132676) (lf 62129856897103) (lf 1187975)) (node (lf 8855234388183685070992) (lf 1630359) (lf 1153060608667254972) (lf 11274731560))) (node (node (node (lf 1712273) (lf 14630715482) (lf 1712273) (lf 1712273)) (lf 9298023808193998979228) (lf 12913153249393756454942) (lf 3408193)) (node (lf 981871590655615122) (lf 179225630408775) (lf 62129454243881) (lf 3457393)) (node (lf 1026919682631049348) (lf 16040714443) (lf 13577312605488242360368) (lf 1106046)) (node (lf 1396149973103861782) (lf 123709622493337) (lf 141304157569216) (lf 12080185396)))) (node (node (node (node (lf 1122439) (lf 16912449590) (lf 1122439) (lf 1122439)) (lf 35737953443865) (lf 53332555817037) (lf 3162383)) (node (node (lf 117110136348821) (lf 16107159664) (lf 117110136348821) (lf 117110136348821)) (lf 11806208975238511067168) (lf 123710025212113) (lf 3342673)) (node (lf 8117414157133615939732) (lf 6107537483) (lf 1630370142700273738) (lf 3441021)) (node (lf 12685025453) (lf 6107603027) (lf 9445818463007429755056) (lf 15301640209))) (node (node (node (lf 1417361) (lf 123158187999296) (lf 1417361) (lf 1417361)) (lf 12752216218) (lf 123709890978005) (lf 3178785)) (node (lf 84628054252200188107210772) (lf 9445602264933595545776) (lf 9445746396616225063072) (lf 3318163)) (node (lf 14966579351) (lf 7315628109) (lf 139104396091565) (lf 1523845)) (node (lf 1369155863667154960) (lf 121510599237829) (lf 1711436586065690716) (lf 105563317338136))) (node (node (node (lf 1433759) (lf 119860995244116) (lf 1433759) (lf 1433759)) (lf 139100906021037) (lf 8265136760400524181660) (lf 3424567)) (node (lf 7969822190145161576584) (lf 1459221260487196741) (lf 1612349146718330950) (lf 3457383)) (node (lf 123705863938201) (lf 7449747535) (lf 8523735119) (lf 1105974)) (node (lf 169328549208084) (lf 66526963769429) (lf 69826438225983) (lf 116559507521576))) (node (node (node (lf 1220629) (lf 15033221216) (lf 1220629) (lf 1220629)) (lf 69823350956063) (lf 123710025195679) (lf 3178821)) (node (lf 4093911069) (lf 44535120453701) (lf 66528037642341) (lf 3424627)) (node (lf 1333122668064800809) (lf 53331750412361) (lf 132507192107185) (lf 11275477032)) (node (lf 35737953558581) (lf 52233044189259) (lf 3350935) (lf 125356405981236)))) (node (node (node (node (lf 1122313) (lf 14228602964) (lf 1122313) (lf 1122313)) (lf 106115288703145) (lf 68725718605909) (lf 3293455)) (node (lf 1237015) (lf 141300197744829) (lf 141302345490641) (lf 3342675)) (node (lf 6375596059) (lf 120410282221763) (lf 7584194637) (lf 3383707)) (node (lf 15906349229) (lf 48933972369429) (lf 206716307046456) (lf 16107044881))) (node (node (node (lf 1679533) (lf 12885884992) (lf 1679533) (lf 1679533)) (lf 68723839311901) (lf 121510733455565) (lf 3457321)) (node (lf 88520954929301) (lf 9445602263833815416992) (lf 1603340847951945796) (lf 3440993)) (node (lf 35736342749209) (lf 14832738507) (lf 1135039063399366828) (lf 14630821978)) (node (lf 106114751783081) (lf 990910679573102740) (lf 1711436585126035516) (lf 123155503644696))) (node (node (node (lf 1187857) (lf 131955623329876) (lf 1187857) (lf 1187857)) (lf 139101174472885) (lf 1826911) (lf 3195197)) (node (lf 102814874558611) (lf 125908377247941) (lf 196819964190790) (lf 3359083)) (node (lf 8264866511433774596240) (lf 6375989319) (lf 131957436039342) (lf 14228185172)) (node (lf 101716973625493) (lf 66526426865689) (lf 14093884496544365527102) (lf 11275124776))) (node (node (node (lf 46732801187861) (lf 15033417824) (lf 46732801187861) (lf 46732801187861)) (lf 106115691405487) (lf 14967070879) (lf 3227975)) (node (lf 6241624093) (lf 57729796874311) (lf 66527500738601) (lf 3375481)) (node (lf 128104447402149) (lf 62127843418185) (lf 132507057856721) (lf 1187894)) (node (lf 35737953558569) (lf 104576584825608357357961290) (lf 3514795) (lf 138550545711156))))) (node (node (node (node (node (lf 1597575) (lf 14227767350) (lf 1597575) (lf 1597575)) (lf 66524279136281) (lf 122060556427466) (lf 3227913)) (node (node (lf 117108257235091) (lf 15301853284) (lf 117108257235091) (lf 117108257235091)) (lf 105565935485086) (lf 53332555800657) (lf 3162443)) (node (lf 14832345243) (lf 44535120437257) (lf 66527500509225) (lf 3506553)) (node (lf 6789194545579406164104) (lf 101553901350691461298487312) (lf 141303419314353) (lf 589841))) (node (node (node (lf 684626317392527492) (lf 16107651184) (lf 684626317392527492) (lf 684626317392527492)) (lf 101716906541208) (lf 53332555767837) (lf 3277079)) (node (lf 711652314142883974) (lf 141300197744817) (lf 141302345474257) (lf 3490133)) (node (lf 10805829783) (lf 6241755211) (lf 62129722662989) (lf 3539327)) (node (lf 16040452263) (lf 51133264076821) (lf 1024123) (lf 16912621692))) (node (node (node (lf 148439304486928) (lf 15033172040) (lf 148439304486928) (lf 148439304486928)) (lf 106115557187765) (lf 123709890928845) (lf 3375413)) (node (lf 101715631349909) (lf 1613893) (lf 128108474179749) (lf 3424613)) (node (lf 53330676293661) (lf 14832738501) (lf 7584211047) (lf 1089656)) (node (lf 132504104607917) (lf 1827033) (lf 140754468831452) (lf 138548666662936))) (node (node (node (lf 1187977) (lf 125358956118106) (lf 1187977) (lf 1187977)) (lf 7084401006900703232156) (lf 69825498701855) (lf 3309887)) (node (lf 120409073901723) (lf 1026937276964839556) (lf 57731273498665) (lf 3375473)) (node (lf 125906229502117) (lf 16040730831) (lf 13577312605488510992464) (lf 16107233392)) (node (lf 103366241058964) (lf 15101272277) (lf 141304224555201) (lf 12080037940)))) (node (node (node (node (lf 1220741) (lf 835638) (lf 1220741) (lf 1220741)) (lf 31339638497305) (lf 122060489179290) (lf 3260685)) (node (node (lf 99516339658901) (lf 1032294) (lf 99516339658901) (lf 99516339658901)) (lf 35738356162593) (lf 12986944728738600452128) (lf 3457357)) (node (lf 12684861589) (lf 99135754527527676485877768) (lf 15638233256) (lf 3375485)) (node (lf 8560118009301034123400) (lf 1008921229322190992) (lf 8892402629997261095088) (lf 14630920282))) (node (node (node (lf 630813) (lf 12885491776) (lf 630813) (lf 630813)) (lf 104466222637210) (lf 68725718556701) (lf 3490073)) (node (lf 18143619768329) (lf 141300197728417) (lf 9445746397716005191840) (lf 3277149)) (node (lf 12819095707) (lf 7315529805) (lf 132507057823949) (lf 11275378728)) (node (lf 62126769446953) (lf 12544182333624451366932) (lf 1007707) (lf 98966247473176))) (node (node (node (lf 1302663) (lf 983112) (lf 1302663) (lf 1302663)) (lf 103916399665325) (lf 139103322218653) (lf 3522869)) (node (lf 7969714099905612644488) (lf 55531042086981) (lf 127558718357668) (lf 3359079)) (node (lf 106113677910169) (lf 1695823) (lf 69826572574799) (lf 10201653272)) (node (lf 1482805) (lf 122060287819926) (lf 139104060407996) (lf 12483625000))) (node (node (node (lf 10403094675) (lf 138553095848026) (lf 10403094675) (lf 10403094675)) (lf 1564735) (lf 12913288357382577569822) (lf 3440961)) (node (lf 1286173) (lf 179227241070663) (lf 66527500755017) (lf 3482023)) (node (lf 11275657350) (lf 16040845519) (lf 13577312604388730732592) (lf 10200743953)) (node (lf 170428060852246) (lf 123159866671256) (lf 141304157438144) (lf 116560312827956)))) (node (node (node (node (lf 1237127) (lf 1032246) (lf 1237127) (lf 1237127)) (lf 66524816023593) (lf 68725987057755) (lf 3211535)) (node (node (lf 6641530511650192507012) (lf 16912449656) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11806208974138999439392) (lf 141302345490653) (lf 3195219)) (node (lf 4228128799) (lf 6107553867) (lf 1941613) (lf 3473789)) (node (lf 15906250925) (lf 185823505580115) (lf 1007699) (lf 15302008932))) (node (node (node (lf 1679505) (lf 125357211287616) (lf 1679505) (lf 1679505)) (lf 1548349) (lf 123709890977997) (lf 3211553)) (node (lf 84628054252196339615170568) (lf 9445602264933595545760) (lf 1876069) (lf 3342687)) (node (lf 14966841503) (lf 100344827939109294114947140) (lf 139104127590605) (lf 12885991488)) (node (lf 97318524526761) (lf 119311307415701) (lf 1711436586065690684) (lf 10201137176))) (node (node (node (lf 1695903) (lf 123159530176596) (lf 1695903) (lf 1695903)) (lf 139100906021021) (lf 9298167940976811278492) (lf 3473719)) (node (lf 7969822190145161560200) (lf 117111747289283) (lf 196819964199015) (lf 3506535)) (node (lf 123708011454621) (lf 5302214727) (lf 69826438291535) (lf 1523847)) (node (lf 169328817643540) (lf 53332287332377) (lf 1720444884832075870) (lf 119858042454056))) (node (node (node (lf 29139004497941) (lf 131956428636256) (lf 29139004497941) (lf 29139004497941)) (lf 69823216672799) (lf 15101321423) (lf 3195205)) (node (lf 6241394717) (lf 48933166964805) (lf 62129454227529) (lf 3473779)) (node (lf 1333122668064743432) (lf 62127843434569) (lf 132507192074449) (lf 12080021521)) (node (lf 31339772813353) (lf 51133398278219) (lf 3416479) (lf 12080431156)))) (node (node (node (node (lf 40134926082057) (lf 14631256154) (lf 40134926082057) (lf 40134926082057)) (lf 106115288703129) (lf 68725718605901) (lf 3326223)) (node (lf 30238650343447) (lf 106115691389105) (lf 123710025113761) (lf 3375445)) (node (lf 4228112407) (lf 120410416439491) (lf 8389501029) (lf 3408255)) (node (lf 1062952877965025444) (lf 51132995625029) (lf 206716306915384) (lf 16107315312))) (node (node (node (lf 918828892453732484) (lf 138551351017536) (lf 918828892453732484) (lf 918828892453732484)) (lf 68723570810909) (lf 139103053766869) (lf 3522857)) (node (lf 84122774184073) (lf 13356277955) (lf 195720049893444) (lf 3490145)) (node (lf 53328528793625) (lf 15906480331) (lf 1080994217999302828) (lf 15033475168)) (node (lf 132503030849705) (lf 120960776315028) (lf 141304224653533) (lf 125354526933016))) (node (node (node (lf 139273) (lf 14228062292) (lf 139273) (lf 139273)) (lf 139101174472877) (lf 53332690034767) (lf 3277117)) (node (lf 120407060603027) (lf 954875284410613892) (lf 1908841) (lf 3391851)) (node (lf 8265006124671624773776) (lf 7449731143) (lf 16040706222) (lf 14630838362)) (node (lf 103915996881045) (lf 66526963769417) (lf 1720444884026638398) (lf 131952670539816))) (node (node (node (lf 1243039678521868309) (lf 15301656676) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 106115691405471) (lf 1008928926708908190) (lf 3342663)) (node (lf 85837127663781805736280084) (lf 44535120453641) (lf 57731139051561) (lf 3408249)) (node (lf 128104984289445) (lf 62128917192781) (lf 132507057856689) (lf 1523729)) (node (lf 35737953558553) (lf 104576584825608357357961242) (lf 3547567) (lf 12080627764))))))
set_option maxRecDepth 524288 in
private def p2460512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x163a52dc71b0c021bf43d183d50b36137c52d8a5d93c21e5a52dc06d00d60134025852d0abe163a52aca3b0f26104452a4a598dfa180438d8a1b8b56286a52ac78d08ba295252bc517097129563d1878907aa14045268a5392b2166a528c3d51161293e26f84d6949b0f4c1c0848a947728ec3d1492d8b32135c49686f2949707ac524c7210cab1c0c32a45dd8bba291e26b8a458e42290e38186d28bfb1c942fe83aa94771eac238878f0b5a1e341ca89c50f1a28ec3bc877d03f628e21d4c1d5075212fa514ca29075929061ee807b1382168251fc5ad0de128f64bf877c947711c43c7878d092e28cc3d585ad0efa28f422e806b00d228ec300871b12fe176c3c2826f04ba0ae251ec06b00d207cc10089030f0928ee37e8a398b3e28de1ec8788946b0f7410c859e946700dc019845b08e21162518c23703a528be2e282b8945b08640a4859f091a25664ac87009457141c2d04a298d4217dc37f859e944f1c1446f89d8944b06bc2b44a23859a0eaa510ca1711f5287e2a2858e943b08dc0e84a1b8a92175a50cc9630975285e4e186c2942b157c2c84a13932612ea508c9cf0b45283e21c85ca941b0c842074a0b80d6019c26f84fd03221dd2504c9f90ef119c639382930bff17fc3384a078abe164a502c55109a922f645e86c694070e042b34a01870215ba4ffc4e30b3527ae13789eb057127f616584b893f7169c28f85b6859f148416784b893f3094c3c049f783e607ba4fac51909ea12e24f9c14711b7236c02349f18b5615444c349ef8b421b3e37e86010d9e27b62a884d693d709343c049e98c1200c24f3c45d0bc1279603d81d493c707ec3be49e189f61e224efc51b117f22fc38049dd88ca011a4edc07b0759276627d89d7859a12e24eac23b03a5230e461860a93a7084c2cf49d184de08b2364c6c90971273e37f89cd8bee1b1425d49cb84de08dc15c49c98a3e12ea4e3c59b138b1bf44e1c6010de31bc42cc49c18e0e17f41d649bf87d61dc24dec23b0b7126ee45f86c693730b34352c4b90d4a0eaa343c70b0d0d0b96160833b05c924d62f289b7124a14cc49a49b78b961724229896492cf0e344b3492584c224924dac3450682132a4d7c9af1367113429b85c6935f24dc4d749b182ae113c25749af8b8e17242278924935b0d2c01f844f0a8526ae1a382de934f0d1c172499f933e269c3e984f91091269e28284f70fb5267e4cf88809347268c29b8539134d26a64d185350a66269e46e803f134b09842e549a38b8e172412f88dc841f083c4d0c01f0175267e42684ff0fbd049e09381330571237622288dc8dbb0bc416245bb8b761c3c30086dd0de214541fc8598933b088c0ac80d4933709740f1499988ee12aa4cbc5ad0bb5253e086834b129d26560e482b4932723b42cd49918b5a25fa4c7c721131b25242cd498b8dde1a124c4c91d0dfd261e13985d8930b24741d949838b6a2606489870e92ff09cc2ed497d91fa1b0a4bdc04704f2199630d86e50cc925e60b2850b09991976386865c92ab0d4c4aa4977843a24fa494c21d125125d612381e08d6f08740e482b28c3f1adc2fac0470bea187a4b9c381092125c6074840e92df0afc179496d8aae175a4b5c52f007d25a612e85ca8c7f17fc31f496392261b0a0ecc1d912c616e24b3c52f0b292596299894e92c722f432549618a9613524afc5d712bb244c35c495b834a016a4acc5f90d79255e232849112ab0d542eb49538e2619224a8c7130d89253e29a803e929b1c1c317c6c10c5d241648285d89297154426e49498bf21c024a3c7010e0619ba4a2c5db06c21762318c70d0c61250e2cf89150bb525062a785d6927f072415d493d8c9a05dc49dc5fb0c7924e616b83ba926f14e401f493588a2171a499c5b912631bfc497c7130e2124b62fb86d0925711842ed4907920e18f2494c1c90579193e2ff864e924f07240c7492584be00fa491c9150b3d248637f891f8e2619240ea45fd8bfa1a9a364c3af0d4b1b2437786a4923b1c4c350491b91be193248cc54b0b46245e2ec89158dfa244e38e871a9223135447e86fc921f15b4486c7010e061baa485c7050b45242617584d4920f1bbc38249058e061c8233ec6fb0cf923ae47586489207097415e490184ba172247fc64711fb1c7436748fb859a12fa47cc529006123c62d783950b3119ae19e88f081571c6c39086010bf2191c335865503a60a4c05581ec8ceb1a1c385867491ef133c26683490a6200fa47ac51f0a2923ce38e86dc91e30cfc2e348ef89d2135a476c6c511d71c4c37f48e983d6135c32b88e78dde1b52472c07503a9238e074840a91c31c1425c88df8bf61b2246ec443007d236e30b88d9806217ce2f9860a91af151c26b48d58dfe17dc32481d091a707ac37e88d18e3a1942467c5ab10f9233637e86010d9e135a465c4f50975232611d85b6918f13ec42348c5859a211a461c5f31183185c02348bf8b6a22f62fc87149177166c2cf84e9040220ea45cc3d9108d22de274859c916b13d42ce48b381260f02458c4e90b3522be3fb84e90ff1229645288a2914f083440148a5914a229c0b288ad900622ae10b87cc9153216c274885c914f2294102820102ca1f42452c1f303c2228e4508803041a1f9a450c1fb04021faa44fc89d1106222c2708890913b227443f84e91101227627184f51111) (ReplayFast.packedGroup 6 0x2a4e4b0877d0c0201b40348033006e2a0c103845b0ee20fac2594a5f84de2a4a4b0c77d12c21eac3cd8ab5149f1b3c2ce49618d421e7c01980371506080422d85e90f09240e2a885d88ce71a843cf877d0f56157421c8793087e1e341ea86730b3e1c1437786d50f36297c2a88a4e8ce701ac03481f3040207ec3c287790bca240a32cc6730cb11a862ae84110d420f444b0843f0f4e28bc3c449618aba1e344b084390f261e6c3d58a510e0a1bbc36a854b11dd2ab62a48a878b5617624f5c165030d1d3603d83b28e571cac3a6800a8d431a844b0c7a7150e10443be89df0b3616745418a370f191a86543855d0c0210e421f87930f1a298c38286ef0daa1eac35083cf05d225843cd46a1813a1eac208855d08721e4c21f878d07aa2a1c53187010e061bf438e86510e421bfc38986a10efa1e6c2a581ef00d601a403381f30402081c0fd87850ee21de412e80d7056601d413783ad0b2e176231ec09d03dd1576300806d00d200cc01b878f0aba18f43cb89eb08aa116425985e30bce1e7c3d587a30f0a13d42d68aaf0a92176439087030e02299c2ce4a5d8772033a4f5ca5d08221e3c22487930f4627ac5564ac18b5a2b124f5c7a30f3618f43cb84e314ba11243c9878f15821df43d58a8313d52b1e2a88ac58b362b0e48a85d695831e8c31e879709c6297422487930f1e17943d5878508c21e3c2d68aaf14ce2a8655285da8de32a843784abf8aa2175a4f5c5ad08c2167438087030e42176c4bf89eb0f09297e025804d0abe297a4f5c06b00d227aa551c461143529763d18ab10f462a8c31e8a5c95472a8c3d14abd8e2a2ade38186c709752a8e31e87970f4e10443c785a9147f167437f87130e221afe28f85b48c7b157435f8033006e115c22c878f0f4e16a4300806d00d212cc20887a30f362ad431e87791562167437f87130e222a8a31ec7a308221e6c55a87a70efa2a0c2ce86ff0e0a1c4c37787110c7a16d42dc8517046e1e243008a3f156e0ee404984d10ee22aee0b287751573007c0bb4ab78782131c0f34a3f8e561d3451f84cb099a0f3c16d81650eea002c0518177003e1dc255ac4ef0f112ace38087030e4227c2558ca830ef92a8e4de87850bd229e43cf4a3f8e9a01344b784ca8de70f942d146bf8aba1e3c300806d00d21afc3d18aa3147e1e7c52f86f30a16179426f87930f121dd43d5878507be118410b85ad0b461c043818721147928fe51f8788954b24542ce4a3f8f4614042b08aa30b861e3c20887ab154a1e4c224878d072a0f642cd86fd0e3a28fa557c2730ef92a963d585ad0f4612041ef8461154a17c2551c7a30d7e15743c7860100da01a420884b30f262a8c556c79f0f121eac2308a52954701b40358aa295571bbc3764aa98b3626241d546f38bc612ca35fc04b009a157a2aec78f006600dc20883d10d7e128c1f383eb0f461e3422c87890ee20e545158aa90f2e15743794a09803e05ea2aec395009601342ae8a2b00da01ac29685950b92137c5208a088de71e8c3c486f309be140452f879e8de71dc41ca87a31456168437f87130de61eac2d6859895530f4427d82cd07561a8438986ff0b41186630c804695171c4c37988f094d722fc2cd49119222166a517c50114f224c42cd4a2b840e1df235fc78f006600dc22a845707d21e8c3d587710f260f4420884610b5a1e2451787030e02274c3bc8a2b0d7e1b043928a8a945701ac0348a6b091a1e7c0a487850bca097415e892903e628ac3ba4a8b88c216b451787030e02175c2a28a8b1552297a517c06d00d601a420886bd0e4229ac24685d70bb61e7c0a4854504de1e142f28a2e9553137c2cd4aa78a8a1642552c06b00d217943cf850114d61af435f87030d821c0439285a30bb607cc13782b2945f28bc2c84aa38a5a1642550c71d0dfa168254fc25304652a7636086be953701243a68093011a029a2fbc5f70e2229e254cc237046529e62d38a7893bf169c4ef4a0d801203a45064a978a3212ea54ac16504512a4e04e81ec9523146c2b445f98bf2192c0e84a8f8ee2024c10f80d6951b169c4de4a738b2e16e2532c5a70b6928ce2fb86f30b3118063d18a650efa29cc3d387ab146611742088a830c012a262a285170b211c6e45a8525117d18062d2806d00d601a454486010e36175c2ed897f0a8a09bc3c282b9046e16e438885f70dfe167426f85931517286c3cf4a898b4a01b403586fd0e1e16742da84df0a2e16543cf8a878a021e2226dca4509b523f647e870e94cb29943d14a858e361c743734a65809a012424b847f08061e4c53985ef14ca0a8c15582310f012996519877d150629cc3d387ab08ba10445428a650b3d2a162d2806b00d21bf437f86010bee1c6c38885db0b7209bc11b82b2950701a403381f303f6081c3bc877107d22a0604980d694ff26042dc4a7d9302175a53dca590b3929e628d85b494ef12342dc8a75925e1aea539ca33009a012421f844908fd29c62a384d494a70f7c2808a5314d529be15c878494db09bc0f54a6b87020f7c245465780ea195a534c08d03cd299e100877c94cb0f7c3c44a5b919a1672516c3e3145929564e7859c9477089404982288caf0b1c1e045fb8daa17ec32b81ea946728cc3c6845d14761e4c52a8a5b0f3d298e1ea859a94b71eac2d58a5b0bae29862a8879a94bf01b403585930b7e)) (q (ReplayFast.packedGroup 6 0x138c36946c58d8a166a36fc6ef0dc517ce2f9859e8dab25242cf468582c60642328c1f303f62c9a325c7030c95192637f86178e261b7a30ac8a910bd02b6056885f108613bc42d46098e422cc4301c5a51676155402386170e1a182c30a8b368be72c1c37f45cd871a12c2056c84310be02b411187b9043a1fbc58c83e513a61c1437786d5163502ce2e4894f0b9502b6056880710be02cc42e81c9056a08dc12387ef056307ec46a859c816702cc42b885f10c602b440388430f161e3439d82b10fde07ec2ce86ff0e0a1c0438986ef0e061c4432486ed0e422c842f981ad038615b42b483770a2e180c2e688608c0707ec2d285d904ee011c30b870d0c162b2c47c45f3900e217c15887ef03f6167437f87130c9202b458a42b18166215c42f8863015a210c1238b01056a0adc42c81ad02b21ee41f2859b0dfe1c1438986ef0e221bb42a4856915fe145c2e488608167217c056880710860f7c2cd86ff0e261924059885d03920ad411b82470fde07ec0e840b3900e217c42183df0b361c0438187210d7a1c1437786ed0dfe1c4c3888863015a1e2c1c080b30fde2c842b3856d035a0ad415d824d0276218424884650b4a2cc459d85f28167218c0568247056a06b42a4856c815b201c42f8843056221740e485e50bd2218c43088570c0607cc111821d0f721fbc30485a507be166c37f87130e222cec38087030e422cc437e871d0ca21af438286ef0d0a1e2c05685d708ca011c30b870d0c162cd4018832f0666124c18880af03dd02b62d283df0b361c04381872116621af438286ef0d0a1bfc38986490e2221740568b3d08ca0d541af848b061e16cc05981d2967b169459d878b13bb011c30b870d0c16185629180308c1316941ef859b0e021c0c3908b310dfe1c4c388878b166e18243858615167a27742eb4b3d8f1616941ef859b0dfe1c4c3888b370c121c2c30a87010e061c845988555008d180e403885f0562217443185e910ae179443085a510860f7c2cd87010e061c8459886bd0dfe1c4c38881c90f16180c2eb8465008e185c386860b0cca1fbc59d8b37166a16e40188237065e0acc33bc13b0925180e403885f0562217443185e910ae1794430884307be166c37f87130c92072433287ef03f602b409d8a1d056502b62d283df0b361bfc389871116761bf438e865103f6151438087030e422cc435e87050dde1a1432481730f16255c02386170c2a1c34385860b0cee180c59b8517167a2164285858f06e6124424985d5085216cc16a81ed03a602b401042d585aa0c4259ec52b00612cee2158b39847e16e259bc5b70b6a08fc59ac42900612cc613b88c388ce176a332c247045917ce46188f88563218c42f88430cca088c3dc83e5100e08743f789d30e021c0c39087050dde1bb437f87130c921c4415582b103e60a2c0b9878b1662179c43085a50a92176413b85f3166623e4304860b0e161c3430a8643008e06c41bb856c966701dc11f81d29663217c1f289d30e0a1bbc37685610f1a1cec42b85eb07021524560856710aa145c28c88590b9e23740b1819e959708fc2dc896b81f6074a332c86310be210c598886310be201c2a4885b12d606b456585690a4a199442c4acb8dd61c0c369c6d3159525ae43185a510be201c1168237055e25ac2ce87010e061c545964b3190c209342f3885707be0e042cd87050e021bbc38186ed0d7a15242b3856d0a2e06b4159813b092610442e745f38b6e159c592823f06fa17ca308c0310d6a1842332cb010cca1fba597c5a7165b146c2db4b2b882e2152594c58d068a164a593cb010fdd2c960d8856895df2bbc2b34a6f94de286a591c567156f2adc3754b218a92218a58fc15705712c762d285b69637135c42d4b1990b6154443145f3806217cc32146798df619e2362c6ff0e261b1454b4b178062182c386864303612c5650e82b496271a4c588c70d0ced2c3e12685c88b9b093456e85cc961b01bc081809a96172a142b44b098b52105c2da460d8c1a00c2583c7130e2216da582c525142519960fd859d0e0a1bbc36a8aca8a9b1534023866504f52b062308ac0960714944e74b0182ca25d257fc5a50a4a15a42db81ad046e0ad257ec24d04592bee092810102b92be6367859a95ef27343684af58a4a16da579c55110b52bc62b48aef8b6e2bb649786e892d707cc0fd87ef048e0aca29ec53112d514ee29d803d0a792bae0fd880695d3169c2db467b8e1619ea573c8fd09ad2b9650c8a1a95c700ec01c853e8507101c0ce81050cd600fa140c28300aa0a02570c7150d7a10ac2dc80f509192b7e2298451007d2b76226844f007d2b6e01d803d04cd2b661c0854709d6256e28d85668d4b0e541e986a491e30bdc17a848a8bf717ec26a46f98032256a353c6a711e21b0437c4ad7801e004c1e04ad587a60e545114ad3832a099a3b2c7650e86002a568c2c106412b3e007810f12c92b36007801307852b2e2a584d695931c2c30a8046955f1c4c38886bf8b4e1afa549c5a50b691a8e38186a28d8f1c0c363462b8e0618aa339c6730f4529be2fb871e8d43139c25f46838e061a0a339c6730d4125862838788920709bc48146a18f561e9c350879f08221df44b08a930f3629bc55a859c94df1694036806b00d21bfc38087130e061c4439085b50b72145c11b85910a8a1764137827314dd) (ReplayFast.packedGroup 6 0x101a5cbc37d0a3a159a5cac131081918e60a586130c712e4e248832d09192e46081806f012d0bbe00f82ef061d2e3e40185e510212e3619a88d886bf25541af830e97171de400280070d692cae2128b2a9713216c2a5885c970f047c08b80b8886310c430786ae970b0f8c4e94b41968201fa5a4c42916912dfe46c8b7f11812e0e2a8888a97030dd42484b7f88ca2dbc4aa8429164a12425bec2db07752dee475859e96f3045c2464b6f88ca2dba5bbc7f90a961fda5bac5cb0b9214e446e4b73824207b25b8c02302ed05ee02f806302f52cf60f68b3d01412dbe4aa848a96db0f542cf4b6b8a9620e25b4c54911012d9e03e81d296cb001c002801896c7192c4a481d30b3e01d41e883be8507172c2e3828308152d861b586d296bf06640b44b5d90ea152c43b4b5b835a15b2211c427084623621d1c3a3097d2d6648d81d496af108c5a44b5587020f8424549db87ae276a1adc35b11b523561c088d496a71e6446d4b518a0e212232bc95112a612fc32b81d4969f0fa41dd4b4d958616725a5c41516930dec2454b4782760ae24dac2110b3d0a464da838e835f06bc1484b458aa228cc38f85d6968706bc5004b418c42183259fc06500c212423c7c78f000e001402d4b3d8c4a186259bca330e3d2c960a5860f0c712c865908217041a1f2a590c7d104221faa58acb15040a08443f34b158f9607ec3e6437986fe0de446d4b0d926227ea583c09504b6078a580cb010f9a086c3d84b01840e08143d64afb8a3e2032579c7d907be1f4a568c13101d9282610d8a08935f221c27e87e4923304ac0ae476d8a7a00fc16e84d08ec31d843b5c51f110d1da644a888f0ecf151c28a4763826203aa3b0c4b9110d1d7e28f84b88ebb20644bf88008eb7146c28f88808eb3004400781e48eaf169441647558eaa1d5c1ef83e50f791d5e42383e30f6d1d5643c87c507c2213a3a9c16b03d100a603380288ea308543e681ff0f59085610a81fd0f611d3e43983e30f7d1d261e0811107751cf62d4881e8e5b00ec075471d83ca078c0cc816a8e27207c2d485b48e1b179c4d7470b89d22462005c74500151c0e39d870a8df71cdc38146f78e661bea37ac7490ded1bbe39f86f48dcb1d1c37746db8e961b92360c7390db51ad639886c08d571cb435a46a98e821aaa34ec72f0d5119a639a869c80b71cf43344015801a0052014c00d0051009e00680268047017c011402180be0082012c05f0049001e003805a800b001402d400b8ece002a385c75d00151c0e3ac800a8df71d5400546f78ed6002a37ac76100151bbe3b4800a8dcb1db400546db8eb6002a360c75300151ad63a7800a8d571d8c00546a98ea2002a34ec757001519a63af800a80a30144005404f809e002a00dc01b0015006600c800a802b0054005405380a6002a00bc017001500c63348030808f1ad4023463b8d6a18ea309c6e50c25183e372860e8c3b1bec30e469b8df61b6a312c6fb0c49188637d86208c0f1bec303468d8e1a1a32344c70d0d11198638586608b331c0c2cc46998e261aaa34bc71d0d5103fe36080fe8c371bbc30d45998dea1662347c6f70b310e5e34d83968d1b1a5c1cb46338d3a0e5a30ec699072d0cde34683368c371a3c19b40ff8c6603fa023c61d008d184e30d80468063184c018460f8c1e00c22ddc5a70b7502ae0fc80aa8a9b152c2a649b989ca26e2059c069016529061098a40935317944d449b18bce26c20dac063036906ce03181b2829701840a5414d80c205320d8c06303610e0e0328382870f01941c3438580ca0e1252cc5a5119126ae2d285d891eb169c47a49a7843a2c024b7c01b12dd250e00989aa920b004c4d342f380360bca171c01305c500a600a8028872701b41c9438f80da0e3a1c8c06d0721025e00780968133003c04c409b801e026a0e6c06b0399072e03581ca82b701a40ad4027802a009a0aec06902b9029e00b80a685bf004c16f415f80d2057a0b7c01902dd05c600c817085c3004c17042e780260b9a0b6c01102d905ae008816a82d300440b4490380d22bea388c00f16191b4e19d8ad085cb004c17246518226116c01e826c815b02b4431826f0f1a1cec42f86d30ca207cc11182a305321ee438888610b9626a42e4885512ca16b4227885707c611844a14711815a218c2d2885f0ca2088c3dc82a1054607cc369875d0f1a09f413f805b04de216c388885707162bcc4828b248e23240c1f189228ca31b4c0e4878d0e76194443087018bca2c82328c85b015a218c42f86d3100e1c0438886508e0302b4431885f0da6201c2f4865190ae240c39087030e022c5442c8651160e167a481c5a512051b8e38087030a921b8a454ca590b3d1b4e42f885d10b622a442c80ad10c6152c42f826f0b56176439087030da52cd62a4826f150d2c9e54285d8964b1c042cf83d108ee12ca388cb270eba1e34056827d04fe016c0e4886304de2c942a887110f1a1cec26f84e3159614f442c4b27900e2bac10387ef0f72091c0ac8928964b092c0ab82bc9643093405982bc9637054c15e4b1590be27fc583c3df10852bfe1b783650b252b2e2c683670b2922a60568863100e09bc32888a894930bd42b3494f87be284a47cc1eb14922a1a46ac5490acd182e018860b0e1a190c59248a990b62174454854b0e231674376c7010e061b8e3908a868da7))) (q (q (ReplayFast.packedGroup 6 0x2f9e1a98be697bf002c2a48517096e14ec5ef85ab0a92176437b82730cd21bec12683c497bf13d439087230d8e252455584b90b36159c18186c08b8b00042e2834b0a2e1cac5ef893712ca00fc354800b033613d40f081f314a92f7e2e28107046619a24c4c989075d247e1d1891e97ab15cc2584bc789ea168a5b3c333048528d61ca8a32942f254425f4759856e0acc2c385ea8e97168c3a3c7310dfd1cde38288e718491cd623884068e67147c2f9473192a223ea397c27511b5046608b81190bb50db61b683208cbf01ec59940118b4e2322006c1590565000e38288e711ad0006399800300021b9400683d100221cd42cf400f84a6079a006c00d0e6e1ccc32f800e8c67169c519400f801e00463a5873103e61d62007cc0d0cb21c243a3800f00221d2c39881e5001a1cdc00180010b3a18cc39782210d5628d450b4b47883a16a42dc4b33872a10741d64ad787d20f02559c425182128fe1ae84d4942f2b5c381474b801a1cdc399874b0002000c0fa86e50eca285c559859c93bf0f642cf45fb8aa217ea3a2c1a9050d1d0e11d81f50bf21c823a0c23916cd1cfe4a382928e77176c4a2861e8e7309cc38547358dfa23440f58733001a1cdc32fc2730e9500363a38735001e00440068731048e079a006c7330e96000c000800d0cbe1a72394c5551591197e3a181fb149e18ce2788742878b2744543401384ee07b409085da801b1ccc0fd874b001a197c39c80130e7e0f7c2cf86ff0e521cfc21584290b4a109401884170c6628ca009c65f0e960034399873500260f9c399874b001a197c39a801303f60f442cf86ff12a6000c000873b07d6303a009c739082216940fd80030002277c35583e50b3e1bfc4a883c50e8a004c3a084fb11f630c2009c1fb0b3e1bf446880130a2e17cc0f5823713a10f160fd83e50b3e1bf44688acd0dfe254c59989130e0a2aac2088729078a1cec2168bc711b216cc51f854f11812b3613b809f03d928fe28085a50e52175c4d5856702460ddc1be88da93bf088c5ef465f801a1d2c39980030002277c32f86c093bf07ec001800100161ce428089df0b39197e2d280030002197c3a080130a2e1d942da84ef11fb23f44f6465f8b4a07ec27d8a3e87470e8c51940138026004428584d2801b1ccc0fd87350e96000c00086f5049a0034355865f0e8a17940e48acd0e7601ec5a385cb08721cfc4908b84968f1cec03d80030002016c2d6839517a92b3600180011872172c02d8411089216b439f83e3170a118437e870712262a742ed848d04de2d1a32fc00100061bd412681fb185216743838a9d0cbe1cfc61a8acd0e0530e6009800f087e0f0a61bc4610b5a176c1ff826f01b208ba566c00300022b34208843f00b611845aa86c0986b07ec614859d0dfe283e4a989e48cbf000400186f50bce283a121c2430c1e197a507c0030002283c2e5805b0822112460e873a801b1ccc0fd80030002088c006800b186a30a42ce4c358e6607ec37e88d10e6a093439989d103d5003639a824d001a00440e48995030e09f40b849958bca2652619c42d0b6930c61e2870297bf003c0068bde8533079414c81e6985f24c45b64c2d89ea298a615c60f0cbe0902614c4e90e85285e009801109be138c267874089f313e450b4c2787be28ba612c4e309ad308e10288cd175130862b3859b05f6135260fc213178d0a3e3838a9d0e0a2aac2b6828f092530761ca8a409837179c2e54c1991a6167a60bc27303d530561398a869827138c52d4c118b4a26f2607c9e50d5530360f58732981713f452a4c0980ae0bca364c2cd0d91301e4e1870e86d70dac206412b8256057a602c3e7077d300e04981e29803098c132803e97ff095412b8adf007e0d242e34bfd872a104c4ed4bfb820e08ca5fcc567121a16725fbc16509992a5e4a886e8942f285c54b4bf583da09c456442d1864a0b425f7ca17097129263c980050ddd138629284e10a96292457b84d4949313842928ab70b4a152c5f785d706ba29242ec812309c22ecc2fa867f06ba0bb25f7c4e10a4a2862524c54b09c216942928bef0bae1c8439186c71556292425c4bef8a9613842928bef17661bac363894909720bdc2cd87a097df2fbc2708525156d2fce46c8be897e30f9c1dd4bef8a9613842d285250ace0df417a84b90d86237c48987170bb216d42db8be901fa23625f6c21f12e92fae09680a697d30d745f3c12311812f9646b888e869b1314263834c97c713f42ce4be1800e005a5efc15901ad2f76234896c97b7141c2ce43c5801e004c1e249998716266248dc1d512361a8202fc06500be0c443c34bd988d2175a5ebc51709752f564e1864703a92f4e1c684b497a3071c15c4bcf872a0ffa5e6c1c70b212f2e0da81749793178c2e54bc787ba01ec4e988eb91d6074a5e2c5250acd2f0e4a4859c978305642574bbf857e0b825dec4f9152d187e30f846c9777113c2e54bb9895e12d41b28390976f2aac2b34bb380ca018c2b649378a6e24da300cbb300d201b430084b4976b11241df4bb380d201b42594bb18e3e286a5d7c51909712eb61ae830e97570844104883c9753140c2ce4ba7815e05e25d2c3bb17470b0419d82e094eb29d42474ba1872a0eaa5cfc14701f612325cec3e9077d2e6e21f83be973314a42b344db8aae0bac26d896c86f301941bc4b95972a) (ReplayFast.packedGroup 6 0x192c4a4859f07ca1dc46028075012627545c5460194c21eaa2aec55d06b6046c3c6806d00d21e142f487ab0f461e7c280860107a212b422e877d150629ea300c55d0f0a1e8c3d585e90f3e0d6c08d878d00da01a464086fd12260f9c645455d82361e341f3860086b7046c3c684350ab9046e1ad811b00da01a40258049009a0e54339878f07d6320a1adc11b07d60d6a2b1c59b09de1e6a1adca37157628ac3c287ab023626fc3d3806d00d2019c0258049009a18042f487a30f3e19cc2568c850efa11743c7841d0ac60eb403a80d704460d6c28187748ac7169434f891d0d46244c37f87150bae166c2b18a92946f28dc3d1435b8b4a01740258049009a07cc10f859d17161bfc37e892f0d32244c46880130b720ff42eb823f06b52aee5158785137e1e9c3d585a500da01a42168abb0b6a1c5438786a312261a5c64383d10c0217a43cf8673191712b4644c45d1435321e4df87a7085a1eac2d2811b00da01a40258049009a19cc1f584ad08ba11c43c7839507fa0c941d54abb937e148c3d34a2b82360fac5154a3d847a28e621785b894571eac4df87a70b4a01b40348673095a117451e87a30e4225245338a3883e308040f84a278dfe22fe28f89cc8e17146c3d3446d8a4a13d4535411b8f461dc408d879707ba1d1c3c4411b937e1e9c2d387711456289c64488bf0f12046c2f4879f0a021e2455d87ab07ba26fc3d3859f0dfa244c3828aab0dfe24bc28d85f30b6a03f421689bf0f4e1204643879b0d621c2c091846c82371dc41cc8a2b144e0124025804d117e322408d8abb0f1e19cc4df87a700661e142f68c8b0ef2102c4bc822903c601bc04c4c8b8476307a55dc9bf0f4e0e5420e83dd0b3e28a437f870500f6247449d877907560b1c26584d109be2aea08dc3dd137e1e9c02e804b0092013422e84710f56046c3c74c8987ba19cc4df87a700da01a402e804b00920134258845d08e21eac3c4878f0b4a046e20e83950b3e28a437f86fd00f2247434c891307562f3c1fe85d70bb60b2408d835a945708dc45f877107ba26fc3d38a2b191632242cf870512761e2460f87790a361e7c4bc879b0eea13bc55c4c89846e3222645c9bf191a1e9a45fc77107ba26fc3d388bf046e28ac6458c8d8b4a1eaa645c517191326fc2f987a6945728ac3b848bf8a2e1dc41ee8673137e1e9c0368069009601240268a27191212c423887ab0f1e169420e88bf0b3d32261cc8a270a2e1dc41ee89bf0f4e012c0248033009a00dc644879f0bd21e143d585a70be6167c11d86ff0f021de44978a93083a1e3c2388a0d01322a560f18a9503cd322601a8037137e15842a04c878f361eac2a585a50bad31fe04c81e6944f1dc40f9821304361de43ba816503c11ac61a983610acd11b602e846d11b21ac24dfc9bf0bc6179c63f87a2937f18043d18a27145626fa640c5010b35289e3d18c870a2e18041e88c810f2e0f9c3c6878909f6289c2d04c818f461eac643806d00d23204258845d0c020f4429688a90f3d321e64085c698ff1e143d5879f0efa152410082730dda31fa642c06d00d2320e23884ac990310e42ae4c7f8f1214042ce4c7d8402305a3a3c4fb0e8e166a4b4c5e512d131ee638859a98f316ac2eb4c7781d208ca4f5c06b00ce012c3be8171040a08040fd87750f0a27ac3bc4c7589e2135a639c913157d144e1fe85130bad1b1627a86c498e3285c37f4c6f8bae31b63908a4313d9275e27b89d693f327e42e74c6b81d210322fbcad9084a17dc3744c698702159c54b89d698cf10941e989bb859a26e425c8597137531961bc856698c708440ea4c6181260efa62fc1c90b193176129822c98b7146428a4a238b2e0f645114c5993da20b262bc111128631560048098989f07940f0810f189d314e0f08c51849e094401f4c4f833a00fa626c4f50b35275e28c89d698970d2c089803e989331142278add12ca311e12a85c8988b172c2e3825712c91bc61ca83d90de127f629589fc98872d24245848d06ea03d446d4c418efa001400386f6987f179461ec1c90b2930ee21a8c049873251461ac119118130c645a88ed13e90dae1b5840a985b1dc400380050d5530a60fa81ea97ff051c213848c800300045ff4c01800230025f0c00117c124de0008936850700041414b7580022dd25b2c00116c91db6000876c80a30004028404f8002013a00bc001002d014e00080528033000400c401b8002006a059c00101651c06000870095bf000456f453d800214f256ec00115b926de00089b6935b00044d649658002259249ac0011269268e00089a28e1b00043864925800224924d4c0011351237600088dc91ef000447b403f800200fa612c113020e08c25efc34905c12ede5db87048b8b0414075405b8cd2000461285c50db61b942f386ef00b6002c12e872b12ea078c6148721129230b42e78233020624dc5ef4c2d8002013c0888c2d01da08ca616c0010e56237421f81670e0630b43544c298a920f12612c5c504ba0a8c116866897bf2f7c35445c584ba1b944b485c50b91016e12e85e500b6303629a85c880b7179412e85cb00023034372821f0d56087434e81f30e5626a402d85e504ba2b7456f86ef0e060f8c1ca85c90a5a1aa42d78c0f89fa1bc2606c5e504ba30340e481c70b9214b40b581e0981b00042f2825d01660af24f5c21d13d5)) (q (ReplayFast.packedGroup 6 0x1e8c08d879307be320437e8913006627ba01ac11b0f261e8c1ef80350f5601743cd879f0f1a32023cdc7a700da01ac025804d0bca28523c6c6fd12261e9c3d5803300bb046c3c983df0a2e25043cf83810a0232042a48bb6806b046c3c987a3006a0f7c02e87ab0b4a158c37f86fd129224bc4898b3b0f361e7c1c08529006e1e344f4846715911e6e08d87930f461eac2d283df0ac61bfc4978b3b0dfa244c4ee87a30f56046c3c983df0e161e6c33985510b4a046c3c9804b009201342eb8ac108ba1e3c505c6d3080d27762d280350a2e046c3c9806d00d6017426f858f0a8a175c232846713b91c2e3cd80450f2e1c2c26589410f3e1e8c280811b0f260f7c1c085170a8e159c4fbc98d0dd527be3d3872b8a3600d2385c0450f2e1c2c3cf850b0f461dd439587a30f36046c3c983df09be27bc3d5490b803e05dc49d890a93d705a4268496191ca0f0a4a0c0450f2e145c29689408e171c2c3d1493d803e24f44f2470b89be046c3c983df131a1c2a4a0c0350f4d235608d87930f030f7c2cd470b8236158433987810a2e23542f885c70e1523563c085170e4200cc385478d82361e4c39085a5006e1af402e8ae10922236461a403788ca2502019c6730f56046c3c9804b009200cc02680371436118422e878f0816101c2e78321049a002407547818dd6046c3c9838109be1e042b34771884a30bc5494035806a1e8a36ac50511a900d601a878d02361e4c1ea8c830da91cae102877c8dab046c3c980350f1a10944fb40d78daa1c52033c07b03f2074a01ac7a30236019c3cd804d0096012401a8b8b0ee21e4c1f189d30dfe24bc37e88d112261eac2d28a0b00d311944b64067951e258402287970e56021c4f580670446297c3c24067808a1e5c547872b010e27ac026804b009200d45c5879b00d2019c06b83d10b3e1e243be86ff0dfa13bc52f895311a22ac252fc04d0096012401a8b8b0476297c38a867316c5297e52f8b9c806b2584022879702ca00d42f9c0930b7b08840f240358f36046c3c9877107c600d455a859b0dfe24bc2de8a5f077516f6022879702361e4c4b08165006a1e6c55a877107c6166c37f892f0b7a1bf4489804d12de32342db823703c208743be8a9b0f0a0f3c22e897f0f5516f61df81e7082208dc2de403582361e4c3b883e3008a1e5c4b08165006a0edc0f281e703e608dc64685f2806b01143cb896102ca16c401a803714d92a3e4b080450f2e16c401a8033006e002416d867307760f0c1f4809702ca29b626784d10a16150252fc41113ef2a4c3d549e387d2025a4e7c165043a07824b0c775139e25843d149e184e630a24e7c7750f461e6c3be82050b3a1c1447384d902361e4c3be82050b3a1bf448986ff125e01743d585a515262cc4214842b11b2273c2eb8be91355273e02e85571181011602287aa92d3237c38b86be8f03151c3cd469f84a6173a34ac9cf178d11b61018ab887470f8c4ff435f8a3e284a14bc1b3052d05b610c8079147a165c51440af813e02e2022c7a313c20134025804912d22e2c3d183a30ee2084c08d879307c605b43838a9d0dfa2344489870513161bfc497869f0f0a01ac034805d0f02278c3d385a5167611b40228465128a255c5b785d704de10a4308866704f2147c2f9823705661e241af80af13ed11b63d1804d009601244b48b8b02361e4c1d1877107c6084c0b686ff125e278c3d385a516761c1c54e862f0dfa2344489805d08da282c295803111b21a54460813f08ce12442ed8385170e0c1c63d4a0b82361e4c2d28b3b042601745058a9288db1e8c026804b009225a45c5811b0f260f8c109816d0dfe24bc3d385a516761bf4468805d08da282e21488d90efa2b3446049e387461dc434f8785096e01ac0348035006e19cc126877d13c60ae42f2853f0b9d278e0b686fd11a20134025804912d22e2c3d1821314d90e8e34f878507461dd41118a5f0ef90e8e026804b009225a45c587a307461a7c2d289e3151e282c3c6816d0dfe254c02e8c0b03a2075463d807d16cd0e8e026804b009225a45c58a0b0f1a05b437f895312a21e8c3be81fb0746075252fc7a3009a012c0248969171607ec34f878502da1bf446886ff12a6297a505c3e914152ac63c28a5f80d601a403382b103aa08dc03a82b314be0332505c16d0dfe254c026804b009225a45c587a30ce6282a547c16d0dfe254c026804b009225a45c587a302361e4c1e883d50ce61e34505cab103aa01d41df416d809a012c024896917161e8c08d8793170a1dc40b68a630b3a2ac43c6416d92d21e8c34f8785096e00d427e8775044605b450549698f4627844b487a70a3e32143c6869f0f0a1e8c509811b0f2601a403383d107c62a3a642c7a302361e4c1ea89690f4e10943d186bf19071c544a485630f11305610f8c0292d31a7c3c2825d0ce6173c34f8785096e19cc01a803712d214fa25ec95109792e06004809694ff29fc2ec4abb884a2a4a541c335065e124a53dc4651701299e10b8be2946f07f427384d714571b6432c8c168d3f1a7c3d149bf82da064234fc77d04021a7c37e88d1182d2646230899085870b0c179469f93c21672300cc150ef9046e08d87888abb1bfc4a8875e86b703dc149411b8f561e8c4df87a70b4a18042ae835b02361e3403680690096012402683e714ce12b422e85d70e42) (q (ReplayFast.packedGroup 6 0x35061a082e684d300ec01e82689a7f20dc11d87f492c7258c4e44d3d8dfa244c2ed882c9a7734bc2ed89151a6534e609b812f0da6102269bc75b110a14644494d35994e1672695c5a71a55299e3f28a67108134ce4148d31962a1672697c7e511321ffc10887e5111e226446988169a5b1d5c695c5ab113534a62f4859099cb33944314d279a222262692c4710bdd348e36188df12261c142ed859d1131348609b812f0811347e08180ea9a3b26242cd4d1b912e224c3f18815111a34662a3877c9a2f12e42da8cf999f2216268ac8830ebe225a689c5a71a113446441888b112e1be44b1875e9a1f23b43b04d099a12343463d8b829a1b154443f4d0b9642168a684c5d90e421b1c4a484bf0b36220a683c89918f6221a682c1cb0bde1642681c1c30a2134060e1819e99ff263c2ed4cfd8bb6258c25c4cfb8b9e171c12685f099f310944394cf783c2079c110809899eb2ef43ea4cf3900a20444078ad9101533c63f987fd0ff61fe43f787ed19df10946134ced8b4e23242da8831084a20d2675c7fb0fce1fe43fa88a1186133a6196843099cf00ec01e826a94c317a45304ce587aa338e238887c9777059410e81e88e1b179c5dd870c827f084c27785a0817304fc24681210171338623c847719812f4e2f48bd299bf0d041a384b4981b098c606436b86d61b4c2064cdd87860eec03a83d116f72dec0e94cdb8a162fda66cc3e919a2024c1df834715be300466bc16103d133561f48c6099a7201c668c09315ad333e40684fb100933363ee85071095332e24d84970775332627d85a2998f0f741ec87b6998b08ec1494cc388ee0e4265ec1a10b21327e1f28cbc9793171c64f8bc89983001400386da997f1f244858852997b141c4854b6596ca12cc25883e70222026265dc03f05ba0eea65cc84913f6214265bc03902d525364978b08816f086c00f85a3129a02da485c21b121532d61f68be1077d32ce0b38c4f09a132c6111815901a132be4af848e995b309401f4cab84a61a7c0f1808f12c930e61ee89d2971b161c2bd819e94b3096c12c803e8cdf08ec2d2866f0e2a1c841498a59137a30e407b8b8c995307ec10282010fee1f7441c816517d9329e65387b504021ec2653c219040e200a652c5af103d328e2818bf898df15446374ca18b96171c64fc5331801327649b85ce8b0b16142574c9b846604bc0764c9982b612b264bc24b049200fa64ac2571927095401f4c918b96171c12b8936991f078451d81e69893178c6244c1783fa305a5a8cc8f16a21f6a647c4e309fa1f72625c88509fa1f8a019c0331895313e0198c4e98a700cc6294c4980663122622c033188900060198000980300cc6004937806624da141c03305052dd60198b748edb00cc3b6400580660012003c033000d1c06019870095bf00cc56f453d806614f256ec03315b92b3e0198ace936f00cc4db49ad806626b24b2c03312c924d60198934934700cc4d1470d80661c32492c033124926a601989a891bb00cc46e48f7806623da013c033004d00fe019803e91a713c4469859c991b138c25c4c8b8066110421e803e990f083445b4c858066009c0c34c838336079a634c033000e1b925fbc03302ca2fdc2678349189d319e1ec8c8098a32254139883a986b00cc6284c2f8332044c1344753811e087c3a94c23884a1afa5eac57117a9302e01980070d392fae576856697cf14044254be18066111c225803e8bbf09cc2ef4bdd978e226c2d48870978f16942d6886e976f224c2d2889494ab13d452a4b7f806600140038668825b13cc26c4071825a01c25b3c4af0b0212b25b2c10902b52d8e28d87f896af10745494b4589f62722595c5ab0bb52ad60708232956309bc37c4a9b840e1f9a547cb370df129f627787ec94e71bfc536c5af146529860ac84b288030f7c3f6411d8b4e28d206dc40107fa047406d4a5f838e0af250ac1370961282612687e893f3169453e8a9293e71c5436384c093df169c53e86be93bb275c3f649bb8ff215243ff4941980e16d246ac03908b501c603880ea8f5700cc0028be08f4f2cac42b841d10c91a0639886808f4723440f5479f8066001c00286f48f37069c3cbc03316c91e4e27289ba8f131394633455b8066040c01f45598ab201642ad47858b4a2dfa177c3db05dd13de27b8c688efb13c461147798b562d123a3c3d90e8d1dd61088c0a8c73018431c472b87a62d5a37dc50714111be62a88a868ce701945f346018b5a2f721b4c3e717690b0e1b482c28bf701c45f54563806600140038764823700cc00280070df501b601986f880d70f5421285a30dfe24744978a730755013613985fa809709342e5404989e227b2019c0330f1101160fa81d0806b01d41d940338066046c0228035128201b4035804b009a17bc50a40458f5600d44a080450ce627e2022c7a3008a235437e88d100661e140258049009a2e2c4f0877c808b01143cb80350f46046c3c980330f0a0f7c4a0806d00d6012c024804d09be141c2c787750a8a2fdc5c5820d0b3e1bf44898600806b1e7c39587a7006a046c01985f10ce6171a02ec14113e500d63d1805d0f5500ce3d187ab00ba00d43bc80330f3e158c12e870b8bca17222b1c7ab0f46046c3c983df0e16012c024804d0f4e16942b186fd12261b4c3398a610bae117423084070f1d1e3608c8c428067) (ReplayFast.packedGroup 6 0x341c2638299092e237412a8d57000e0afc160847b1811125e0998d0705b6131c1408d7f05820a641a384df092e257421d8d03007d355e0d0819e9a0711c4207822b033e068468182869a4f146c41d495d882209bc22d80e10222103c69c845d1a5633bc678895d0bb61c843918949155635da24bcd07098e0a040998d7f057e0b0414c83471a4e10ec01f84971813103c115819f0b123022693cd0705320d1c1408133058235fc16d845b01c2103c6c7827d1aad341e28681331b060a641da82bf05020b1c26f8d9304de10fc21a8d271a5636146838da71a121c842ec8d0d1abe12fc46f87050b3a07ec40283df1015369e3638949097e16746d2c80d03f61fd2683c85310fa0f7c6834d938532360c21a843f1afe363e2f78d8f050d361e443887d10c60f5463d497d92fa27b2604cb8d033e32f42bc8a0d86e2001a099c281053234f46c983b9191630246c384c7141a04cc1248d00984f214c43e88951132309c44d4a0d85020a641a3805900a203a403983cb141928be4298895113228bc44d4c098a220a646c98c8b0502361c2638c090492368e0e3819e9b3734c437f87050dfa24bc47389131af617642ed89450b6a16e46af823f0df2365423388749b2b1be46c8c52316a5302614c8d93087e10d469e85ef1b1e04ce0998c09050d363e02c8d17197936166458249182a08cc20185fb8bf60f3a6bfc1371b0904ce1438133026e0f3a6bcc51b1021351e61a82329a7b0ed44a14a69840a234a24bc473092e125465e8006850335fc14c84c7068e0a046c788dc92bb217c44c884f112221e42ed895d14990a066a384711afe0a0416d845d04de29a46cd850b1af129a614c8d7f05020b6c1a38d4708e2116c2638d9c850b10ec01f42818532364c21a843f1a5a322c1dc8d7f1a8e11742638347082209bc26f847b1a2e0a1428882811b2a070c4148d3d033e166c6be82370bb61c7c49785b910a20f7c43d4285826e09bc28582851b3629a402882889b1f36441404d8d9b1e17c26a3c2991b1a00241608d47081d367e6cf88629b4329e43fc4d9f8df2216a6cec1110226079a6c6c2991b260ed42208d8b05e636326c5c0571b15366e696882510521f3c41687e91036154410885d9122a2f6a576caed15b136662dc8d97846e067a6caca591775364e4a182989b23268c4928d8f854e067a150c2a1054612ca3a8cb210ea220f26bfc2991b0610fc208826f058e137c6bf4285850a17bc65ec1a9197935fe69688231056147c6bf435f904620ac1af88289b1b36241e786d30266362e02c82889b130f3c038840e9b0f0a641a382e09b0b015c09786d3081d360e14c834705cd36060e38d4e9aff16d438a870f0d8e244c6a184b91a1a17626a3c107025e03aa69ccc3503cd34ce100859c9417220c44c88971a8e222a172c80d040e1efa14cc2e5098e34e414c8a0b1a66173c12682869a670b942638299141634e413784df1a660b6c1b5829d01d21bd436085a70db6014c22e86e50bb61c844a4859b07be11c45244d63948a1be2699c2e5098e0a645058d3904de137c695829d08ba11c423d8cc1000e00142ed86e50e061bbc390894914c5282e02c81a10da631ac20680510456038416c8d64853b238c6b1840685330a0414c85c7053a173a14cc2e505320b7416d82811a72131c13784df051206940d0805114d2282c22e8d3d1a6620a42cd859d07a207cc1df8187010e009a6bec8991aa61672534ca5914d1282e69c8a0b051135ee4f6888c9a7716e42128b2d10b90a6669c828900b21b4c14082e5098e09bc203840d08ba347c14c8d3b1af534f66968d3c9af711c46bccd2d09be33c467785db0e421c8c4a48aab1aee17de42f85f7112d35de6a2859d03f633ca677ccef113534ee22e8d2d09be142c69d4cef90c62264429889519de21f26bacd311ae71c144738c5998b220926b8c33b05820b7a6b7c6fd122617644164d6d90ee35ae46b88749ad329640f34d67964216726b2c19f007d17de4278879111617dc4484cfd8a3622523a2c6f910710b9613782c709be34e4172836b01d208ac2e78d63080e1d1413e8d2b08ba11ec66080070f3e33f4354474585ca0dac0748d63080e08ac2e78d39050e1d1402c81a11ac917862a885e09acb11c468b85ef0b2214326b1c6d30582014a172c2e50b9e171c14e82809ac30f7c4c94d5f8aa21fda6a9c81703f61ffa67ec51f19f90b961728d531a7235761df8d5b9a3e0daa6acc3df10e535561e8859a9a73015c69c4a0b80b2282a6a9c3d11a5a09bc16384df1a4e166c37f89511a12350a6a8c5511119350641188291862209a690c22103c5345e1a0838e8e5b2e8c20342e58e5a0b946908d5305ca101a396c72d05ca09bc0d4827d03421034203822b0b9e345a691c8991116229e2d58c6e9143228440981f51079228645088a69a2f350416384df1a4634ac22e84711a2d348e69285909a2b34ac6918d430bb61c844a4859d1a291cb66a8812f0e5935466a882e51aaa10226abc47b000d355609b8d5388f6001c1714d5185ca0154396840c9a9f17942c84d4d820a01c26a4c5ab1059347e0378d1e9a2f35242ed87210e3e1b1c4978baf0eb6345a5d7c885175e224a6a5c75b0b6d3526443886310a6226c447876b0f1221f26a3c4e1112135164308a6310f5350e3b0889a8e5b0b8c17380090e59))))) (q (q (q (ReplayFast.packedGroup 6 0xf2e22e83ca99730b6464b8d2498d7166c53188b898a3214c4318747110d1e263c48d24942f357c2a8888d047620e23c4cd2b08ba17a40568a17112e213c44588791106147c3c44a17942e36946288d5f0fe61ff428f842513f131460fd87471009285e2ce8b4d0dfe285c686491998a2067a456c8ad117b080410287d081370494160840d172a026c48c8d2b08ba04cc16384df0a1e11ec00381bf045a08dc61a8d111a7a0d0416b85910a8a175c390871f129224bc2cd8cb907b2216445e8860923311c409282c1081a2e5404d8d2b08ba0b1c26f850f1a861d5c11b8d1108f6001c68b81bf0b2215142eb87210e3e2524497891905ae35142dc88bd19f1246611b82c7192e0f2a3abc13304590d961b2836f0b210f2e69e8d111a56228c68a8b4d025715441db409b9a56038422e800909be131c16d850b05b200a401f847b000e06ec0cf8237186a092404d84711a2e04ac2c883c70796033c2a28c6b0eae175c48c87fb107a1d0c4094d6185621bda6aec8751072083413a8ac916a619040a382969ab715443ee4d3d910e22f444d4d1f8532175a688c897117a220a635cc6b113101ae0358b4c98d71ffc4318c1f0f911b6e36d88128deb34ac451859d0dfe1c1437e8949125e239c48986f50532176426b83b68deb34ac3d4888f0ffe226c37a84d68eaf2c845a646db91221d5c44b412581ca049426f829d08ba2d8463586e50d6a1d9468286db0aa2341e2d58b4c9a0b07ec37b4b0b943615245854c7b977a1f32628c17d03553056449854911351bd637a88950676210237ac5490baa19bc41d455d98a220421dbc83904e6203a1d1c84b105e27c440242f385e6217219dc23b1659049607281330676039409282c707460edc2ae8ba318d61bd24a1c24718291bd61e884df0dca31ec35446ef84e61aae28f88368abb131c16e8d388747250c09283bf011a3184072869f02660b1c26f8d050dca1aa437a86ef0d561d942ae83a29a0b0b742de412581ca04cc092833b868e16f2092c13301ca0cec09282e3878e101a092c12505c522f63af88bd13f5246644b87e3111a20fc2a8891898ff157c6824bed907a3444482c2731025049626380e502660cec635869f024a142c16f803b007a0d044828943080e11ec5cdcb9b00a2157a5cdc0511a09250e072813306761cd248cc217169924161238bed18fd0496072869f02660cec63584df0a220b7c4d3803b0682049467782990bee34ac20383cb08ba04ac5a681f3194e005406a47578b4e2cb438a8a431292235c4458d3310710cee19d85bd986a08b21afc0571a3d0bce449842510ed049e6d3888c81cb0394093843f1285049e072834706be131c26f81270a16250c1dc88290822322c21a85bd038e35a43e7882b0fd235844da86ff125e365c17945bd8822241420881e703ca08dc0f9859d0dfe24bc41582f38eae16e2093c82901ca34f4208835f098e04cc26f89430a2211041dc8c8b086a17ac2de81c3024e08dc41584df0eae16e438a8949030735842cd412783060ad4111815d1232015c09382f3079d16f62de8905920a363a2dec5bd187634d2482c6ff125e20ac24bc82d0fd2304440c42698f9e2094413877d10010396414835f01ca171c2e784df04d2125c16e8c01124a17c42858d74892f352426f8d711ab620b2134c0e509be09a41b58497080e1b4c02b8d1f105a36f45cd42699ae21cd2072c35f09be0394134850b1aba20a46ba890519aa1d546834d5d89be20b46b88d2d1ab734ec22e84069a7731bc4124cf187da3182035c551111a216c035887499cf1544412426981ca0d7c09984df04d224144148c3b0b360f446ae4c3b8e0a2aac6d7882a920b356c61d4269898e137c6b882df007609a428887350bd633bc2fb8299120a339c678818302ba088c15a81bd080e117423d8d8d03f63102482cd2d043a24140f0845d046e36e4390871f129224bc6a28d3b165a21da6ddc237165a2042482cd71080d09a61a0803b1ae234b426384df04d2049467782990bee2414451859d0e0a1bf45558913105617646dd8cf2920b07840f9859d0dfa244c3ae845d120a1022092c5ed08e2102425583eb0249346644a8899111e1f9468c88168ec71d8c4144dbd87a21d8a674c51b165a29e42a4856701fa33a26d4c82b1b5220826ddc2731031039602b86d3009e039423e84089b73286c4134db78c3a18620c1c75903060ae26dac091196936ce0dc819e9b631ffc106884096d72dac41d4d4d881635341e74daf9042206c4128ad9104d36b611280cc9b572cfc3c84da9884a2072475c2b50572088c481449b91d6167224bc4970936171a38ec2290e39369e21288749b2707ec10987b09b1f228c2ce4d8d9a5a2d320adc16103c104962f684b1024a056a6c2c80d09c220426c1c4e1107535fe40c82731001257620381310819241668f81e68ec725742cd449786d62e6c098c1311a3d0d7e1af84970e5a2e8c17082e3081a00ec3b1806f078e2e6a1afc90508e2137c1af8d779052358640d83df1041350e42988991a86358443e4969910e226c4b48d429a0f35cc2cd4c0998122032681c6ff12a2208c3af882a98132bec25c495d8e0a239c4f68824920b2e8c1708347080d125e21f8904853315242a88888850311cc1b8413385020a6468384c7092e237421c825516ea363409982811afe) (ReplayFast.packedGroup 6 0x238c2688169033208b4137827d076a0c7c00343c993d60b7e01e88d484db345c1ea88b8842b34c437f8705125e239c6bd85b9046e08b41378d9a809b0304285806b09be013447184070816038413684d101d7059c01f831b063a0ce45cd404d8182142c03584df0099029e5908d670dfa252448984a6809b34ac01480eb09a20b7c19e80e901ce0f2405383ef0eaa0f3c174804d0ea22262026c4a311161f8441e8813042a013219ec40f067a351a1e4c0e9020e1014073803f02be0d0c1e683c9058a01440298c7e879b006c16283cd019e077406a44a3882208a469a86ff0e0a24bc4738d7b0b7208dc0f18111007e026419e897085bf194455a826c81830b7c06088e30a1601ac26f87350816038407386f50946102c07387350586238c69584d1014e0f3c1e887390dde1d4665f87e48e87242c3e4473990be1f8442787fb10261f140fb893c8deb0fac0ac85848ddf102c07380e10e6a17a469886fd12261b6c137827d0bb215142a8856307160c6c5e6803e8db72d7c11644a78e8a17646af86f90f3219bc44642df8182238c285806b09be1cd420580e101ce0b7c251c4d102ce00fc18d831d00a21b9400d86c10d3a0f441f5890b18590b7e060840b01c2142c03584df04db34ac268826d045a09bc16f84a1911a1f8c44b883f102a085c46942df9a5e0b7c24bc88b107a1fec40987430df10b7e69788a30b3a1bfc37e8709125e244c2ff85d91b3e1d144a28d5f147a331446481191b2909b60cc826c8183030416f42a187160a82060c50b00d610dc64b843b007e13440b38a0d046609bc13e80e9080a0ed406082c4876b1bdc3b286e514d21a7216fc4df00d6142c21b843b01d600fa060c2f101810afe0cc823081d710442688167033208cc11680e9080a04bc388826f01d6223444b889b1ace089648a86f881d700a41378225050e34bc3778051058a0ba41e483cd01a61d440758d5f0306154450b82b1101d060e502888a81d71bbc69789ab0e422524502859d1115030600380e7081d01ae1da806b068e030417340e5907a08ec3fd40c180d60d1c26380c101ca0b0407588dd088a060c24b82bf1b120f4416f449793522494680851085bf137c414859b0dfa244c0dbc82d104a20644f88800826700a46d640eb818203941608183081e01ac15f84df01d6041c0388411079e0f443b18a2e81d7030407282c10306002403583b5057e131c26f850b081e041c075805500ae157c6a48347020e116c01f807108220f3c25184a107d62f342c88c57105606540f38497105a339c5f640cb8dd6290c26b40c18196131c1da818300d60d1c06088dd088a10e412a8b750be22e546b882df07260afc2ac840f06e2039c00340c180d60d1c0998cad026601ac0c183b5068e00e422d8d7105be032c2888559046a039c2538009057e030420881b6894f0afc01c8347192e34440e1800706e2129c2bcc4a9057106de695851109be15e414081b70e2a0a644a48d7c8af3225c430889b112620fc428888d102a228c1ec8738836f34ac2ac84df05021c5438b870f12922aac4898d7d013617642ae8579000e06dc48c82370dea1b6a2bcc37106e6256a140c5b90b6a368411d8d268197131c1da818300d60d1c6b882df00120afc2078107007e03041408255171a2dd2060c4c71a72314c04c80cb01820f3a140c3b500d60d1c6b8818305be103c083845b007e34ac15f850b098e104409984df02de283414085450af232e444d8d7b148a344a65ccd9917db1c5438789491226359c6be87890bb11bbe36888e7125e1c146b38d7d0ff6304441e4281881e039c37782810356001a506c5e9038e325c4b4c2b9056a0564113428187160a02377c589037628321dac06b086a10fc64583b908820ed40c18347082204cc16384df19722efc69d82c11b12143c6a186ef02c234e2377c96917da363c37f86fd12a224bc4898d1315261bbc28f8d590745344e41f888d13e22052377cc0915261bbc6894d43992e08b269dc18300d60ed409980e51a7608d265cc06b076a060c09982db01ca32e42078d3b81d2006e00d8017079d32e620282348307060c099806b0806237465c8d4908ba137c69d8183026601ac20188dd105a32e612a8230830711c403583470306116c089840308ba04cc26f82311971340e42583d910b5060e6a2806b086a10fc6a182db058e137c4148d03030535160358403026608d26a1c06b0266039420182349a7b202c21288069a23131c16c8b95992e36cc01f412583820ae2035c06b024a0b0420345858b0a12b22e2c51f104501ae09282c1001201ac688840d172a17142e74d2580ea35a2691c205100d31ae2cd8c6b1a2f210c1ef88569a2b0f544104d1180d6117426f8cb9905a34b469d4c9399ce175a1e5c5cf05ae324a035c12505821034070806b19721a7c22e82c709be0f2c16b8d11049a11c4691845d1b0e228c0954d118b9e01aa095c59d0dfa244c2d58b4d0256176a1e5c1250582103407083cb00d532e616c83cb9926173a04dc5db14361572035c09b0a1a0494160809b0ab234ac20680e1172a117409982c709be0b6c16c851108f600fc00381b7123208dc61a8c970db6228c39a806b19dd026e09283cb01351e26409827310791d5e41b897f10190f2e3ab8cb90796091c69243cb89be0b1c11b8d3d0796325c16b87890a1d)) (q (ReplayFast.packedGroup 6 0x1674679875513da32a2006c0a70a22044c26f80ad001a22344288169112500360268197022634ac053851705f614440568249007200f469584df05320034140445b9766182a140c2991a56101c189822d04de26ac38f812b8c2e1452006c41108b616d438a870f1292244c2cd859d0bb2331c0f9826f0019044e02680a71a56145c26f8113025611741408d2b09be228c2ce86fd1226026c250c89b05f70bec3ff412b9a56044c09582819122225c0728b2c8257228c095859d11362454689412b9a56044c1408411080e0c4c451859d0dfe185c39582990a29044e38a870f1292244c6be82990bb2363c24b40a7809a1314285852f0a7a03840538c970465029e07084df0226351c22e85171a56029c24b8b210b3a04ac37f889b10821ffc49788c8892f1e2444c411381c2044c6ce840a8227137c089826f014d0d36645840a814f34ac69784a1014e125a089c0e108160384089822e857f210c212884682d3000c633404d82d2013403584d1057e1d640b188dd0b8e33ec2e78257007e0d343b186e4857f013403584d1057e05a426f875902c623742e38cfb0b9e08dc12b803f069a1ad43b1c47111c512762d58c72869b05fc18e849d06991d660b485108db71174637412b964204aa0b4c169009a142c03584d1057e1b6c1378d2e82d3013403584d1057e26a428584df02d2222c3f0883d0ff62eac4098371945627b20b4c04d00d613440b482bf8d3e059c46e416980d601342688c491352142c26f81690332173c21f826d0db6342c37e891304de1d1446885ab0bb2357c2a88c29101d05f61788370809b05f40268d2b1132226c17d82bf0ffd0bee44788950a8e33f43d484df05f624bc30b8a79165a0cec3b480fd064e184432288d711ce290c38286eb0b3a15a410881b085f7137c36886e90dfe13542b3859b05f6214a395ccfd112a24bc30b8a790ca21da2377c9830bb10afe03582bf09a105f60be806b09a2013415fc1650a2105f615f804d053234ac03584df0e5605f413785d90e421c7c4a4892f0c2e1bbc44888970a3629e432885148ddf166c37787398e86238c205840701c21ce401f4743991603ac136473987a20c7400d472b9a56117468f87210e46252455586dd0b3603041e883bb09a2058c64546dd9116213c448889715b211c443c40c19a56117423880c082ff102c20380e1063a00fa0bec17d111601344488897053234ac26f822d046e2b9c596417d857e01342ac806b09be1cac39c817f02fa08d411681ab01d203840738237007e1b7435acd610d691ce603584d08dbb0c7436e80068e570afc03586ef82c61342328c4110626101a251c9ed11110afe0268510850b0afc0b44215800a31a2075c437050902de1f58a60809b02dc429850b009a34ac03584df042a0e64447889b0fca22641f8847110fa0f7c2cd86ff0e0a1bf447388d101d5085626f8863113233942cd8707153a1bfc497894911361ea422e847110fa2b845a484250b7212346218117028230ac0e78d2e824b09f4092412d886a0eea05bc04d08ba34ac285806b09be11c405b821519a21d540968cd108e211742cd86fd0e0e2524489862f153a175c2ed85550aa222343ee884b10ea1f045708b490436007c5c38b52842b137c035850b1a56013422e8471016e073c09681dd84da166c37f86fd0e0e25244978913153a175c6d585550aa22234425885b10ea2b84093872b0b7212345a98141185502de09681dd042a1e6444687dd10961fdc43a821107be16845a686ff0dfa1c1c4978913153a180c2ed84a3023e0eec1e183e900ea02dc3e0421583ba2b1c1e882150775128e20885b90f1a12320eec0c1025b31bc44540c184da166c37f86fd0e0e24bc4898a9d0bae176c6d58d5f0aa2223442d88750c06049c5bc404d8a1601ac26f804d0946030444c887d10a6226c1ef888f0fca22642cd870511ce1bf446886ff10a60e641f880eb825a0bac0758cd10e8503ae3f28817113208143d48d2f03de18cc08f8db681830134035865103ba1bbc39c840b080e0f0c07580c08ea3059c69c47398dde102c20383c309a2059c2ad831d0ec91bbe645833d82ce1342075c4a3009a01ac3288cd10eaa137c2858b010b461bf448986510df209bc07581dd81d20cf447140eb809a01ac66884a30a1613440b38c8b0816101c1e180e1120603ac0ee81df0eb1194602684a3073234ac26f83f10ca21e84445887913da31bc368846508ce36dc5194651809a128c695850b00d6137c58a8d310dfe254c377884b0fee21d41ef875108161ce432847519a621bf44898875101e2cc438288e71af61bfc49787f716761c1c54e84110b6a2dbc6c8473991ca2b5a328c4df1a5601ac32846ef8d9e34c20dacac90c8206d2328cb910786085620882148947013403583b5886a2fc2060c4d102ce156c18e86e4809b013414580c11a56142c26f83b5039e128c3d4888f10c6226443e8853113610941368a630dfe1c14383891d125e239c54e85b90b6a13642918c2b01f203d41d982f50925128e12384a3111627b44738723094f274437c44a384da166c3838a9d0e0a239c49d86ff125e24740e7828b1a5635ec1e687990fba212c42d880f10ea049c55d82050b72148c61580f901ea0ecc249830702ed0f361368af8879309ec08f81ee876b0304285806b009a0f2420580e7080e) (ReplayFast.packedGroup 6 0x9b42388551055d0ed621a873517460ed20eec1c9043a17a452c82b4819b003426f80cd110622e444b417f82fe1b92096c4290a562a4a066c45d001a137c066812d10fe2124367859b0b3a0f7c1f2887303ba1efa096c0cd08ba137c096888d10a21b3c2cd859d07be0f9443d87c703bb10d437a8281114504b6066800d03ba04b4645857d00d60d242a1412d89be166c1e8800d08ba00f401c812d00d62efc3978ba30a2e237c38b8a9308220a746c4412d89be166c09684c28afb137c080412d87a204b445942e7849e056a0eec4df144d033600684df019a21fc424891910b10336006845d098a137c06685170af615fc2be8693144e166c1e8826d095603ac21b819d05ce077449e469390a221843c683d91325077622e8a270b3616741e8826d030212ac46a8411114607745578d33045a1c7c1378744819b117426284df00d61a4c39c80cd144e20aa066c59b0b3a09b406688a303ba34cc4adc82f07b220c239cc45d09be1ce43828a2711ce35ea39cc4df0e72166a349c1c50d2620ac49eca27014e166a349c693111a2144430891987b22be2349c693144e130a349c24f0d25242e2f4892889430f1c1ef84a091670f44459875491ab088c0ac82bc8f1b22344288861059a3232349c161033d0d465ff848b11b20d44349878c91a7222c328c5510ca122e6305888a8f33169438a872b0cdd1e3646083850282123a030c06100c60a523c4c00518151da660085ce8ecb1694232846711822364215823d0b711d8e19a84b886b71c242ff86ff125e08f41ad85b88eb324bc4a8852b191a0cc45494743847e28e2397c4df058e295c035472b947a1cba388c2ed09b11b7621c85e317911afe1ac83188ca316ac4b185d68c1722fc1a645f78bc61742262c00d0a1d0d3636889ec855f185c49786bf0ca223d2155c5470e2a1c5c0dbca4312922aac6104181998e1ee41f28842819b17a41e88743095e12ac0ab838d007d029e40d83d91039013610b82190f59003600680a7009a09744e780cd001a029c4d48d18809b033441680cd1132003405389a9112a223c2a389a30bce21f426f804d0a2e354c5fc838110a5029e06680a7105905a604683c2814f05a40668853014e225444785471132003412988a5019a226400684df009a145c49b8bf9088a03841c08ce3081505a60668841014e225444c888f09be1ffc0018c86820335541dd40cd8c1620a4305800d02d2137c066818102ca0aac49b853704ca040410e8c4e820306dc390894902010aae0b284d08303029c30584c48203167469a81f303d10336053860b001a05a426f84c5019a145c49b85370a72111439589251346179c3958d490bee36e4089845d04de209c08083c302060d32080c29904da166c382840b080e2aac08082c30ad206b4159822307de17ea066c00d014e182c26284df0dba171c2e7872b055e179c13082ab02d2137c066845d0bee36e2066c5cf081605a403880cd07760f0c1f48b90819b05a43888407058635341f780cd03021342395c8a3154a06da36ec44311ba10e421f816304da166c37e8913036e1ad64928d008c170034026893701c2095c11945f78e42252426145df8dbe1c8a053c00d0a5a01344d484df18b229140db400d801a20b4053800d105107a604781e8898b0a6413442e38d620d743758a431409029e171800d014e05a426f8d2d07e213120eec80503ba0f943d844c59036209c262859b18ce0f9440e8cd10f6513164158827104a206c3bf82990dfe1c1437e8c3b125e2aac4738913090229e45cb8ce9140a347c089842f17e50b8e00680a709be0fc417144c38b3616741e883c707be0f6417d83bb086a12863f981fb10150f1e3f681fb10090bee57587ee85c70a64696877f1056206c41288270fd2200428d81fb116e2fe45a68d6f07020ddc13b861e814f029c006850b02d2137c4148d730b36167458081dd040a1f4c57983d90faa0a0621a8cd483bb20141ec8cd282d3130c03540a789be00342858d751051026e04d8bb70b4a223440a883f0a96177a006c00d039e029c02684c50986137c28881690a820cfc1a5828103ba1cd42fb41dd85c6077420342e38e6a33ba140c2e30775077622e8d2b08e207720b4c9a70bda00f401c8cb3049e34e40f9822118ee08b4119809904de039c143805907220a045b2816910f2222c4488899112e213c37c8a8515b10a0620183c7077505a62f68d2b16ca1d542d186ff0dfa244c089872b1135044e14c85d881830924116409791ae222a006c0a71a56013426184df001a05a404b85410696128422e8d2b1a3e030439083bb1292355204bc0a7001a05a4089804d0986145c01c8249032e31dc04b416988ba224444c8a1b0e462aac36e409788ba34ac26f809711361ff440a829903f62d3204bc5111a56137c17d80c102d2025a006c0a7009a00342a0833f0696101a006c0a70a22044c02684c30a2e137c01c8249032e31dc006888b1122225c4278281012e104421a8a7915da21e2140c88b1122151c44b88991a5617dc1408411045a09bc37c87350e3e0c4c095428191fa29e2006c1130492013463b81970072029c2888d2b0986145c26f800d012e104421a8c27053205a442887fd102a224c43d81fb07022fe204bc3c30776025c11183ed019217ac15e4169882210d42da87150e2e290c4a48aab0b36))) (q (q (ReplayFast.packedGroup 6 0xe045de8a970acd2a9632a8aa4973720fc139881493bb27743f74b6996d2221a0d7c841035e1f922efc5ab0a2a177c5434b8d933e27225c3cb5d10f91cd639a884a96f32cfc3e34b65849e08ca4c3c98716c92dd62768a2496cb360c41c4b5f963e14f24c0c5a50bb6260458e4a7f8b4a29fa585c51b1615133e26784cb067e00fa377c5a50ddd2cfe3e087c309c21efa360c6c110712cb608c8292899f133c0cd84ca930f0a644c34993902e264c40743cd89ce0f32590c79511b52c161a5854095f316542c581a303952bde43a87d915db13cc4f64aeb8b722c7428f8cf895b32fcc5024acf8a3e1fd21ebc651076e176a1e9c3d310860f5c3db43d387a60f843dc4ac78a7a132a562c39d03a52afe439887713ae211a46ec8dd11121f74282884a956b11744534aaf9ac628123c6c78d0ff12a960fa81ec94af0b642654a4b94961762524c54518bd28e6273860a945f244c515c299150d01ae035885a942f00ec01c8540941b078c4f5c0990465278e4c287ac936730d462981e302ce023c01f472d96ea1cb464a4145828a12324d4caf709ad22ce2d288b293472af42db49939b0a2052035c06b10c51b066c18836884f001400386c086a70d841a9856a875b01f421383ac85070f64141475384b61d4a4c2c4ed11ad260e1108cd892e3178c6068add19411c362f3870d136624924aec1f913c91cae59f8c4286e3169439542ab89d60aaa0b6c3dd02d906d603181b4841308241b8433b8b4e0cea4a7c27d04591d4e01c87528b7b00f42de413f87ca04fa495c5ad125524f627a8b048203070c080491f8a6a360235fc4e30b4115f62f2857c864b0c9435f48a1839e228248cc325063100ce0ce803291d70cfc29f44f78a3213da471c59515960e3a46ec8dd09e613ac3ef48dd909a13b43e948b384e607d445948d3980e26f21a8c87b10e621d41a8887c80d701ac42c48b38b3219ba04cc06f020602623c6c5190fe906960d28170832b064c0ca81e68ec72fac2da46dd800a1b7239ccd5f0ffd1cd62a888528e633434443472f8326066415c472d8a6e110c2e341f783ee1fea37ac105007d0cc6198876284d309a437a88248e23070c15946f58a8e209a36ec0070d51028e0ab84b0802f028c00b46db887e172c2e3825318020d2419f895d078519c633886f88b0f08dc2e844c5815a20721dac161007d00661378c5c801b003400c850c82db10bc0b6436b90f60f8c3e3435189c221da0edc4110e4612b455583730acd061e294816988522a4a066c1090216078a035c85d09c2218200cc3b5135203341da88990db610fc36e823706d615ec03580190ffe36c466e4019876a1b6c21f86dd06d615ec03583c30b0e13141a881df02d21da404981db12ba009c0c3831d00310dae21f836a8db70334429800d110e22643a3886286a30ed412983510db51b9656785c68d2717942e882bd02a625921dac0cd001a137c3498863076a214c443889b0ed622644a7887c8d27226c443889909be1dac34988528dbb172c2bd85ce8db71a7c2bd8c4486a30334420800d110e223c44c87a90ac2137c208843f11ba111421c886310fa298c1ea86ff0e0a1c1c4a8895311ce2a7416786dd0ffe36c439883510e821b6c4f446dd84660034074850f02c233da1a8c55309aa0d741a846db8cf61c422bfc2cd10a50f362d581f707990dae2e38965159e04141b583c28afb14d412f85d08987001c524449d992e09f415c43cd869a0abe4a8891e850704fc03d817f930a1bfa080c21d02c2061a066c4df0202222c2d586db019a0abc21f8101001a101c1418ba30af620a421f840b078601bc0bf85ce855f04042d5888b09be1b6c080882909be003426280cd02020f3442f884f10f20f4c1578883059a16ac2058d0904de125c2f2824d039223aa1e6cc49019905fe12a817e855f217c4278883087221e41e982af059a16ac68442af9352125a080c00d019a131426f82af08ba040443f88490ca21c844a484710af9040622e84df079a352424e843f19261c8436389490e5e040224ec45d098612721e6c45d02e6158426f83cd087e24d46228c490af601ac34f85cf077608dc64a83d10646166c37e87070e12244c54e85ff1b5615fc3fb85ab0bb6175c2aa8d5c8aff0eec1e886e4879b0f3424ec59b08e209b21e6c45d0dfe1bf448983cd093a1cc442d449d88ba12721e6c65110950abe066800d055e208c42484df079a31242bec78110e50f36367887e855f0abc41284df001a03342bf83cd0dba1cb4367857c8dbb1b3c2cd859d07b209b436e82fa879b206c157c4df001a03342bf83cd1096238c157840b080e0a0c0708ba30af60eec1e1869f13c51b962cd849d893a1bf21e6c0cd09be00342bf83cd080e2e8c37283ba879b137c1e685e318891b961e88af88aff10e421f826d0b361c14473857f10fe343426b457f8d9e15fa328c5ab157d15fe42582af8e8e216a066c00d09be0334157888311a6225a261c6fd1226324a14bc0f7052d0abe69580cd001a137c15783b50afe343442484c310e515fe26f800d1a560ed42bf8651109621d428f894e8ca3137c0068d2b076a19442bfc8511aa221ec261c5d707be263a157cd2b055e343442484c310b10abe695857f055e212c42d851f0d270f644c989d88aff21444308d5109870f6456242af957e1c8438f89490b36) (ReplayFast.packedGroup 6 0x17da0f4c22103d12ec634c8bb09afb179c2e84d5d8b9635742e4426584ca35f26cbcd970b9d0226044804e9b5f1f5460b8806950b2a1450d41cd856e0af40d081cc8103020405d4dad97861c526d5c13700090a1e426885110921384425412f846608b409782869afb2b8c2e44d0590fa210444a83810d5127e623089f899c308bc060815d820e00fa045c08b009d0336066815c814717a40514cbb97c232ea665c08d009d330626684cb02ce0b7401f4c9b812a112c1df4c418f860f7442e418183021f1442f83db109d2d065a08866985b16d444d4bb3908e11844294b8b84fe08b25bfc27f0009227644e859a88ab00fc22a81c311a92dd63e48207102d2d0627a886a942b179c0a88a15056d01462a48890809f013c0284053843a2c1c52c8d7c80a3014c028800495a310744314a5d992e09fc15c4a3f8bce249415b4a3b94da1c7a503c83909e21f42289c6fd12261bfc34c8512933b024c1f68bb492830e544a04989906e13ec417493f83aa074407c8b40924f13ec3c047ab8892172a3cfc223127d095e12a8937089e095c2e547978a8e21723c7c34907751e2616687b68e07066c0b546f784a6326c62e46dd84a617242e58bfb126d1aa60a483e109251a7628c88488cd3146442c4563885a130e2918a92848707540e880f904850016002856288ff01ec631421592da155c51f400b89e2135c2ea8a68800b085400580050f1213c42cd870511ce3304002878900920852213c54716e90f162cd811b823a1bfa02dc70511ce31d2002c0051981006e4e2859e800f0834337400580361bf448980050df2158a002c05b0236001c00282730ded016e0038005078a19a44d386a9042a002c02d8dab0f3d0f1610a8007000a2e2c6828b8b042a002c2cf86ff12a628742138007000a330410a800b0b3e1bf448983c50cd1109e66085510ac506362d58b3082ab16b451a40d3827e01ec4c4401b842a002c0c6401581220554067400b842a00540028007084e002c36e83d1003611742b18cc10a96341a00ac007000a005408d82010ded00560f983d1000e001400a87ab08fe1a74620820703f630b45c580d3133a024c136447f800e001410286f6884f109c1e88007000a0034261847f0035130e2b186dd07a2001c002801b08ba229c6704427842a0f440038005002a1eac21383d907be0f9400d8703098630b42b187970f1e0b7449383bf012200fc56888f7033208cc5bf4927893229723cbc3bb0782332c24c8be1092a035450381c5038e28ea3c7c007000a109c1ef84c307a2006c67084710f1e16b41ec870307ca30b4620845d0dba0b842238c61171607ec2a88b4c8dbb158c10a84ef084d06360038005002a1e5c2cf859b03e6137c493811b042e08342b1869d1716138c0c681650db9249e2cd84df03e6001c00280150f2e158c45884f11766249c34e4dab9b5a1bfc4a88dab139136b62cd8dab89f6109a6d3c92f184536861f68b7c9b3b259404a83689b3708045b64d9990c6109444d4ac38a962b0c4584d97868e079c6ce83b908a93656499859c85cf08741734d9188c216b42eb4d8f9a7a20526c6c26f045a35fe6bf882c95f72bec40a476b8ed6226a6c4c8670a3e21ba6c3c851059a22126c2c80904e620ca6c1c83f083a20c20e5c05903952b462388ad081e3169454985b9065203c46154aa592fe09cc55287208e571cac2dc49d590821ffc4ea889a9b0335fc2ec4d7d82b600fa6bac1ef102d051620c81448f4f1e9c437887b082621826b7c3d3108e0f6c3de4d6183f613ec37842558b92171c12a8adc9abb0d2c22a4097812e2242080c101007d063e02c8055037a063c03682b29ab3296466b803e9aab151c4474d4d872a21c26a5c4611041351e13986ed1a65351608b81ea9a8723344584d3b8a322952697c721040225245b64d2d90c615fc4434d1999b2217a68bc23719b934560ff87c49a27065c0ce82b89a23148c3064d0b8fa2086c3da4c338a5230ca684c5a71a9514c6298858e94d734dc44f8a6a9a0320440fd87f899ef05942694cf382ca08840f04cef81c224da674c2011001339628085030fa5338e37e88d11851336642782cd1105231642b88c510e5334e42d8831100e21642718d32998f345440e4cc5905e275c41b4cbf9036275c4114cb990ea13a443b4cb391ee22ae0b1803e856308ec158426b840222aa085c2b50576325c52c819d021609aa4dec6c510e5035e10680d7137932b641284ef103532a643a84ef108d3236606884b191713ec43f473390be216443085a70e6529465288c8389d2000a63fc4e9104931de11b804498e721cc5de87d898df21344ec8880984f309c425850111112afe55f885698d30ae406382b498af2d442ce4c4f8066320a450c8a111461fea54dcd9315361eba622c163031119d626f89210b390b4616886751231310e3fc84f50fe930ee3fc8b2f0ff92f061f68bc0984f13a4277884c8d0b070c3424a1f86e6287a39bc73713fd303627184ef10912f9e2748be6981724dc01f85cf03321332476c9ff11da3232603c1c50322066c2c74bf784422fda000c0010b952ffe653859e97e314044244bed912613d44424beb91261b1444241b9849206e41594bc99106147c44b4bbf8d8a20da5dbc89111021fe43ba87de82bf057c084810d077d2ece002800700152eae28b8cbc952f)) (q (ReplayFast.packedGroup 6 0x24da081c82d10fa17c444c81af110e1cb44ed86dd0f12218c0818db1138a2db20d7c841112a12dc27a8b2d0ffe094c13285c90b960d2c01f819b189e314c0078c5d046607cc36d826f0b3a30c404c87090afe08842ff81ae8aff08dc2bf8863087e172a6a6c0f501f202ea3cac5230f2934160cc810f007d25ce43e8973112933860a88a5c808b08ec022881699172254501887c8d930f6c03d86c8987b15244354bd981220ef259ccd0510a52cb628c820d14a92bee2d5854918b52b6611b849a959f141c10d85a0940b0f6444e49c79bd22b243948bd8926716b42a784691699230e66583be8f3f24cc2cd46fb95be098c56f81670df6079a3adc2db09a11bee56f816708a624dc1dc84d08d57276c3558adf087e16fc0b38d9709a11aae4ed869f0a5a17c2304c2731559127e38a8608850309d446141358856365200acdfd002a1aac2d88bc9191604d46998afa826b16c45e4849f07b237fc1f28df707be38042d3876b002a1aac37e8949026a244c0208275000e176c567846b0501127e2d8876b1792322c00a86ab1c0a166c37e8913026a09d437c41359c0a005435585b11792169c3b586fd1226322c38288e70aae1bfc49785231bf600ac11e85b9084210ac30f83d681d709d459640158b622f247028c0d0b6200547008dfd0ed60f7c2cd86cf1c0900563ad8dfd0df6072409a845d1bfa00546fb83e51c0a30342d8859b0dfa169c489876b0bb609bc2eb85450eb617a428b8d29093e03ac15c4135826a1bec6fe47958ca22b6437c46fb96a216c46fc859d0e0a24ec67080151bee143c3ca81ad0df51e562ce870511ce38143ad85e90a2e16342e2c54509ad04d670281351bfa303413785b10ed600546fb8e0507ca08942cd41358eb6072400a8df70bd204d40f98213056a2b3c12385c4826b1d6c2d385b10ed600546fb84811c0a148c09a838d03ba37f45678c8b0de61bfc38286fd125e239c48982150a3e194437c8a050f2a048c5f9861f06cf108459c41358eb607242d385b10ed600546fb85e90a46145c61e8d290b2a16742a2800d0dfe2d346c48dfd125e11a423583e51a9a12ac20885b9046e0ad410e8acf047e37ea075c75b071a325c2e240158eb617a42d8815901d637fc00a8e0d178237f401e81c7082210d46458bdd026a235411b8a5915f6271c6ca41359bfa322c3ad85170b6237e42878d950b1a381c11b81a90571005628b875b0bd205641b3845d01d637fc1f685b10ed6169c3cf8df9169a151400a84b5179a2f8200ac3ed0bd20e341c5850f005216340e381c1007e001409a80148f3f169c2d8876b0a2e1d6c2f4815906ce11740e4879f06ca235413781370bb62bec0028721197a25241c6859d14b2271e0fd8ace86cf137c5a88c3d0f3e317c1b381a90abd03ae0758471138d03ae0ac875b0bd2145c4e3800d01d600f40e38e0b1c0d03ae4e380eb07d612ba4e3cdfd07b216c46458bdd1b120e544e34e0d97c22f02705c49d0b8938260d9829485030a046c44aa9872a0b3420e8aa89a9b166c37f85b11b122b0470083e71bfe10741ca8aa9059a3532645cc0d1915381e2c68acb0abd381628f887e987b137c61e8b509c07071c5f04d4d8b4e35345194e018a3e21ca6fdc51f164137e66fd8df919c137fe28f88589bfb147c4244dfb8fc637e657d8205179137de28f87be9beb071c01f4df38e2a1c3c4a489130b3e176c436846110f10176245848d065e0172490c9210b3d053608c814c9be3166c49887429bdf07ec00945578aae24224b5c1fb047e25ac6ca4ded88ca15545a64deb84e6001a6f4c46b04ea176a6f3c1590bd21e7a6f2c11b0b3d378e513859c9bc30b1c2604a2189ca28826efc20114a937761b08ac896270b4c5898384945313f42cd41e991ee096c0f448e189f623844934079885e01e45144ddb947a158c4f483710e5217626ecc75911b5052e08c814a9baf119c08c848c9bab1bfc6e9c2cd0979373607c83b293cb27943d94bb5976a11246e64dd187da373e1df8dcd96fa021a6e4cb9104612ee63b383f50b69261e2d289868a2716ac2894aeb8b562baa069c3dd01a525661ef895881db0f645dc40dd87be25ca027c0dd009d038e071804e8107020c0274087810e013a042c085009d03a6074804e801300240764d1d87ba01ec68e4d6f916e167427887de97730e5420d82c9155104262258c0502122ee25cdc157177127e65cd889a8def37243f343d387a635bc42b41119b3221f206fc0df009d022604481e2811b044421f808d0ded0e7e2cb85b5073e12e2086c34b056e0ad40868197007d1a9647283c08bf3105c4fc41f583ea19bc11d85f889ff104c16684ff0d49372e43a855110f901be037804e9b931fac13987fe997f32fc4134dc7997e20725a1c84110fa1f945a1885284cf043c0cc81df04cd311e2d587fe93b7324456f8539188d1e262d585af10e10eae1e989db07561e243df46c18d8220fa5bccb790f913716439851910ed27763fc89dd0fe9370e23086509b831cc426b44a5894a297a6dfc44d124936f6434839510b53536433839510b126de62488228dcb26dc22486e5176901ce039804e82073534431400f84a6003c119806f02061bda6dbc1590bd20af26d9c19715b9338628f87da99030d2c0198ce092b332044ac897294bf2b7412f8a5e8f131e243dc45f78892) (q (ReplayFast.packedGroup 6 0x2fa62298964976b18443224bab95920bb25aac42908561e2a007c00f103d2cf6694838b071a33840024b2593da21a258bc42908560742588c54f0f392a5e23381d08a0b141428c8a9695f324946be4acd9b3a17da564c67d0c312abe28c88368f070f9c3c14a618442335a47ec25d18351dce0978d5704590e3e344879c83cb024c110816503c9072e57c88e303960e3a3b3c2dd14c11cfe42387d90a0a21da379c05114950cf604a833d007d099e13384d08cf72ddc26b44878292086439f86f287071fc41abcc5d103d0c9e1f3887a836f13a4171854b070606dc50d83270dc2185c52189490dd230820dbc4e90e4206dc39142e38b56152c17185d70e421c7c521861709aa0d5c3b343838b5613a42a5867b0706286c19386e10dbe185c4a487170dd2166c2da8567090a1dca193c4e9155e048c3ce85ab0ece23f458e85b501fa0c9c3c5438389d21c8438f8723129224bc30b8aab0b3616d43b38567064e121c1c1467b89d21a4433d88a6955f13a42d5854b18da176233dc67b0f22048c1768aae94c314bc2694a278c3207bc31280a093f703f421849f79b8221fa4afcb510b35090e29082428e5b2d44596472b802a16d214ec89713f6220a006c00d0e5a17042e18c9509960a7416c80e88d5b148c3c341f7962a1f840fb881287c30f840fc87210e3e1c9432a892f153a2b3439543ff8a96257c5aa40f18d5a1c541ff80f107f927a60d68c97056900ae0158b24939700ac6f5479580561e5239dc02b0e750176015805c938f00ac4e3449f8056127a4c7c02b1bb925ee015897a928f00ac6ec41f5805607d249fc02b1bb5243e015893e800f00ac00340f1805603c2121c02b0485241e0158d1091b700ac58b48b3805622ca3ccc02b0f31187e015861e86e300ac1b8476580561d92337c02b0cdd1ca6015872891b300ac61548c180562fd23d4c02b17d11e960158bf2884700ac2114431805610c23c2c02b0f091e860158b3c8f3b00ac4604619805618623c8c02b159117d601585f48c2700ac30940478056011a307c02b0c1d18460158610806300ac018460d805618323c5c02b11b11e1e01589e88a9b00ac2a646038056180a270c7dd0fb613843ef478396fa332a25fc9c9110a21846c384be8eff094c5fd8d5c8ef70e546074777802e034239ec73d0b711dce19683828a3f11dc23c800484b714045014189931e24aa062c165043a072428581910312096c5dd81a5004e031435b425b8a16059412d88f685a72c4428f82d28edf015409741d191b600ae01587a082f71bfc37e892f12262c744e589aa80cb14b449285f680c713bc26b406189f6289a02fc44717a5010e1f68bb480831bec1e182dd1802079a016c4f50a322fe2015c77f00ca00ac137876e805701941378043008200b40158b5300c61e0c3c384ef0ef6017c03040638082010c015802d16a60f44032827d04fe00143d480630f3a241c3c88477071629843c5406583a205ea031c05f00c601943bb417b82f61e443c383df0edf017c0218041005a00ac2cf86fd12262d4c37c87a882f71e1c3bd805f18321dec02f8043008200b401587a907ca1dbc5a984ef02f61e0c030cd33128e01820bdc05f02f61dcc12a8de70f4a1e742d2898083a31dec02f817b0ee6018c0218041005a00ac03281d10f5209cc3c1878707be0f943c8876f1bce2d4c3ce87778a9613a448788b683a31ea43bd82730f06017c2cf86ff12a608b411b824703a21dda12ac5e7049a095464085ca9303152c48b88b68f171dbc1f2878680bf37dc02f877703f61dea02fc05f0ede081c3bd405f93021e443bf817b0ee61e1c4838043008200b401589a712862c843c584fb00be249a4c0c17b0ee6365c3bd81fb040e08043bb876f0f0605644fb81c90bd2379c6c9826f046e296412e8247071a1e943d48aa70962117409b898117560a22553c41106962a9c53f49f78f521e742a487870a02018c03289f70ad937e6285896680bf0b3402f4cb5812617cc0b08cb49b2f365c6fbc78304021dea6cbc3d103e605ec3b9878707ca0f643b7878b0ef607ec3bb8d9718c2326c2238d5882f71e840bd82050ef505ee0208043005600b45a9817b0f4136b6278859c82f713c40bd43db88c2347a107c07b07b6083a586cb0d0b35365e1ec83e51b2d241e1ef878682f71674483817a9b2f1e2c049876e9b27087c6db4d8990fa0f544314975843a25d2645c1c3007d2f560ac8db715ff0e2c565859315fe00cc5ea4c2d839e2c540fd880b1006379c6c94bf78a16317a02fc7051316017a5a1c4211b292ce60e085e902b236dc15d803319792cb66d685b4938b141c42949738aa6135a49ec3d910a51b6e40b82050fc905fe60081e103ce07cc03a817f0b3d0a7614e8b6108190cee44d8cfd06750eb648e892f0e86165c1d6457f8b3624342b7433b9132225443e88530a020f7c2cd87051556355464542658a021e02081c10310a507c644d85a71859040e081889b19fa226443e83df02062254280859b0dfe24bc44d884103e20cec3ff41f184ca221c44c887d07be040c44a85010b361c145558b430dfe24bc44d8b0910e200345fb889910fa0f7c08188950a02166c3828aab11361c1c54e86fd11a221043d487c902922ce44b9842b0852205c35888db0242048c0f84265913221f41ef8103112a24f444d41af812a) (ReplayFast.packedGroup 6 0x17a42e68af8814721b4051835389de21a2051c0a31a9a21ba156c1c91bf1028e434803510da16740368545119901b6051835310d60ab40368b5f0fae0d54437886d10d213c4226886901460d4c43582ad00da2d7c3eb886d0e0a239c024887080db0d54437886700da375c43642ad86a621ac156838d192e207a226c0350b3a21b2156c23706a621ac1568517089a219c29e824b103d11361a9886b06aa21bc01a85e9014621b422687d71bce07243dd8593108a0f9426f8a10889b0d5443785a710da13f44d142ad846e0d4c435835510de169c01a85e910da162c2c884df055a07046ca84110a3e12c21aac9ad06a7028c1a9886f04aa207a196c5b1178e21b401a85d7065a26aa1a9c86d006a158400787f10516146c4388355187a1bfc38286fd125e2aac4898b2f14f22ab450d823f065b0d4c196844c86a7048c3c3878b0f22190c3398353194606c21aac03506a911364808566853f179c4928a3f056a055c645429b849a207a051c00f1b7a028a0d0c5e70892113c56e844d04be1152051c29f0ade028c5ee887103420a6c252456f90e209bc2f4886b0dc61296435835586aa21b214dc26f09020a6a0d0c86d10e2028c5ee81a104de12042c984df0b3a0a6e37e891311a22024009873a814721c40d0826f10da179c14f829b10d634a42c9891f12ca137c3c48157014612d422e83d10b421bf448985e110d10a6e438826f053621b21aac9010b390a7e438826f053e207c152c27d16fd0a7e436838b10d60a6e42285010e790686438829f0e1a21c4436829b034221ac1378bdd05490a9e29481d083430684153429f85360dcc0d0829f054f0e2c3138004853f06b4436886b168216743828aab187a15b214dc29b054e06b4436800f0fe20a7c43584a510ce2d044da886f0a4a22d437f87050dfa254c555891311a215a42b78bdd06aa2024438871b1bde25ac19681d0936b172c6d985c88e7b1b8c2ce44a5894a1c3443744a5853e21ac2d8826f10e22f74252462784fe207a252c86d054b2604434429f853e068428f429f83921f5c0e382a5053e0a9c436800f0fe212cc25883d1094a2f844378855136a189c404400f801e21c2036c86d006a167437f89511392219a007cbf910d6003c01a886d00da1c844a4859f0b3a335c42a87130fae08745408c370f7501b65fc886b0bd2003c2d3806d0a8a1764137881f048e365c39e8b289b2f072410e82b4965321b40078035165101b6436800f006a01b4594c59d164b1c144738b2480db2fe4435886d00da07246cb87d680db137c5fc886b0bd221b42c98b2914b221146c98507004e01b43eb4bf9801e073c1458871177621b401a859d0dfe24bc2b08c3d0a362cbc53c8bf901fa0cb446c4da78d62187a5ddc86d12031404422400f90de003c480886e935b353443549019776179c48088fd033626b26a6cc49103d2eee2f386dd103d07a606287d6826b0f8c2cf87070c5e353409a403590da07a46de8035177621544368809040e32d43dd49399272230a670c1df077d2a060ac83ed00be2a0452c890b00512eee40f8dbd10da2eec6d38867134e33844194da790da369c3dd82071011369e6de8035177621b44048201106621140ac824719ae13ec485859b10d61bfc2928dd2977707a4436473d8fae1c4e6cb886c806b21b401a81e98fae0814404403590ca36f443685b11b8221543d383d51b4e219c0b288090402081c41987bb108a269c0f486ff123a24bc39e8713046e145c5dd803509a107a60b2886d07aa166c13284df03d221aa6d3c86d1b4e375e27d88449b4f21b44328dc110aa0f542cd8da70dfd37066de886d1012080410388330f76250c40f406180c2249a6dec7f110da07ec4044d9d839236da6cbc507108935f604f87909aaf09c43ce4c3787ca21124b6c86d0e9b0f7c422462790d2335c43688710b622f7437e891311a237bc37f892f0e861c14473891d03de189c4b6835d86ba252a313c3990f221e743098787186e189c54983330e9a0282688c70511ce0122685c4ef10893386100880899af21b41ec8844993f218442f80d71061042601d83e7021118ee13c897b0cce29ec31d814a817302e460740ff847203fa2dac5a50d7a1c54570848b0b6a16e419788d899032a2c42f4c6d809a342a61bcc37083e1e2a61bc855025310b43c541018dfe24bc574406d87160e342f481dd14b224a4094815700da0402615c27314d1232600a88c897d306c458dc0470c891d4e1118b1a8e171c1c54e86fd1226375a2bec2990afa30ac5f4870a8afb154414c857d170617946368d5b186e249401f85d10a2e14b439887750ea61fda61bc2990bca30da636c2990392088c6158692923f247c56e4c378a661744615c24d19cd30860e488d48b070acc2c182b697d30a644b2844f1b9611145f4855110d211846de85ab19ce30941378b37966e2caa5afc5e90a1607245af8c5e983719443ee44c38852130a608c23b0b4a1c543908c110b6e306421086ac983337a4300879097bf09cc4034477800a0e2c23b80b69773051c0e84035858e00d25c0c805132220ba34bc9130d2e30da20dc92f0e5507d613981f4866f2e045ef42c988360b241be8315066d1b261ca86c88dc32f841de42c18582132a2d4c51b0b521b8438a8bb8981f1e443564bf59132214c3e48c9f0fc92fce4438c311129)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x220a17dc2fb10bd029e05388288d3b354c44c46759b622262333cc4b112d196e3a788828c4f2bcc3f045f3915e1fea196c32d1a55178658a87e08b9b099452989590dfa1c1c215842912262a7408c8784881310240074593922624aa207c40f001d164627787808b170a6444f8d068ae7224444587e109da025a290c26d1139020e00b8082828f08f40a38a76830b061466a44db994e204c68a883c897b225c442889310c2361c6184499948625242ce809687730b1c25e4083810601ca0d9c2190f91061666883470b1617cc4c18c35185d057e4208b6b107220ec401883d107e1b042d289ab13021c8465388a3117a25240f2895b117504ce40c87e91056035c41440d1902e226c24c8895189224d442087c911320804068888702661ffc0c286ff12a6239444d8499112a31243e480d1110e057c0c2c87d036622620afc6ff12a6226c3e48ad7058e126444a81330ffe03444438935108222641008c4910fa0e6442988e10a42243a099c0d1110e24d444c8cd104a6162c16389af18e2299a068c93518920344071c2530d55034644c8c4910fa214c1ef8935108208043ff859f0dfe254c067807514620ee2067c93518920fa45ce8ad708a2114c16d801700e6038c0af80d1019e04cc0c28cb289331f2444d88990ac2136c6a98499110e010c43e88530a0209942b2c70511ce2f921dcc075012224dc2e783b90cea132a26dc943133a040a24ccd3b1131113637d85ca86af11842098a4d0d7a1a8c56a83ab0fe90d2e55b8a02852b1a7442640cd88ca136a064c0c9019908e61a5878e801b2264230800f08ba00342e78cef081506ce4938852801f1e2400741a1838a067a036cb93091a1e1c07d823903a501061e1804105ba13243b44035841a035c2cf842b08521bf4489878b050215ca007c86d10e201b43f8800f10d21c144738d0b13d9003e436803510660834007849910c901b6436800f10ca00d4419806d0f760f8c10c81a10dfa167a0d0c0351066003c432806d0f760524436821907c621c44898281034221bc2cf86ff0e0e25244978a9d12ae1e440d9824595c22e4c3c341a19226068413783568343003c4328035106621c4140806d0f76176c2ec8945048a06844374245806a20cc0078865029221b410c83e310e2167c6f98707153a06ce3b28169950605a20d0c0351066003c432814910da08641f181cf0b62167c38387090c5e2a742ff82950526263c320865b0d22091401780f901fa124c2b28385034206ca036c81f10e221b401a8833015220246c2806d04a611342c587d7185621a2226c86d006a20cc1008871001e219442a8d9b0dfa244c4688281128a1e82036c86d006a20cc404820110e23614007886510de01b442a87a707aa366c6f9870b0dfa244c4a2893e80db21b40078865006a20cc4388d8510de2024100881f19aa33441a38c350b161f5c389844d00da1bfc49784c30ec905060a08bb88b17024c69045759a2e173a01ac03510d115ce1bc856f88ca1e721bcc6ff0dfa24bc48986030bad08961bc802b092100d643680350fe2003c432857310aa0f542b7826f10e220240fd82250b3d15be436800f10ca15cc42a856f14a221aa2b7c56f10de15cc40f800f0bca09346ae8c25009515ce2b7886f126a21ac43684e9000615ca237c46f0c261aca2b7c00f10ca21c42ba84670ade1bf448985b117ba01a401a87f10dfe24bc59d879d09861e2a2bac56f0dfa244c328887086ff0dfc5cc4383990622da0b5c24703ce078c10e816a83d310a42918b2c806b21c40f4803510de2c942264035806a003c40f85e5009624d43bf403590d62eec007886510da21ac0e7828b070621bc5ee80350a36113459686ff085610a449788d9165d0e0e007886510d6073c4b688710aea1bf44898aad04de0e0a2bac59b10d907a6434886d03d213a443541e990da21a427184f103d2219a2b9c86d001e219413288448adf00d4007886510da12663a6859e86df08342ce86ff12a61d0205ac13d013e02d21a9c2750c3d003e0078870865b094c6a441a387ce32ea0d0c3e51341003e404886d108a0d4c007883310da21141008b2510da0d4c2ce40a3919a22da036c86d178e2a82007c86d00da1514051886b03421174438836f001e179c4378bc7006a24045a6400f801e028c43688710342117403685450a3e068c19682bb057207cc5a68ca5049a2f72007c0a310da21c403681a108ba151400787f102b212643dd8213065a2d34652804b17b90cb65dd886a83430684438429b8cce09ea0d0c0a310d60684437851b065906860d085e70536179c0d08add04be17220d0c0a310d621b400787f10a2e0cb443785e70ade15cc10882130fae1eec0d08bc110aa319c422456f8a2e0cb443780a310d621b4036854505161bfc38286fd0ade2544555891302ae24dc4338b41177a286c55685690d62048c5f445738a2e0cb443780a310da16742cf8b4107a226c449b456f8a2e0cb443785e7014621ac436806d0a8a1c1437e8aab122615bc25883730ace1c345a0456f8bce028c4358add166a344a196c0a310d621b40368545001e1fc414589010b4a00d44368b2d0b3a1bfc38286fd125e2aac48985b7047e0cb2252c5730aea17a42998965124a113c0ab82b909620dbe0d4813706de0012051c0a310890a6e14d85d088ab168415786fe86ab) (ReplayFast.packedGroup 6 0x17746b2462984de25a22eec15708960ae4257826f13cd16262f481c70b122f843b681570969069e2f48c210a1607245fb80271c0e069c0c5408985ba17a4263808903922fdc1958e0703522c7a044c4c711160b7416d85e90fc213cc4f686d90c7e02242c68e0703520ae415a815702b233041134089835a071c0ba803f03e602240fb45c38a620b742c7cc97105114c603f8bc910aa148e624882885f30934414415d99a20b6c1f48cd118c20d1c1f88107010501fe44c807f10be177444188790a2e2e0c0ae862910520be411a88970bde1d8c2128531037e148c116453190f2217c5c188830c5208d444b8425025e148e11b849714fd08b62858e070b1a06a411642358b6617c4285832108fa06fc2018235088a110c2e181a1007d08d62e7800f192a0ce42c781a90469100e20180e90b9e295c64a43218a160c8407080e90582132c1958347080d0c86285840b081e111422182c106420db401f8363038a14c217cc5170bba220c03f815d0c5220a417c824d0b9e1114221803f0a13058c35a42f98bba220c03f815d10be222c41489a70ff60a2c0b98b8310f2225c40985ab05f21c7c0348b310f221ab43a1823f00fa0ece38a864b03ad0be621285230a3616ac48e892f0e86241c3c5869b05f201a4598879c85f31c843928a43153a135c4a5850906020bf417c83b30916124c03d8467005518a6445886d10bd05765c185ab02ba038e24b80e28b6732442e4844319290576414888b00fe217c43c88130ade09bc13b815d114e27b423286d10db218644a986590c4a19943fd81f703de2574050415d8fc20574445456f8fc2222c37c83e18e42290c4f6815d89e6213a071c813107a07f4525407f9052038c44b876300fe177444188791706057444588970ade1f841f0884e8adf222c1cc85ab0a2e031428587fb0c4203a42d987210e3e15bc2cc45b38b56175c37c845d04de102c117843d192d15be291892f108a0ffe307839687c316ac27989ed11ce1a3c1cc868d114e119c2b7415d9116225c43c8dc30e42290c0ae87e1109e13cc26b415d9116370c44185ab0a2e031428587fb07fe18841f0884f0b661f1426583e9010e0b741df815d00e50f8620b8461002e204c3e283e1109d188616d84ca8b67105c23083e110250ffe01e80390655038e03f85dd110616ac43c8517105209344ed85cf0bca104456f843f11220144230888b1a3e1c843928a43153a15cc0b1884f0eb60e041ff8caf09161f1409d83d1010e088c3bb407f8bba01fc445883d0c5a1c8432a8829092e204c44b888301c622840f5408181c620a203fc83d0bba21e429180810b6610ac306862100fe05244ab8909111501fe41e839911061f1431487fb111618b4390864b00fe075a040c83d0bba220c04087c50c521fec546870f1226222c316c9050df118a6427883d03ca1f844458b8309e6204c24b81fd11d102062918763107a177444183990b5621e428b8149117a24040e7888b12ae247c11e884f010225e43f040818a461834310801f09e60204316862911ce244c3ca49578152136a48fc88b107a21e40a48909892e19c2480c83d02921fec072820b14ee0764233846500ee074245ec0a90ea90dc61b886f89147111445148bb84a628320e5c2dd1a72131c0b381ca90df137c43745b588c216d2457c313080d228e221803e90df27b444545dd896e2f2441485dd04de2bf424b45dd91322e0c44585ab10f221bc23285dc90df21bc2d5887908ce17762ee887189ca213a437cd630c3219f44a589ed09ca0bb2436c87908c20e543bc486b8b560a0439485d888fb11f423d80048da717242e38443124904c62038131001d0d7e5b086d306be102a16bc2d7010d21a63fd88a1121d219e557883a90cb33943ef850710992156448851911051d8e28d88908c7b18f41e746e78aa624220d0c163034110063f984010ff51ac654d8de703ed09ae178800483fb09ac40981fd0fc10cbe2b4832f0ad90d5e1cc8356828f10ac0a344598cea275222bc6b1175d0dbe280836e836f146c0db43f187e2115a206c3f108b100261f88008801f10340074407880e003a205c40b001d03a6074800e81bf037c007431f863e003a21ec43d001d1106220800e888b11140074405880a003a201c403001d0386070800e81cf039c007443f887e003a18ec31d001d110e221800e88fb11f4007447588ea003a239c473001d11c6238800e887710ec00744398872003a21bc437001d10d621a800e88f711ec007431b8636003a2a3c4eb0a3612042b085b10a8e34ac1c0856706761b9c48985d708ce01a458b8762908b16c46958b3a90670d0c5534357872a0d5a25fc4b7097d169e2d88a6a806b169c01a481f8b56271a24fc5a5093d0eae1cc83aa90133524649473f8e7e35b2099cd2b02651fc62d68c1883d3169c0f447d79a56327a3ddc5e917a91e9e01d8b9a80f30f7403c46e58bc61b923c7cc6f11211e26669885e8a3b2fac44b432b8a1632ca020c6fb00810b261958b1283ff147416440b583fe02d235ac03d0d690b4e19982d2841b0834616476f97161dba3c0c5ad1bd11dfe2f38a5e8e9f087c540474d87ca2b3a086c03302191cf610e8d58837309f40dc436b86d6225a38dcc4111211c4e62187fa8dc732a443c46bd997221e2359ccc710511ac65f68896878f0f1c42746ab9b4a)) (q (ReplayFast.packedGroup 6 0xf1c28085611af215a200ec813153622840f9801d04be03740ac80f704de0adc2f3899281ef204c54d88a101ba056412f8d010d3a00741e386ab09f607dc0f980f70bce23540d681c3037a2b7431485d10a2e15fc1b98a150962001422e84730b5a33fa07bc8130d5620541e384fb12c6204c12f80f71a010376409825f1a021a7400e83c70d561f9c10981f702e622840f9880b027609bc06e413b90260f1c12f8d01022f202c13286fd122603de556869c81bb09943838a9d0e0a2aac1c083df09f60a2c1558a5301ba04ec07b8117056606b42bf852704490aae23384650baa2fa42b642a987be1b1212fc8170d56204c1e38a9b03e6007445081f7039236dc40589270dfe097c349881512a20f1c5a2881284bf1aac40983c7153607cc00e88a103ee07246db880b124e1c1c54e86fd12261bfc497891d07be1044155813b091a124c23083730552265412f42a99142204c54d8153082207dc0e483c704de0aa41a08965087e353c17d8545144617621a0cd2b102a17645448a9285571aac40983c7153607cc00e88a103ee07246db880b124e1bfc49782bd0bca097e695872b102900761e388130d5613ec3f38a9b03ee228411b801d04be20440e482ab101608340ac85e904de1a741888d2b102a0d044198343992e20021a0c5e902b20d0422e83eb0b090d06409826f19fe18a413e8800862317a44928261049a25946df838d1b1632f46d58354855722842bb86f284bf22842bb8813046e0f1c35584fb102a1a3c38a87170d8e2524555859b0d3a30242a483031789007611b83c710261aac407801d1a021a3440a852505561a3a00ec6ab078e204c27d8a9b114207dc0f981c90dae14cc492825f06e60d041a1838d137e202c00e83df169e0bec166868106211b5e0fb88a10392204c3f38a9b0de6202c10681590bd21b5a379c815046e0f1c40984fb07be2c3236bcaff054a2002347cd2b15ea2052346c577114118a61e8851f095d15de12688008abf179c56e84b48a6717940e48c3f0a66259449287528a63038400744ed89da13a43f0446d9112146c4464211839e08442f043719aaa22521b6cc95080e102c18e80e886cb10e420341bf8a1606fc2c642ad8ef2222a101c0e90815069e38a872106e104be12b882880ff10dc21d803e80df17a41564067801201ba032c07f0a2e204c0328829034e226409785310e1a225c3b18b8300ce091c1b2834f0abe080a1a7c437087637d41a742038f8a0d944d387e1111617a442784f309ae1b5c36c862f0c7e080c0d6896706d90d964d387e11132137c437884f0db218fc1b2855f08da1f122afc2470bd2056410f86e1099f0a9415b4203803e080c0bc436d909e269c3f082471b2615dc3e281810276055c00f8203007e02ec0b38d2486cb091c2f48437087600fc0e381671b2635a45ca809918aa2cf41b6855f06ca103a033c12f00fe20a40d385310e1a225c3b185e911322e0c40985170582019c21b843b192e00fc0e3834f09be142c445862911d10d3e2f48acb0b2a0a942bc406790261fec0d38899025e01fc41485310e1a225c3b1806510be145c346826f069e1bcc3e280670c9a239c347815710de11c42038d71099d1a3e23a85e90dc21a3c0028c970382259c15d850b044d11d6073847508151bce2f481590dc21bcc00284750d3612c41c68c968de705642f481c1093a0fac5e946e1871611cc258434f834e2264409868d04ee09bc3fd812f00fe20a4298870d112e1d8c2f48517046e08fc3568791069e1a3c0ac8125000a1a6e073822e8d1f17a434780050bba054411382b68d1f070415a822d044d1a3628b807f105204bc298870d112e1d8c160881311322e0c47c42c18ff617a440981f703f2142c0e487c515960a946f3412f902604bc4508497113216ac414807f0582225c62486f285831fec0fa883c825f069c414807f058210dc21d8c35025e00fa160c51700fe20a40d381bb1792125c44c84710816101c4458b830df21c8452184d701d2137c160412f8a2e01fc41481a70376225c3b18bc9025e059c0cf41bb88721a7a0d3c06510be1a340d388911132125c55683951475069e41481a7112e312403f412f837604ba346c829034e225c03f85170c5b09342f385c8834f22645c181a700ca217c44587e1072a16bc42784f3125915de2f4849d14ba381c59e80050aee0d9425841a791322e0c0d345dd8a1617a40e4815112ce29720d3c763002a142c032885f072a20a403f85170bba17a40e489671c0e325c09281a702ae22aa2eec899092e28ec54345c394b20e3405b43c183f21f12032c5c30a2e14c403283c1111620f442789790fc207f4279888b1026226424b8b8311d1170e03f80650782148c44b8589907a1fec44c81f510250f06298807f0ec6225c22483e716fa230c032833d9132224424b8aad0e42204c41e865513c21fea032c53100fe01943b1870d112d0196298807f0b12019401d803d197501962c485170a62019403f833d09a2066468286e0867b17a4409833d0f8a1d3c61084d10ff607dc0ac8b4f15ae2f8403a872f03aa09bc3d18646867b222c1e08075067a1fec0fc88990996137c0ea88ff13d916261f3807e80cb01fc1f3806481130a9441440658a6201fc28b85c311320b74032888b1a5617a44278b830112069c3f084f313da239c39184cd0b12) (ReplayFast.packedGroup 6 0x1a7428b8051069503be1f580c281bf08e449240c382b214ec2f380dd0a7e0d142af4089872a298c1ea8413138101ce00e81fb1a02145c1e3807308b61fca039c073078e00e400e81fb0e2607dc68088a102b2179c06e808915ba179c2af87a7068a00fa044c0390d56145c1e883ed189a375417d40738a7600e600e808903f61ce401c4057854a1fa201cc3c701de0bec00e808903f62a6c0fb88a103e6015c29e807300721fca039c7ff0a5a1ff429e80910a16072428b85f908820f0c1df84c905b6064406180df00e5015e00e808903f603bc17d8a9b00ae145c4508d01021a10243f9410d82b20fb408685390a6e0e442af410d87121ffa077c0ef078e022400e81fb03e6228454d826f0fd2043429e81530496160a086c01d011207ec62387ff1536145c4508d010a02102463387f30e0a1bf40ac83eb1556244c11285670bae0dcc22e855f160a12b2077c1f7003a02240fd8c470ffe2a6c45081f301de340455687211a022524085cc67078d03be3ff8517039214b43fe89ab0dde1c7c212892f0fe616dc11b8db6811303bc3fd8057114207dc00e81f90a7a07cc3e2808902a60724159824b105103be34e801d0ff607e43e280570a2e07dc45081f31122045c44b825f10f217ac077814f000a06f402885f904c21c3c4898a1b166a1174085810d067e101a130c8971a5616dc4148237054a0ad2077c11704be17ac44b8d2b00ae145c45081f301de1c7c49785b7105208dc26740ef822e097c2f58879112e224434e8517114207cc59a82b7155a20a464b833f00a2286c2fc845d01dd097e08b88971a56224434e801d0ff607e43e280570a2e07dc45081f302b2097c00281bd053e1c7c1308b350565098641481170d3a145c44b803303e622843fd8d2b003a07e43e2815900ae097c00281f7037a0a7c38f889104c2325a14fc92f0b6e20a411b827d0565097e08b869d0a2e225c12f8237163a1c3c489819d006600743fd81f90f8a22840ac88910a82098650d8345053d097e45081f7003a015c3fd81f90f8a1a744488117112e02240ac851703e61c44130803f160a0d141a483430e3e24bc414869b16ae097c42f434394360a7e22e834284c3285c08bc057022e022445041178d3a228400e87fb03f21f1449b815300a2098429b889103ee07cc14f82b310f206b408b8381109d00362d585d7001a20a208bc5ab0a2e15ac08b8b2688e7222c2a3884e83b70d141c840dd8386067446a405788e6213c0ed80dd08e6224400e87fb03f21a740fb88a103e6014402b88970a8e222a077c26f021a101a02bc5ab11220e043e2805900ae145c0b989370a6e09840a981170bb21c8c555856b035a0af415985bf051203bc14584b10626236c18a8530822f24dc13085370a2e09bc08b82b7105206b42df856b001a2a12258c5ab0bbe145408b8617035a1ba42b5447381ba076c28b801d03f634041e3845b93761026132890d04b5076e34e80dd003a22840ed81fb1a021fcc38683898ffa06dc3fb4039807236d21aac50118ce1bfc382892f155630cc22d434191b62a42112c69d0a9216ac0fb88a103e6070c0ce83c70566319c137891683b71a7406e801d03ee22840f988910ff621e40fc87c502b2089449b889700a2076c17d834106aa00fc582838906850d5628b803d0386045c37785df0822107445741db911624dc44b8d2b1122145c1f6884f09d632ec4458159007a070c08b8ab503b50d0e1f584ac86831174239841d14dd097e1f683ba844b21e445080dd007600e43868540841b09843a941db82b2222c42784eb0a9617640ed86ee81bb145c00e81f7114207cc0e4850b0a5a14f429780dd041a1fec43c81f90f761f12106c1f71142072400e81f3153607ec3dd87f281bb1a740778d2b03ee22840e4801d051603740fd82070ffa0f1c1ef87f70b221bfc37e8707125e244c54e84c316621e1206ec1f30ff6225c0fc87c502a6037408b847b17061bbc2ef8411062610240708828822f09bc2c782b281bb2e0c2fc401d902e203c2a883c71026007408b8815041a03744d5420d901e0f1c409801d07be045c40a8d2b0fce084c450828b0b221bfc37e8707125e244c54e88450bae048c31d40dd8e4225242c8880e803b204c0fb801d01ba204445081c9153607cc4058db700de0d0a08bc1f7003a0374408850b1142072440987e715360a2c0f98b8f0a5a14cc5658117101608340ac83111b6d045e240829081bb0f1c40980dd022e205c1128815102606dc407422590262a6c450815901ba0f1c2808561003a179c55687211292166c63383d1100e11245a78bc1096a0b7466140dd803a228406e870d078e204c28081f702e62284405826507021c1437e8aab1226089450d869c844b202c145825e81bb0f1c40985010fce084c0fb817311420a2c695881501ba202c13283810e0a2aac112825f8556205a112c81307be173440b40dd9026205413783c70a022a6c45081f302b20374112859b0dfe24bc12f82b3035a2c2c34e427988e6101a12fc8151a5615846dd422590262a6c4508159003a0f1c0fb81f307a20f6411240dd90262a6c450815904de0f1c280801d03ee07cc06e859b18ce0f44112c807027600f41a18710827736d465d40f78492092c65d40dd902e048c0fb817311420a2c06e81b104f2198432040dd8baa20543828aab1026))) (q (q (ReplayFast.packedGroup 6 0x1044216841f10be368410141bd847e0194577402191b61e943c5856d0c0a1e74375802108d21a0c187830d074a10c20d8c8a10d3a00c444b8891003a1fec0fb817305161aac2928b23112e1494695884f06ee0df4079823f0f162864085c5d70ce61762079c5b715e21c3c48985d9036209dc58d40978062213c018889101ba00c444b889114f21c54521809680e71a74018801d0ff603bc45081f710f201cc079846708ca1e74018889710f22d5445080310ff6225c34e887903ee0074077828b00e603cc028846508ce2244427838102e6019453c871715561e442b58641036103ce448884f10f20e0444b8d2b01e606f4214878b1122213c43c83811a5606fc3918aab021601440ebc0650acd06fe5988b110bad06f6079848f195e1aec35c854f125e244c5498b31054d03ce422842b14e901ce43c889700e608fc42280f3076501ce43c80a9051601cc23384650c7101ce43c88971a562244054828b037a06fc39087230e4a1a0c5558a9d1122213c43c8381015205cc0858073091506fe59885d70a9e18e20dec897091229ba08bc621010e1dda085c891109e0376275888a80e72d243c5860d084a18143218679004206c416a85251401018622e84068073179c46a85d103862b72018c3c7003a07ec3ff80311a022ddc2f987f7036e23343fe8c6700720bea018c01d03f61fdc01884ef078d00c60fb801d03f600c411b81f301de22840e48db70fee1ce446684a10b3500c600e81fb0ffe357c018801d03f629f43fb400f88162d8400740578c42080a018c0311142015c37e89130dfe24bc00e81fb0ffe00ac3f4862d1a56176413786b1187500c602b86fd122600c400e81fb0ffe00ac45087f30fd201843fe824d0b9e364421f4061803a07ec02b86fd12261ffc3f98707153a1bfc49780ef0152228414585a50b6e16e42eb8b31066a10ac241878480af00740fd859b00c207cc45081f7003a07ec01880390ffa1ffc077815901ba01cc680859b07a234ac085845d0bae015c38f40dd8ffe2f840e180dc821703bc4508159095a0dcc5b18aee81bb10445f08a7f0fd209bc12482b280e700c401c81f7003a07ec3ff87fd0b360f44695802b01de228425086b10bd205641378a7f1356104438f84af125e147c2db81a9037e0052030c7f307be0f1a01cc8a1126a00740fd802b01de228468083c707d209943f981590bce11241dd8cdf15f100c617d80311a02042c00e81fb006226ec0188d01022e037400e81fb00721ff437e89130ffe00c468087e905f601843f983d500e61bfc48e802b158204340de80e1088a322420541bd914200740fd81f70fd2093401581f3037a00fc35588a1003a07ec0fb87ff0fd2093401581f30e2209bc1e385d90b9e104451141bd8b9e110c01f81c30e22069462240dd85f600740fd80610fe60f5401887ff037a2b0406e41bd9a02045e28083c681bb2284077802b003a07ec01880390ffa01843f4815300e61bfc4a880dd007e04362218cfa81bb00ac0fb80dd02c6133206ec01d03f62772030c6fd122600740fd80390ffa1ffc01580ef114207cc0ac85e7021a03743f485ad049a0182086c01d03f600c44dd4073806201ca06ec5d904de1fa412682b680e700740fd87ff09be1c14473867b0fed01862f384390ba100e600e81fb0b6200c401c86ff00af24bc61d40399a02042c17d403185f607dc00e81fb01de22840f981c9006236dc3f980571a561ff421285b90e2a252401c83c680af072438087e8806300740fd88a1006228243fe403185f600740fd80310fe61ffc2d284250b720f1c00e81fb0e2a252401cc5910fed00ce2eb8a1f091500c617d801d03f607dc3ff802b01de228435885e902b20f1c137831107b234ac3fe8031168e16e420886e100ad00c638a870f1292244c2cd89ab09be2922015c0ef003a07dc45081f30a2e00e435580730392060c01583c703f613ec3ff87fd00661fcc2f48db701ba08dc0188b1d05f61c541ec898c806700ac0fb801d03f62284077807303061ff401c86ab00c20f1a015c8a103ee03bc039818300661a7443c802b112e00e43fd8d2b0d56145c054801d0516130436186cb11be1b1c4898a9d0e2e127c2eb8a93025a211424185d9017f09dc3c24033914207dc077807303e600e41f581c91b6e00cc2f480dd02b2060c5e98542806305641f6805f0a8500ae0f981f701de00e403988a103920b1c68c802b0bd205646db83ed01ba017c0198bd9007d00ae45081f701de00e4039801d022e21e442786ab0596060c44b8d2b0a2e02a4145869d006202fc0de89cd021a1c7c17a88f116621244215802a837b139444540bf807207cc0fb80ef00e634640de857b0b0215c4163884f0d56117444584e5017e0ba408640bf87d20f3c3a4823915ae00fc05f8c06806300e40fb80ef00e6228434e801d0ff621e442786ab0596060c44b8d2b0a2e1aec35c892f0c2e244c4228b09166200c434586030bae0c9428a41bd8d3a06f445081f701de00e403987fb1a321a7428b8183112e08dc58e87150c9600cc16383e9077a01d40eb41bd83e622840fb80ef007201cc0e4884f0d56145c15a826f11161be42728a18830707244b285e50419045e427830905ee043601c86ab0a2e1a744e686d1030503be00e8a9b07821fea039c073109e224445081f7007203bc43c86ab113e) (ReplayFast.packedGroup 6 0x11844398bb309f605c2000c05500860e642d8843f0156117400087ff1132210433a80d1110e21f442983e313a628b40a484fb0e0e2a740408b9f01fa126a000c04300aa10fc055845d0b62000441e884f0ff6220c0328879022e1c8439286c70c562a740ed875502621f120edc43f1bc22d3a098c39904160524248813101762e7c040413186160c1c25c41178b562e0c2eb40018b560002040c48d1726045a000c043087e00041e88755077e02041dd4001808610fc09883c31746000400785310be225940ed413180aa10fc055845d04c6097a040c091010204c2131c07500aa2284490425f91421fd43f684fb0e722d32055c0ab0816101c1f48b9117460f0a124cb4b121d07f641a897f101507ee5c0884683b70f2c074419d81c224da040c2d71929010e0ce8c49105201540ce8081003a11245ce8075012225942fb823703b61ffc429849b09f6010c44341db833a020402a8c4908922e743f48c491a9201542f1801d00ea02444b285f7046e2b4c24d81d309be191c2c689130a8a36020cec055003a067440984971132014447c419d81020fb4224819d00aa2d3c1638dcf03af00746a0419d889202045a782c707da02a402a801d0b62373c068889f0b3a1bfc37e89511226043c2d68113033a15741398c311019043e23880ab974a101a040c08107ce1b92040c055021e125c44c836901022e442d681d70ff61f14409883d0156044a0ebc237046620a2087c055003a11240eb836907ce01d41dd82dd03b608dc0878c951a9235fc60584df1a6a126c37e87ff1226044a0edc4490b9e11240eb83e716fa0da4045893683af015400e8449113e0da41f380750776075c1638ceb15b2173a0ebcae3066d0206224836908e22e44205405580aa30042288cd5010106be1ba845f0921066e2518894828704f40a1408183ae020402a825318021144131819b046e32343aa859f0dfa244c6bf8171035e214c42084870f9106be6a48ce70bb1023604683be833725c402a82531802114413181d707ce0eec1638d40832f09bc62e8d7e82971184439406180c22082098c5cb0492173a046c13106be0eea02ac0550df611442298adf087e112404081d7011a024c0fd8b5119a20b840a588210b3a35fc37e8913125620b20a5c1fd16c9023602a86fb15be052c0eb808100aa112421f808d1a92099a046c08d00a905c643e88351b96351c405414b83ce058438e406188c2202202cc31f04f101060d7804080ab02040eb806107ce2b341dd82c704be2fcc0408cd504be0f9c1b48095159a009c0eb85cf0472052c0cd8197191e14340c581710b16016402a845d03b63262133c7550b3e1bf4489882d03bf35fc4958dcb1b0101860408cd503be1d540eb85cb0b9e17c428b826712ca0b1c5d1829f054e09f46bf859f0dfa244c404892b00c109f613e8530854f221c476888e84fb118413e429f90e623b443a427d8b5a248c1eb41df889a077c2f8426787860eec04a83e70491098e60082530a6e0b7413383c284c324e401f4081913202044488813107a09cc55687210caa075c0f540818a4621e4130843f102620f44c887210d8e0204032888304c637846684263902620f443c8261087e26443928a9d08c210443e281490eaa1232130c83d0102075c43c881304e6098437c888a84c31c9c2ff87210d8e01944418cd50f8a052414982370b9e259404a83c3109e222c16384e50971020604086fb04bf1e0c1b441df8a5a1bec3b480410b9e00ec01e81df0ed909264b285f0844b210410b87e4841b2efc41d4191804e14340c84203846607f63b7800883f7098c53041d789b607cc0eb81f903e6136c0eb882883f333a440c41d784a6300a0dfc1fd115a20f20dec15907da017a0a1c14303a106c62d684611699067641b88670971052e29f803f15be0efc08785ce81e7186433e84d709ba13cc17640cb90f2370c44c4089925603cc044824d01950226595892b087e173c22e840b011224dc07080ca811310fc205840701e62e8c1dd83c307d202245c88c5d0195045e219860f0d5d03ce21f85f10b9608dc077845d0bb60cb46a488a10002337462340ef8b8e172c0ce8407081619ac37a408984de0224065cd4902250226152827d087e11f4203831f0405015e2858cf68063225c044887a805710744a040218a16045a00ec031105200c401088a103ee07240f9801d0e02225a00ec69d00622e0c44580211142019442787fb005603bc054801d051607dc06588830a16015c160887880af032c44185ab0bf2015c390871f0b3224bc42284c315760ffa02bc5f90b562cc4034865108ba1e743c886890c6a015c54987170dbe145449785ab00d21aec36884d712960c0417e8493029600bc18c40578822109402b885e819713944d4407381d208ca010c69d004200c442788911142222c03985e710f200c404bc54b09d601940658a0280e700c401088a105f200ac2e4802180621a740288031109e224406e809700e600c4427889103621a7401880210e462aac0eb8031112e1fec34e80210e462aac4508d2b003a07dc1bb837d01e600c444b81f702e62284145834081e705cc145823f00ca03ca010c41101de22840ac8031112e34ac3fd801d03ee175c2ec845d04ee20a40df802106e6042c256878b07da10bc17d402188ba06fc24080a902e60a2c0de8020837f)) (q (ReplayFast.packedGroup 6 0x2b041ea86fd12261c1447386ff0b562a1c14080370f3a17d434484230cfe0a3c1c0813110fe0bb453841318c2e254413e89f4803300046cf801902610a9e38288e7113e35aa0aac89f02a90a7e6a485491b0109f648c8afa84f32a8c3f94267881221220a1c1430dfd04c6098885c84c7094c2e4425f992216cc222893684af161c0e9420992a62b1451942038b5e1dea0ffc2171b59010e02182031051010e101882d008603bc1018d491afe00040ff8807101e0e5454741ff808607fc07782031a9235fc0008209103a277c39a8a4a841335fc104424987b22012077c5e3087211c4077422b87b23322105c85909f6210a104c5ad0dfe1bf44898a351b3d080e624804283ff25c400e41fd8b560f5a0fdc201102d076e1008cce837713a43678d6e835f216c3fb8c1f0f81067614c85d90e4225242ce859f0c2a0f7438d89810f81066e40f878683333554477888e822b239408a41558e0a239c0cd41438b560aba06ec25315ba10e46278203010a27aa069c39501a5010e021882d0086209c414881b000215246a4881d18ce1bf44898d8080c31bfc4a88dc68087010c0328899112201440aa8061067a213c06e82530002217c1ca8899109e20f424b8aad0e421c8c48986a30c562aac0ff8567144a0ddc3f08cf30302136c3e28a95028601d405d8307075d055602188990002217c038c89100ca227c66c888309721b0c4798afb062601541ca85ab17dd01562388364808701c4000804300aa218c4298c670dfe2a2c030c47108720184205822b020b038464e4055984e01c42a48043000201540cc8c670dfa244c50d8aad08ba09bc0308c6701ff055437f406184ae10e403b836d0b9d01562a480fe8087041400080430cea0152021c89f020a01c400085490262010c0cc889f18ce03b437f86fd12a2244c4ee8cc5143611a40304043800201c4082889f026215242d584710872101c18980431092228462d86490b39010e63386ff0dfa254448989d7008504c6334885911422952082c0710002309c082886310a6159463341058a9204140988199905e351c402413198ce1bf44898019155904162a4800101ff20c4067cd47100d01c6000889500e2033c613889510ba1fe441d884d07b222842cf86fd12261e0437f895301da22542d5883b0aba176439487410f0d033e000885d109a0f642d58c270b361bf44898019022501c6426800110ba0f642d5848108e210e420580711142167c38286fd11ce244c61388890226347c2ab80878246187a038c84d037601c428b889f11023754502406194362ab4091806080ef24dc2e080e1045d01c60ce81ba80c30dbc0e840559a5a2fca021c837110e2204304880c8003018441480611132010c00089db0be2222c43c884f0a5a01c402a87fb1132370c3908655107a125c614881280e3010c0008061111601543fd883d046a1f84279820910250186030882f00c2010c41c88350b221c1447384ef13da2102030c07700e220b402a80431142018437e80fe80c3010c489806080e301dc00080550086228404380711059021e21f859f07a2373c3aa407180aa01dc21f8001026214b42e7820b0dfa244c038845d101101c656d82370816101c08282c3007e01c41e7819907d223dc6bf881b09be121c3d9407780aa0004450813103b6082c06785b101a214b403b8a2d082207ea03bc0cf111e01540218001114204c40ed81fd0416021c3838a9d10a60f7c2d880d109de18bc38288e70dfe118c0a481af14da1e441f986a909b20dec17f80bb00ee1e1a067c055008600044508131010e1bf44898248810f14b42cf859d0eaa137c3108087019d0926124820b1b8607f2124c20b03fa118402a88a110960f7c2cf86fd1226223c1db89968417015402188a10dc6167437e891310ea21f44f8880a83fb076c00081310a5a0154450843f03f7173c64a82dd0ae9076e021805508021fdc4508c470e721fb43ff84ef0b461bf448986f70bb104c602a80431142000408185f113b6352441088271036152428081b1169a10fc22e80ee81030a544654001800220b4000882900022064000881b00aa010c00080811142352c41083df0b3e1bf43838913153a2d2c2d685d7103e15543c381410832123207fcd770b3d0206000882900aa000421f80ab08ba10fc6a4808d0eba0f441f4806d8e4225245ff40018102010c2d880d1000201543ff8675113221f41f189d30dfe214c42081490e0e2a740d786fd11a2254c40b80ff00da35f446040ff8b5e226443e83e313a61bf440b89c310a621040a48707153a06bc1fd83f30d520dec6718d570f1601dc07f4117918e21ca040c00100aa010c1cc8081109e220c0328879022e02a441e881313221c84391864b10d20b2c18a837b082a186a08bc0010086020443c80550ff6213c3aa87c5107a052410584610b5a204c4c88aa5013e1c84392864b153a29ec3c8806c810300042d68055008622840408131022e1c844a4859f0b3a0f7c606884a822f00042d680810bb6010c02a88a1022e04c405483990dee1d5c0fd83df124e1bfc3838953153a0922098c873108e13ec6e58b4c822f020402a8043114200042d687550b3e1bf448981fd11421d542cf87070b5a1bf448985d70bb62a740fd85551696045c3da8803028a09dc0e841178b5a25fc40f87b1028a1e1a040c0430002) (q (ReplayFast.packedGroup 6 0x6c44de41458072037e50d8aad08ba09bc05580df0295042601c801d0b3e1c1c54e86fd11a2244c37f8951110220443fc87c3109a21dc2d58def011209bc41380df082210fc5b784610f3a05145a5878a81bf0004126889f19f6145c25c82c71b920f0a004c89f01be002462682e50b45002601c86ff0dfa185c48980091b72208c4108461018310fc0cb40098dfa244c000821d04ba0b9c56f82330ede05ac6658b0719f6002406040df800200e4440884d10ee249c37e8913011209bc3328826807300e408480df02b724f443140398072037638680008073227c08483d10002179c14c80df0072037400e815b0b3a1c1437e8aab122605fc0ac8d0704c611746df84ae82ff00742ce86ff12a20ab411a83dd0f821eb43be87b082b7220440888890fbe21741e687f881bb00e406f80dd04d100e606f889f02120f44000815b003a167437f895102fe00e411b824d13ba3524104881c82ff056c00e889f0212037c2ce86fd1226000415680ad07ba095455887c082b7000412e821d02fe056c56e42ad903a0f743d940df82120f4406f42638a92286c556845d04de12cc15c837316b508d611a88588187270c3618647075100e600080c30071037e22480010bce1eac06f85c684a721741ec884c82130004386810883af000412e89ce837f0a6442e86151a86216a084c1bf110e225428c84f50212075c00e869483af037441641bf821206fc00e859f0dfe075c42c88230b5628d4000824d0bce10e42e54235815a33d20ebc6c503ad06fe08480dd1046042406e81bf03ae313437f881d072a06fc2d68a3283af042442e88810b56075c00e87f903bf227c22a41d78212209c06ec0010bce037402541bf800210e447e419794362bec22e88ae8183286c556845d04de101c06088ea81bb113c00085e701ba098a084c4490002179c1f383bb032e0b74084893715f1065e22483e707760b1c00085e70096075c224817f91fa0002071c4631a8a123200dc3950035033e03289cc819716bc157408f8fc213fc427405790b61f5442e87970ef9010e650825304c62fec4b24019900e0f5440540018032010c000885f113221e402b8461072a0ab202bc08f0033010c000826d01c6006406580430002015c4168d7f1a9212dc2b0881d03be1c7c3928699153a0e540b88461082605fc0678cfe82ff0e5449584130bf9015e06580570dfe038c00085af02fe28d4431417f81c616bc06580570dfa244c021817108c20f5a090c857106226444034057803214b42cf8bff03e622840df8cab13660d1c02b40e38086000413680e3019600640218197108221f40bf87ff105a223c40b8d9b0dfa2344100870511ce1bfc4a98121046a1f942788d7514d2135c13885530f3a18642118625145a028211ac52d0642142c2018c7704650486447845d046a1f942788d7509ae04841b0846e846b14b4190417f905a0064065852d0d3e10442228443007e059c0bf82c709a1065e00c80cb0a5a010c2d581971142167c38286fd11ce244c1eb82c9100620e43a28d7f046a002c3e842c9808616ac0cb88a10b3e1bf4489870511ce032c00c852d0592203c2a88d81046a31d43e642c98b3e1bf4468891304e627c461487f6832f065c41c88190032032c296804304a608d445287d11a22167a0cbc04302e216ac071829f0dfa244c0cb83d6853f366c40785911009065e021817101c6065c6cd880f0b220e8a0cbc04302e200642b0829f101e065c37c429f8e1217fc37e88d108ce1194139820110d619043d08c17029238220b8c835101621d4100892313e1038e00088631062201c13982010b3e1bf44898d9e8197010c06588790002217c0718395113211842d58497166d038e065808f91322e0c44c85ab107a006424b8813041a038c390865502e2023c61487fa811f023c41441719026136c525408f84a608846908cab03c2023c22183b4819700040658c50819f0ff42458317060a0b22065c0cb008600040678831106a20dc41c83d50ca224544ff40cf8002010c06580ce8283194443a40cf819e05c40a0829f1b3620320b8c6fd122607f2067c85910b619443908949019d05064398875019f09b44ff40cb800205c40658831106e20e41ea8140819705c400c85610002033c45082cb16da1bf448980cb10fe0b064f8880c81972db437f80cb05820edc2e986f709c60aba165c8a110b2216c147cb191825033e0b88001019e00642b0828f05950b3610c8c128597065c160c2c1101a34bc54342c18dda0a7a153c6451c110a7e1ea89ff1b36203a147c731019717541ea846708ca1544394880f0f3a19041008d9b0dfe1bf4383870912a224744688a9d0bfe032c27e8e0902921e82067c85910b62c6427180ce8283154439b40cb8d220b3c2118787019605041c28293059a37320b8c04310e621d427181708197050421184928033010c2f880191122222c14780cb0e42290c46b84eb109d032e065825f10510a3e021810300320144000885f112221e444184f7109d083624b8a868033309c000804318d61bf448980190086040c14c85f1041a09f412f8d491b0109f62d683da841b010c38288e710ee1af46b540198086000400c852082ab20c41ea88348033010c0008019106220d41ea820c80331bf448980430206055414f80430206055415382990dfa244c44f801907aa) (ReplayFast.packedGroup 6 0x144414c881b1406145c2e784cd02ce228a03bc001043e26cc29b810c80cf00ec000821f104201dc22189b28077000410f825d015626cc119899b0ede00ec03340898002018412e89cf0011018603080090102023442e8811007221dc1ea85ab003a167c37f86fd12262cc404489530e0e2a7446880a9104e03042088b6f144d03063fc801d0002093467d893702a6038408a40618182023401c801d010202a4000828b04da167c37e891300c220746a4880110361fa401b8b3107021e7421180f480c30074046803904da167c37e891300c20224004825f0196228c22185bf0726286c22e8aad04de156428884cd02de064c14281ab01ce1014074817d000903d63838a9d0dfe254c249863900fa03d40e940c180c2007401c87d901822ea2030c06102e60074046803900020a2c136859f0e0a1bf45558913028a36e46a48c271036050c089414580020224004825f0196228c2df85088197023400e803904da167c37e89130112002403bccfb04be2ab41378076811b02240048081087e0fa46e74089811a00e443b884d07be0074044859e81831c14473873e811b00740308549184e06c2030c01d00722e1c423850100c1020600480390102204443b87c30212081c046885d0b3e1bf406087f90196041441340cb8002097448980ab072a104c34b40c1840e167c37f895312ba2172046c0090082020401c800910ee1f0c2d587f9170a1bf44898827011a10fc060845d1a3d02363e187f9170a022637e891304f90206004803901022c0404483d30b3e1c1437e88e7122602340658269020b000412e86dd11760a8c11780e10b7a24dc4518cfa819709f439f408d80720224040829900ae023406f87e6811b0f4c580859f0e0a239c37f8953011a23bc407408d92ba278c3e0405780ae201a020c6fb0002097402085ce8113020458080090072022421f875510ca167c38286fd11ce244c50d845d01823162044c081160200e4044872112921d542cf4089853209f440587d90efa21d2040c00903ae00740048039010202241e9859f0dfa244c13e808d08ba032c3f48c7f0209032e06080cb02c6228a082c039010202241e9808d08ba00742cf86fd122609f437f8953001204140b188a3018204c64f2881c820b00e4040808907a6023422e801d0b3e1bf4489827d0e0a2aac0b9800900020a2c0658d49033a0aac1c0881a8197000412f80c10b7e1ad445140c180020934082840a811b00744544089810200740b9803900020a2c3aa8c270b3e1c1437e8aab11ce244c04485ab143600dc23382ab0702212c5d58a708103007401c8b870d7a018652d88748013030441380c11046030401c800904da018444e40098012030401c8821011a1c84363894904ca0202046cdb908c210fc1f4808c8183002400080c11102032c4a1884d0e8e2172065c0c10b5600e443b8009003a1fe4065885d11020f540ef40cb8ff2220444f859d0dfe0fa432b40c180020934004803901822da443980cb043e250c136889f113a212438286fd0e0e0e042048aab12262a742b68517150e06b434f826f0566104433b40cb8182203401c887316d20024054801d0196267c6988d070dfa119c23288d1144d032e01c887316d200041458173019604c405683d50b3e1c1437e8aab12262a1c50d88490a02050e1c082aa82630004126843f0b9e145c13340cb90e62fc40d840c1801200e400080c1028613d4000801d1a621bfc4a88c73028a08d406585ab026231ea065c6fd12261bfc00e84f5019609e20a2c4f5003a34c437f895107322ef40bf40c1801200e400080c10287250c13686c4818313d40008039003a22d437f86fd0c2e244c0a280c1015a06440a187e6832300e445a86ff12a206440a285ab026322d437f86fd122600dc5988130828b22d437f89510dfa244c551819081bf05143e5400981be208c413803901be002458088b50dfa244c4108db908ce11846a480370dfe04c62fa868b0261037e004899f0072037c44087df021228a438288e70945037e06f80091602267c01c800104aa2da432d85a30dfa244c0cb8a8684ab037c0008009160222d437e8913037f2ab40cbc26f0cc906466e288ca82ff22d437e89130dfe185c3ec85ab1436152457d8c310a3200dc230840905a1037e0048b01133e000414585b11a621bfc4a980df11021fe41218bb681bf00244cf8d310dfe25444a98b010002037c11a817f0f7e1fd423f87da82ff267c0a1878d14a9037e004899f1a621bfc4a886fd1226185c01c8c73133e05fc5b4865b158210fc06f417f807231cc55180c0828b2ddc3be87f6801300e400483d3000222741f786ff0dfa25444898abf028a087445d8db908ba11840a58445088600fc0e181610321051601c800907a6227437f8951028a32fc0df4145800200e4004814507a6227437f895113ba007455f86fd12261c145558617123a0fbc056817f08220eac2cb819d04de2bf20bfc14b02fe117414a8a1b0e8e22020bfc78f032e152412d88488297101c20582c30bf5051626283d3113a1bfc48e889f029605143e187bd06ae1eda0a5c7f30ff20d5c3f64145872a2ff44628d1c801300e43aa800882131f0c1f188768157352c6dc40098072002400e859f0dfa244c08481451b72208422e8461087e02aa0a2c0390b3e1bf448986ff12a2227c0a2843f0a92))))) (q (q (q (ReplayFast.packedGroup 6 0x10602587ef103a010404088a08083012c3f7807d04da0102025c01d0002002403e826d0096221467c808f0b3d012e03e826d0b3e1bfc497808d0096015461181168097000403e826d0b3e1bfc046885109f6012a047c41b0dfd023600087fd0fe61ffc00a877080fb007403e80711106217c68c808f0002002442f884f111613940c083d10ff6225c2f4808d0fc2379c610826f046e0824329809700ea074c32688df0ebd025e658809d03da204a047c00100121fec44b883d01ca023c0e981d90c8e0e6c4e1408f80120e9c1ce88d2811b0024350891b0d860e744e1407d80e2220c42f87fb109e007444584e500fa2d6447d407d8002225c04684e50742204c3c9800900f601f4295878b0c460abc32981ef03d6047c050408d80122882044c009047e10bc03e81d880e301c442c885b003a0a3a040c0ad042101de004823f1b2a03ec24d407180e2323442483d90b361c1447389f680e332340388077003a167203bcc8d0dfe254400a84ba80e300043a3885080cf08544a3405580121152028c0091465012e0008009055e2212021c001105501060008861002a21643ba87d50e6608ec40e80ad106100e612580708037001c40c400d8002002441b88c9110900266958001800203740064001800200342f3800901020024020801b00720026006801b12e2002200dc001001a179c00d8449009620a4021801b80360024020c88310be2264004889100ce1f845de86c311e600342d58afb062601041ca80548083019c27c87e08037006c291800c80370224033801b00a201043f240518036221a020c01b0ffe019c10885af0166218a00dc0670b5a006c02087db0f961f546b087d2808300344db800d189200742d687e90166207200dc5ad00ce006c2f087d516a21bc43e9401b901a0034624801a80770924403401b8b5a019c00d82110fd1006e00d803b0166201a01dc7ef07b21fb200dc20310390036006801b008200340008067007602240048891133e0194441889900a220a201dc0771106019443c80671132118401d8891133e2b9203bc01b0087000449a80088037006c414801b0086217c43c800d012e224444c8a9f01b2023403b8104811b16ac209846117622f3a021c01b00ca220c0068899008622444148067133e0004028ca19037d010e00d803b801a00e601c882880370034004803900ce1f3c004800d007220b4006826d001200e4044803b040a006a01dc009100200e600085e5008500360468039113200ec43c80670fc20194047889100a202ac50d800d08c210fa055c72315561b54427408d8072019c3f08883113200ec43c808d11220144282884e811f025c414403b807220a401c88790ff6023c44c801d10be204c03387e1012e2244032888b0ae615bc27682e300761b4436c82770c32254c31f860712ba2dc204bc0010bca14b404b408f8072217c3fd881300ce007404788990b5601943f0888310f222444cf8051177a28641578b310d9a1ba432781d500fa3192047c0391106019443c808910be019c047403980ce002401c80010bca14b404b88210156022200dc01b103900e60048001126a00e40448008807309b4060801d00ce00e400e859f0dfe254c0338001051616c400d87ef10b21f541218774803716b400d4039910e1f9401c88628183007403388730fb2233c3f9885701670e5427e80c3040502ae41687cf19ce20946bb84f11581025e5878000811b24d400040678002019c0e480ab011a14b42858c3f012e00042f2852d15960a4204bc0010bca142c296809717ed02ae00085e504ba02cc494408d80ce000449a808d01562264443885310c609b46468899003a1d2a055c001098a023400080670156060c065826d000217942be86d3191a16b456088730fe6211c6b0880a8157019c00085e5015622643ff888710a6218c69687c9111e323409f8283042601ec37f8411018102ae04683d3000202ac06584c5191a00742d0870511ce03443fb8d5f09ad0346646801d0b421bfc4a980d1101a25743df40d1991a00742d086ff12a2000403385e517ae1b4a065c883109e3464032888b09ca25f425c40ab811a000405588830ff6213c42f80650f8a222c27286c88157131464683d3003a03fc2d0408d8002019c0558935011902ae00081590306088c1f5877f17a62be2046c067000217940c080ab11321ffc44388630f92223c646808d042601ec35f84390dfe03064a8895317ae095a055c0670002148c646818101de00742d685a10dfe28d42624097800207242f284a51c0e30fc0d4838d124a15e457c408d8ffe214c4318d2d0f92034c447408980021794369853512ca228c4d24071854a0ae2033c0090002019c2f3812f0012019c00085e700e2217c040c449009620a2038c00900ce01c444c40678012226443c888b109e00ee0048097112100e61ea82028013002401d87e5011200e46c488950a06166c38288e7010100ee004803b0002019c4d3882c811300ec02080678012007401c889500ce36242cf870511ce0662033c00900ce02a441685b101a1019e00480670f9102064c2888e80cf002401c887d0ffe2e1438288e7112a214c2808061911e0dc426b403b80122254443803910fa0aa4429400980120204030804100720224432826d0b361c1437e8aab122600ec03b8827007601dc000825d00ce) (ReplayFast.packedGroup 6 0x3c04e8063111e1ffc42087e503fe03ac42086ff12a60112031c00f013a018c43a87f301de20d43ec81ff12920202031c00f013a01b437e891300c6033607a811313e204aa031c6fd12261bfc49783a300c602443fb40638e0a239c2a88062813b003c04e87ff0fee1f2c2788d5f14b50276145800f0ac2033444787e509e2167438286fd1276239c468809c8173105c05c8b08819b003c06680ef01ea02ac688806c819b0334010c8750dc600843ec40cd80da1bfc37e892f122602446e186fd12261bfc497809100d21c1447380cd031a18641cc861d00a1033602487cc81232114407808389860b543c340738092212a036c59d0b3e0f7c31384f1109500ce27880219a221672007c073001e00ca00dc70511ce030a007c021001e223c4298817108213bc158400f85ae0084097801b0122003c040804f8dc62f0a007c04f0a2e14f40078461129a1c7c0fe404f85ba0b6c28588e3038a00fc007804f08c2020c0fe875500d9024628582e10eaa2ffc37e8949122602040fe845d08c2024429e80e10882102a048c62109a6058c17a401b9afe35dc00d4021804201ce3fb87f30ffe1fb427786cf0b210086010803381ea03bc07580e709de16440d588cc80430b5c06681c90a160bcc16e8c970042009c3aa859f0dfe1c1437e8707125e239c4688a9d0066223c43e8853102e211427786e70122003c29e807311c50246584841701c6303a039c2db05ba325c00780e9045e00fc151868480671d542cf82db05ba00cc066400f81c2003a019cc970392142c039870511ce00ca007c441001d008611183e9065602440a982f7173a008444788530822145c277828e85ef0fa4111809102a62e7401085830822110428b826f14ca0a3c38785930dc50bce16b850b05c20bca019c03310ea372c37184d685eb03a417a8441087a00fa17ac755078601d454c8b7a85e71d542cf86ff12a624bc16b84cb0a2e2994208896085c30fa43a48ac6819b2094410882d1036339c2778d07019a01dc0f48a9685bf32b46b9859c85af003416b888310e2222a118c2311722301216bc00d1132003444188b902290b560c6860318f211943c84009801237b2104c0090411042e004810a8057002401540cd80120332168c00906a90006000846c80630004018415d80020572167c00906cd0b2e00083f08593000420641478012051a163c00106d5057e000815e82670004099424580120912157c00906f10ab6004870a826b002409a42a980021f5a078c00901e10a76000829c852f0024396429580020c9a148c0090e550a3e0048b2c850f000419d428580122602141c001097d0a060048df084fb00246f7427980121cea034c00900d109a6004828084cf000460a426580121e7a088c0010221098e0008b7884bf00044fc425d801224fa12dc0010d8107c600081f084af000414342158012085212ac0091b2909360008d828497000422c424980122b0a121c0011b0d08d60008d98842700046c7420380021daa0f6c0091865035e00480d683bf00242d341d9800214720ebc001132501ae000806a83ab00041a841d380121d5a0dfc0090e85026e000809a837b002468f41b180020b7a0d6c00105e506ae0008d50833b000450541998002115a0cbc0011b51049e00081268327000468d41918002199a06dc00901b500de00480368307002451e40138012004a08cc009023105fe004894482fb00245b74175801216620b7c00912a9053600085ec828b00042f5412f800217ba095c0011029045600088968227000441f410d80021ff2082c0010f8d03fe000886081f7000444940f580022232077c00110f503ae000889a81cf000442840dd8002221206cc0090a2902ae00087e2801b0004055888510fe00344408071836e221a020c001110a2c24439400d800200240558885008234fc41b80710902221c43f87f50e62005400687170e1e1c6436f89130bfe1454328807d06b2187c1fc89c28083000402080ab110a221c43f8731002a3034069c0090b3a2d3459686ff07ea04aa068c4d70baa07aa020c071008202ce2f480b2806711840194071815621fc4398c0d015600040048885110e1cc400a8b4d08ce01c2067c0090a5610a4596402387be008a061c0011af5011e00484e30b3a1bf4489870511ce1bfc3ac87090bfe011c08c827506b62ed470440478012138c10a8067008e08f432282971b2903062f48c21037a325a055c0ab01821bfc646859c8183323445f40b387ce10d42388bc1029502ae000888d09c600044468a4f11350286004859d0dfa244c3f88787047a2d0a04ec88f102e35d40f584d7023e05d42a981b4812f000469b408f8dfe1bf44a8861712260004442856108ae2bec50d8aad06b20c94091838e811b0024294841f165900b600088850dfe25442b084570a9200b418186c48037167c4a4801a810320d440582730cdd01c60008009110a2cb421584291bda2c82019c0090e0e2a7437e89130dfe24bc58484170a2e00ca020c01d0082227c038407d801203aa038c0711106217c020889100fa194c374871f0002002444c88970a4a1fec40980130112020455e800918661e2a040c0090f3a2c444aa8bc480fb01c4067888280cf0024033405580120532025c00109790106000807d008221e442f8d19112e109400080091106225c03289f30e55)) (q (ReplayFast.packedGroup 6 0x3dc06b8be1038e046c082801b027d00ce0378021000e0b5c060817b0302167c37f891d00661f0432f885a8067060416b81330b3e1bfc48e803301c62cca0bdc5e907d6056423b81c1024a127411b896717a6137c2088254826702b401c81811bc9030600385e905ae0f9c07b809101ae112c5f080170a7a071c26f859d0dfa244c08d811f095234a42a289ab04de030208fc2270579046e2f481591b6e049415c80050a3e0a8206bc3e701ee17a44cc83bf000a0a940e08c690183089c15a409187ce03dc2f4850b0182005c4cc83bf054a3722019c0ad006501be414806f0085005e1f38be1038e112c29e85950b1a2b2c703801709521e6c0d4802705761cbc0c5822680df01bc416401785c218842ca8acb002e12544b783ce80df01bc010800708220b5c412881b01ae13bc2258be10b3a095429e823703420242037c7e9105a010c003802100de035e412881d1036046c098406f85ae374441287b3103604fc27786ff0e0a1bf449788e712260b3c4128ce70f2a034a01cc5e900de325c61040358b3e1bf448988d104fa09e2010c0d7022a0084072883d11321fec003848108e201945c1801102a61c5c336871f0dbe01f463c811f01b1008601c80d7111622643fd8021000e0b5c01a87e110be04cc42787c509e6283c1a6416389e60d340a9c92f0c2e299406c8411115d035e0108039000e0b5c06b888f10c61ffc0a981630dfe04c4429416381d61ffc420892f151a254c075824b074218ca0a9c88f006a1f94431813310a61f2409880e980f61bfc4a98c6281af035c3fb80390fde008400380e91abe054c09887ec82a71fac24087050dfa239c4898a8718f209d40a540e98fee001c16b80350fda1f2c688813081af035c01c80e901ea20e442d884b13be25244e5880e828307d440740e981ae00e4003848101d2044c07f81ab01ce13bc4ef83d91a0e244437e82eb12260d4c37c40e9800e035c01c814101d204c42cf882f04760e8c104871e81d3120438485ff0dfa244c38288e703fa03a411d807d02970d7430f40e98dfa244c0fe86ff125e06fc38288e701d21d120a0c48110622c6411d884309de167468387050dfa1c2447389130bfe155c03e861e81af008401c800705ae00d406b87dd01ea216c14584810266212c0c087c117b6141c37f86fd0e0e0a0449789130c5e158c0a040d7804200e400382d70266060401a80d70b3d0506107878b0c6e015201ac06f0a1600d464b843b0a7a0d3a099c4710bd2056405b83eb095e0e341c5807f192e0a945e84021804220b2098c4ef07b21682010c0211051047e1ac861e80431fa401c80210086206405388251036207467381330b3e13bc216894912220bac3cc40218fd2010c00384710072008404880a70b3d008600385e905ae072408f85170a7a10ec0ab8b6707a200842cf411f83920b5c28580070bd2317c70381a91bce06042cf86ff12a604c2079c0770861035e367808389e213bc3e9406388e2052a01cc00705ae10d41f384711ba2052a01ac1c900de17a464b822d0a7a055c37080388043339c0bd400f8d5a1e1c20f8a64800f003c00380211132217c43c81150fc2222c0328b8315761c543878a43122601a4328846701e500860078021006a03ac43e82350ffe362406b8840806b0084003800f006a018c43a87f301de20d43ec823b03fe13c412a86ff0e0a1bf4217892f11ce244c3ca8cec80c7003c0038021006a0f542cf870511ce047c1ea8062806b1fbc07f885710b620c401a87d5047607fc27886fd04aa244c24186508043001c007856105160084447886301d621f43ff87e51b122db427882810e0a24ec0f4878b0c862f2a010c0070042003c003806d07aa167c38288e70106047e07a80490155020e007800700da0f542cf870511ce020c3fb80490f95020e145808281c71c14473807b013b01243d640918e0a239c3e78049104901b642d803380661f52003c00f000e226442f8879022a222c414806517062aec2fc87170e1e1b7c48980d900d21944189845d08ce1e7420784070d1203840d8803f06460c62003c00f000e218c075887d046a1ffc6c48b6d01ae1bfc37e892f075a23440f886ad0cc2205c1e481ea809f047c13d4007801e013c03688750fe6215c077883504da167c06b87050dfa2524216842f11ce244c00380e3028101b6007804f04da167c38286fd11ce244c01a806301ea044c03482690bea19fc06180911295018e2cf8707153a1bf448986ff125e1094156817d00c609743f540638dfe24bc21286fd12261c1c54e817d055a2acc0368744806b1fbc07f80351061013e0078063015a02740a9804f0e41054e031800f015a02746e580ef0fe621d40a089ab04da167c37f8705125e239c0df80e98ac6038e3d2894a813b0f542cf87050dfa239c48980e301ea01a432884670139038e3838a9d0dfa244c38288e707aa0a2c21282ad02fa020c3fb809d8bea27b44a5867f012313bc17640838dfe24bc21283d50dfa244c3838a9d02fa0ab404886f900db01144bd40639042003c3f4881d032e010c3598b6d055a1bfc157892f08ca1e44031400f801e1fec44c888b10f204541cc881300ca2e0c2fc806d0e421c7c0ba892f108a130c1ff406d8bf201a40c687910c26018c38a839702e9018e42284c30f0d011637f86fd125e244c4228082801f) (ReplayFast.packedGroup 6 0x244c38288e700dd035e01188b70dfe002c23881b7000e0dc467e8152817f07b40df878a813f05bc5d6406f842a187a034cba9116e1f72031c02307062092011c01d0045016e1f3843500c5008e0038023112901163ca81528047001c011859f0e0a239c4448c2713d9008e0038895000e22243fc80230422016a011c01d000e2254003800b001a008c111815907a2011409d8c27007a070c2ce8827192e0acc37e826f145d01160038252806711c40ac8435027611d4256840703720d8c00240238f860f94426400b8016001c07a80fb00660b1c458870511ce03ec07a84e904ce135a005c033000e0a2c54d8045001621d443b86bd10161f643de88b714d21c1437e88e711a207bc04f854d09ad002e022800700161f9c3fc80df0ffd002e02280330516002c54d8007050e008c05f83e3170a13b42a582490e0a119c2328aab00ee1e741bf878a80172a6c003888910221f7c3e1810909e235bc53487050dfa1c1c4a480771276239c4688a9d03de027c00581e90c220a6a005c8d103de027c48984f1042a1e440da800b174e0912022c0331536001c143804516ee17cc52d87f6808b001c143817300662a6c145804516ba21d443b86bd1a0e22dc14281230e0a1bf403b8aab122602e4294808d1b4d0116003828702e600cc54d828b00de167c37f86fd125e244c4228045006e01a4407818d030e2d4a034c59f0dfa244c3828aab09d2152c0344045800e00cc54d806f008a167a034c37f0171016e3ef8d111add00ce003803300b6043410880f51ade1c1447380fb01ea13b446b405b806602a4145802383ee001c143802316ba21d43ec805b1add008e003802316ee17cc3fb88cd1a61008e0fb802300d202fe40787dd1752140c03b86fd1226063401b8b530a5210a4147406983ee001c0dd402383ee001c44488110fbe35bc2788a690dfe1c1437e870700ee09dc497893b11ce244c54e82150c3218e43ce81b50c0e1e2c0bc802302d100ce00e80070066099c07a80fb09d2296a019c28b000e0a1c00e817300662ddc2f987f30fee1fe4683859d050a1c1455581430fd900ce14580a90066001c0a28287003a088c0b9806916ba21d443b86bd050a167413787050dfa01dc555891301720c8c4f4832e81731e2c46d810b0ad901a60038287003a01bc0b980a90516001c61380690b3e1bfc49788450e0e2a7437e8913006e02e4407818d0c7205a45a940b98b3e1c1c54e86fd12261c14555854b050a09241bf8143017e2012034c01d000e167c37f892f108a1c1c54e86fd122602a4444881100d2063431c81690f090116022881080df05cc145800707be309c425884d0b3a152c14287051a0e2aac24282aa80671fa4019804280bf03d401cc28501f500ce4108007050e007401988010b3e209441387050dfa1c1c274854b050a2aac4898a9d00ee0dfc05f403387be206a003c01d000d008609880e6802f1b9c00f80b8800f008401981150ff62264003883d01ca222c08a80651706004438b870f0dbe244c06c865107ea16ea003c0070066222c44c87fb00de008416b801710be00e43e2818100f604543538b3280733204368884f00722bb43f0401785ae001c03785e9006622643fd83e700be03dc06b844b17c2005c29e81c701b61b4443740db92a6067c26386a481af0f9c07b805f0bd230144cc8005054a0704634823080f31bfc37e892f0c2e244c54980d907ea1942019c0330042001c03c888f01d61ffc420823b10a613bc2ce82550dfe104420e895310c60f9c1df8075049501e6019807901a31fdc3f684ef021a167437e89130e721bdc4d54079806601e406880f51072212c3ee8bdb12920edc33740d180f200cc010808301a2359c68880aa81a3020c2ce89491822022a05bc3d90789022e41787d109de1b3c5ed407980660084003807901ea20e4425808b0f820f941db859f129219ba045c0f505ae035c42d8d031bc901e60198021000e01e407384ef0b3a1c1437e88e71226234412f812b01a22caa03cc079011606042cf86ff023a20c442182a909de02da045c07905ae0f9c06d823b011607d4402408b89de09542088b7d077e0eec04582dd0655036e3da882f100604fc27787050dfa239c48988d101a2194203cc2d701ae01e41ca8de507b220bc459880480f3210c03c84ef1785035e6e8844708960caa060c0a10f3a0ca431880da809301243e840b7883e0282048c1750e4101e641889cb100d00ce01987ff01d6223c0378021000e214c277807904fe017c05b88630f92107460e40798066223c16b8007004201bc42984ef0ffe03ac2f4807910c610741ca813114821bfc3e4895302b211dc50e812480f3223c42984ef0ffe17a41f3809101ae03dc2258be10a7a071c08d87c9023e04fc2548705179a239c2e2403380de0084019810d0fee0a2c00387ed09de167437f892f018209fc02f80b700f1030608687f705ae001c3f684ef0b3a1bfc497828b018205ec03cc7ef0f5e0e545a380ed00f22362019c06f0042001c16b80330bba09fc02f80b701c6041407a80e7015603fc074813e81c7060416b85dd0b3e1bfc08e806c816f11e40a885e907d6029405b84af02720e3408382c880bf11e40a885e907ce017c2578e0314b900ce0378021000e0b5c01980f501ce038c07f839514e604c2071c0f501ce13bc24082950122))) (q (q (ReplayFast.packedGroup 6 0x39c121813f140a1bfc4a8819882830004008813f0066250c056828b0282227437f892f05223424217842d11b105060008033128602b408dc13f07b2046a09fc13f0282042400080330282087c4a1824716a204940a14141800200cc4a1821f048e36740a880dd01ce03bc27d8141124d05460008033048e250c10f8d9d191a050e136859b02861bfa09fc0010066250c09f815101ba064407f80e7045605060a086fe82a30004019813f1286087c123802916a201ec2d086ff028604960ac85e9024a0adc13f8476828724bc4a8828b0149004e1e2801310c5029600880af05222bac67c82bf01fa27f446c407b800200cc4a1824704da05642f4807b024a029423b413f800200cc4a1821f048e3674136813f0b3e037407386ff09f605064a88282827f09b401980ad0b3e1bfc497813f014e0a4209fc26d0b3e1bfc4978951015e0054148877119f2231425c408d8a36023209cc6ff026f24bc1484025804a166a072c0e5106104ce06d825b0432098a098c7d504361ee2091c7d3040a201208fcd230fa9010e0768b3f04361382019c043105a00cc41381b71049046e12b8852823332d400041018202166a086c1d7040e098a085c1db1311042605582050255041e0958207020903de43e88870406214c69688e080270474009885681db02ac10d8104806700cc076403b92b6080401d40f38226080409540ed83f20b7a074c1fb1081039610b87d481c720c41ee87b481bf1efc10c883681b706cc42040d78f82086441c40d58226085c0554055830a0002019c043000201542f482df03e600cc58086db07d6056401480d5014a11dc0e082bd057608dc52c826f10662f4a04fc7e504361f22019c00100aa0b7c0f980c501ae00cc646809e8067000406d81c90bd20f9c64d804f0066069464240db80020fac0ac8de71b3a036c09b828914b20e3459c8bd281af0004062805505be07cc23880db016600545ba800100aa06040628c8d0bd2035a06dc0010b86367206bc59b0dfe1bf44a8892f12262ba411b8d9704de26ac6cf873113b21cd2051c80b040e1ef202ac82d000235dc41280a3018a01543e78d110b35028e6bb88250516208c27180a313fd03461ca83d508c2104c289859e817f146c12940bb938a1f92007c81f001d02e627d8d0f045502be6968760814f33e427d82be81471bfc4a8892f002a0a4457480fd10460cc4040409f814e206c40e8aa910450236129808c8137108404040918b3a24c4684408d878a2172044ccdb0001009637f892f0049020e4978ae90103004446c407b8002056410f83eb01a901de278880e80df020c666405f80020f9c64d8cbb04b2059c29e8da28027004400940558002209427884e90f9e0314413404f800205845f08260806700040e4874f043a0f9c0ee8d9712ee0e34223823919c205444cc8d290f363212011c411052100763b287910489004e20b85b48023073c0004007884a21e2000c001000e162408a4007800e000400880eb0ffe223c44a8841102e13a415840118002228400e84810046015402780130066004c00088a100aa008c00e8481028208ec00088a10a9613a464382850022341c12a8705085a10bc47387a509a900ce00088a11072200c41884e9006601ba027c01307320004450805500460074240805f0022203c4e5894917ce1672008c23b000222842748c8704aa1bfc497804f0a520042009c00111420154011800700262524613859c80bf00044508055000e017a027c4e9009d017e41c81b71075013e05080f2803b013c00382870002228400e80558002001c12f805e803b001c143800111420074011c00101a100760008007050e2284613859d0dfa244c04d86ff125e252404084670046004e00080070aba19bc41d4001803a0002005c1530e3d0006000800b10be226400388911116152c02a84810ff60454409884f09d601dc238876305c6054c329871f0026187c63c4077822a226403b846908d613ac2a5879d15ce02fa03bc3951132152c0488c7880c711740a9400b800e0004448888b001613b402a88990a96120408a881311f209dc3b1849905c6229c2d4861e801701540318001000e067444c88911116152c08a884f09d6002c02d806980d22b9c53c4069914e0fcc0ba85a88017204c1f380f7001609bc47c4063800220a202ac001009f0454003889108e621e201bc119015d00d604f8d068067167449986ff0dfa24bc48988d1017e09f43ce40259612299420e885680472114006c0370f3a061c3c540018002001c13380fb01ea13a400e80a28003007401180010fee06dc3ff400180460004006880f111e2f9c2ce808d126601dc37e891311a209f45a9400d8002008c14584e9116e023437f86fd125e2344167800d1aea205c3c581eb0cc6013a006c8b70dfe24bc16786fd122613a4046854b126631e423581d080170f9c0ac82230e2204ea000c0230016120400380d7101e223c00680690fba1c1437e85031556244c468827d111e286c0008da6801b035c407888f0046002c240828b02e6003402d87c1035e216c1ee807b047e30e401a86ff0e0a1bf43838277125e2aac489862f03da02fc30286371622015405c80bb0a020092006c17301ae223c031800d0046002c145800704460fac019829910b6000404482d1109501be14284e90a96341c09188b70dfa) (ReplayFast.packedGroup 6 0x64bc800082472a54000412182ba0002064c0c90001047e6798000823724e4000411782d60002085c1e500010426332800081f326cc00040c5818a000207bc975000103c6665800081cb326c00040d599820002029c053000103461738000819f1cf400040cd832a0002060c90b000102fe69c8000817b323c00040bb986a000205ccc53000102de5838000815f269c00040a58d6e000204ac0950001024e04980008143079c000408983c6000203dc24f00010176128800080b3091c000405182ce0002024c1650001006e10e800080230004049801300aa2e744568411052d003e00880eb001e01440558013022603d4278801b03fd0046019800f00a2004405d88530092016405b808710c50166008888f0092004c0078051002202ec112859d0dfa234438288e7102e0fac23884d905d218f2024c0010022004c0078051017608942ce86ff009204740ae88628093004444788530026003c02880bb044a167440b887d07be04bc3838a9d0dfa234438288e70dfe24bc420805910c604440c1828f03d21b9c26c878b00ba1e743d48b728023003c028806f009200cc007805100f6021c00988ad0b3a1bf446880111b5e20c2008c0b70021021e00083eb0126334409d82dd0ea101ee0008049001e014400988ad0b3a1bf4489815d002609b41e281208093003c0288013115a167437e891311a2012403d8a870e8a356c37c8c17101d01ee24088ad0b3a1bf4489870511ce0edc0fe83a300ef1b9c04340498026003c02888ad0b3a1bf448986ff125e04bc02c826d009205fc5438b190e8a372c134825c809322b42ce8707153a1bf448986ff125e0edc033804904ea09cc0c1880b042605f412a8791051a05a43c34049915a167438288e70091019e5ef883080b3000401980510026024c6688cd50396110429e405180020884044402f80ee1f32012ca0704e60edc27887cc80471f54278885a8023167437e89130dfe24bc00980110f02008c0bf825c8047167437f892f03061bf4489878116ae0e5420e8699076e1804060401180221bfc4978b57168e0e5420e891d0dfa244c4a4883900a203c4300802f08d61e7432e8240801f003c01180dd032203ac00980d50156006c5f14023801e004c5a888ad0b3a1bfc4a88023015e008c0078b51002622b42ce86ff125e0a445a88013115a167437e88d112261bfc4978951002a2ba407e80a7085a009441b880d03a609cc6a3878716e61ca2012cb51002622b46f140238002004c0078b51115a167437f892f004a008c6784051802220c441c88d9072a180407880f908d60ec4169879c80972d4420e824d083e0394050885a8077221c4978951002a0e7c0284031842a069a012c00f16a200c401d826d002a009201dc031001e2d4401d804b0b3500ee000809300660f441df8cd1068e0b2c65b8d388063003c5a880310002003c5a88013025e024c02c859b0dfe24bc01d4059800200cc1e883bf088210f469c803f0e06065428788e280971bfc49780010077024c0118b9c8053166c37f86fd12261c14473892f10622164072885710b609a4067802900cd003e0008013015201ec007811301ba03ac01d8cb501fe039c27d83d90b361bf448988d10f02029201dc00f01d60374009807b01de039c27d83df04be0622007c00100f6012c65a800f110e214c43184fb016d003e6468001196a05cc2b0800f0b361bfc009811d10622164403885b0402011a007c001196a004c01d895b0b3a1bfc37e892f12260a44210800e8097000403d82210096221c43e8853082e13ec1ef8265078a08dc6018862809701ec009804b00b2042c08b820b01a21dc202cc04b00b101ee000801300f6037407580b9196a03fc07384fb07b2166c37e8913019902e60758013022602a407780e7124e1bf448988d104d20296079825f025605fc3d0407b8002004c03d8cb5014a34b4443886301d202e442940a5991a0292053c4bb10b102960008015196a0884009847107d60294080859b046e1bfc49782910822021420582c3079e07840f180bd02c2156c1c684ac814b00ec681859d0aa2054c37f408588e2101a03dc013009603dc13680590216029c09c859e80b309b42cd86ff0dfa254449788d1014a0a4463e8d3c8097004c02a403184da166c37f892f052222fc67c40298eca051a009c0010066091c0258cf30026064c00080130066250c07f804b043e091c0f1807519e601bc08d81250061004e000821f0066091c02581e300ea33cc4a180130052219402c859b0dfe2474599805680b300040198247009633cc00988650052250c05f8057083a0f64091828e8053000410f8033048e012c0f18085136600a421b8059021100a6000821f0066091c02581e3010a26cc18e8cf3007a0b641628145039a253c0a7826a80270004025821f0066091c6798943051600a4037807b023604942cd86ff1292004a08dc001009600cc123821f1366078c04282d9063a0b141788109854a1992039c70511ce214c03987d2809700040198943027e050408d81090095046e0008141006604fc4a1811f0236227437f892f052200040088141006604fc4a1828b023e046c44e86ff125e050c44081ed085e23646844143800204fc0a080331286047c08d889d0dfe25445c6411f933e1f5442c811f10ba2c0c5d44141800200cc4a180ad0282)) (q (ReplayFast.packedGroup 6 0x2fa00ac88f0f921f9443e884110a6005400b40098dfa244c38288e70f2a01e2002c0330ac200642ce8003015e00140068009090201cc5fa83dd078a1674383862f0dfa244c382898b0dfe24bc01087dd101e007c2b180370046155401a40238e0a262c3c88691070e2b2417740218b3a1c1449d8ab90dfa244c38288e7183601dc37c4019800600cc057804100be00260018033015e167438288e700e6002457b887c8013000c01980af0b3a01cc002800d17ea16740018033015e1bf44898a4f0fba203c00f81e90012063409a81d0800b1c14473800d0f9202743e04003800a03d407581ab000603fc0068107119a0082001c00501ba006401180f501f6003408281130432000c45a4023800a006407d800d01d6008c01380ab01da2ea401680e6804f037401483d10d89008e00c800501d6009c13380228053014c223811a804f001400c80fb001a03ac0148027015603b40478ba88053001400c80eb01f60034163808f0b35009e21a805302360f440ec402584de042200cc019000a044c07581ab1a8e04aa00cc019000a003408280eb0356008c01280ab0186239c382874d01cd00962408033003603dc05b8295009d008e002800d058e2b040774019800a03d406e800d020a03ac0d58019059a044a00cc00501d606ac07a80dd001a00640768c12803300cc02c801b011200640784015884208f412a4011821200ca007c00d0ea900160028015001e008c0088091052e315c07e86ff0e0a1bf44a886171556244c25c833101021e1c3438025053206f440f832511e900963f2888f084e2252008c00d0086027a007c015000a00340128027001e0a2c0268011052d003e00780290049003e0138025002a00140ad8041001e24c45ab4027804a0054013802f142600fa017c027004a0a2c014c0150b36040437f892f0522107c04d402787a20054002800d004e221c04f8038804f0f440128015000a003458080391a1a034a012c005002a00bc013800d004a31b42d086fd12261bfc4a88297008e0cc40188029022100c60028015005e009c006802518da168437e89130dfe011c4a88471014e276439a8152805300140068c6d0b421bf4489870511ce252400a803b052e00a40188126804b0014017802705160094020c00d026201b4431402f802a0014006802f008231b42d086ff0dfa254448984bb008f005443f88871a1a018c328403b800a0034636803b106d01060178005001a0a2c58085a10e0a239c4fb803b8b421bfc4a88015000a0a5c080833101fa0202017c015000a00341e8803b18da00bc21a810e80770054002800d160202cc017c3d1001a00e432d401d82d20072008c04b15a1003e006818112bd00160068005002a003c2b0813314aa008a007c015000a00440b9800d09b634d437e8913005e284c007800d01c60f743e487bf008e1f02007c00d0f7220c44318859001e216a013c00d0301009600a859b02021bfc4978291085e10b40404005802a00cc00880ad001a001420e8026800b0a2c0198011015a0094006810d002a00440068005004f299438a89490302166a002c033015a01640068411084a028c0608471010a11d44a781570816001404c831b019d009600a859d051e1bfc217842d0105004600a8025002200ec011c88100e221fa008c025002a003401980590036014c00880f1021a0a3c0118411063a046c3b780270a1a016c20380c9031e11f201fc00d110e343406f80d28077003450983d10072036c30580d680730a3c2ce84110dfe0ee41dd4025804a00540068d350dfe1bf448989cd005f21fc44382c1106d009600a800d0066014c00880f10032008c1728a1309760f4446f811b0e2e10445324023851e167420886ff0236254449783e70976010200cc03300a6016400680b3087a0c741198903080e004e052847b054900460688116801f0864023400d801a03d4006801304be03ac079800f007100360078c270066003c00680110046021c0098025115a0a3c2ce84110dfe24bc57482370032107402b401987d611c400c808508160534257833f01c203e401f80c700a20282012c0230066003400880870026003c08f823702022ba4129895b0e2a2524699880718ce2012011c0330026003c00680110a2e00640438c27011900660a68019086e01fc05d80510ee5006623883eb010a102c25784ab01c20ce405d80f9007e031c02880cd033d004600c800f113e008c0088013004a299438a89490f12166c502895b1a662012012c00f00261074126885d100e377c42c40238026003c04b889f03ae008c147820104b603a2011c00f001a075c008806b113e004c0a6847100660fac208808509560ce405d8d8d02be34cc37f87050dfa239c48989f7130e00ea00cc00f012d003606a80930026003c08188ad0046167438286fd0532015c47389130e7e00645438771001a09cc6934023801e004c08180d501261af40128023140e00bc1ea829f084a1bf4156891311a205fc054400d8dfa244c37f892f0026003c401880b1022201c10982ad0306003200cc013001e055400c8273150e2e241ea8b5c81ab024c092800f023e08dc1368c270202099428d81ac81270494009800f0216024c0908b9d115a2374288844108220a3c28b80d4824b0044007806b03aa10941ea81de815302a410082730f41004600780970021) (q (ReplayFast.packedGroup 5 0x1e2c3ce8465114d00460018173001220f400887c510f205242b084db092e000c0028899111601945c186710df21bbc07e8727085218442ff82a68023000c004883d1116220c44c8011002e1f82008c00500060044004888b1132046442f84970016047438f86f88017000c002888b08e201945c1800b0df100460018009107a220c44c801100061f84445801790262e0c51b40118006001443c80091132125c02a885f084a01945c186ee8013000c4418009002e003400c889900060014445801111050066002800300b217a44458c2100ca006c42f841d072a000c00c885e80370f9c0144019909e06044dc4017800a000c0048883113221e420b801588c2003a009ca4718f1003e001800511322e0c4f7400980062264004800e802328e43f0400f8006032a004c0b30006001444c8879001a002442f8425001e04dc38f400f80b2000c253888a8013000c43c828b1106226444580090fc2139c4f68a43000600144418715025a0a4414e842b0101002600680590036014c044843d023603c43b780c900260022006c0031051001608a8003800a309c0014005800601bc002800f00920034019801113d60282008c0330092000c26f805d11ed003e0018c27000a000c019800100dd001664680038006001408980f501d604ac0618a4513e1000e002800d000600cc05780ed015603ac082812b01861b64473863f0cb21c142cd81ef016205da002c005001a136c0028003006600340578b00800b003c002859d0e0a239c030400f800a167437e89131456003c1378010801f0edc0db855c801310f418e8406800b003c1cc80050b3a1c242ff87070c5e1c1447386ff125e000c0068009111e1f240ad884102da205c00a89730f221e743568129051d0056006813d04e202d400e82928013167438485ff0e0e2a7431786fd12261bfc49789490006003400481fd08ba00540c1801707ba00841db880f02fe007c1ee801880431bf4489870511ce1bfc2a88044803f09e403e80b5003b08dc03a8122802f00343e089f10f61005638288e713da20e2004c59d0dfa244c37f892f123a10745ab8015030600241ee8ba10666066a004c00d00121f0200ac399001a038c1e240098aa20022007c0050b3a1c1c54e862f0dfa244c38288e70dfe24bc001800d0066007c000801d04520084011800f002e0052011c3e701ca068a010c03d00a202e200bc0330006000400b401f90c6019c6cf401d800a000c006803300b600045fa8017801a16743838755153a1bf448986ff125e25240fe801702e209a42328a4f0f82052400e4019829209a400e4017811620e2000c0490a1600043b3853d012a) (ReplayFast.packedGroup 4 0x3000e001444588990a96213c27580690006000400280071116213c27588990a961d8c2a3801313da1b444738a43125e1c8c3758a2b172e159c53c8b2f0ce6003c4fd40078002000c448400180060014003800110be01940154001800a000c0048899000e01945c185f910f2002c0068001004601ec02880bc801700140018009000e22640328b830bf2017c43c4007800a000c44c801100ca2e0c00a885f092e1bbc0058006802b000c44c8009002200345c1888b00021f841f0820c802300140018015001203143f088991116003402c80651706005c43c84710021005e001800510be10944e886ee802b000c05988790006001400480c50fc22264445800d00ca2e0c00a80250ddd0056002828b085610a400a80830e3d005600280030ca21174008c163109d003e002842d085e1e2a004c003000a003c004888b1132125c0328b830df21bbc2ef872107ee05d2007c0050006003c2408009107a222c44c8471001601945c1827502a61b4438f814b0ca1003e0018005110621e40078417002a2262007c00300221f84441888b09ce21e4001888b1132003c23388a6801f000c0028899170601944458883002e0a4400787150e2e119436386df0f3a1d7c06c86891231005e002842b0852)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460512 : (runProg 6 (evenMask 217) (s2460512,get4 s2460512 0) p2460512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h17 h21 h53 h58 h64 h100 h107 h122 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460512 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4063 u29 29) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1382,Z2301,Z3341⟩,⟨⟨(R (R Z446 u2 2) u9 9),Z4149,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,(R (R Z1582 u91 91) u127 127),Z2435,Z3653⟩,⟨(R u70 Z661 70),Z1807,Z2664,Z3860⟩,⟨Z993,Z2028,Z2899,(R Z3988 u29 29)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R Z4082 u29 29),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,Z1415,Z2339,Z3415⟩,⟨(R (R (R Z496 u3 3) u9 9) u43 43),Z1619,Z2472,Z3708⟩,⟨(R u7 Z704 7),(R (R Z1901 u69 69) u117 117),(R u53 Z2759 53),Z3883⟩,⟨(R u71 Z1144 71),Z2124,(R (R Z3076 u58 58) u59 59),(R Z4009 u124 124)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4101 u127 127),(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1502 u22 22) u29 29),Z2362,Z3545⟩,⟨Z556,(R u65 Z1673 65),(R (R (R Z2566 u18 18) u49 49) u58 58),Z3763⟩,⟨Z749,(R u70 Z1944 70),(R Z2803 u117 117),Z3926⟩,⟨Z1198,(R (R Z2167 u105 105) u122 122),Z3199,(R Z4026 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4121,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1523,Z2385,Z3606⟩,⟨Z616,(R Z1742 u100 100),Z2648,Z3805⟩,⟨Z882,(R u7 Z1978 7),Z2859,Z3964⟩,⟨(R (R Z1317 u89 89) u122 122),Z2241,(R Z3237 u59 59),(R Z4045 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4068 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1386,(R Z2324 u105 105),Z3372⟩,⟨⟨Z453,(R Z4154 u115 115),Z453,Z453⟩,(R (R Z1586 u91 91) u127 127),Z2448,Z3663⟩,⟨(R u70 Z670 70),Z1813,Z2673,Z3864⟩,⟨Z999,Z2039,Z2904,(R Z3992 u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4087 u29 29) u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,(R (R Z1426 u91 91) u124 124),Z2343,Z3432⟩,⟨Z527,Z1623,Z2476,Z3733⟩,⟨(R u71 Z720 71),(R u6 Z1915 6),Z2767,Z3901⟩,⟨(R u71 Z1156 71),Z2132,(R u57 Z3111 57),(R Z4013 u127 127)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4106 u100 100),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1509,Z2367,Z3564⟩,⟨Z566,Z1704,Z2586,Z3780⟩,⟨Z758,(R u70 Z1950 70),(R u53 Z2808 53),Z3936⟩,⟨Z1207,(R u123 (R u107 Z2204 107) 123),(R (R Z3206 u122 122) u125 125),(R Z4031 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4134 u115 115),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1531,Z2396,Z3613⟩,⟨Z625,Z1746,Z2652,Z3827⟩,⟨(R Z892 u81 81),(R u71 Z1997 71),(R Z2881 u64 64),(R Z3974 u124 124)⟩,⟨(R Z1321 u122 122),(R u107 Z2253 107),Z3310,(R Z4049 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4073 u91 91),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1390,Z2329,Z3378⟩,⟨⟨Z460,(R Z4162 u124 124),Z460,Z460⟩,(R Z1609 u64 64),(R Z2460 u64 64),Z3689⟩,⟨(R u70 Z677 70),Z1825,(R (R (R Z2698 u100 100) u115 115) u124 124),Z3874⟩,⟨Z1003,(R Z2060 u100 100),Z2909,Z3999⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z4091,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,(R (R Z1478 u85 85) u125 125),Z2351,Z3443⟩,⟨Z536,Z1631,Z2485,Z3752⟩,⟨(R u71 Z727 71),(R u6 Z1923 6),Z2792,Z3908⟩,⟨(R (R Z1184 u22 22) u23 23),(R Z2142 u58 58),Z3158,(R Z4017 u91 91)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4111 u100 100),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1513,Z2372,Z3572⟩,⟨Z576,(R (R Z1715 u2 2) u33 33),(R (R Z2592 u113 113) u122 122),Z3786⟩,⟨Z775,(R u7 Z1965 7),(R u53 Z2817 53),Z3946⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),Z2223,(R Z3210 u122 122),Z4035⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z4139 u127 127),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1540,(R u107 Z2409 107),Z3619⟩,⟨(R u6 Z641 6),(R u107 Z1783 107),Z2656,Z3833⟩,⟨(R (R (R Z950 u81 81) u91 91) u115 115),Z2005,Z2887,Z3980⟩,⟨(R (R Z1347 u19 19) u59 59),Z2276,(R (R Z3315 u124 124) u127 127),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4077 u29 29),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1394,Z2333,Z3385⟩,⟨⟨Z469,(R (R Z4166 u124 124) u127 127),Z469,Z469⟩,Z1614,Z2465,Z3701⟩,⟨(R u7 Z695 7),(R (R Z1874 u5 5) u33 33),(R u53 Z2754 53),Z3879⟩,⟨(R u70 Z1100 70),Z2117,(R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59),(R Z4003 u115 115)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4096 u115 115),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1493,Z2358,Z3472⟩,⟨Z552,Z1637,(R (R Z2562 u49 49) u58 58),Z3758⟩,⟨Z735,(R u70 Z1935 70),Z2797,(R Z3916 u100 100)⟩,⟨Z1191,Z2161,(R (R Z3181 u58 58) u64 64),Z4021⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4116,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1518,Z2380,Z3579⟩,⟨Z580,Z1725,(R (R (R Z2618 u19 19) u49 49) u59 59),Z3792⟩,⟨Z784,(R u7 Z1973 7),(R (R (R Z2853 u115 115) u117 117) u127 127),Z3954⟩,⟨(R (R Z1295 u18 18) u58 58),Z2237,(R (R Z3233 u59 59) u64 64),Z4040⟩⟩,⟨⟨⟨Z434,(R Z4144 u124 124),Z434,Z434⟩,(R (R Z1555 u23 23) u29 29),(R u107 Z2415 107),Z3635⟩,⟨(R u6 Z650 6),Z1802,Z2660,Z3840⟩,⟨(R Z976 u19 19),Z2019,Z2892,Z3984⟩,⟨Z1378,Z2287,Z3333,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4064 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1383,Z2306,Z3351⟩,⟨⟨Z448,(R Z4150 u124 124),Z448,Z448⟩,(R (R Z1583 u91 91) u127 127),Z2436,Z3654⟩,⟨(R u70 Z664 70),Z1810,Z2665,Z3861⟩,⟨Z995,Z2033,Z2900,Z3989⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),(R Z4083 u29 29),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,Z1418,Z2340,Z3424⟩,⟨(R u107 Z504 107),Z1620,Z2473,Z3710⟩,⟨(R u7 Z706 7),Z1905,(R u53 Z2761 53),Z3884⟩,⟨(R u71 Z1146 71),Z2126,(R (R Z3078 u58 58) u64 64),(R Z4010 u124 124)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4102 u100 100),(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1505 u22 22) u29 29),Z2363,Z3546⟩,⟨Z562,(R u65 Z1679 65),Z2579,Z3775⟩,⟨Z751,(R u70 Z1946 70),(R Z2804 u117 117),(R Z3928 u115 115)⟩,⟨Z1200,(R (R Z2168 u105 105) u122 122),Z3200,Z4028⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4122 u127 127),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1525,Z2386,Z3608⟩,⟨Z618,(R Z1743 u100 100),Z2649,Z3806⟩,⟨Z884,(R u71 Z1988 71),Z2860,Z3966⟩,⟨(R (R Z1318 u89 89) u122 122),Z2242,Z3304,Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4069 u91 91),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1387,(R (R Z2325 u105 105) u125 125),Z3373⟩,⟨⟨Z454,(R (R Z4155 u115 115) u124 124),Z454,Z454⟩,Z1587,(R Z2456 u64 64),Z3670⟩,⟨(R u70 Z673 70),Z1818,Z2686,Z3866⟩,⟨Z1000,Z2045,Z2906,Z3993⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4088 u29 29),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1457,Z2345,Z3434⟩,⟨Z528,Z1626,Z2482,Z3735⟩,⟨(R u71 Z721 71),(R u6 Z1918 6),Z2770,Z3902⟩,⟨(R Z1158 u85 85),(R Z2138 u58 58),(R u57 (R u53 Z3116 53) 57),(R Z4014 u127 127)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R Z4107 u100 100) u115 115),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1510,Z2368,Z3566⟩,⟨Z569,Z1705,(R (R Z2588 u113 113) u122 122),Z3782⟩,⟨Z760,(R u70 Z1951 70),Z2811,(R Z3938 u127 127)⟩,⟨Z1210,(R u123 (R u107 Z2215 107) 123),(R (R Z3207 u122 122) u125 125),Z4032⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4136,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1532,Z2398,Z3614⟩,⟨(R Z627 u69 69),Z1752,Z2653,Z3828⟩,⟨(R Z894 u81 81),(R u71 Z1999 71),(R Z2883 u64 64),Z3976⟩,⟨(R (R (R Z1344 u19 19) u25 25) u59 59),(R u107 Z2256 107),(R (R Z3311 u124 124) u127 127),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4074 u91 91) u124 124),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1391,Z2330,Z3380⟩,⟨⟨Z463,Z4163,Z463,Z463⟩,(R Z1610 u64 64),(R Z2461 u64 64),Z3690⟩,⟨(R u70 Z679 70),Z1852,(R u53 Z2703 53),Z3875⟩,⟨(R u70 Z1095 70),(R Z2063 u100 100),Z2910,Z4000⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4093,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R (R Z1479 u85 85) u89 89) u125 125),Z2354,Z3456⟩,⟨Z538,Z1634,Z2486,Z3754⟩,⟨(R u71 Z729 71),(R u6 Z1924 6),Z2793,(R Z3910 u91 91)⟩,⟨(R (R Z1186 u22 22) u23 23),(R Z2143 u58 58),Z3178,(R Z4018 u29 29)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R Z4112 u100 100) u127 127),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1514,Z2374,Z3574⟩,⟨Z577,(R (R Z1716 u2 2) u33 33),(R Z2593 u122 122),Z3787⟩,⟨Z777,(R u7 Z1967 7),(R u53 Z2818 53),Z3948⟩,⟨(R (R Z1292 u25 25) u58 58),Z2234,Z3227,(R Z4036 u100 100)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4140,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1541,Z2410,Z3620⟩,⟨(R u6 Z644 6),(R (R Z1795 u100 100) u115 115),Z2657,Z3835⟩,⟨Z951,Z2011,Z2888,Z3981⟩,⟨Z1375,Z2277,Z3320,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4078 u29 29) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1395,Z2334,Z3386⟩,⟨⟨Z472,(R Z4167 u127 127),Z472,Z472⟩,Z1615,Z2467,Z3703⟩,⟨(R u7 Z700 7),Z1880,(R u53 Z2755 53),Z3880⟩,⟨(R u70 Z1102 70),Z2118,(R (R (R Z3073 u58 58) u59 59) u64 64),(R Z4004 u115 115)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4098,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1494,Z2359,Z3473⟩,⟨Z553,Z1638,(R (R (R Z2563 u18 18) u49 49) u58 58),Z3759⟩,⟨Z739,(R u70 Z1938 70),(R Z2800 u117 117),Z3918⟩,⟨Z1193,(R (R Z2164 u105 105) u122 122),(R Z3183 u58 58),Z4023⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4117 u115 115),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1519,Z2381,Z3598⟩,⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z1727,(R (R Z2619 u19 19) u59 59),Z3795⟩,⟨Z786,(R u7 Z1974 7),(R (R (R Z2854 u115 115) u117 117) u127 127),(R Z3956 u100 100)⟩,⟨Z1307,Z2238,(R (R Z3234 u59 59) u64 64),Z4041⟩⟩,⟨⟨⟨Z437,Z4145,Z437,Z437⟩,(R (R Z1558 u23 23) u29 29),(R u107 Z2419 107),Z3642⟩,⟨(R u6 Z651 6),Z1804,Z2661,Z3854⟩,⟨(R Z977 u18 18),Z2022,Z2896,(R Z3985 u91 91)⟩,⟨Z1379,Z2289,Z3335,(R Z4060 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4065 u91 91) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1384,Z2311,Z3352⟩,⟨⟨Z450,Z4151,Z450,Z450⟩,(R Z1584 u127 127),Z2440,Z3656⟩,⟨(R u70 Z667 70),Z1811,Z2666,Z3862⟩,⟨Z997,Z2034,Z2902,Z3990⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R Z4084 u29 29) u115 115),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R (R Z1423 u91 91) u124 124),Z2341,Z3425⟩,⟨(R u107 Z507 107),Z1621,Z2474,Z3712⟩,⟨(R u71 Z714 71),(R u6 Z1912 6),Z2764,Z3885⟩,⟨(R u71 Z1153 71),Z2128,(R u57 Z3106 57),Z4011⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4104 u100 100),(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R Z1506 u22 22) u29 29),Z2365,Z3550⟩,⟨Z564,(R (R Z1687 u105 105) u113 113),Z2580,Z3776⟩,⟨Z752,(R u70 Z1947 70),Z2806,Z3932⟩,⟨Z1202,(R Z2169 u122 122),Z3204,(R Z4029 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4132,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1526,Z2390,Z3610⟩,⟨Z619,Z1744,Z2650,Z3823⟩,⟨Z886,(R u71 Z1993 71),Z2869,(R Z3968 u115 115)⟩,⟨(R (R Z1319 u89 89) u122 122),Z2243,Z3305,(R Z4047 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4070 u91 91),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1388,(R (R Z2327 u105 105) u125 125),Z3375⟩,⟨⟨Z457,(R Z4156 u115 115),Z457,Z457⟩,Z1590,(R Z2458 u64 64),Z3671⟩,⟨(R u70 Z674 70),Z1822,(R (R (R Z2694 u100 100) u115 115) u124 124),Z3868⟩,⟨Z1001,Z2051,Z2907,Z3994⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z4089 u29 29) u127 127),(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R (R Z1476 u85 85) u89 89) u125 125),Z2346,Z3436⟩,⟨Z529,Z1627,Z2483,Z3737⟩,⟨(R u71 Z723 71),(R u6 Z1920 6),Z2790,Z3904⟩,⟨Z1163,(R Z2140 u58 58),(R u57 Z3117 57),Z4015⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4109 u100 100),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1511,Z2369,Z3568⟩,⟨Z574,Z1707,(R (R Z2589 u113 113) u122 122),Z3783⟩,⟨Z763,Z1952,Z2812,Z3942⟩,⟨Z1212,(R u123 (R u107 Z2216 107) 123),(R Z3208 u125 125),(R Z4033 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4137 u124 124),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1533,(R Z2404 u43 43),Z3615⟩,⟨(R Z628 u69 69),(R (R (R Z1768 u3 3) u33 33) u43 43),Z2654,Z3829⟩,⟨(R Z896 u81 81),(R u71 Z2000 71),(R Z2884 u64 64),(R Z3978 u127 127)⟩,⟨(R (R Z1345 u25 25) u59 59),Z2262,(R (R Z3312 u124 124) u127 127),(R Z4051 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4075 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1392,Z2331,Z3382⟩,⟨⟨Z466,(R Z4164 u127 127),Z466,Z466⟩,(R Z1612 u64 64),Z2463,Z3696⟩,⟨Z682,(R u53 Z1860 53),(R u53 (R Z2721 u49 49) 53),Z3876⟩,⟨(R u70 Z1097 70),(R u57 Z2070 57),Z2911,Z4001⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4094,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R (R Z1480 u85 85) u89 89) u125 125),Z2356,Z3469⟩,⟨Z550,Z1635,Z2487,Z3756⟩,⟨(R u71 Z730 71),(R u6 Z1925 6),Z2794,(R Z3912 u29 29)⟩,⟨(R (R Z1187 u22 22) u23 23),Z2154,(R (R Z3179 u58 58) u64 64),Z4019⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4114,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1516,Z2377,Z3575⟩,⟨Z578,(R (R Z1718 u2 2) u33 33),(R (R Z2615 u49 49) u59 59),Z3789⟩,⟨Z778,(R u7 Z1968 7),(R u53 Z2820 53),(R Z3950 u91 91)⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),Z2235,Z3231,Z4037⟩⟩,⟨⟨⟨Z421,(R Z4141 u115 115),Z421,Z421⟩,Z1544,Z2412,Z3632⟩,⟨(R u6 Z647 6),Z1800,Z2658,Z3837⟩,⟨(R (R Z973 u18 18) u19 19),Z2016,Z2889,Z3982⟩,⟨Z1376,Z2278,Z3328,Z4056⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z4079 u29 29),Z141,Z141⟩,Z1412,Z2335,Z3388⟩,⟨Z474,Z1617,Z2469,Z3706⟩,⟨(R u7 Z701 7),Z1883,(R u53 Z2756 53),Z3881⟩,⟨(R u70 Z1103 70),Z2121,(R (R (R Z3074 u58 58) u59 59) u64 64),Z4007⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4099 u124 124),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1497,Z2360,Z3512⟩,⟨Z554,Z1639,(R (R Z2564 u18 18) u49 49),Z3760⟩,⟨Z745,(R u70 Z1940 70),(R Z2801 u117 117),Z3922⟩,⟨Z1194,(R Z2165 u105 105),(R (R Z3184 u58 58) u64 64),Z4024⟩⟩,⟨⟨⟨Z315,Z4119,Z315,Z315⟩,Z1520,Z2382,Z3599⟩,⟨Z612,Z1736,(R (R (R Z2620 u19 19) u49 49) u59 59),Z3801⟩,⟨Z787,(R u7 Z1976 7),(R (R Z2856 u117 117) u127 127),Z3958⟩,⟨Z1309,Z2239,(R Z3235 u64 64),(R Z4042 u115 115)⟩⟩,⟨⟨⟨Z440,(R Z4146 u127 127),Z440,Z440⟩,Z1562,(R u107 Z2421 107),Z3645⟩,⟨(R u6 Z653 6),Z1805,Z2662,Z3858⟩,⟨Z981,Z2023,Z2897,(R Z3986 u91 91)⟩,⟨Z1380,Z2297,Z3337,Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z4066 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1385,(R (R Z2323 u105 105) u125 125),Z3353⟩,⟨⟨Z451,(R Z4152 u127 127),Z451,Z451⟩,(R (R Z1585 u91 91) u127 127),Z2446,Z3661⟩,⟨(R u70 Z668 70),Z1812,Z2667,Z3863⟩,⟨Z998,Z2035,Z2903,(R Z3991 u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4086 u29 29),(R Z189 u100 100),(R Z189 u100 100)⟩,(R (R Z1425 u91 91) u124 124),Z2342,Z3427⟩,⟨(R Z521 u91 91),Z1622,Z2475,Z3713⟩,⟨(R u71 Z717 71),(R u6 Z1914 6),Z2765,Z3886⟩,⟨(R u71 Z1155 71),Z2130,(R u57 (R u53 Z3110 53) 57),Z4012⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R Z4105 u100 100),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1508,Z2366,Z3563⟩,⟨Z565,Z1693,Z2583,Z3778⟩,⟨Z755,(R u70 Z1949 70),(R u53 Z2807 53),(R Z3934 u124 124)⟩,⟨Z1204,(R u123 (R u107 Z2202 107) 123),(R (R Z3205 u122 122) u125 125),Z4030⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4133,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1528,Z2392,Z3611⟩,⟨Z622,(R Z1745 u100 100),Z2651,Z3826⟩,⟨Z889,(R u71 Z1994 71),(R Z2880 u64 64),Z3972⟩,⟨(R (R Z1320 u89 89) u122 122),(R u107 Z2250 107),Z3306,(R Z4048 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4071 u91 91) u115 115),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1389,(R (R Z2328 u105 105) u125 125),Z3376⟩,⟨⟨Z459,(R (R Z4157 u115 115) u127 127),Z459,Z459⟩,Z1595,(R Z2459 u64 64),Z3675⟩,⟨(R u70 Z676 70),Z1824,(R (R (R Z2697 u100 100) u115 115) u124 124),Z3873⟩,⟨Z1002,(R Z2059 u100 100),Z2908,Z3998⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4090 u100 100),(R u6 Z262 6),(R u6 Z262 6)⟩,(R (R Z1477 u89 89) u125 125),Z2348,Z3437⟩,⟨Z532,Z1629,Z2484,Z3746⟩,⟨(R u71 Z726 71),(R u6 Z1921 6),Z2791,Z3906⟩,⟨Z1181,(R Z2141 u58 58),(R u57 (R u53 Z3122 53) 57),Z4016⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z4110 u100 100) u124 124),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1512,Z2371,Z3570⟩,⟨Z575,Z1710,(R (R Z2591 u113 113) u122 122),Z3784⟩,⟨Z771,Z1958,Z2814,Z3944⟩,⟨Z1269,(R u107 (R Z2218 u105 105) 107),(R (R Z3209 u122 122) u125 125),(R Z4034 u29 29)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4138,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1534,(R Z2408 u43 43),Z3616⟩,⟨Z633,(R (R (R Z1772 u3 3) u33 33) u43 43),Z2655,Z3830⟩,⟨(R (R (R Z948 u81 81) u91 91) u115 115),(R u71 Z2004 71),(R Z2885 u64 64),Z3979⟩,⟨(R (R (R Z1346 u19 19) u25 25) u59 59),(R (R Z2275 u100 100) u124 124),(R (R Z3313 u124 124) u127 127),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4076 u91 91) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1393,Z2332,Z3384⟩,⟨⟨Z468,(R Z4165 u124 124),Z468,Z468⟩,(R Z1613 u64 64),Z2464,Z3699⟩,⟨(R u7 Z694 7),(R u53 Z1866 53),Z2753,Z3877⟩,⟨(R u70 Z1099 70),(R (R (R Z2086 u9 9) u33 33) u43 43),(R u57 Z2924 57),Z4002⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4095,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1481,Z2357,Z3470⟩,⟨Z551,Z1636,Z2541,Z3757⟩,⟨(R u71 Z732 71),Z1926,Z2796,Z3914⟩,⟨Z1190,Z2158,(R (R Z3180 u58 58) u64 64),(R Z4020 u100 100)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4115,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1517,Z2379,Z3577⟩,⟨Z579,Z1724,(R (R (R Z2616 u19 19) u49 49) u59 59),Z3791⟩,⟨Z781,(R u7 Z1971 7),Z2823,(R Z3952 u29 29)⟩,⟨(R (R (R Z1294 u18 18) u25 25) u58 58),Z2236,(R (R Z3232 u59 59) u64 64),Z4039⟩⟩,⟨⟨⟨Z433,Z4143,Z433,Z433⟩,Z1553,(R u107 Z2413 107),Z3633⟩,⟨(R u6 Z648 6),Z1801,Z2659,Z3839⟩,⟨(R (R Z975 u18 18) u19 19),Z2017,Z2891,Z3983⟩,⟨Z1377,Z2281,Z3331,(R Z4057 u115 115)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z4081 u29 29),Z161,Z161⟩,Z1413,Z2337,Z3390⟩,⟨Z480,Z1618,Z2470,Z3707⟩,⟨(R u7 Z703 7),Z1889,(R u53 Z2758 53),Z3882⟩,⟨(R Z1105 u85 85),Z2122,(R (R (R Z3075 u58 58) u59 59) u64 64),Z4008⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4100,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1500,Z2361,Z3515⟩,⟨Z555,(R u65 Z1670 65),(R (R (R Z2565 u18 18) u49 49) u58 58),Z3762⟩,⟨Z746,(R u70 Z1941 70),(R Z2802 u117 117),Z3924⟩,⟨Z1196,(R (R Z2166 u105 105) u122 122),Z3198,Z4025⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4120 u124 124),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1522,Z2384,Z3602⟩,⟨Z613,(R Z1741 u100 100),Z2647,Z3803⟩,⟨Z789,(R u7 Z1977 7),(R (R (R Z2858 u115 115) u117 117) u127 127),Z3962⟩,⟨Z1312,Z2240,(R (R Z3236 u59 59) u64 64),Z4044⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u9 9),(R Z4147 u115 115),(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1563,(R Z2432 u127 127),Z3651⟩,⟨Z656,Z1806,Z2663,Z3859⟩,⟨Z990,Z2025,Z2898,(R Z3987 u29 29)⟩,⟨Z1381,Z2299,Z3339,(R Z4062 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460512 ok2460512)
