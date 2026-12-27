import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178773) (lf 286725) (lf 286725)) (node (lf 57727649128485) (lf 105565196386356) (lf 57727649128485) (lf 57727649128485)) (lf 13356277955) (lf 53332689952801)) (node (node (lf 1187977) (lf 3547567) (lf 1187977) (lf 1187977)) (node (lf 11879702699) (lf 128657222615126) (lf 11879702699) (lf 11879702699)) (lf 58829174300739) (lf 136905372803241)) (node (node (lf 101715631349897) (lf 3285391) (lf 101715631349897) (lf 101715631349897)) (lf 35737953542169) (lf 114912858317001) (lf 7449960527)) (node (node (lf 35736342732825) (lf 15704342535) (lf 35736342732825) (lf 35736342732825)) (lf 106115557138589) (lf 136904298930329) (lf 1007675))) (node (node (node (lf 1122437) (lf 3440925) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 14631223386) (lf 1400875) (lf 1400875)) (lf 125907840311491) (lf 827491)) (node (node (lf 29138736029715) (lf 3178833) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416605737) (lf 131956697071716) (lf 35737416605737) (lf 35737416605737)) (lf 1053962173398221003) (lf 109412288167125515646877738)) (node (node (lf 102815008792731) (lf 3219847) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184565) (lf 5839151123) (lf 111225898279995991999184976)) (node (node (lf 2617548835) (lf 13422960712) (lf 2617548835) (lf 2617548835)) (lf 4228341791) (lf 122060489179290) (lf 1720442135247568958))) (node (node (node (lf 110512261243017) (lf 3375401) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167022243) (lf 16644522042) (lf 129205167022243) (lf 129205167022243)) (lf 5839118407) (lf 107598678076773038304034852)) (node (node (lf 117110136348821) (lf 3391835) (lf 117110136348821) (lf 117110136348821)) (lf 8855301943827497320592) (lf 1679557) (lf 13429720636300764741676)) (node (node (lf 10805813403) (lf 1490949) (lf 10805813403) (lf 10805813403)) (lf 94905178124558541550665754) (lf 14295802005) (lf 8892402629997261095088)) (node (node (lf 55528894308389) (lf 2064401) (lf 55528894308389) (lf 55528894308389)) (lf 35738356162593) (lf 16980287645) (lf 1157561459784024256))) (node (node (node (lf 647215) (lf 3506485) (lf 647215) (lf 647215)) (node (lf 15906218155) (lf 125357748158536) (lf 15906218155) (lf 15906218155)) (lf 128107668906183) (lf 7047258153)) (node (node (lf 100615985488019) (lf 3359079) (lf 100615985488019) (lf 100615985488019)) (lf 93091568007182266614972436) (lf 16040730831) (lf 139104127590605)) (node (node (lf 4228112407) (lf 16107217008) (lf 4228112407) (lf 4228112407)) (lf 33539064504365) (lf 53332287332425) (lf 7852564533)) (node (node (lf 8412526037914533249156) (lf 16912678936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 141300197630113) (lf 52232909938719) (lf 3211529)))) (node (node (node (node (lf 1204359) (lf 3162391) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678565896) (lf 119858847760436) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1613893) (lf 12987084341976450596896)) (node (node (lf 1204243) (lf 3227973) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 123159932829786) (lf 11745452199) (lf 11745452199)) (lf 12175328513094859710530) (lf 1117024664621449384)) (node (node (lf 7969822186296669536392) (lf 3457393) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719541) (lf 123709085556937) (lf 909391)) (node (node (lf 87045020344130017658339344) (lf 2064391) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139100905971885) (lf 1794139) (lf 17249050861))) (node (node (node (lf 73735) (lf 3211553) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 16107618416) (lf 58827831877675) (lf 58827831877675)) (lf 125908377215173) (lf 876643)) (node (node (lf 46732801155093) (lf 3375445) (lf 46732801155093) (lf 46732801155093)) (node (lf 91880723694654925561987088) (lf 16644915306) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5167996997) (lf 1071986469458493610)) (node (node (lf 120409073901723) (lf 3408255) (lf 120409073901723) (lf 120409073901723)) (lf 106115288604825) (lf 48933972369477) (lf 132507192107185)) (node (node (lf 3422904355) (lf 14630469649) (lf 3422904355) (lf 3422904355)) (lf 106115691405471) (lf 15101288605) (lf 8657838145))) (node (node (node (lf 368645) (lf 3162411) (lf 368645) (lf 368645)) (node (lf 1053944579064422562) (lf 117660629778496) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 118211393167559) (lf 129757943210148)) (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 5436465227) (lf 132507057873101)) (node (node (lf 10805813397) (lf 12885991488) (lf 10805813397) (lf 10805813397)) (lf 105016045559979) (lf 12617996333166656897094) (lf 1007733)) (node (node (lf 95119098552483) (lf 12215058456) (lf 95119098552483) (lf 95119098552483)) (lf 96718788228421268019740704) (lf 1135026967093543068) (lf 3219847))) (node (node (node (lf 1695889) (lf 3391803) (lf 1695889) (lf 1695889)) (node (lf 12684992677) (lf 16913072200) (lf 12684992677) (lf 12684992677)) (lf 128107668906181) (lf 62129454227529)) (node (node (lf 84628054252200188107210772) (lf 3506535) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103366442524836) (lf 14966972615) (lf 8855504637150434525356)) (node (node (lf 10805829787) (lf 1187975) (lf 10805829787) (lf 10805829787)) (lf 11658617006051033448476) (lf 119311441764505) (lf 1761463)) (node (node (lf 3154452519) (lf 105564391079976) (lf 3154452519) (lf 3154452519)) (lf 9445602264933595480224) (lf 105784551419033653416149022) (lf 3178765)))) (node (node (node (node (lf 1597587) (lf 3408153) (lf 1597587) (lf 1597587)) (node (lf 97318121808009) (lf 131953475846196) (lf 97318121808009) (lf 97318121808009)) (lf 55531042054213) (lf 17248821471)) (node (node (lf 3422740499) (lf 3342663) (lf 3422740499) (lf 3422740499)) (node (lf 16040452263) (lf 16644784218) (lf 16040452263) (lf 16040452263)) (lf 129206375243971) (lf 1925227)) (node (node (lf 32437673631771) (lf 3391859) (lf 32437673631771) (lf 32437673631771)) (lf 106115288719529) (lf 8855446076609906966672) (lf 131957436268750)) (node (node (lf 123705863938201) (lf 11275477032) (lf 123705863938201) (lf 123705863938201)) (lf 9298023808194401697948) (lf 12765696389844703002698) (lf 140754468831420))) (node (node (node (lf 1122439) (lf 3522851) (lf 1122439) (lf 1122439)) (node (lf 10994520702001000833058) (lf 109963645616186) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8412670172895966150788) (lf 7181459491)) (node (node (lf 86321931657363) (lf 3490133) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751783081) (lf 2064632) (lf 106114751783081) (lf 106114751783081)) (lf 7315497029) (lf 62129722712165)) (node (node (lf 981886983952629915) (lf 3539327) (lf 981886983952629915) (lf 981886983952629915)) (lf 7084382990303170461848) (lf 12544308436063486623812) (lf 132507057856689)) (node (node (lf 11476967587) (lf 15301640209) (lf 11476967587) (lf 11476967587)) (lf 105015911309471) (lf 16980336845) (lf 141304224751809))) (node (node (node (lf 9887797121271134814212) (lf 3309867) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3288703013) (lf 128655746220096) (lf 3288703013) (lf 3288703013)) (lf 1646665) (lf 7449894983)) (node (node (lf 10256524826167014998022) (lf 3440993) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 31339638579237) (lf 5302214727) (lf 130307900350637)) (node (node (lf 1286293) (lf 14362001413) (lf 1286293) (lf 1286293)) (lf 104466222637210) (lf 12617996332616565440534) (lf 1007715)) (node (node (lf 125905692565667) (lf 116558433779736) (lf 125905692565667) (lf 125905692565667)) (lf 141300197744825) (lf 6510338139) (lf 3326211))) (node (node (node (lf 1433759) (lf 3277117) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 125358553464916) (lf 1433647) (lf 1433647)) (lf 8560262142083443769540) (lf 13282160193960214593576)) (node (node (lf 84122774184073) (lf 3391851) (lf 84122774184073) (lf 84122774184073)) (lf 846777897163456660) (lf 1712209) (lf 1957999)) (node (node (lf 12819095707) (lf 1491079) (lf 12819095707) (lf 12819095707)) (lf 106115557187741) (lf 119311441666201) (lf 17249018041)) (node (node (lf 100616656707747) (lf 123156577386536) (lf 100616656707747) (lf 100616656707747)) (lf 4765294659) (lf 122610245099727) (lf 3293453)))) (node (node (node (node (lf 73733) (lf 3162395) (lf 73733) (lf 73733)) (node (lf 8560081976655523119240) (lf 12886392896) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 112713432342723) (lf 15101272225)) (node (node (lf 10403094675) (lf 3195211) (lf 10403094675) (lf 10403094675)) (node (lf 26941189365801) (lf 131956428636256) (lf 26941189365801) (lf 26941189365801)) (lf 129207314800843) (lf 59930565173291)) (node (node (lf 50031738707987) (lf 3539315) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297257) (lf 5704933443) (lf 1974385)) (node (node (lf 8264866511433774596240) (lf 12482723857) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4362592315) (lf 104576584825607806998102042) (lf 1720445434587889726))) (node (node (node (lf 1122313) (lf 3162407) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 123157785346106) (lf 102815948431523) (lf 102815948431523)) (lf 5302198343) (lf 107598678076773038304280612)) (node (node (lf 117110136283283) (lf 3424599) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607917) (lf 15906480331) (lf 59930565189677)) (node (node (lf 2214830101) (lf 10201636888) (lf 2214830101) (lf 2214830101)) (lf 33539064487979) (lf 12544308434414017740820) (lf 132506789224625)) (node (node (lf 29139809902627) (lf 16107044881) (lf 29139809902627) (lf 29139809902627)) (lf 864796144030826654) (lf 15101239453) (lf 141303956250849))) (node (node (node (lf 918828892453732484) (lf 3375413) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 90673421238059478307651620) (lf 116561655005256) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 99135754527527676485877828) (lf 1612349146315407398)) (node (node (lf 118207768879251) (lf 3391845) (lf 118207768879251) (lf 118207768879251)) (lf 31339638464533) (lf 7449862223) (lf 132507057823949)) (node (node (lf 4228128799) (lf 15301640197) (lf 4228128799) (lf 4228128799)) (lf 1548349) (lf 48934106603593) (lf 811059)) (node (node (lf 125906229469349) (lf 125354526933016) (lf 125906229469349) (lf 125906229469349)) (lf 141300197728441) (lf 53332690001951) (lf 3514795))) (node (node (node (lf 139273) (lf 3375425) (lf 139273) (lf 139273)) (node (lf 4228243499) (lf 16913170516) (lf 4228243499) (lf 4228243499)) (lf 8560262142083443769480) (lf 136904835899593)) (node (node (lf 101715631349909) (lf 3178861) (lf 101715631349909) (lf 101715631349909)) (lf 12819292311) (lf 62128917192781) (lf 7584210991)) (node (node (lf 1318945) (lf 14362001415) (lf 1318945) (lf 1318945)) (lf 139100906021045) (lf 119311307448473) (lf 141303956054201)) (node (node (lf 819750800968704134) (lf 16644374568) (lf 819750800968704134) (lf 819750800968704134)) (lf 5570617411) (lf 1008928926708908190) (lf 3244303))))) (node (node (node (node (node (lf 286739) (lf 3227925) (lf 286739) (lf 286739)) (node (lf 57728185999397) (lf 109963242962996) (lf 57728185999397) (lf 57728185999397)) (lf 13624713411) (lf 12987084341976450662480)) (node (node (lf 1319057) (lf 3391811) (lf 1319057) (lf 1319057)) (node (lf 11879702695) (lf 131955757547606) (lf 11879702695) (lf 11879702695)) (lf 58829979639883) (lf 132506789159081)) (node (node (lf 6789122479188201341064) (lf 3375473) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638497305) (lf 123709085573321) (lf 7449960495)) (node (node (lf 53328528777241) (lf 16107044871) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472885) (lf 136903761928345) (lf 8255266907))) (node (node (node (lf 1220741) (lf 3522845) (lf 1220741) (lf 1220741)) (node (lf 32438747504683) (lf 15033876576) (lf 32438747504683) (lf 32438747504683)) (lf 125908377182403) (lf 7181475939)) (node (node (lf 46732801122323) (lf 3211601) (lf 46732801122323) (lf 46732801122323)) (node (lf 62125695672361) (lf 16644866148) (lf 62125695672361) (lf 62125695672361)) (lf 1053962173263995074) (lf 109412288176132714901618730)) (node (node (lf 102814874558611) (lf 3416479) (lf 102814874558611) (lf 102814874558611)) (lf 101716973658265) (lf 6107586627) (lf 111225898279995991999184944)) (node (node (lf 2885984291) (lf 14228267092) (lf 2885984291) (lf 2885984291)) (lf 11732417495893935505438) (lf 15101288661) (lf 2105473))) (node (node (node (lf 6198790635083801870468) (lf 3408169) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 837765199746654370) (lf 16912957498) (lf 837765199746654370) (lf 837765199746654370)) (lf 98530627489893313900199942) (lf 130307766132933)) (node (node (lf 7822122132367603810436) (lf 3440987) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8855301943827497287824) (lf 15906480325) (lf 13429734148748914294828)) (node (node (lf 10537361557) (lf 1491077) (lf 10537361557) (lf 10537361557)) (lf 94905178124558541550600218) (lf 118761551593620) (lf 9445818464107209818288)) (node (node (lf 55528894341157) (lf 2064529) (lf 55528894341157) (lf 55528894341157)) (lf 96718788228421268288241712) (lf 1135030266031145164) (lf 3162371))) (node (node (node (lf 9961593105864873607174) (lf 3522869) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686309) (lf 128656283091016) (lf 11879686309) (lf 11879686309)) (lf 119311039013061) (lf 7584161865)) (node (node (lf 7896026205551489900678) (lf 3408231) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 93091568025196665124454420) (lf 13893198023) (lf 139104127590573)) (node (node (lf 6375596055) (lf 2031621) (lf 6375596055) (lf 6375596055)) (lf 33539064504349) (lf 53332287332377) (lf 7852433461)) (node (node (lf 8412526040113556504708) (lf 98967321215016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7121298999747529801888) (lf 6376087583) (lf 3227913)))) (node (node (node (node (lf 1335431) (lf 3211543) (lf 1335431) (lf 1335431)) (node (lf 97318121824421) (lf 123157382692916) (lf 97318121824421) (lf 97318121824421)) (lf 46734412128323) (lf 106390194929471083827036192)) (node (node (lf 1543675923) (lf 3342661) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 125358956118106) (lf 12819226795) (lf 12819226795)) (lf 12175328519692063703115) (lf 1080992018976014504)) (node (node (lf 7969822190145161576584) (lf 3482023) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107974313) (lf 132505178579145) (lf 909359)) (node (node (lf 87046200935750735069642768) (lf 2064519) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100905971869) (lf 52232909905995) (lf 141304224653501))) (node (node (node (lf 188423) (lf 3277089) (lf 188423) (lf 188423)) (node (lf 58827026554915) (lf 2031798) (lf 58827026554915) (lf 58827026554915)) (lf 125908377247941) (lf 811075)) (node (node (lf 46732801187861) (lf 3391829) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494582086001678942224) (lf 16913350762) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7315497035) (lf 129758144315562)) (node (node (lf 120409073868947) (lf 3441023) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184553) (lf 48933972369429) (lf 141303419363561)) (node (node (lf 6644129827) (lf 14630920282) (lf 6644129827) (lf 6644129827)) (lf 106115691372719) (lf 14698586317) (lf 70926084087873))) (node (node (node (lf 368669) (lf 3195179) (lf 368669) (lf 368669)) (node (lf 1417261) (lf 119859653066816) (lf 1417261) (lf 1417261)) (lf 118211393151171) (lf 127558718357668)) (node (node (lf 47830433718291) (lf 3342687) (lf 47830433718291) (lf 47830433718291)) (lf 3959840803) (lf 5436465223) (lf 132507057873069)) (node (node (lf 12684894365) (lf 13422362629) (lf 12684894365) (lf 12684894365)) (lf 105016045559963) (lf 12617996333166656897046) (lf 958563)) (node (node (lf 99517145063587) (lf 102264782405656) (lf 99517145063587) (lf 99517145063587)) (lf 96718788228420168508112928) (lf 1135030265628426396) (lf 3227907))) (node (node (node (lf 1302663) (lf 3440955) (lf 1302663) (lf 1302663)) (node (lf 15906218149) (lf 117661971955796) (lf 15906218149) (lf 15906218149)) (lf 128106595131529) (lf 62129454227497)) (node (node (lf 84628054252196339615170568) (lf 3539303) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 103366442524820) (lf 16040714439) (lf 9298240007368015970476)) (node (node (lf 12819112095) (lf 11274616839) (lf 12819112095) (lf 12819112095)) (lf 11658630518499183001628) (lf 123709622509769) (lf 16644751542)) (node (node (lf 3154436131) (lf 109962437656616) (lf 3154436131) (lf 3154436131)) (lf 9445602264933327044768) (lf 123710025195735) (lf 3195149)))) (node (node (node (node (lf 1597603) (lf 3424537) (lf 1597603) (lf 1597603)) (node (lf 128104984289445) (lf 16644472884) (lf 128104984289445) (lf 128104984289445)) (lf 55531042086981) (lf 15101321377)) (node (node (lf 3422773267) (lf 3375433) (lf 3422773267) (lf 3422773267)) (node (lf 16040583343) (lf 16913219674) (lf 16040583343) (lf 16040583343)) (lf 129207314784459) (lf 61030211084363)) (node (node (lf 50029859676187) (lf 3424627) (lf 50029859676187) (lf 50029859676187)) (lf 106115288719513) (lf 8855446076609772716176) (lf 131957436268718)) (node (node (lf 123708011454621) (lf 12080021521) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808194401632412) (lf 12765696389844703002650) (lf 8657952863))) (node (node (node (lf 1237127) (lf 3178789) (lf 1237127) (lf 1237127)) (node (lf 10994736874783114616866) (lf 116560715481146) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8412670172896167501956) (lf 1876069)) (node (node (lf 99516071190675) (lf 3539285) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849705) (lf 14027432139) (lf 62129722712141)) (node (node (lf 1286173) (lf 1089543) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 12544182333624451366932) (lf 132507057660081)) (node (node (lf 11476983971) (lf 15302008932) (lf 11476983971) (lf 11476983971)) (lf 864796144299327662) (lf 16980336797) (lf 141304224686305))) (node (node (node (lf 1417373) (lf 3457325) (lf 1417373) (lf 1417373)) (node (lf 7315267629) (lf 131954281152576) (lf 7315267629) (lf 7315267629)) (lf 44535120453701) (lf 1612349146718289990)) (node (node (lf 10256777031044682629126) (lf 3490145) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 31339638579221) (lf 7449731147) (lf 139104127639757)) (node (node (lf 1548445) (lf 14362386518) (lf 1548445) (lf 1548445)) (lf 855787295844155546) (lf 999917878962077846) (lf 1007699)) (node (node (lf 125906229436579) (lf 117657945423896) (lf 125906229436579) (lf 125906229436579)) (lf 141300197744817) (lf 53332690034719) (lf 3350935))) (node (node (node (lf 1695903) (lf 3309885) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 128657088397396) (lf 3288719403) (lf 3288719403)) (lf 7969930299079227113608) (lf 136905372803301)) (node (node (lf 119307280507029) (lf 3441003) (lf 119307280507029) (lf 119307280507029)) (lf 105015777091735) (lf 62128917192783) (lf 7584211051)) (node (node (lf 14966579355) (lf 12482723847) (lf 14966579355) (lf 14966579355)) (lf 139101174472891) (lf 136903762043033) (lf 16712016057)) (node (node (lf 100617059377319) (lf 125355600674856) (lf 100617059377319) (lf 100617059377319)) (lf 5033730115) (lf 122610245099679) (lf 3326221)))) (node (node (node (node (lf 172037) (lf 3195163) (lf 172037) (lf 172037)) (node (lf 8560118005452542083208) (lf 13423263816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111478853827) (lf 15101206689)) (node (node (lf 10403111059) (lf 3244363) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622121) (lf 16644833376) (lf 35737416622121) (lf 35737416622121)) (lf 129207314768067) (lf 59930564976683)) (node (node (lf 10404224882845128286226) (lf 3252619) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297241) (lf 5704933395) (lf 62129856716849)) (node (node (lf 8265006124671624773776) (lf 12885426193) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 4362592303) (lf 14967070923) (lf 1720445434587758654))) (node (node (node (lf 40134926082057) (lf 3211559) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204227498147) (lf 125356808634426) (lf 129204227498147) (lf 129204227498147)) (lf 5839069255) (lf 107598382910851810972958756)) (node (node (lf 99516339658901) (lf 3473751) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607913) (lf 14027432133) (lf 62129722662989)) (node (node (lf 4093911069) (lf 11274616837) (lf 4093911069) (lf 4093911069)) (lf 34638576115755) (lf 12544308436063486509076) (lf 141303419117745)) (node (node (lf 55528894275619) (lf 16107315312) (lf 55528894275619) (lf 55528894275619)) (lf 860289795624386718) (lf 16980385997) (lf 141303956250817))) (node (node (node (lf 253969) (lf 3391797) (lf 253969) (lf 253969)) (node (lf 11879686315) (lf 117661166649416) (lf 11879686315) (lf 11879686315)) (lf 99135754527523827993837576) (lf 1908841)) (node (node (lf 100615985504407) (lf 3424613) (lf 100615985504407) (lf 100615985504407)) (lf 93089501971846011145191444) (lf 14027448523) (lf 132507057823917)) (node (node (lf 6375612447) (lf 15301910628) (lf 6375612447) (lf 6375612447)) (lf 35738222026805) (lf 48934106603545) (lf 679987)) (node (node (lf 125906229502117) (lf 128653061865496) (lf 125906229502117) (lf 125906229502117)) (lf 106115557105825) (lf 6510338127) (lf 3547567))) (node (node (node (lf 270353) (lf 3408193) (lf 270353) (lf 270353)) (node (lf 7449468971) (lf 119861129461846) (lf 7449468971) (lf 7449468971)) (lf 8560262142083443753096) (lf 136904835899561)) (node (node (lf 119307817394325) (lf 3195245) (lf 119307817394325) (lf 119307817394325)) (lf 855785096552431766) (lf 62128917192777) (lf 7584211023)) (node (node (lf 35736342749209) (lf 14630469639) (lf 35736342749209) (lf 35736342749209)) (lf 139100906021037) (lf 136903762026649) (lf 1153058409375531192)) (node (node (lf 819750800901554310) (lf 16912810024) (lf 819750800901554310) (lf 819750800901554310)) (lf 6644359235) (lf 1008928926440472734) (lf 3260687))))) (node (node (node (node (node (lf 548899) (lf 3277077) (lf 548899) (lf 548899)) (node (lf 89464347826474012186542088) (lf 116560312827956) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13624729795) (lf 12986944728738332016672)) (node (node (lf 1450129) (lf 3178821) (lf 1450129) (lf 1450129)) (node (lf 12819243183) (lf 16644751446) (lf 12819243183) (lf 12819243183)) (lf 58829979607107) (lf 136904835670185)) (node (node (lf 7969714099905612644488) (lf 3408241) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953443865) (lf 132505178595529) (lf 7449960527)) (node (node (lf 53330676293661) (lf 2031623) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472877) (lf 9150593986187843240136) (lf 8255266875))) (node (node (node (lf 1351813) (lf 3522847) (lf 1351813) (lf 1351813)) (node (lf 58827026571307) (lf 15302312036) (lf 58827026571307) (lf 58827026571307)) (lf 117111747322053) (lf 6778806339)) (node (node (lf 29139004497941) (lf 3244369) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446957) (lf 16913301604) (lf 62126769446957) (lf 62126769446957)) (lf 1679437) (lf 130857723322570)) (node (node (lf 120409073885339) (lf 3359103) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280873) (lf 6107586579) (lf 111225898279995991998988336)) (node (node (lf 2886000675) (lf 14362001425) (lf 2886000675) (lf 2886000675)) (lf 106115691405495) (lf 15101288653) (lf 8657969249))) (node (node (node (lf 7379454313395251101828) (lf 3424553) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053937981860438178) (lf 109964048269376) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 113812943986883) (lf 128108474179749)) (node (node (lf 7822230220957683957892) (lf 3490139) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959857203) (lf 1941709) (lf 132507057873125)) (node (node (lf 12684861595) (lf 12482723845) (lf 12684861595) (lf 12684861595)) (lf 94905178115550791936065562) (lf 1761367) (lf 9445818464106941382832)) (node (node (lf 88253503491431971867082756) (lf 92369177608216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 96718788228421268288241696) (lf 1008926177527169180) (lf 3187075))) (node (node (node (lf 1302673) (lf 3211577) (lf 1302673) (lf 1302673)) (node (lf 12685025453) (lf 131954818023496) (lf 12685025453) (lf 12685025453)) (lf 128107132035269) (lf 7584161833)) (node (node (lf 7896026205551422750854) (lf 3424615) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 93091568025198314593222676) (lf 14966972619) (lf 9298240007368016167116)) (node (node (lf 6375858207) (lf 2031749) (lf 6375858207) (lf 6375858207)) (lf 35738221977645) (lf 48933972287513) (lf 2040023)) (node (node (lf 1368103) (lf 12215189544) (lf 1368103) (lf 1368103)) (lf 9445602264933595545776) (lf 6376054863) (lf 3293449)))) (node (node (node (node (lf 1597575) (lf 3227927) (lf 1597575) (lf 1597575)) (node (lf 128104447402149) (lf 125356405981236) (lf 128104447402149) (lf 128104447402149)) (lf 55531042021443) (lf 12987084341976047943712)) (node (node (lf 1812111379) (lf 3211591) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 128657491050586) (lf 16040452267) (lf 16040452267)) (lf 113813212455107) (lf 1117020815994978472)) (node (node (lf 7969822190145161560200) (lf 3506545) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107974297) (lf 132506252353737) (lf 132507192090831)) (node (node (lf 106113677910169) (lf 10201735192) (lf 106113677910169) (lf 106113677910169)) (lf 7084401006900703232156) (lf 52232909840411) (lf 17249050813))) (node (node (node (lf 319495) (lf 3391779) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 2064566) (lf 58827831894059) (lf 58827831894059)) (lf 7822338331541218279556) (lf 811043)) (node (node (lf 83417800140907063963435012) (lf 3424597) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318524526761) (lf 16644964464) (lf 97318524526761) (lf 97318524526761)) (lf 5436448837) (lf 130857655943338)) (node (node (lf 837756402579759250) (lf 3473791) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184537) (lf 46734814781461) (lf 132507192074417)) (node (node (lf 87650737709102135901454371) (lf 15033171985) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691372703) (lf 16980336853) (lf 141304224751857))) (node (node (node (lf 630813) (lf 3244331) (lf 630813) (lf 630813)) (node (lf 3288703019) (lf 123158187999296) (lf 3288703019) (lf 3288703019)) (lf 927851487757353094) (lf 129757741613220)) (node (node (lf 47830836387863) (lf 3375457) (lf 47830836387863) (lf 47830836387863)) (lf 3959840787) (lf 6376005711) (lf 139104127639781)) (node (node (lf 1319069) (lf 13422862408) (lf 1319069) (lf 1319069)) (lf 105015911211163) (lf 12617969311018801217558) (lf 958547)) (node (node (lf 125905424130211) (lf 105563317338136) (lf 125905424130211) (lf 125905424130211)) (lf 106115691421881) (lf 1826911) (lf 3260675))) (node (node (node (lf 1433735) (lf 3506491) (lf 1433735) (lf 1433735)) (node (lf 15906349229) (lf 119860995244116) (lf 15906349229) (lf 15906349229)) (lf 128107668971721) (lf 57731139051561)) (node (node (lf 84628054252200188107194376) (lf 3309929) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 101167217803412) (lf 16040845519) (lf 9298226494919463764140)) (node (node (lf 14966595743) (lf 12080021511) (lf 14966595743) (lf 14966595743)) (lf 106115557187765) (lf 136904298930391) (lf 17249018089)) (node (node (lf 10846892702916925472774) (lf 116559507521576) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 9445602263833815416992) (lf 123710025195727) (lf 3244301)))) (node (node (node (node (lf 873787397950718084) (lf 3490073) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6789194545579406164104) (lf 16912908340) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97926090784102505085681668) (lf 15101272273)) (node (node (lf 5570256915) (lf 3424585) (lf 5570256915) (lf 5570256915)) (node (lf 8781505959783715651750) (lf 125359358771296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416439491) (lf 61030211084331)) (node (node (lf 50031738724379) (lf 3473779) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184567) (lf 5839167571) (lf 131957436039342)) (node (node (lf 123708011454617) (lf 1490961) (lf 123708011454617) (lf 123708011454617)) (lf 1564735) (lf 12765696389844702937114) (lf 7449862207))) (node (node (node (lf 1368199) (lf 3227941) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 117660227125306) (lf 102816082665643) (lf 102816082665643)) (lf 1630279) (lf 59930162274341)) (node (node (lf 117108257235091) (lf 3359063) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766697) (lf 13758980293) (lf 62129722712109)) (node (node (lf 2214830107) (lf 1089553) (lf 2214830107) (lf 2214830107)) (lf 34638710399019) (lf 12544308436063486623764) (lf 141303419314385)) (node (node (lf 93469629776035) (lf 15704342545) (lf 93469629776035) (lf 93469629776035)) (lf 864796144299327646) (lf 15101239501) (lf 141304224686273))) (node (node (node (lf 1679517) (lf 3522861) (lf 1679517) (lf 1679517)) (node (lf 7315234853) (lf 16644571200) (lf 7315234853) (lf 7315234853)) (lf 48933166964805) (lf 1612349146718289958)) (node (node (lf 87421443301523) (lf 3514795) (lf 87421443301523) (lf 87421443301523)) (lf 33538661834789) (lf 6375989319) (lf 139104127639725)) (node (node (lf 2214846491) (lf 14630821978) (lf 2214846491) (lf 2214846491)) (lf 103366643761306) (lf 1777753) (lf 1007667)) (node (node (lf 99517413531813) (lf 119856968712216) (lf 99517413531813) (lf 99517413531813)) (lf 141300197744801) (lf 53332690001999) (lf 3449251))) (node (node (node (lf 1695919) (lf 3309887) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 131955623329876) (lf 3288719399) (lf 3288719399)) (lf 8560226109437932765320) (lf 132506789388489)) (node (node (lf 101715094462601) (lf 3457387) (lf 101715094462601) (lf 101715094462601)) (lf 12819308727) (lf 53331750395977) (lf 7584211051)) (node (node (lf 12819095703) (lf 12885426183) (lf 12819095703) (lf 12819095703)) (lf 103916399665325) (lf 136904298930389) (lf 16711884985)) (node (node (lf 783718705347707014) (lf 128654135607336) (lf 783718705347707014) (lf 783718705347707014)) (lf 6644342851) (lf 1008928926708973774) (lf 3162383)))) (node (node (node (node (lf 303109) (lf 3244315) (lf 303109) (lf 303109)) (node (lf 8560118009301034123400) (lf 14228570196) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907571876035) (lf 17248821409)) (node (node (lf 84672462880915) (lf 3260747) (lf 84672462880915) (lf 84672462880915)) (node (lf 62125695688745) (lf 16913268832) (lf 62125695688745) (lf 62125695688745)) (lf 981897982156300482) (lf 109412288176133265261609034)) (node (node (lf 10404368998033204142098) (lf 3449251) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288703145) (lf 6107619411) (lf 62129722695729)) (node (node (lf 8265006124671624741008) (lf 12886089792) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 4362592287) (lf 14967070875) (lf 14093889000143992897598))) (node (node (node (lf 79791760533807327459983364) (lf 3227943) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167038635) (lf 128655343566906) (lf 129205167038635) (lf 129205167038635)) (lf 5302181955) (lf 107598678058756990325784612)) (node (node (lf 117108525703317) (lf 3490135) (lf 117108525703317) (lf 117108525703317)) (lf 7084346957107568115856) (lf 1712333) (lf 62129722662957)) (node (node (lf 4093878293) (lf 11275378728) (lf 4093878293) (lf 4093878293)) (lf 32439015923739) (lf 14564368581) (lf 9445818464107210014928)) (node (node (lf 29140078370853) (lf 2031633) (lf 29140078370853) (lf 29140078370853)) (lf 1581121) (lf 16980385949) (lf 141303956119745))) (node (node (node (lf 253959) (lf 3424565) (lf 253959) (lf 253959)) (node (lf 11611234469) (lf 119860189937736) (lf 11611234469) (lf 11611234469)) (lf 99135754527527676485861384) (lf 7584161893)) (node (node (lf 118208171548823) (lf 3457381) (lf 118208171548823) (lf 118208171548823)) (lf 93091568025198314593337380) (lf 14027448519) (lf 139104396091597)) (node (node (lf 2080595991) (lf 15704563818) (lf 2080595991) (lf 2080595991)) (lf 35738222026797) (lf 53332287348809) (lf 13651140117477859147826)) (node (node (lf 6641602578041397330052) (lf 131951596797976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 141300197728417) (lf 6510338079) (lf 3383707))) (node (node (node (lf 401425) (lf 3440961) (lf 401425) (lf 401425)) (node (lf 4228243495) (lf 123159664394326) (lf 4228243495) (lf 4228243495)) (lf 1663051) (lf 128108474212521)) (node (node (lf 101715094446217) (lf 3309933) (lf 101715094446217) (lf 101715094446217)) (lf 1515577) (lf 101553310987325458780586000) (lf 7584210991)) (node (node (lf 53328528793625) (lf 15033171975) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021021) (lf 136904298930377) (lf 1007723)) (node (node (lf 1384489) (lf 12215287860) (lf 1384489) (lf 1384489)) (lf 6644392003) (lf 1004422578034032798) (lf 3293455))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3326229) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89464347826477860678582280) (lf 117659824472116) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 111063963566275) (lf 12987084341976450662432)) (node (node (lf 1712273) (lf 3195205) (lf 1712273) (lf 1712273)) (node (lf 16040468655) (lf 16913186902) (lf 16040468655) (lf 16040468655)) (lf 12175256455500821782594) (lf 1117024664621449416)) (node (node (lf 7969822190145161576596) (lf 3441009) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1405158271937216536) (lf 132506252353743) (lf 7449960495)) (node (node (lf 53330676293657) (lf 2031751) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472861) (lf 8265118743802991411352) (lf 8255135803))) (node (node (node (lf 1613957) (lf 3178785) (lf 1613957) (lf 1613957)) (node (lf 32438613270563) (lf 15704965226) (lf 32438613270563) (lf 32438613270563)) (lf 125907840344261) (lf 6778806307)) (node (node (lf 46731190542357) (lf 3342673) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446953) (lf 131957099724906) (lf 62126769446953) (lf 62126769446953)) (lf 5436448843) (lf 130857723322538)) (node (node (lf 102815008776339) (lf 3383707) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280857) (lf 1744981) (lf 111225898279995991730552880)) (node (node (lf 3422871587) (lf 14362484822) (lf 3422871587) (lf 3422871587)) (lf 106115691405487) (lf 16980386011) (lf 8657969217))) (node (node (node (lf 630801) (lf 3457321) (lf 630801) (lf 630801)) (node (lf 1053944579064430763) (lf 116561118134336) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 118210990497987) (lf 129757943210180)) (node (node (lf 7822230220957885309060) (lf 3539291) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3557187619) (lf 1695823) (lf 139104396091627)) (node (node (lf 1286299) (lf 12885426181) (lf 1286299) (lf 1286299)) (lf 94905178124557991190806554) (lf 52232641470535) (lf 9445818463007429755056)) (node (node (lf 88255274378863047984037892) (lf 98966247473176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 96718788228421268288176160) (lf 1135030266031145116) (lf 3195139))) (node (node (node (lf 1433745) (lf 3359035) (lf 1433745) (lf 1433745)) (node (lf 15906250925) (lf 16644636744) (lf 15906250925) (lf 15906250925)) (lf 114912455598217) (lf 7047028777)) (node (node (lf 1253401) (lf 3457383) (lf 1253401) (lf 1253401)) (lf 103915996881045) (lf 16040714443) (lf 9298240007368016167084)) (node (node (lf 86441664369572614550798358) (lf 2064517) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738221977629) (lf 53332287234073) (lf 2039991)) (node (node (lf 2751782947) (lf 102265856147496) (lf 2751782947) (lf 2751782947)) (lf 9445602264933595545760) (lf 6376054815) (lf 3326217)))) (node (node (node (node (lf 1335443) (lf 3277079) (lf 1335443) (lf 1335443)) (node (lf 101716168335497) (lf 128654940913716) (lf 101716168335497) (lf 101716168335497)) (lf 46734412161093) (lf 15101321425)) (node (node (lf 1812127763) (lf 3227975) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 131956025983066) (lf 12819226791) (lf 12819226791)) (lf 129206509478091) (lf 1117024664621220008)) (node (node (lf 1269787) (lf 3359091) (lf 1269787) (lf 1269787)) (lf 136901614297269) (lf 8265082710607389065360) (lf 132507192090799)) (node (node (lf 106113677893785) (lf 11274616849) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808194401697964) (lf 50033349713947) (lf 16980484285))) (node (node (node (lf 581639) (lf 3457315) (lf 581639) (lf 581639)) (node (lf 58827831861283) (lf 105565599039546) (lf 58827831861283) (lf 58827831861283)) (lf 8412634141899923931268) (lf 7181459523)) (node (node (lf 83418980732527781374738436) (lf 3473749) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751783085) (lf 16913399920) (lf 106114751783085) (lf 106114751783085)) (lf 7315529805) (lf 1941613)) (node (node (lf 981871590655615122) (lf 3506559) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614182553) (lf 48933972254741) (lf 141303419347177)) (node (node (lf 11208532131) (lf 15033573472) (lf 11208532131) (lf 11208532131)) (lf 105015911309487) (lf 14698586269) (lf 141304224751841))) (node (node (node (lf 630829) (lf 3260715) (lf 630829) (lf 630829)) (node (lf 7315234859) (lf 125357211287616) (lf 7315234859) (lf 7315234859)) (lf 963883583311200390) (lf 1062977070777794724)) (node (node (lf 47830836371475) (lf 3408225) (lf 47830836371475) (lf 47830836371475)) (lf 1482805) (lf 7449747535) (lf 130307900350669)) (node (node (lf 12684861589) (lf 14228168788) (lf 12684861589) (lf 12684861589)) (lf 104466222637226) (lf 12617996333166656798742) (lf 958515)) (node (node (lf 99517413499043) (lf 109961363914776) (lf 99517413499043) (lf 99517413499043)) (lf 106115691389105) (lf 53332690034775) (lf 3293443))) (node (node (node (lf 1695879) (lf 3522875) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488486564) (lf 123159530176596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311039013001) (lf 62129453998121)) (node (node (lf 88520954929301) (lf 3359083) (lf 88520954929301) (lf 88520954929301)) (lf 103366241058964) (lf 8781650092566125297862) (lf 9298240007367613317292)) (node (node (lf 10671579287) (lf 1490951) (lf 10671579287) (lf 10671579287)) (lf 106115557187757) (lf 136903762043081) (lf 17249018073)) (node (node (lf 96218610196643) (lf 117659019165736) (lf 96218610196643) (lf 96218610196643)) (lf 1597507) (lf 123710025195679) (lf 3260685)))) (node (node (node (node (lf 1089541) (lf 3522841) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034123428) (lf 12483739706) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 97926681079912863791333380) (lf 17248821465)) (node (node (lf 10134659219) (lf 3162443) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 128657893703776) (lf 1450033) (lf 1450033)) (lf 129206509461699) (lf 59930565173323)) (node (node (lf 50031738740763) (lf 3506547) (lf 50031738740763) (lf 50031738740763)) (lf 101717107875993) (lf 6107603027) (lf 131407344681134)) (node (node (lf 7084274890716363292816) (lf 1491089) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356244511) (lf 12765696388194831515674) (lf 1720445434587889758))) (node (node (node (lf 1630343) (lf 3326245) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 119859250413626) (lf 129204361732267) (lf 129204361732267)) (lf 4899528771) (lf 107598678076773038304280644)) (node (node (lf 99516339626131) (lf 3408215) (lf 99516339626131) (lf 99516339626131)) (lf 132503030833321) (lf 1679563) (lf 59930565189709)) (node (node (lf 1946378261) (lf 1187973) (lf 1946378261) (lf 1946378261)) (lf 34638710399003) (lf 102762974708232082422267924) (lf 141303419314353)) (node (node (lf 1351717) (lf 15704662122) (lf 1351717) (lf 1351717)) (lf 864796144299262110) (lf 16980386005) (lf 141304224555201))) (node (node (node (lf 1679533) (lf 3178801) (lf 1679533) (lf 1679533)) (node (lf 7315365933) (lf 16913006656) (lf 7315365933) (lf 7315365933)) (lf 48933703852103) (lf 1612345847780524070)) (node (node (lf 100615582834835) (lf 3375461) (lf 100615582834835) (lf 100615582834835)) (lf 33538661834773) (lf 7449731143) (lf 139104396091621)) (node (node (lf 2214846487) (lf 15033475168) (lf 2214846487) (lf 2214846487)) (lf 104466155389082) (lf 53332287348821) (lf 811091)) (node (node (lf 125905692598437) (lf 123155503644696) (lf 125905692598437) (lf 125905692598437)) (lf 106115557171377) (lf 6510338135) (lf 3482023))) (node (node (node (lf 927837191354318982) (lf 3350935) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3154468903) (lf 16644735060) (lf 3154468903) (lf 3154468903)) (lf 8560262138234951729288) (lf 132506789388457)) (node (node (lf 88520954912905) (lf 3506539) (lf 88520954912905) (lf 88520954912905)) (lf 105015642742935) (lf 62127843418185) (lf 925807)) (node (node (lf 14966841503) (lf 13422362631) (lf 14966841503) (lf 14966841503)) (lf 103916399665309) (lf 136903762026697) (lf 141303956185273)) (node (node (lf 819747502366670982) (lf 131952670539816) (lf 819747502366670982) (lf 819747502366670982)) (lf 5033746499) (lf 1008928926708973726) (lf 3211535)))) (node (node (node (node (lf 565253) (lf 3277083) (lf 565253) (lf 565253)) (node (lf 8560118009301034107016) (lf 14362787926) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 117111747289283) (lf 9445746397715736690848)) (node (node (lf 1220629) (lf 3342667) (lf 1220629) (lf 1220629)) (node (lf 62126769446959) (lf 128658162139236) (lf 62126769446959) (lf 62126769446959)) (lf 1053955576194228418) (lf 109412288176133265261609002)) (node (node (lf 10404369013426501148690) (lf 3187075) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115288703129) (lf 5839151171) (lf 62129722499121)) (node (node (lf 8265006124671490523280) (lf 13422362641) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 4228341807) (lf 14698504347) (lf 1720445433782452286))) (node (node (node (lf 79791760605864921497911300) (lf 3309863) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129205167055019) (lf 131953878499386) (lf 129205167055019) (lf 129205167055019)) (lf 5839052867) (lf 107598678076771388835266596)) (node (node (lf 117110136316053) (lf 3359067) (lf 117110136316053) (lf 117110136316053)) (lf 8855234388183685070992) (lf 15906513101) (lf 13429734148749316948012)) (node (node (lf 10478020867438799962132) (lf 12080021509) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 94905178124558541550665770) (lf 14564368533) (lf 9445818464107210014896)) (node (node (lf 55528357437477) (lf 2031761) (lf 55528357437477) (lf 55528357437477)) (lf 35738356228129) (lf 16980287693) (lf 141303419248833))) (node (node (node (lf 385055) (lf 3473717) (lf 385055) (lf 385055)) (node (lf 12684992683) (lf 123158724870216) (lf 12684992683) (lf 12684992683)) (lf 128106595147973) (lf 7047258185)) (node (node (lf 118209782161559) (lf 3506533) (lf 118209782161559) (lf 118209782161559)) (lf 93091568025198314593337364) (lf 14966989007) (lf 139104396091565)) (node (node (lf 6375596059) (lf 16107044869) (lf 6375596059) (lf 6375596059)) (lf 35738222026781) (lf 53332287348761) (lf 7852564565)) (node (node (lf 8412490009117514285188) (lf 16644243480) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197695665) (lf 6376087639) (lf 3178761))) (node (node (node (lf 663569) (lf 3522881) (lf 663569) (lf 663569)) (node (lf 7449600047) (lf 125358687682646) (lf 7449600047) (lf 7449600047)) (lf 58829979623499) (lf 136905372803273)) (node (node (lf 119309428007061) (lf 3342701) (lf 119309428007061) (lf 119309428007061)) (lf 35737953542185) (lf 101553901283135817486237712) (lf 909419)) (node (node (lf 53330676293663) (lf 15301640199) (lf 53330676293663) (lf 53330676293663)) (lf 106115557138605) (lf 123709622395033) (lf 1007707)) (node (node (lf 26940786663461) (lf 102266661453876) (lf 26940786663461) (lf 26940786663461)) (lf 97322144410151951708749891) (lf 1843297) (lf 3326223))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30b62f3879a9857301c3cc4c2993e22a6451c82a707320f0a613c5c10b7e0162612c5bb0b7a0162611c5d50c16132c2a44c2180aa015c1c64c1f8aae2ee260ec0270c952e463108b90922324443ae41cd839a1922599c0351665306e5198a31147228dc5ddc5610a2e2eea60cc6730c9d305e1628a16982b1d8c3b08a70982707046098bd28feb247c3fa4c13960e0b72608c403093d2d5e3298b570c6d2f063ae8bc10a91303e03180d10ff624044074c0d858a0b72605c53111ba18f2604c65d0c6d2bf62bb8afc915b247445648db923a236a409c91d1025301e603892c97a318843308bd0912b247444a4c0791ce194a602c77d0f31300e19483e2980315243298bb591ce22ea1f5c08501060e545da83ea97ff021c04286f10e861b1c37f89b697fb15745e14bfb93861e5a57ec679010e020457e4909921624225fcc4fb08b12fde3b687909617127435548b191622c2c16f4bf587321e625f7c6b117dd2fce37b843b16b21e5a5f8c3590f212fbe31186388ff31fe40314ba1974226fa5f6cb350c0d2fae30688d391aa234a5d7c01102562eba5f4c8b511992b060038ac1104d2f9e37b879697cb1c84492c92517c7249c4814be18106020406f831b02152f7e3798bdd8c52194a5edc10f0b252f661ac86af0f212f5604f8bd497af02e41774bd58812150a5e9c76103822baa5e8c1c10c792ede3be8bb6979f1abc31b4bcd95e222a25e5c5631793061c3034bc781520b825e2c561178713ec301406580ca1d944df49c39256239648e88e480d31d7c0e082dd160e2bb2032c06900ca270a5e0c8b712462442568c515087610442a48ad10a61270e2fd85fd0b4e270a5dfc76317312ef61538722977710442984bb98a2a14c25dbc6f50f2d2d3631186b10dea1e945a68638976b0c544cb4bb38a2a14d25d8c17d0c152ebe24f85a0962b0e6458a4bad8eca269a43fc931078a1f6e3ed887e97571bfc3294067810a020c033806507d62ea63b383ba974f1bfc32a4ba586120fb25d1c6230d6e104c31b4ba18ece265a3e3c9210f8d2e7e0c287eb8fd6018a5cec43b09f61c844818abf924e2afa5cdc6a30d3e12ac24340a5814a0b7a423c0a9108d1fa63f48050973314545cbc0a90a692b2e58886368f8b1f145654b95887615225c9c0a905bd2e46208863711ba14c25c7c229045e164c2c881150232121423f8ac48f3b1e9c1cc879c912f247c44b4391880612d4218438f8722014c1c74b8d8f6a2e2c2df8b1297171e442e08b2a96270e1c5894b89897e12ec3234b878b762c643c885bd16252e1625b849c9707131402c85bd0dd92e06260842c96ff2a542b68a7e96fb130421848ef91de2df44f5866b14c12df6337866913e52dee0418087134e26bc2b6861e96f3197453f48ef91de2a825bbcb6f16eb1b8c5674b738c96256a5b8cb6f0dbe2b3a5b7c791070a2b3a477ca650cda27da3eec65f0cc227aa2c5c7dd11de243c34e858b0eb92db6194819502152d761c182ea90b72d7442d4b6b829a2caa5b4c2bb07c92d9e3a382870e792d96135805896c707bc10d4b6184d201625afc8d70dee1f7449287a096bb248c4214b5b8bae2cec5accaf90a9122e648e88b8916b249c45a4b5795e2235a5aac17902152d4e0ec86770c912d4621d8652969f202448f8826899f133426747ff8a820bba3e9c0630fa61ffa5a6cb450f2d2d2e28e85cf0b251f563ea8532915722ac49188ce96931c243cb4b478db20162422c91d10892d1658288d69687235c31e483d803e007441e4b418852191a59fc6dd0e8d2cae36e8b2a967b1bdc320c6210ca518ee31d874b0c812cee2eb879a967325043b38962966f1e5c59acb0511992cce14780768fab22b430687d511a12b0e5618924966310d43294b2f965a21ea267c4cf0f2d2cb6491885a91b3248c46c4b2b8dbe016240ac8d51029196637f86589033247c40c453b8f3613643cc45338a661d3429d481b9242206a594c37306a12c9e2468406964b152426b879696470e0c18483e696430de41a84b1f803e006c423c5150a6d1f5e3eb8846963b1d7442c8927121d2c6e2f884990b412c663718058962f2c1442c4af7803e006c57b4b158ba21e6a431c7db10c52c4e1c280588fb31f644584b118a6e237646e890b115d2c3e1708b0d91622c2e46a88609613248c4554b0795a6217a582c92712492c0e0ec82e8960310e4329483d8c4218f2172c91b10790b6e16d874f05c9219e3ee886695ff19d457ec42908f52bee366879095f322e448e892a911f246c4474af78a2e14da57ac3830f212bce40f884f9202213a578c92711c12bbe260805895db1d7c208863c95d7188431c4ae986fe0162573c27304612b961f984a9090e105c571c897123e2212570c64b0c92130c36d805895bf188c358869e95bb249c4774adb8c461a8a56cc23506a5239e48588e6957b2af40034ad7869a168256ac09f0a692b4e3eb88dc95a32b0c45a4acf8b6216cc02c4ac38fba22a23fbc00703862b0a25cc6a70d5a09b425c80588fd71fdc3e4c0510f921faa566c6f30ca92b2e3e180069593126c3554ac781562b160038ac380a21f0c48f87e89583247c3e14abf91c2194a369c6d50da6016224ac445092a101a55ec0630f8e24843fb4abb8fee018a55cc4030d492ade18b810a956b2a8c32e8aac956729dc54285571535) (q (ReplayFast.packedGroup 6 0xbf418989df01520b845868bb29907189431385930c0e023409b80a90f8a045c413818899032c5c162851703821e6c3cb83a1073e31e41818c7f11a2233c45688b9105a220429a85490c4a189c2c9808d09ae2af263fc5170c06181c26787ef1056062409a81390b2614d445688c298f31e6c63f88d1119e21744408c79181931fe3cd839f07420b143018607099e05e455d83e711320d645898c0d094a216443788250b2218943118488962f0e644898b170f3531f640d8aba98f714742a54c79866e164a489c35b1225317e3c0877f146d31363c08b28983b307454485df14f930762e885d714f5304e26f84e908f10516120814482fb258c54d8985137a2ab44ef86070c06060c0be8ba789f213cc3f54b9181820e0417546e78dce0164215864c8d5b090462f86a689cb01d427286ad1222090a5c3c4e9089d2cf63148ba69653285c1da879a95a328a45db8a2693171bcc34e49878c4618da4b8c025183925a627687150bef01c42fd45f58bee01cc2fa496780de01ac2fd49378e561cbc35249279536277c2b38a669247106c23949218de62a5a040c66b154501160408044923f25944df8058923b05442a1491980ca16ac48c4917801e245a48dca9b150a157c4ef490f8362243a48cc59b0b5e244402c49178172245617682eb04d2077a489c2c505fe070416e49118d4a0984356490f84ba0772485c1bf15d524063308c1291f71d7c5c848d58f6e2e1a464c55915a1231632e8b3c802b250c00a48c192ce230245fc965117d21de1d28b2883c724dc43b4031804200c2042c02503c501de1408084808b008402240438042010a01ec079007900fe03c803e807b00a401e403f805200fa006c00d00ed002e00580768013002403b401592e20052460c98b002922fe4c3801490ef25a400a406d80da0052035c06b002900de01b8014806b00d400a403180620052037c06f002900ce019801480a321dc028400790ee001a41bc877106d1f9e43b87e6900f21dc40340639192018a3e7c8c90f9d1f9646487e48fdf24043f747d192021f423e6c9010f992276480889c8f97246c3e54835923620d2406c91b1019200e48d88028fc7246c3f148bd924223ea44cc9211131212e490884a9093247c4244839923e20e2404c91f101120b648e882c9107248c48843ff92460ffa3fec9230ff9220649188c090d3248c4344825924e2092437c927117d096644082588ff722043fd41679102059a09fc881027d2156440886e902f220440b485391aa2312418c8d5117920864858820835b242c0d6475d92321d72417c9170eb920b6489875c904b243c3ae4823922a1d721ffc88307fd096642a82589043214c12c41ad905e06b23fec82d03591fee41881ac82cf20940b3413f904604fa3f9c821027d018e3fe80628fdf1fec03140518fe601423f6c7ed00a11f463f78050800f1f4400347cf8f9e001a3e6c7cd000d1f2e3e580069893131402c4b8f8f0a2e3a5a6c77d169901a6336806898271d846094c0b8ebe302a5abc62116ad2e4632f8b9096d7020c5b54ad18ebe2b425b8c7b516e1071e00e81c68f3b1e043ce46598c521962621c32f189930d632e8c3497c30cbc6214bd38cc22f4a5d1c75f17450aae03e82aa831301ec0c4418b80f6062a057c01b015d0aa603e82a8838b00740e240d38056034a068c02b01a107b601681ec888700bc2214417803e105a572c01f15c9105600f841489fb01fc27e403d803200f227fc07f09fd00fe00c803e815b006c05641e384ba078a5c0c7b1189d02160428c788ae715cc5f04b7d804e2e02289c02716f9113e01b844e889b00dc226404580620112288c0870a25143e043850e8187021c28840238046030a062c02301890afe04282be857b021415e42c3810a0b0a0cbc083032d0676041819c808700c4021419f8106067a573c24d15cd0666041819881c700cc07141f9806a07e2072c03301c910b6013842c818f008c06342c1810a0b020cdc083033507de01a81f683f700d40fd41f5806a07d2218c027086110be013842e8867009c21941df804a077a0f0c02503c1077601281dc987b020c61e4c11804631223e1c4b518210e460138390838f1884315862d000e071c3e1891f106531e612d82c098ef061c18083c498eb01040854c7389321aaa638c50108e530ce61983a5143931be492879898db13b426f874498d71cfc270874691eb242c47a4c69960a1e5a633c0410219217648e885c91e3248c4784c65883a101a631c6cf0d4a12d43234c6182e60d42619cc3314ed2dae5b5879098bf1b24365805898bb08f41a747f58fea018a62dc26104893166260864c97bb10ec5ee4c578bba1e6a3f8c05111921fc262ac5df0a3a1522629c7570c6d30ce1958c33129e268c53c83730f220f941f38267098a053402c47c78f8e001a444c91b1111314611f834e910f228c4908886989f0dcc3c84c4d8d0a312e2c1877a989302640a180c483c706c40f14c478082040a622c9250e45310e02085830215310612e834e987f1bfc3cb4be3886a2f8a61ec169028206625f1c4f108e523863908be311c130ee24b8406987314745364c37884e191a0a2c357069e051425c4b4780c61fd43ef46e78db62d1a372c6e500ae1b9a61ac6210dee1952619c7b114f130c63358bbc985f1e641dac39914310ece1da80710765) (ReplayFast.packedGroup 6 0x2fca4f4caf90f2d268633c86730a3a268454c8bf314bd268628e82c50cf219cc31989a10a922ce44f449a1916e20c4584892f0f361e5c1cc86f713422e5c53a49e98a3a00bc21d8a5914ca1bdc3cb892b125e22b441688d302ad268641888b5125e23343cd879719020e841cf86f714ea260c63f408b8272329c0458c8893231f6c498408b8116327a49dc6790876280a0d5c43b1801022e60e878106660b1404589f1151229f428e81ab149a0e641ad82ff0f3624ac498885d0fb6303461481b7195506ae4d7895715ee324454b408b983a022c64a85550aba157c0d589551356297421486790c96191c48e86e116c906ae16285270f02147449d893d07320d6c59d892b125224c442e882d10d21f6c19f83410356045408c89910ef60bf41e182df04e609340578805109e18a411949918ce619e453289eb12d70a9c17f83c2927b1d9c50c493b992226846498679065a1dea045cc1d192a1e040458c8687f724ac494893110ba21a43ed82df068231dc1e28135011a055408e80af10062072045c2c50a3a022c49d896b127a27a41cc835b167624ac4948931117220b443487db0a92152c19f834118ee0fec0d5811702321f3440780d0927b24f44c88af713ea324631486ff15fb220c19bc9290f2d022e28e82c50a4e0cdc1cc82ff06b62cec49589291262217445c882d10d21f6c60682df0a92152c1a08c77003a06e4045802f07f60454652433795fa18a419b4afd8a3a324449588b90a9210d421d8afd148a294421486790d9a191a57ec9a10aee2bf421486790ef611dc19680429343298c4a689a115ed3246648879a866f14741628bc11106209441788b7119e24a442c88530a961e6c3cb8337036e1bfc65586f7154e294c4dd896115ed32ae36b86730c91329e5588a13150a27e460e8caf0f0232ac54d8a9112621f6c6568869165a0b142938963130a329c1cc82ff06b631dc16f8341067e30341e181150232068c0de829b015e200442487c50c5e08ca653ca550c52329a659c423080d32ae3c08caa995f0b143c08cad110614745484139827232a664c8aa2904318a454f4139866604e44108ab1150a284c60e8781195232bc5484cb187420e7c3f54caf858a14744418cad925232ae3cd839914aa26fc4b28ca7176e2e345564ca9983a1e044fc8b1714aa188c653c965137e2bdc5544821983a32544108c86994b02bc3e6880490432084644c7671459208664f851d058a1e043b384d30f021e6c3cb86ff191106fe0df835d054208a44104ca38ece0eca64dc1191589324e4ed898d12722bda26bc8030fd90cde0b08c81005e0e7c3cb84d70fde20ac2c98607022a0cda648c76719130ed46448a26866f0cdc0c48303181932264a1899715ed320603f807b0c152bde2e085bf02b31b4c5898790827305641ca813892e722046508592927f234c2a4815782ae180a485c417000e222a0abc3fb0a6a14c40518453095a326a09ccc1d02ae1e0449f8ab30f3624ac494892f115a22e44698a9b15222a8c542851d0a92152c53b888115ee14d42c885310c06181c09c808b07ee12a403f802f121618844f1896d858a220a0abcc1d147228cc4a28973147627fc51b8a350aae317c3cd81570a2e24ac58488811172307c5d98593081a02ac0518ca0927f30743c0893f14e229b45358a050f3614744ac493f8f02307449f8a7f14f6281c3cd851712b33224494493f8f02321c28a893f12b225fc54a8a0d0aae0b143cd892b125224bc45688b9105a22044698531176615241fd85910c0612a422980a3193524fe64985151902278c505893f12da264c3cd892b125224bc45688b91102234c2988bb30a92152c2c886070826103409c808b121532063cd82c5169f1454269cc91125505666408c1d169e28e4519894512e6266451d89ff146e28d462f85170aae055c58488810a622ecc2c98591081a02ac0518ca1106222d449788cd0f361e5c303815909a609fc63e811a9943152c310815d1106046c1638c1b8f9620720abca331472155c51b851718be26644b988b7119e24a42a4854b0c06181c3cd87970996055c13f87d30fde229c40f8ca10b26230c4568c1b0a62114420986f709fd32860ab808f026a046a410c6b910412d3e3c08b4f193d242e46c84d10c42220c16587cb11361fb433084890d72242a64fc76713f92d3e5a78c9d8ece28725a7cb4f1931326e20b88850c5a1f1264cc76714492d3e6438b4f192f1d9c4f24b4f969e324c64ac767143d324e2ab8c8e98f3220c4944b4f983a31e45a78c8f8ece288a645c4b70982101a5a7c517058a322c45b88cf0a96180c3038b3902ae323c17f8303169e164c4618c918c4220b25a7c157022a04640c48b4f01a1323e310807f0382145c162882d105e1d7446187d910c6164c2c88bb31226303408a84a701520d84646c1890fa220aa645c51719112246003889098f3070428b8953150e269c4d2897914fa2c5c5248c89119e24a43cd8a1f07420e7c18a8c7f060631e2644c2c51905321e3b38a208c4b0b145848b2d11060b8460686250c4e02ac05183610f8a1fa4642c4130a61320e310888299032acc60e8c5f14ee258c54d89f9130a2a8c5488a4115622a145098517058a2c5c640892b125224bc456882d1102234c6418bb29903290458b8a55058a07044de8985137e25944b18a2b1902))) (q (q (ReplayFast.packedGroup 6 0xd0419f8af3823a2bcc1194cfb8eca2a0a677c6730e7d32361998bff8ece2ca24dbca4f0ce6253637b8a5287d7070400e82c5129a0fac1d08d00929b26cc2b785d7129926ce4ae8c8d13662ffc36689bb0dea26da4aec95b0d9a1b5c4ae86f512c132362d98b7716e22e9e3698aa10dea2a7a4a6c92b117215bc2ab85150a9200bc49d43eb8b1224c43ed892910d224ac677893c80bb294437a8a5280b7325c02d85dd0bb6175c02e8ba70f320e541cf894d07d60b142b78c8d10c2205467c8cfb0add34263118a8099f71e3c567826707ca0fa418a8c7d02f225bc4ca856301520ff407487ef0a36203c0694c8d858a30341708359015231f41f2826719f531f6196831513912e9e49588db10ba30341ac835b0f222e846788d091256217460683590f221abc1ad8ba111b633c42d982c505c233fc66f8139125a242449486610c72188c5d38933126a32325d3c6af16e21b4c5538981136a2e9a02ecc97038201743cc894d07d633d24a6c767185d017664b81c100b6175c2ed85dd00ba341c5d08b771a0915be3c883851742341c567405d9256217466f892910d2236c0de81b9003a0b142c4805d073e0e644ce899b12ea1fe455d8cf10f220d6416f80a319b218bc3e5405d9256217466f88db0382162402e856f133a33c22b7c9310fb60d6c1e283c300f60a9c63e897f0dae260a02ec92b10ba337c4948869037a06e416285890f220d6416f8341067e028c08e881f109e24f449887db125623941e1829b03fe080459e823280b7325c1628797125624a449888db10ba1f6c09c8cff129a016c02e83a119ca15bc60682e106b21e445d086af19e2323449d8d099a0a2ddc683c76512a534163b28a7e991b198431c863b0eae14bc312456f87421e5c6468d0080431abc6828b770dae0084013856e9a0b1abc4ad8b710da62a8454f872303fe2cf2681cba119f9340649887db19ca24f267fc361037a303267ec791070a33ee5678cf98ece250a625c767076925362c48c970f2e24ac494886912621f6c677885d058a04e44a68359181a07046258c8d974233da625c2c512ea24ec5b9c765149125362c48c970f2e24ac494886912621f6c677885d19be0b1409c88db0f222e842d98cf119ee0b84054894d0cb619846258025004e2dca625c65b16562ddc47789d9065a312a4a6c0a90d5e24bc469892b11b6253431d852f08263204646860699ef070467ac76719e728944a18b76929b1abc49788d3125a24246798021004e24cc4ad893b0dae15be4a98961178a1c844a684f10cf215bc23d4cf38d5e2cac5bb897f13622a845d3c7230e420a745d34cf18d5e16cc4a48acf0da62cac3718a5114a6293c31181c10cd618e2677c85d19be0b1409c839906b60f0c60682df06820cfc14d82a10372028c08e881d103e213c119862f0f9633b63b3896e8c5f1464317882c99d702a463b8b2f05bd33a611d86a699cf14542a54ce586b605fc1e24ce38cba27da670c5151059337e162836319bb02ac16f4c7d92621f6c494886912562174162839906b60d0419f82df0786023408e827318f90fee3c0808b07f633545584cdb801a002401a4cd99036212c1198345011a047266bc6d10c99117601d845c99ab16b453b4cd38d7613e439049a3858a0e641ad89a2969b070431d43fb811632242d683fb13d9268e16f8341078631dc1e2808d026a0a6c05788030ff10fee1fd85d70eca29aa4a7c31507c90fee4a789a3058a16245a68a7116ee291c1cc835b05fe0fec3cd4b4d929e268c0e08b17148e2dc453a866b169a29cc0acc5b10b660562668c6d30f21333e42a8930999b19cc37b8a98961f070431243fd860602a45878b9685330ff4494888112622e3c318847f09061a5c3e387c50fd22aec1b081bd05320962414c3fd162e188c31387c7000e20a444f81890c12129c26484889997146428d87c495832b040c44cc989f6159c3014cc781be041a5cbc563172d33163818883198714943e546bf8d7e014447f4cc18466213c4024cbf89f61bd4390445588aa114c3014bd591b22cb431e8bd505c11c0e3178523110506b647382c50c52220c2928523196a195438187f90f9608bc0dc81ac996b07a40f38abc811732d40458cbd8ed228aa27ac4f50c0532ee325864704d607725c4cb890a1d32e64fc896b155932de15383c2996b1d940454b85970a309a657c5250a46045c55e4cad954e13ec5314b858dc61e44134825f0c9a1a9c355842309ce2e120abc82d0b22164c648862b094e132408a8489112e1fa209cc01b003a0b82045c1390116055c653ca2d127f1d9c558493b8aae1454495892f115a22e449f882c82af24ec5428781183a24ec55981569343234c301415794262a4454d82c50c6614740ab87970de232444d08aa882af1474495892f115a22e441688d30a9200bc59c815714ed268636686a50f2212dc4d04c87971e0cfa49dcc1d0f0224ec5358a7b140e29f428b82c5194e321c6488a80994f19cc33c8a8314b6329637b8b37178924ee60e87811276327c6438c1d0f0232941628a6d151a14546484ca5858a321c60e87810a3a3244649c767144d321e36687910c8e13044d0c1530b8924ee339867918fe26845028a0b1276284450185150a922fa45fe4c7f98fe29bc2ac8a5e98ff155c2ae8a58934319e433989a114da29745478b658a2a) (ReplayFast.packedGroup 6 0x26144b189290ed22a1428a88830c4224ea0bec64d121e1aaa0abc90f0c9101864ab8933058a005c4ad89f9156225944df8a9102fa28ac03082ff14aa1ed40ab824b184d01863c08a2b137a2614558852712621f6c49488691256239442e82c519fe055c3da8a5507320d6c67289a306820cfc1e18c0d05be018408a8119037208040ff80af167a33020abc9bd130a258c3e083bd02ae14742b74157925e234c494888112561e04441882b0b26055c316862b0232045c560860882fb2a444fc89310fb624ac42e8781058a005c18180a519fe257452a87b5155a1bdc5158769155a199407389bd130a258c4968909125622e44948a85123614742a58883019618b4315817d0f8a0a743f484f90e4d260649788d3178505f6073892f11a605f24aec39906b631da4adc5ad156113de27b86b30e4120ae08a859288b700ec22d418983121fbc41549578ba22ac42d68a90929f0b141ad8c77068221a443d493392662a6a4a4c84b046524ce4998a2a926b1b3432640a5858a0d8c05240d3858a034a499c01707fa1e043cb879b07322ac452a87b5126924861d0839f1575247e0b685fa92030574047811c91971884330863c90cf002c45f484f8eca287a26bc4d7015d209e214864e902b06e456247d78a42023c2a547d381560b8a3cac2c519be0b7c051811c8e37146c05185348df7179459246518bca2d645a440678bb6019a00bc0170bd3327c509452d8dee28420c5cb750f21022e2eb8ce6802f022c00b8a9d031616b4537418b8f0227c44d6897d0b120ccc3288a4d07320d6c17f8a9b0316244c6068a95036e14b43cc89310fb632ac614452d999a192436686d70a59062e17f835b07321e04162885910c22cb44338b050fb221ec1a0833f0f321e6c1e2815f04f6136409a87f50fa6209c465818b0bd202a42ad8bb28ca31e044d78957058a2ddc54a81c115362dc45b7815915321abc54b866b0c4618e446b88250a2a1d9453e452d92422a6200bc017194d0fee5cb82038a32146c3e3401787f6022c3c0801681a70d6c675405d904a235c31c4017802e27e402e82fd002e0bfc52a80d314560ff42b7879b058a1454269879481a70e544df896504062dba02ec01700ba034c4fc452b80f201f410440d38a4e14ac1ca83a1073e28ac06982278ed22aca069c9bf12ca213c296863b0f2e034c37d8b711559034e427852d0c761e5c4df896516ee1e544de8985058a16243fa891f10be21644308ad30fae1f6440a88d301a6145432840d390ce26f44c28abb10361fd441387f912c60b1449980d300960d8432885190a3604743e5822706891946310882481a71fd445087df0ca2034c4808603009a00f427f80810e360822499c3bd015602a40c48606923f247c51543fd8bae15ba069c0a90ff2203432883fd0306146c06980e8923f26f44df896512c60b1466f8cff181a0b843f48359015212944ef831307ce0f940c7891f04ce2dba295c795109e0b14499852b0f3226fc4b28b71126b1bdc556452b925624a442e82e10a56320a499c84f0a5a2cec2b94901882219b4298875715d914b63ca89bd130a26fc4b28963058a24ac49488db10ba2c3c17087570a5a18fc3578b6e909f07043cac965137e2ddc55146518fea1fa4209853288171464205853080bb005c4fc805d0c77175c2b9ca2b0adf1da4542405d8b1201743cd83eb87322952033c4cf0c05017652a892b10ba33fc66f82c5027224c43ed892910d20e641ad8ce507860d0419f8c0d05be0a6c0d180a3023a2614010c81d103e1f2c427862f0465005e64b801705fe0c0c49e85b30042019c2eb805d1a0e2dc431d8b6e80cf0bf41998067058a325c0108cf719fa26cc02d88d7116a0b642ab85150a92194441242d98eca3252010c30305fa340c01085d700ba33d40e0805b11ae2c143cc83951a0e080e3c78acf04ce0f9202ec997131a15cc4d340218f2e24bc469892d121224ac47288ad11b6340c5d0802119ea016e35785b30cc218e43118cf90da6324a010cba10b66070410182d90042155c5d94017992e016c1f5805d002e175c2b78bad1a0e16cc5b8863b8da633ec37a87651501005e68189b31742005a312c76715a1005e64b8d030c4a1e6c1ca82c50f1e18ec2ab851507fa31f41f383e502f2099c3038acf119e005c4998935161d18ee31d8d070f1e1e6c1ca85b3159e1b4c133894f15a118ee67c8b708c4b1abc2d982c5125624a449788db10ba234c09c82e10cc218e431d87570c4614bc640862512661b4c4c0405d992e016c1f58ba1129217342eb879512b6257435782c50b6601741ad890092b70ccc37882c50f220d6461085b3181a0e3442c8b2d04ca097c433887b0682043c4ad86f1136e294c37a86a714a126de1e182a719f5256e39f87430cfe143c26d85a092932e8464b83eb12b6325c4db892b191901764a48b2b0da601724dbc8db10ba30341ad8cf092b70ccc3c88359181a21645828bfe87d706dc0e083eb13661e441c28ba1159e009c4ad8c190dee25821f5c3eb038232345d085dd136e25764ae8b7512ba16cc5958ba6936f07040db83330f2216cc1c68cef149e26dc3244cef8f2209941ac87950bae07043788d01165a21ec1e18d05054e33bc67d4d018f2209941ac81bd0372070437882c50b12337c16f80a31a0a33bc67d82a70dea1bf41e1887b10d2)) (q (ReplayFast.packedGroup 6 0x2a3c2ef8cfa804f009c644405b88be100421740278f7a173416285ff15e601942c085750ada15f40d688ef004e2dec5bf89d314d6254c0e083030152021c1708a8110be2b4c5864027835a01942be85750b0215543de8781058a179c2f285df004e029418189d9127227444ea81c1010e14545b789db00b6188c4df40a5902a029442f886115a61f6458689d9173229c2052c781058a04e4057892b11b6211458682050106276453880a514c102be16281390dea1e044c68799015e07045868c0d11ae0cd456e8ade815f25fc4d889d914e2298455d80af014a241c27b41ad80ca15b464a86330f7a177c0138767035901963de8781058a1d9c20780648b1719ac586406580ca250c5128625010e19ac51386f50c461ac4586858b11ad205640a85a7151920564aa80868c4b169c510440f8b7a1ef43b38065128623520d6ccf3144103ae02e81ad0c49029601d851501520c0c16288ad10262174416853701d60b840528cff081e0fd406588148c4b2bcc49e82ff135d06b602e894f12c232244d981ad11de26ec312892b11b626ec3b38c93144a2c360e08bee93771ef467c8ba1010d09665868536835b26ec31285a712562394498892d125226ec4d9890910d21e041628767144e1bd412c8665192218a459e894712de286c4a0899514420a6c66281e909ee06b43f68caf07420d8c1a049bb8f7a00965d0802493671ef43c0857d00ca25c43b38a25038219ac4a1808717ce188449588db0c721ac451349718f7a15f4032867912e216f446a4961955e33ec3de89611376021c5538781058a26cc6484af38ece28a202ec05d13f1021e2de808693372d145db405d80ba269c3c082c5133509ee13d89a2937f2b4c4114205805200b44bf81c1040926ae03f807d0e4d26363c0839f0dfa1e62295c6e11631020e29581c11361009e2d389aa804b2bcc3668025004e1932032c065010501764c68781058a253c5568965137e2ac42de8b25154602040e085a7152216dc53b8517010e2aa431186b100b92c962de89bf12ca2352043ccd1070a3092041c083010e187a4aac5a712a92c56017802b0a990d863148882854713f402888a684b30d840de82a304521ad412c47d3858a0d8c3e94b0f88261aec5a64af395f60e1c46a4ac18a2e164a4dcc623136f1ac431b49b38a2a147453a85ad151d26363c082c5129e26344d3899b9366266c55649b3934e2ab452a89af8f020e644d189910f35269e17f8a5493370fac4c289bd14aa266c1ad827b90fa21ec43c885d10d22c1467f8c0d068209ec19f49a386b632da4cec0a90a6d266e52a835b197126363db8ab09303194c3ab8548929f005c64f894e92fb0b341a04975860a061c1e4494f802e284a4a4c6bd0e45251e31681e70ca924ce20184b5085d20a621d845881a7034c22c406198b2018229dc4f909621c82030c64d0c921cac33a8ab9085900860c28606802f005c0308021153a27c44d6897d0f020b1419987b10f5a293454c839906b60bfc614887d10f621e442e8869160a33fc6068341067e1e6c13dc53b0f3206e40af827b15761bd44a447958c92193433c842c8acf0c0c5c9429b8e1210e46038b488533147c2a440d3916a224a050c30101a500860108c9700c1008603080170142008464441578a2a1522010c781058a1ec43d680210536055c1cc835b05fe0a9c1e1887d10f621e442e8869160a0b7c6068cff06821e6c3cc853b026e06e40af85d10dfa1bd44bd89a919b22aea0abc781058a291c5258947133625d42e885170ace24ac494892f115a20b444088d3172e20ac2c88593178a11f408c8117148a0a644148a51149e1b3433c81570d55159e2e8878119190a6e3c082c514ea2a3c4c1895f1372294c2b385d10a2e0e641ad8929162e21a44408aa1067e2e3c2c88221154e11f436686aa80431624499892b125224c443487db0042260449e402190ba1e041628a751306257c529839906b60bfc67283c305be30341a0833f19fe0a6c04681b900421e52499c5890f020b14499894f0bba175c5b9839906b60bfc153879907861bf437a887d10f621744348cff05be30341a0833f011a04dc0dc8af2929f1e045f349338f02294c1cc8b3b19f50286030893301423222400c86f119902be18180a519fe1f22050c52700c2005c3d887ad0142253c4958929126221743ed80af100226061cc896b86b625aa400c7b1127902be4348781058a2a3c4c1895f14a60e641ad82ff078a0f0c16f8c0d06820cfc67f8185053602340dc80af100221243e287030465253e0308781129e0e643cd89578eca30724a7c01700c21ec43c08333149617445ff45678f022a3c58a8a52853b0e643cd40a1802e01843d687b101ce028449887db12ba267452980430dee24c43ed895d14961744529829d148a159c4c0429d92621f6c4ae892906060b142bb829d0cb619e44ab429d92621f6c4ae8a53125a242449588db12520c0c162894f053a1abc5a08957949e07043108bd4853b1c84278847b081210a414e494f94a619ac527842908f6191c23b84bf09ba030a050c3030f5a1ec46258781058a1e6c3cc853b0ba217744bd89a914962a3c1ad895d129e1bf443e87ef10ba207c05282df01420472499c06108bb16b464443fd89f6117214ecb4d149d0806362864680c32a6c499806114560ff453b8781058a) (ReplayFast.packedGroup 6 0x2f1a14ec78105392f0e17f8bc28adb1d842b64b0f8cd62c3a19ac761066925763d4895c972f1d8c5cb482b8f0e20aa2b3c7630acd1c0e3c1870289cb13b42724bab8c522eaa577c66315dd2c4637f8c0484f71d84588407f80fe09ea38dc7630e35337e3b18cde92271d844894b2586222c9220ac3f3082926be0d889ae89bb11dc26e847a96672e845994cc180163302697c817116534b63a887969127175c21d84591302224a5cfc17f173d34ae487834e9a53175c5db4d27802204b265fc66f197d21c60d881de86d321c41b44b31966211ca692c2410d4d314e58488d918a5348e1918579017e319a629cc530a61348644085908c4f189c0d086389a3f094c12b83ca8c1b12bc30647e18fc200f268ec6210ca9022e2ab808a9a371d844a74d198d7a1fa2637c92b1172339a618c6f518de30c268bc1fb0429345628e85df1729344e3cd81610a950fc614f83f09a2303342f3854a8df722d458286fa89b3102432344cd899a13643904d0f836e2baa686c2530785342e09583549a0f228c27f4d058a2a06aa3cec4fb08221c843ce86369a07204c04f80ec9a03147463c8c188ea71d4c3cb410d821a042c04b80e499ff11e44a1847a99fb0de41a74cfb8d621a7267cc15116fa26fe0088022829f0bb4174814f137d33de174837786ea0ddc02c4cf585da0ba4324864b029e130c4dfc26d00b1153e1a8835702a6097c02c451f95e222d44c085490a9e1c243ab851f0a4226fa4c0caf1116a2602679c325064e010a678c2c9158931f61908c7d13fa2efe2ad8bbe99df214c4974ceb898a054c02c4cc38a46330a672c5bd184a2cac66ec37b0f21336e3a587490d6611fc34e4997932e002c004800d002933663da82bb0e8d33462ab8763015600844558bb2913b122444e881e999b13e42a64cc79742309a4bdc46916f90fc615287ea85330fc414c496592ca25ea102c965040925fe4b2897e8273259409c452b92ca14aa367c9650d9d33164b28cd095ef259457b496192ca25820c5c965031505664b2815896df25945b74cc192ca336a373c9650dcd2e164b28b848d5b2594356414592ca0512036c96500d9259e4b289669233259448c406b92ca01aa019c965006501be4b2806e806b259401a403792ca00da5b5c96516d5309e4b28c26984b25946124b8b92ca2e2a5c1c96517052cae4b28b2a971b25945c64b7792ca2dda46ac96511a92c4e4b28b1296e325945b84acf92ca2b3a570c96515c101664b280588973259425c46d392ca1b4a1fdc0a9030e2c4407683fb0fc200fa65cc77f0bbe1e5a657c4b50939321e4348881190d3236124826e83c7078c3d888be8a7f05442e285410a7e11ca4d7c25d0485078e6578c8d070625940f182e905d6098c0a88c27135e008a646c965070632bc0f18cb919a232343c8852b098a1ba413582e899730e0c0a68caf07d932de0a68198991b3234657c321117d32ae0a3812e991b1ed41c18c8d05760ae43c886d703be0ba2646c9650f6a0e0c5b583ec84f7133413d4c8382a231de17582ef064a077a62dc3d11641021e4b2808698b3179c1ce879e8a9b175c301440f8826103420742d984fa0b620adc54d09aa152a074c0cd0a96056c07440878f6e021a5a4c5150a6e0704588840d05c20b6c3ac82c9169218e43e582570fd92c460dd82c705c1096605482588cdb177c5db42598ec219b42088b1104b10e5e1b281c305b5059e08b839702cd312e28e8c4a84b3070412c875915d9312e2ef854a9893061c0744c298de21a9a60cc77f0bbe1e6a603c5150a992ffe27686a492cb33e44b24bf584fa09d41e14bef96122ee25f4c37905dd2f5627d872697870d940de82dc976b0d9416e825107852eb62b48542974f08fc1ab4b99848a0d525c9c76306ce33725c8c6f518090b663e382d8916302a42ad88b117312dfe3dd867f0ef509660e0866d04b12dee38287f496eb023408d4b738ba21dfc3cd8593072a2da6087835090e31f444384b618f6a2da21e6c2ed079a0bba5acc3f3090d18963358624969b0dcc1a7413b879204ec1e14b49827a2eca592c1f307560bea58cc78117e92c360bb817306a50966208876315da0b843ab825895df10ec5ef4ae98a2a2e545f48bc4959b155c0c38b99138322ac30349bf8cae033465a49bb8826103456249b382da066a4d8c7a90bae31324d7c2eb05d21e4405d826b18911b463d58bfc8d9f1b44367805893530c9c4d1c0bf05d51bb602a80530dd926762a68bb50cad263633f847a931310fc2208abc92ff0e241c5805892f71e441c4838b15dd25863c8864902a62d824aac5150ab626724a9c50d08f1250e200844e92730d4412f835691df0d441aa828b18b520560ec86488fef30c43cec8d9120918963b08623137e2c322f2c7a70f3a24946184415895210522bac9bf0c6d15b631382c71059103e0dd87f6866b189c163888285b3135413dc165157508165c88ae8837319f40208476835b18a456641398016003401940eb8bbe29fa057c2b90e8501761898cc6804f01740138c96814b1f64417406586022e4a013c05d0f020b144a780eb004e01944c489c1155e295c1cc835b05fe09ea032c0650b4e0b643c082c50bce17942ef8a4b12f626a41cc835b05fe268c43e887b10f221744348b05181a0b7c67f8341131a1e640dc813715761bd466c40658b4e)))) (q (q (ReplayFast.packedGroup 6 0x158453e4e158efa2aa24dbce0d072a196c53b8821136e1e8c5b74dbb954a2aac3118dba9c2710ec6c64e118f6a1d0a4dbce0f0f3624ac46d8aa3155226dc5564e0f8ebe2a8a706c7810efa28f2705c7690bf5382628a86249487290c3c28aaa9c0f19fc5584e05955e1e9454e4e039256236c6fbcdf7154938064a78a429bff119425d84329bfb2abc3d38a569bf71d8431e4df59bea2a926fccdd1104228943cd892b11b637de31b8df595561ac45574df3929e29026f8c79b0f321bdc6e24def85260a2c3534ded804e284a6f5c685156137a6552875f14f1346e5218aa51a3628526f3cdd90182073c02c4de1940e282c5088a030ea637826f2ca67150a157454d4de38ce62ac26f0ca07141e2bbc5014ddf947e294c5088a99014227726eeca750a2a2a0a6edc6731b8137661bf8dd786120ba26eaca350a2a28ca6e9ca9f14fe298421d8baa9ba31df45554dcf863e268a6e6c6ff1551372e49588db1b9318f45514d7b864a35ea6e0ca691b822aba6e3c32505d136ce6d98a7e9b8b2a0c2eb8a989b8710ec5404dc1950e2aac54e875315dd36fe21d8a649b7b1df45fd4dbb955e2a1c5558aa514f22a74358875f0c6e2d165a28712904318844104db9950a175c54d4db7856a09ba6dacb450c6d36ce2eb8a949b630ba417783230045157e6d88db313a2157c5374db38aae156c4eb4db194fa29ac2b189d29b5f0df402c4dad8012219a6acc4c50d4905be1bb8d58813705bc04d80e49b5719d45a048d58b7a2352563caed0e3614cc56385309b532b3c1c285b30b4e21dc1d2812907ca0fa418981989b4f0e2436f879095971d7c5654da5977214c428b8a7a9b47106423a84b3080d3686260837e9b3f07541784d9d817e2eb264dc11519351fde2c586b10fed366e06f831305f5366615882149b2f0e941a84d95850a1d0a6c9c7450e7a099c15e4835906a1fb26a7cd4f069d0b0610e821b04c60b026c8c4490aa5363e59b86089b1b14545e04d89898a1ec46c483e9029a01646c5c261069d3626262826700b2051c1a84d8786560f941f382b5029a01625bdc70716f51cde05d82ea8e5f1cdc397826e86ff0e041bf805886330c6c18c804298bb0dec62e4d858f0a1e0c51b4d79971635e46c1c7911b0316fc4bf4d7f87060ba43c8826b098a1ba24bac7ab12e92fee37f8bfb167935f63d88af692eb0a9c4ba4d7b83960ba26bcc6dd12fd2c7648987610c422c726bbc35502e204ba1b8c37106de01626bac37d06f601626b9c47f0fd533963d98ce49a1b095c6864ceb8e1a1c3c0044ba1974233aa679cba119e5153e5d0854e99ef2e8467b4ce59742339267acba119e9021e5d0808692cb2e844b24205974208124bfcba112fd14ae5d0852a8d9f2e843674cc59742331257bcba115ed25865d0896083172e840c54159974205625b7cba116dd1b9e5d086e6970b2e845c246ad97421ab20a2cba10289002e5d0800a80132e84004400d97420032612cba118492e2e5d08b8a97072e845c14b2b97422caa5c6cba117192dde5d08b7691ab2e8446a4b1397422c4a5b8cba116e12b3e5d08ace95c32e8457040439742010a02ccba100b112e65d084b88da72e843694cab86aa0d3c0b88caa9ae32e842d785ab00b1173e28e85cf17290e4e18680bf072504463f681110ff135be5d0897f0f2209ac1774867974200344334c278f8e1f241638bc2902b2e8461386ea829f2e840ec88150c96130c0a74c2b8e961d2437b866318550dde5d0837687272e844d182ed040a09a40a983929adb2e8436986a698c32e841bd8ace8b7305dc63045b5974216d42dc80589ad715745ca4d678f3e270c68e4a938efe2a4a6b2cba11ac2359c366878f0da61b540a381511aca0d541208c771ad31dfc54842438d561a9414682429acf1e441bc8d659ac2317a4a4c2a51291358e14582429ac32e842d885b312fe33126afcba10f6205626aecba10dae30dc4b0491d974210a4323864b123a131413580588ea7239c49688e910621bdc2ae87a50bae1d4c5ca44e389c6101424e4d5b8026125c12240e181c227f25fcc16f17f1356609283549aaf1bfc5074b758d0633020afc5970b22057c5ba4d5585720fb26a9c32f18cd354621a8c009a9f088434f4d4d910624a43d04d4b882210ec32f8b569a9314542ac88fa9a8f19fc2be84709a8b155c2e786029a8728ec0e089e69a830bfc4f24bf9813604b2334c669082215845fc4d3f8cbe197453241399742002409c4ce38c42338a604c6211811338e329866119c52b1e28c81bb158d34f625e85ca9a77136c25980c29a730e442d081470982172a69bc17917c127062b1818713822e5a624c0a9060231220cec19b033a0524020810881a7155c28a865d0876104427d80d3172934d62278d3388ee11e425d84309a53010410f4cc180820872650c2911742330258bcb15162d25ce3b089728f3b1d7c3ce402783fa009a207c761081d26c61de89b0802f0b3c00b47138f4a34a22c5c7610b151c465d0814300b1171e38880750e25170e2e180550b8d2c5e3eb8ca092e714744b9479d8cd21e72207c781162d007600e840e959b1d8c5664989805e2622698c2cf004d0186362806099231df46484cb5805a32d2629c75f18a522c63b188b081431d8c050418980f60622626c333189930be3c08c2e99f7188c67d4bc78ec6) (q (ReplayFast.packedGroup 6 0x1eec1e68645083a108c5588acf0b4e0dec0c587a30e721f041e9826f069a16842e68e1519451ce617982050f76290c1e6864515622b3c1bd872d001a062c3d1841d0802100c1ca865b1c720d2a396c28b050a09ba1a5c5a1069a0d2c13787390e5938e62f88e2697330ebc5cc43cd840a0bcc3dd895b07991eee20186ab1bde2ae41a685a102ee1eea1e6cdff079a0bcc2008403040a102432d8a431562169c2e38e391c820e9c00685f109dd3906567837b0b4e1f043c84e39956626e653b8e0f11be2a8c55489b9155938de31b88d9120a1c8c55743cd92b60bcc201820515622b3c1e6846b847a1aaa1e6cab1040a2b3c2d985a7098210cc23584691bfe0bcc200840314862dc41bd8e37079a0ee400883b1033600343c887a30f221cac17a82f909de042c2e6802305d629dc5428a551536284c56689de9c6f0ebc515472d8e5e09bc48b872d1c1713bc0064d098772290e0bb8a4294d3342453f493f80ea386c48b43cd8ed20ee40ba81770aa50bce4ad82050a262df433a83b705e50ece6f7823d0d4e1aac24c871485e70bcc289438f80de1c52179ca2b074a1f0455882f1959e0dec0c5420589820e541788645040a37bc179838f0ce619ec33c87950b4615042d68e050ece0ecc3b283cd142e29a44a742f380260bcc2728177001924665678ab0871f08146f7838f0b4624fc0bb8919077613b4705438f840a0bc46f78b7d0cea25ec1db838e92f7166c35284ed0e2924fe10282f11bde256c1c7c64509822df44bd845f0cfa19d42f5838f077605d42a9876a871f0e3c49f45eb8f462ac45bb89e2871f376422687c1071d0ede2d38ab0871f35842e542f38022126c720420585e21914260820502ee0bcc20e85eb0eca0edc2f685a90b4e003402c828b050a09bc71b838f075628b271bc76706fe0eca1dbc1770bf601d41db8ddb1c6b1ec45bb43fd87fa278e4f18a990f4e29324f1c7a50f52294a1fec65b0f3624ac497889511a60ff452c8a6f14ea33244e843fd9bbe38744a7876313c6280c50583fd138d387651c8bc5146117ae17882f3002608140bb8645098217ac5588acf0b4e17ec03a83b704922ddc58983d304dd17ae70682f105e6108c20e820502ee173432283950be217ac0068e1b05160a145588acf04de1e3448b8ca31c032ab43d28a9a994729dc5338aad15361e6c59a8bc4975316a402c42f385e20bcc2d184290b5a2ea43b28dda9753256c179c20502ee0bc432284c1072a2df43ca867d0cea2ac456785a719462ea43b4893f05e61e8c5bb4ba987660eec5bb8b1307a62ea2651c97f12ca1f046ec83d307762ea6145826e840b2ea41024c73946634c45024a6994d22a1c557843b185526de17782e9061a008a3e1ca7714822aa45428a130a2a2ee431482c5014911360a8815305dd081617884c1136e168c21485af0a7a16b4639895b040a381c22687c31bb5081670284290c8a0e541028ddb0f8610d46518a6918562aba651c67b1c0108161028ca29c0f01cc70e4de386160bb2639c9b70b5a378c1784b5f955629a45438aef155d26de178864509820e545be897b0f2a117c33e86751562169c2d987c305e62ddc58987a307a2259e174893f94ee24ce4998dec85e738343e082f312ca37c449887db148227e45568a5512d6284a499c76314250bce54d8aad0f562952178c2f1126605dc2cd8e3705e62ae43ddc4ed00190bce17889330b3638dc0bb893f1ae22d7c2d685410b4616743dd84c1085e11ac70385fb07760edc4b38e0509da1aa404e89af04b60bcc17b8e35042a346a49fc51300261394006493385e2390c72285410b5a35c420d893f12b624cc039807102ea05c471c8ce9136d2d7e11d8c73001526de04e806a8f770bc43dd81770b3638dc3b483ba8f770bc4260805b0f7611a43b4855302ea24ce6f783ba8f77130421989330b5e14f46fb42f1936e168c17881770f762d7c3b287ba9b2b0dfc175491785263652178c9b71ae216b42a085a309821eec721841b0cfe1a147028d1b19460c841bf891705e2073c4604e43898224cc721842e9c7b2a743d48a568f77256c4db40af8f7602ba3e1cdf70ed2154c3e181751c3b01d41dd4df78aa62fe42d04ba98022100c7204a4380e605c43e185a0936f130420483911bfe144c0088e3d1486169c2d08177136e1d945afc5fb00ea2ea24dbc1770b9a2b3c5af800d076e13b44db8dcb857238425afc1770b4e2b3c32d80750bf62d7c3d1876916de0eca5afc5cd14ee383c4108285051638341ca8b5f07662c4c13781b71b961e6a5afc1771c39237e46f87d914ee2ee45424a43898210cc2048e450b9a290c6f483950cb62ac433f8821155e2d7c6fb4e458722144c721c0111c8338f42d04e3f91b237da71ec14702e204b271dc37705dd38e633f87149c6f0a4c3524e3586fe2f5a102c309040a0ba222dca6313ea2a0422d89da9c0338147004e3394f21d8c50a4e3193fa34c450b4e2f8a2213ba6f6ca411bda27e225ac4b5080610b2716c37f05dd38ae5208a13058a0d02714ca831b7e154222dc43b08b5389e5548a67150a2c4421d89c3175538965248a4515de294a711c2c506b60d0220fc5fb12ce13b426f841b083e01643b680af1b8138860ea8dc69a87350c4ff4e1f88762d5a552caa50ec2285270ec0751c15386e23284bb0a1d386628a8c009c2f) (ReplayFast.packedGroup 6 0x154a057c4c107be02bc0b682c3040a137c2cd843308621a14157459b87be0b0c26080af02da137c10286450cf60abc3ca44df9c0a0ff44f142af80261e8c2cd85a70b5217b430985ef1bfa016472585c7055d05b6339867f086502be1ef87650b4616b46b882c30f460f7c2cd82051c7a38142fb82b909be386c2fd80af02da1c5c1f489b384be1aaa161c3df0eca0b0a48cca7514221d8c71c45eb86e20d4a161c91907be167426082050bd62b3c2d385ad0bee0b0c219868512f624e41fe8969923e1db44b2491f9c92116e60a8a050ebe28321fec7b116dd0b0e2f585a7159e2b6400980110bee16b42d9891907be173426084090cb6191433d867912f601145fb872d123e38341248797125624bc44a88b911ca234c71a89b3058609bc4bf80c51bc211641fe831b02060324714845b0e9a1d8c651445b98e6253c70e43fd8842383432d872d17ee0ff422d8e4107322f7451a445988b2285a48fc5eb159e167410289388bd724641ef84c1123e346c2fb85eb086225ec6dd45eb9a3635c456c841b123225a42f58dc095b316741028ad88bd7166c55c86a9047a17aa68dc91f1232166c2e684090cb60bcc2d185ef1bd22e64701491f92320f7c2cd84c10cf2247c4b486a51a3636ec2164d1b8b3a08142118d7115b324e42f5491f87be19e448c859b0b9a17b47258dd11bb50abe157876707d207dc12f829492330f7c33984c10cfe10cc2d185ad1ae21504340859d040a24e47238d1a87bf2ac42d38e5b12320f7c102859d15622b3c72e8e2515b2247c2d3895b0b9a102432d8e610b9a383c4cd4e619c1a107454d8a77155a299c5e28b3518890f7e55885a707be396e3d18b6f1cad0f7e55885a712b62acc48f89190812196c1ef89b892cf2acc54d8a77150a2ab45748a6687bf397420e89190982081432d8e5b07d6246448f8ab10b4e17dc10284c11cba004c4ad8e5b049219145678b1316ee09bc15a83df12cd247e65e891e95b30dec56c491f9562169c2d98acf12b6246472e859d0982081473087a31cae2c4c15c83e909be247a730cab30022102432d8e611c1e208449c8e0d153629dc54287c3154631fc515897f036e26da730c65b083a2dc449c83ea92333974009859b09822b245ff8b990bde256c48c824300a6097c2e58e5f1c95383e7078a769cbf24dc3c84919847a246272ec2050bd6130472dc59d0a9d393611c83569c5337747144ddb9c9a31126ddc65b0812376c6dd4e258be217cc0064ddb883a376a2f7c5ed0bde0032210ce2514a10786210801303c21a2c20c8dc294c70db4190834f05020f924faca6313ea2a045078a7313b614542ad8258884319142108dc386e2370c02c455b8ab2156c4e74e1394c229c47098a7e879b0f343cb4e59955a1e9c52a4e5794aa1ea454d4e198876156470c4e55940a07044f6499b95522a8c55686b115522a8c556899b130d394e1b78dc3846a370a3a1c5151729083611a820d04dd137e26f84ed0e853946495862911ca2d426e9ca7f14c22a846e987531529380e6e888210e5a380c3cb4e338a2a3242622c72d0f2d2f365db86f518892d7e514858b13c927867198b5f179a2782106c20d0529393e6fc8a1e98830ddc6208e3a81ff0bbc07f82e89c9b24ac4728b5e9c971a945cc87148bd7385c1a585ea9c93253c7138e391476279c4ff8a2f0dea1fda2fbc0750bed391e3b98e4704d20baa70bc5eb0b5a385a22cc72d185e24ac44a88e5144611645d58e491b7e2a0a724c895105117ae64485ea9c8f1dcc1764e458aba2fca70bc5eb0cf22df263fc5150aae302a5fbcc7f14b6385c535493385de0ba419380228bd72fdc3228ab10b5a169c5be867d0cea17ac53b89330b4e13044b287c11bb228aa721c7db12d53906518839914890f363cd86ff079938e651f8d311421389e51e8d31141d0fae52083eb1c4d285650a87969b870abc1374bff89322ffa656c30b05d111665318cad1b86116270ac72704a61c8213cca8514ee156c4ef4233868a0d0413c82329053286c5118a1f09f620a26fccb95143520a64148a1a994729ac5378d6b14b126b664089ac906b20d40e24bf786962ac204bc09700652e66352828d0d55285637b8a2893c32a1c53c8a15108e2782521c0710e2924fe0ea82e88f772a8c3b08a128e73305c4fe441f95022a5c1e68b3a87a72a6c4ef856314ed0f3651e839914a10d2e2d6851285e7168c2894205840a0bcc1e687bb14860d2c322876707a6107c1dc8b8114591cb637b86ff154d107e3b3872d06f628b21e9cacf14590d2e10283cd0f760bcc1e985a30b5a106c39c820505e60f341e987671ae215042d187bb1486004c340893f07720dbc1a581e106420baa1a5c3d31ae2081417983cd0ece1eec52184030802168c49f83b90eca16b42d780130022107c1a5493f8eda24fa1e9c205079a1eec20182f309821024219867f0cb6004c1e98767145a2a961bd8bf687a70e5456780591bd204942d481530b422e6470285cd1bf10f36179820509820f341e98ca30c8a2a943ca4ca387a6130417983cd040a10c4552c3b31ae10f4e26082f3079a0f4c32286790f2a168c2d687398eca37021e9c4c105e60f3410284090cb610c42d185410b5a0f4c1bb877305d50f4e7028dd110420e545528e3f125228b43b48df0879b19cc33f842e85e708141ca82f30806))) (q (q (ReplayFast.packedGroup 6 0x1f2c206843d0a6e195c056455b96e2295222ecab10b5a04b455486ff0efa2ac44fc81ab0d1a196c22e8bfb0f2e07a4495892f1456236c47288d300c2156c3da8acf057236a22adca7715462e8c228871914aa339454d89bd130a258c567824b044e008430187c90996228c30d445d956228ac67285ca825b2ac42d68ab116e229dc0d58ab1107216c44fc8aa314aa04b4520840f053a284c49785a712fe1e444698a9b159e1cac6748a2b08ba2f2c4ef445d861a0bac17480b304ba1172096cab10b621cd4515855b02ee0ebc0968dac8e6b2ac42d88a2b0e6a156a41cc5a70f8732f46dc473587620ebc6d684990e1a2b5c354465780a21f2445386568e5f1c2422086528caf2aec27f8bb08c870ec41d78dac8c372aec27f817f0c11185624d81e08ab7156c62e8dae8bdf228427f455b86a20d3c092855a8b4b07a43858d1c8ab708f402c4547805e00b432b44d58cb610245e7805a87470974438416589aa00bc0b280630ff221d444783a30a8e110c41183f706761a8a2a3c4d50a8e0fe42214511888e00da27bc6ff14a106ae55881ab0f462ddc26fc5a71cad06ae55883df0ab606ac26f86cd0c9a2ab437b820d148227e427b8087052a14444a744f794822ab452a85a516320e6427b89311c86284a27bc2690d9a074c4bf84930485137e0d5855b1562196c2c48e0d0e5a28ac5568a41155218a42f783bd16ee1edc54d84df03fa19f453384fb0c2a24ac494892d11ca23c44848061167a13dc3938e15086e10e413a82a910ae20e444b81ed090e08bc351461596ee1edc7068c450b971da46dc44df956228ac2f785cb1426156c0d584df1bd917be55481ab1482156c556872d1c1a196c52a8399163224ac494892d1262239443489090fb6018459e85ef14262ac42d285f78b6225fa2f7c9bd130a258c32d82c51c460d6c4b5833f13f209dc0d282290cfa07b453382e509ee10e408845cb86120e0c2d4c29505d116960c585a70f8106ae55881ab0a560df4092855b0d9a1cb43578aa90efa18a41aa835104420e5434f8b110b3723d4496455b95620f7c36b855b052a19322adcab10b4e1b5c0d586771be6144650984df8ec63352266c0d700651256315865288bf133426a890711ca2eaa22ecac9117d1166435892b067e1e641108c2887bf190c02d436f86e2365a178c36f1b1506ae02d8ab10356193414a82f107be0fae56783b30b350f7e33b872b121e1a9a0d5cab100b619340d5820d83ae2b3a0d5cab100b6193414a83df0d1e243c2d38acf04d207440c58d0b0f8222fc48781dd04d2342c0d5820d07520e9c00643df956233945b88e570cea196c5548a670dfe1df451587691b722a147288796852b076c567420d83ba09a469542058936101c35284eb1c9507d6472806083c3111c2034169825624e41a885a11ae205a40a984b70b9506ae24a806e82db37bc62841698b4a2ea2096c4990e1a1a92062c559035502be22689b681370d441aa828b048901865d58aa880b7026c02d83fd015e11742608061086610c4342816d072216842d385b30022137c062812d00e6392c4b440c580b6026c5528ace80b711740308391098210c4057809b0b42169c2d98011086611a402d84090cb603146fb812d156601cc0b48e4b137105a622e80610722130421880af0136168400885b3018a04b403885a700b610cc2348df7159e05a4564825f1cbd05a65598e0f0862004c204865b1042092446f816912ca25fc39781b71b9105a67068ab30f85031622e80610722130421880af013616845678dff00b608141bd846b0252031434485c709de0034156820c818b11740308391098210c4057809b0b4204a4567837b1bfe016c10287910e56031204dc09b08ba1304030843315621a142188013002211a46ff8391015e081469c85a10b522fe4096807102d207d430f877705f628b204dc45d098201842198ab10d0a05b46f484311bfe0e4402d80af040a102432d8d390b4216a4094805908d6171c277800d046a026c3de8a6303c1026e2e38df5104237f471f872d11c6241432a81e5052a0a5c71b8723154101861ef85a708ba026c70b841d015e01842d984030b421d945fb84c102da0ff4008812d00e6102426f8e4b0cb61d9c22c43df9912018604d8e1700222ac42d98403015e1684096807100e6169c567841d0026191422e84c107be395c65e80611b72259a030c45d1562169c04d8e17083a32f426086450026100c56780110b6602bc2d0812d00e601c41ef83eb00c22b2412f879087d7395c32d83ea87bf2dc4589868f1c960ad464642c392fe03fa062c2c3069d026e2f7864508ba02bc260820508120f7c33d86790f2a12d400884010ece16840a3812900b211ac0fb809b06f61db40c5409b828e01642e58765013603120fbc377126503162e3801303ee0044062845f09de003411a829508cb09941a7445f808a185430d810514f227842ad8a8687bf17bc322845d015e13041028ab1159e16cc2d3837b03161f046e1851108be11942cd85c707be10745d785f68a2312d4216851108d610042e385a109de04a400643df87be13ba2fbc8670252393403545ef8ce6191422e80af098219d425a842d080216840a3812900b22ac41bd818b0e6a1cac161872e88bb11744ad45ed8c422d422cdc46b07bf167c49c42c3846a382a157c0370066) (ReplayFast.packedGroup 6 0x35846af87a30f5e2fdc4148a3b14c236cc5388a7f0f022d92414c6f7105228d45188b47147120a637b8bf7185e24ac472812d14362254208882897532b1c5144b6f8bae034a5adc6f7148a29245268b478ea617b2565c00912da2b1c56589b914522cc42d389e30eca1792598cac70f622c6e1908d7e950329cc540808b152d2b6651a8a3b13ce28e451e8a2f0bae0a9c56bc6b117992b2e004896d158e266c6b08d5f0f461ebc57987670bcb285c51185e5144a1d7c50e45e5943227945128acb143e1bdc2eb85e49597289450f865b0d7a1aec3108a1d128226544b787810dee0ed458c85d70a2a155c6b38c01125624bc0f3843f117220b4469808b012200845624ac78f5a369c5674aa5929e27fa531c28f03f5290e37b8aa0846f021411b80771a2d27860398a428ddf131437749b98ece0022071c0e30139266e3b28008931710442ac85ed17de238a4b6cc89001101a64f78a49140e0bfc1628068806b06bc01a496b88762d6a4b4c5d71191259e37f8a2692b71bfc539401d8a6a02ac00e48df99c22a12448c6e303a2193243fcacf0f12076c326487589ce127a408c1d91bc505060a0819a8f0b288c50e89fd172e2722346c1d519591a260eb8cd68b9718a44c543b7863a365216cc4931ab10aa615a83e283eb2b3c36f8cdc83571e14346416594c229c43a18a7e82c728d45188dd5172904b653585ed14b1025606c803280c3239c48486f91a3a09d4391401d81460072004c009156204b455687a50b4e2a6a004cab1035600242d68e0e801306ac5518ab1035604b434384510d12196c2e58009155a284c4ef809502ca0edc54d8aa90d621df437b898512c607f42d68acf02c629dc1258a550152158c0fa85db0bae0b6428c851b055224ac46d88e515d601840dd889108850aa63c78799072a18541888a2a84fb21fc5884165825a2ab404a800913be172c5098ab103561a1c22886890cb6169c54d8811077a2aa44c2896303fa16b42d88acf14ee2c4c12582b50152158c0fa85d702c907d6358877d17f6186c5e6892b04ea0aa446d88ad10ae189c6658b9682cb2aa4358877d0dee18844de85db05b207d431c88d715a62c145788add0f32018461a827d02c907d628c8aa90efa1bdc4c28963036e06ec13782030442223456f844303ea23ca16ccaa90d621df437b8621137a26144b18acb0a6a10344548b0515e220943cc8061186a0b1c16482d89023196c0d5812d0d0e1a240fe8ab100122ab42e58a13012a169c54d8aa90d621df44ef845114aa058e0c383010dee26f44c285ad14ee02a42b188751022233c4718905125231240768607186a1c8c0338163007e09d45a348758ac60c0446c8b09165a314c5758b970e3600743ad8b92812b2ac446f809483d318840f44095956216b404a41e995d6007431b4095876e29dc02d812d155a1bdc31085cb14262ac40d58689012a07a45208a2b0ed236e454283f98a2a0cda04ac3b7025a2ab42e58ab103561a240fe87c114aa21d41fc8359012922fe2de86d28f8734ec06184e10d490fe62d88d750f21002655881ab025a1a1c344865b00820fe419485a7155a002455487c3036518565678789056a0f920d9c6b10efa31145fd8bcd1256079414b88db1a1e0852085c289036607ea004c6210b96284c55883f90012237c54281ab025a1a243438ab10b4e36e455686f70082196c02d810b0af229dc28a8337148207a61b98acf056a08140f443378f02135419b410b950a36e455686f7153616b42d88acf14ee2acc28a8c01086a11cc2788d3b0186153427088cf0d52135411e8a4080132ac446f81ab025a1a1c3448ab107f2172c02d86150ae20ca402085ad0b622b3c58982b5039222fc06c8109021630440c68b1b00122c9451544d58f0225b21fcc5cb035604b4343865b07f226144de8aad14262954554877d0d620edc54d84d50aaa15e42b88a771b722a144cd8c450a2a24ac4978c9111b6234c1648aeb0042007226ac3b7025a2ab41fc8aa90d621cb40d586870d12010426a87c30c35135632d84d487f3172c55881ab025a1a240fe8aad14aa256c1ac8c61012b1bdc3108a13130a258c520878107320b1458c892b125223944168869186a23141fc8e2b067e02540d282770f9e20fc0f6495b825a2ac41db87c110ea237e2d986d290eb1e4455844d5925624b446d88e512121c84278865b0c421bdc26a8b30855b1b5403b82ad1ada1aac27387148b9704b455881ab0d1216c42e58ace90e30c741c1893f159d219e04f8d6e9073075402c48059b3a36846e741ef83de36620a5c14902960baa26fc1df036205ba096cab1025a2dc426f473585160d42346c2c51049195e18e81d5042904b655885ad025a1a0c0d58ab114ee299c55185a7197a36e44648a848c371df461f443d872a0e6452a843d1455172e4bf81d5195a28aa2adca39058a282a22eca5b0bae297a21ecb1306222d82113c41111b22c2456341e9847a342c45f81c9839208ec13741bf82a201620b7c16f09261aaa0b7c16f00b104b60968ab10dbe2b3a096c1ab0d1a196c558812d08ba20e42d68aa90efa1bfc3cb892b11ca018446d89f917f628ac0f381e914822a8c2288a771c1e2e8c2ad8a770efa1bfc3cb892f11a624ac456892d137a26144b18719081e06fc2d38a9b044e00843f487d10fda332c4028c91059a)) (q (ReplayFast.packedGroup 6 0x2b3c414845908bb076c324445981c207e464480310eca1e3456787af0f621e8c3b384591c420d2a22cc72d0abe287c16fcc2f125e234c51185d70c0e27240c38a1881c31d9c07042c396f2089c53f420f947e0b1422e412d94a60e6434540e199122b3c0fc87890f5e1ec43d180311052038409682df02b305644a78a1682b3083c50e412d8eca285c396891f065e116c41087391c1a30bc495882d14520b0c020815902590b0e22d8a290586145450f42c394de29ac5398a710cba175c0d940e183f232243c48acf0f5e1ec43d18e0d105203843b28a1712d20b0c16fc1d70c910b0e4a7820f8ec627f2070cc8903f21ebc3d880e083f332242d38767191220a42d885b303f214ac4b041f9991216c4018882903f2083c19385f705861dea107c73908b60b7c1968765041e1dec51185831c621e9422e42df88b61ce44108e0d13c6247c621876508ba04b439682df185e24ac41681598a2a056453f42df8e72117451d81599a7e0562096c95b14e234fc09641f999122b3c2d8803103f217dc4bf8dc716621d944f18a1d0abe0d2c512875f05bd0d2e4f18a3b147e197456c42df943a1cb450f8515185e24ac45688670a6907e60188c89105203841078a2308b607e471887a5147d083e56783fd04ce09ac2d88b13065618542ad821683f3116c0daca23129e03d63d28a2881c3116c4108e0d00621d9451489e30e72285c4b483b50142145444189291be100c664488290f5a22c44fb87670061031e3d489c080631b1c3d68791159e097c56485a716de1d941328c6b089e1cfc38782690696031c621858303f21dec23b80f501fa1aac0da859f013a00c2063c7ad0d8e1e44567825f15920d2c563845b0e72169c5b7876504ca31ac227826906b216cc5b880c7142e0ed4355859f01c2253c552879d1a822862070c73f0de21d1c564846f05fa1dd423b820f036a00c4675809d0f3a2874070878108b20b7c45687570f0911be3bd846f043d22c664485a70ece27ea3cecacb154a1e743d48a49116227324fdcc8916e22b1c3d6882913f62dbc4fb8b5b142d2dbe2d885b3159e2cac3c88b6584ca29625adc45b1886253c55fca230f5228624fdc76513f529663a38c6b0a1d27ee6448ac70e7238345b887ad1052285c1da89f716e22b1c3d68a5913f62afa56aca490f5229f255fcb7112d2116c41085b3159e2cac15b87910e7e31ac1ac82690de21c5c148821705fa27f416fc7991256217441682df0a2a02a44e94aa594161ea45004a5988b6253c4fdcacb143227ec3d4851514f902860508a0693f7116c4108a1d143227f44e48a2706b606ac42c806493ef16c436b89609033206408e49f38cce27ea4f8c9f10cce198c4fb49f194ca19944f549e7934a076410f821b056207ea4dcc1d9195926960e98cf49333130432349918b06354a4c5c1d9064a33d22c0c581064e1dea4c0c4b512db2e644d786aa92d329bc5358a47140a27441cc895d13222cea238c43509e211c2365c7470e8a1b2c38b4259860609624a8c0990286008a4a2c75b15aa0baa449c9890a9121fe50d8a1f12d22892438c4c5097a1d1a420c66713e520a64b685ad00d1028651a8a6b14fa292405089d2901b28145068a071a92280a3ceca7d1162275a345cddf14e902863d580a08bef16c4567897f04d61e42034c96d0b4e25b400480690eca38d433989e30cf619e432d85f712322fdc37b868b146a279c5188a39145e10ec2eb84fb054e260448187268d172fdc4a7868b0f3a281c3b18a6a8f3b1d343c08bf30876175c615839914991a2e52c8763140517de3b6818a8bcb21fc0c5c5f7031501a64b685a700121d94034455b87da381c0b58b3280d326e4414896d0012196c03486850d021ce422e8a2502b305644f1822688bb28fc53a8aa10f0218843af8abe80d326e4414896d001201a433f868b101a156c6af89e30bc9103e3d4840e87f3293c51d8a0d14e22a544ec83990141089e310887117ee1bdc5ad812d0f3a210422e83f90d7a1aec20884fb112628d44a889a512f22c6411389289083281c5b78a0282b321c438c83fd0f6205643578de10e5a1176096845d0f4a1e7652f898b14f9117631083f908221e7470f8a7c87f328c452d845d07f104b652c8a6b14de1d4c096480d8e3228ec5068a95182a1e9469847e38e3218844388b650ab6357c4f18aa5129e25144cc8a3513ce350c51c8a2f0dee0a9c17f85570bae2b3c63f8acd19a2092c20987ed0fc6203401e8209108621045848b05116a1c6c62c80d10115156e4388b651c1a156c3d28ba88ab7156c4f88a0b14fa382454b4ba98e322a944a78e27146a279c51c8b45968a162a5b2c71914de1e946394abf94ca2a642b08a831b8a36fc6c6499b814a14c2345c82912da0024034867f147e29d45508a1113ee37743c0875f0c420b1441288d710b22f4c48986af07fa294a034c96d0b4e00244b6868b0f5a20a432d8b710f2616cc0348b2b17e11e4e51d8a0d149e2a5460a87a9002d01a65fb862110e2266c56580691baa28c46a18411181501a60348a5f0f522912034c621082201a45dc88c9087622a43c98abe959729bc3d48a46933721c44a78a35146628c44b48a3890e31d843af8a04905325b4004865b0b4e26e45b28acb0d0a266c5638b4710e220a25b2c9b900122ea44b648299ba6278c4144b479752) (ReplayFast.packedGroup 6 0x1454600843f0882236c45688b911ca272c58789ff13f6022c2d289470fda2aec06787ca80fb01f449e42df8306181a03ec07d192907d60bf860a80fb323c470865d0c42327428a81f513c6116c2ab802d00fa16a42eb86f719a2034c16f88d1135a25222d4cb1f11ba20f216fc65d11b6211441e82df131e0bfc04142df992e0bfc15381c10c42145432e8557005a236c456884510ba2c3c16f89ff041202a43f0407d8c42327428a88e10cba155c01681f513c601f42d488d10bae1bdc66880d3135a252c4a445a9912a16a4334c767143516a621d866880fb188464e851511c219742ab802d03ea278c644807d11a2175c37b8cd1135a2ce44a4407d88a2197422d88db107a01f40e485150aae188432e81fd005a1d9c2ab83fb139101f64b485d70cba16a403e8ad7136916a62ab88e50c421974329843f0a2a22b44fd88db107a00b42d4899d8efa324a470c1f515e5072634281c890271bcc27d8aef0cc623821fdc8ad102621741fd402d805e00ac016899c929318842ab85150cba300422088d1120e24ac414820f18b21fd44a487e88b53197431087971256236c456856d105a272c3f18cf083eb00c464487ad03e905163cd8797072a1bc40a2407b80f6181a11bcaa51459088e39386bb09f900c60188a4100d2284c11182371b7226c4558838314560c242d449b18f022a1453b85151566383c5158ab116e21854556809f0dee1e5c4958901915a14d211bc9b11535053e33e814e844700c40348a131482002411186210c522a8c55482ad1561088e5098a8514aa00246dc8a770a2a1e045598e5707320a74494892b1172152454d808b125e234c01089310fb622b42c48ab10446062c3e086d7046d088e21f886914ee14544c289bd12c62a8c70787e311060b3416587c50f961fa440e835d12020d0c1268223078e05fc4c44acb8d9a0a541568ac987be1932553c21f04360a0c0fd4aa59c6a357c59849d98b06276253acac7191128fe49588b9011528ee19586850ef528e63bd8767066128363dc867f0a1a2d9a4fbc32d0b062dfa106cb71191105663b38a1681431eb433989f680d301a42d380a080d300c453b8763148201a41678a0d0c4218a45518aa902b22ac45bb838f0f4608344a74a0d80622a6c53b8a4102b228344d8c7a5136128be2858b3e93f71d8c4fd4a0d950a14543b189b11b721bdc19b49ff8ec61f8c4e587c913f702ac29a49cb8d7a070c57549b195622dc4556415980622904167815887f71d8c1fd42df8ec60b7a48cc6b11231260e3bf8d008f1f1e3c5c049818cea3572414c7a5105125ae36a846a8bdb197c2f649558ec625524b4c7190e59257e2d68b8492b71ecc6d38c24928b16ec589493b8ec22c5a1fdc30107f50b7e58f8b4880f701ec16f491f8ec624ea0f4c76103d124663be8c3091631d3c4a2455d8aba25aa449c56115d11946220865088df1e0423740618cba01823c7c78f1b11219e3d28cbe908f015c6b748298aae333218ac31518f9009e167802680cb1d8c03248158ebe352a2d2c6610b491f8e3af8c848fa7015c62042598aca09623cec56318911d5e19989b08e871d8c3e9470b8ab21d0a32bc2b50cad1be636f8dca8d17131440a45cf8aba173a315c50d1a8d18561848b5c8c0301d46ad44a989522d622ecc54119f100963db80248ab7100c657426d84da2e820f5c7c90fd22aec0f587c48a770ca469443f98a76105a1c7c6cd0c910b7e0bf860111250b0e2ec822782fe181a0f5c6f903d61952107c39b0e161e7a0acc0310b12395c5598963130a29dc54d8a85142629546dc85150ec60b141ad878107320a744958929125e22e4416886911a6022c315862d1c56008448087d7183503862eb861a81432ac4018cc890b4e1d940188c8901c2357c0508829025a05643b38d5f13c6083c50d8663168d083e5fb8a3f0f02156a0acc9e302b20b0c22d8bf70dee083c5388db314c2283428a8bf314761d4419b420f9a7e089a0acc20f142104b6366864713021922050c0e1006232240508d61025a0c9c567878d0f120bac17480b304ba073c56486a700da0e3a096c8291912038405082ad08a2357c018812d0ece285c4f1855f143e1bdc16f412d8abe278c54c8a3f12be260c53a8ddd1506294c4ee8dc515421e043108187053a1d7c495892f115a22e441688d3190a152416582cd0c16308c21f87c71a0d028664480e11abe00c44f1882907f202840e4876702b102866af89e3025a185437b80a08c2b28cc51c8a351baa28bc4e589ff0bae2702050c6cd0c8e10246af87670f0225a42af8c2f076a24ac05088ad13fa1d8c42389c887f3114464480e11abe00c44f1882907f207243c989190cba1f8a1fcc45b191203846af803113c60fe43b389e3025a1ce450b8781076a25a46f88b4f014104b60968a3e855b1b3411bc2950c9107260e486cd041a19220e4c32f0b061d9c0208c431abe16c42d98acf0f1a1e2415681c90f8608dc23d83910d55156e54c8a3f1bba2a0c5298a65073225aa237c3991632333c711445994ea37745538dc514221d8c648434b8ec613520fcc1d91b8d038664481f90f5e1ec43d1803110522b3c3c6878901c211643b3876508ba0c9c237893f069511be50e846f143e155c511446f864e1cb4617892b143a22b4175809f144a287c3af8bb288b303840fc8c890f12))))) (q (q (q (ReplayFast.packedGroup 6 0x21f657081d700b1216e1ae87c8908300ac607483d8d9a2b241c74735944a27f439a89e4902f29bc52f870b14f903e61f480f907c90ace18b80410565020e4c98083131d1ffe1948c748953105457184a88fcb12b430147e1808611d21ecc3d907ba04323efc1db19ad1f763ad83408f3b0adc0ea821e8f17011408141d183a219221bac0b906e91d460c68c028e6b244c583858a8dd706141e243759c760dd412e83548337066c08646d9928608320cdc14d033519c6136826b0ffd052e0a5819a8c9f12f40614433898210ca1abc3a306a900fe01f83568c5b040402144f98efa13e22d4c6f50efa1ac431184f98d3a166c60244df8d0a0cbc66044958c521a7a232c6651779116e50c87a7145111663ee884114c10ff64fa8a9e87f70af412d8464829305241f643f9847a1b3c35543f5805a0ece2d38c8886ef1cb43cc43538c9609ac3234349898a1baa18ac1fb04390ace15981f383e6087216cc73506a90b0625e82378e8e1cf414382bc841b11e423b84bb018508166268a16805b1d9401641f78ac60fea0dfc72d00fa24ac4728ce283331abc3c58d4e82df289451386b1145102963058b350c3501f630d8a268063130c219402d80fa00b40188a870f620ff456782671b52287a050c0a5172d01f6016820d0ece00b411b8c89005a00c43d883fd159e099c6d48a23005a00c43d883fd159e099c6d48a1d005a00c43d883fd159e099c6d485b302de01f422d81990f1e0e5451487a5014224ac456831483331cb43d8837307ca0fb41d48199144a27f45138a29132a25bc4a0887f0e26310c49585a913c905be0168d5f191105a65618bb2816f31bc30d407d805a38d4644402d992a00b453a8c8900fa00c40168379001e16cc56781cf126501f603e8c888143175c0b7407d806200b41bc807d014204ac685809b11de09741f58790814300c4016837913c601f405080b70ece28740b4812512660e8c0ef8cfd04d60e543c88a250ebe288c2ab8771122a027c2eb8bb311522c140b7c72d0f3d05a604d835500ae014c1d181f6816f00c41bc82c11b8d01f63b3802d00fa2b1c516407d806200b4050807d19120904007837919fa35ec1aa81250da624cc1d984de80fb00c4016876706a601f40b482e905de0c9c4a8835506a208f411f83b9040a01cc0358715016e0b6402c416986ee0dd42498205118204ac37785a117fe392a03ec03102d2077c1d1826b04d201f20b4c031064a075410288c10dde05bc0b48bff0bf6392c2dc849306ed05a609581690b420d2424981bf05d50816377849b040a2e644bd8d3886a70de46b0835307d71dc417443538582077c13583b318b90b060ea8ace83931b6461b41bd80aa014c375419d86ee0164092809a814300b401880a1191103a633d898a8143062c1bc8acb0ece1e242d885b3159e0a544998cf70256342c3bb8b21046a3424327407d88d60ecc2cf8352805b00b464a40798cc62f52023c2c7121500b6018807d005a322405080790e5900b603e8031008e24ac0168a57149a0284529871314a201e636683ea805b00b4647403f92720912016cc9f00fa01e401f8c9d008e24ac01680e913e60b02074c451014227c416040799c7a02844f1402d991200fc0238c9d00fa00c43f0802d0cca325a016c92b120e234401685d7159a24ac070879f13b60e5462e8ace805b26ac3b185570a2a18cc0738c9705fe2ef415385d701c231643cb820f10521c9c66887510eaa13cc01680630fea23f436080491786216c0de403f993e01f40ce803f0cc620f201fc19d008e234443e8c9d00fa072448687a9030e0c0405481fd0aae14543198bbf115222cc45a8817162a308c07480ed00f200fc3ef87e50fea23b4338829f07360f220e4c07d008e24ac3d480e1191202843b38a1b0392289a0cecc9d008e24ac0ce82c18aae1ea42eb8d2d1a09067664e81fd008e24ac46882c101ce1ea40ce88a915e222d428a8557162a175c0458c590a921e5c640820f08821d441fa419d993a011c468892b05821d8c3d485570a2a175c62c8797041e1d446408c01005a11043fc8889183e011c49585d70f2e1d4464e85570a2a300421f8755120e01f4319840907f2067422c8a6503922aba1fac0630fde195441f880f03da000c06842c183fa155c28a890d01520c040c389b5115222cc57888b5102e218c1038b1516721e7407680cb007e1f7c3e2862d058e19540d08bc6833b028446e8e3d01c22aaa023c93d193e323c44a80470cca325c64e85151172155c44a80470cc6196c38c807d0582175c0458549019210d4334832f0082160c5f081b908f20674213807301850b064ff8c9c808f323c64e88950e32278c45c807d058226c45528046840f10fc24a41bd8fbe1fa401e81bd0411056e3b38994808f239464b8947054e0bfc28a88b90aae2c544568763163e211431985310e360fd447084f90f8a1f34023817f0fbe203c01e80d1040e056c65a4aa5915a2efa160cc9d117226c43b3807d193a225438c89ff19120cbc33d88e51172286c0e480410b06022c51380c9167a2f840ce81e500e20b024ffc8ad136b2efc48649b18bae1c2a486c767139113e63e2888512160fe427c8beb12192386319890b128e325a1fac43f07ea194a46ec6730401225603e883d99121f860508af280fb327c03e8c988b5319742ab85d70c42) (q (ReplayFast.packedGroup 6 0x33f220ccb0510de2dca1f0c8cf119a22045828b7287bb0de43c88afb0a561b8c0a3844d03a6026a1ecc5d105390eee1c4879086c31e0c1b0417d8d9a05f21dbc8bf00690ed61628b1c86ff14743bf85df17e50db62d683f4802b1d9c00a419b8cfe066a18ac57d06290d5e6d68767132d0c5633f8952843f014c11e8d6c835f10ec3a988c4833715ec0208c43065e066c039807119fe1cec5ba81af043d02160a985c880ef021403b821485ef280c5228527139e0fd452e85170ba22702053c0a70a690b9e1c186d70f6a1e42158c4c105de11342a085c4855f24ac3d0419799fe01cc609861f029a065a147c4830e021a72144c7bd0afa28ea128c26d02a61934260840313660162109c9a1125d08363d286f70ba21dfc3cb420b86be216a0ffc7ad06f21e44595844d028e0d5a0f9c1870f522fb43ab41ef8bae2cec57c815683c70e541a781e083ab075417b8a6a83c30ed450b41d585ee30e20d9c9d314fa2f2452441ad948e061c4e840ed9a5e03b20c7cd7506a104e609c8a2282f330bc50b413993fa272450c895d142d03fe3be877f151903e649f805881e71aec68c40d983b6016206ac6d71b5502fe21b84391579029657587230c4e09440ff8834812f2a64544877f17cd00de3d780358f220dec612403384da360a006c0590a5630da005c0a5001615c42bc857f0b060ca4020803707060354019867d08d211b4230800d12f6016405980fb03aa195c0f98995195a298a006c32916ba002432d8383065203ec00682b107c60fb4149828b0f4630746b68096801b02cc0f981e301f6383c0048383065200d400682e90012307403987150cb6084c1f687a3012e1b4c24886a4812f383c5548aad03662a8a006c0b303e6078c07d83830aaa0ca4006848d01fe084c1f183950166078c006809f07060ca410983ed0f4617d460e83bb09de30cc37882f70a6a22a4582879e806b26dc10983e3075a2c9c0064033806e0e0c052800b0ae215e42c180330652010401a82b5056201644c780b303e6078c05f80ff04161dac1d682fa806b00dc1948b5d014a14ec0ea805903960ca4020821d006e0e0c00580b301f600d44c58097017d0356052800b0af215fc3418b711656336425e85c4817f106400684451321025e105809703f5029601983290176063c6234097875a1d4201bc00b0b062ac2005c033065201040848b6d06fe1ffc059818d012e035406c800b01e600dc6f58cff08ee083425d879d00b100de04b8deb00661ffc0208329021202cc5b6837f017e025c06a80d9031a002c0798037080a04e40068b25056205e467f8aa7043a13c40ea82e716663284144805901f212fc3d186a9183a2a1c54e8a790aae02945554139805a002469e8cfe81e7154c22382ae81b303540198d9100ea00cc3ff818d0652010406c86850ece310c1ec83e11af60c5206cc0971561035604b804101aa37ac60940d580661ffc0c68041065204240598b6d0bf6002c2888041065200cc3ff818d00162db41bf80d501b1002e0e581ef0015036604b8041065200cc08480b3118103562fd8013001a2c943b285f900122a9c6d18838812f025c01980410652042405980bf06fe07cc0f187ff031a11140068b250562111c06a8b3309be1daa06ac0330ffe01041948109016602fc1bf81f303c60634222800d164a0ac4223838301f21ec43b5409780820ca40198109016602fc1bf81f303c60e0c04b805903aa36c204bc419097a11ca019c329008203cc04b867d0d0a002406a880501b20dfc1ee838303e600cc2238b5d05d203bc0ea821300b20f8c20c8139035a11ca09cc0d501ba036404b8685001203cc1bf812f01be0ca4020813905620a3c10a86570396016401984190922078209cc139077611241b68355047a090402c8033083231c21bfc32901760be60c78c66835b37fc20384b309b6128206bcaad035a2aa206ac329012e035406b837f076e02ec07783dd070626dc10982f907c50f766f58096876f035404b86850c2a2ac21bfc0f306fd035607980d506ff02fc2a184c1076d035604b868501e60ca402080d5021a03bc49e40d5812e1a14079832901aa063463380bb02ea2ac41c183e3042636c217bc5170a2a29ea0f9c1cb070636c204bc0f30652010404b807301ba036c0c689e71a4607cc0098d3483e703cc1948097031a319c05d80dd01b601040398cff154e075425e8058812f0f740798329008202fc05980bb01de0dfc04b82f708ee1114223813901ca0ac40f9437f8026072c4d28b63001625e42248d3285ef025c20c837f00b20ad417b499586fe264e15480589323140423a498f86522d72079c0f30b060ca449e42f7931608741f182f703f5262e03a80710562087459983e292f70dfc6cf805892f300cc07281cb03e2086a49ecb5d15610f764bc832905d60f745ae893c92f30ca45ae8991156124f66218ab089c31384276861e923b19e42bb891c92670af41408285069d24563d6896492270e0c3d88790921b1ebc3c885bb12fd1b3e367864d03b6074c12184b700b103c6078855292170c8c0a7483789fa071441b88a691db188c3588db5176d0196162806491c313f439048dd889a24ca36dc6db0e81225636986aa835f06bc0fd488984ba09122eac4410ba900be15286b50e4500ae017802b180e25e22eac5d502ad0206556808113f1) (ReplayFast.packedGroup 6 0x30922e1c0bb0ac915ee0598565861a0baa29dc1151936014424288ff0d860f82296c3dd0d9a2bec4b281530d9d0816102879088bb1b8c22e45118e26249443344df943a1d9c53b44d781b20ba215fc3270e6d0a161f383ed050a0afa269c32505d512ee3668afb02a6016413482510f29115625b84c102f911262e8859119de01b2210c74b16a2270c65c43eb90a621b21f0c74b09f10ee62ad84e70d4d0cbe386870f06ad0cae33c800c841b01cc22441a78d4e139c35541718eca157a086c3af174d03d62df8d74814b18842068413003e239428b877f186a1bdc462882d0a8e1e5c0d38929125a22044788909158216444d5809309a21f2c426889b09121ac45e68adf171e2b9a04bc65d13961af4052407d8eca0fd42e1807d0f1a1eb43d180f5004630740ea810d0abe083404b8a4714de29b40b889d0812f30741f5832b14fa275c5df88a9160a025a195c32b149227044e9432b8efe1d8c199832b125624a449788ad117222044698bbf163e1c6c4fd8c1f0056152456089dd139a0a643f284551276031c0238c90865732e44a689c10dee2772106c55f03aa271c5058a09140205c60c383e10c0d04361fa81d50b8601f460e87ad0f4603d4011810d140a28445058a091402281c2ab81710a5a32e20b8c92b125e22e4469854b0da2181c0648d37140504363b3820d07ea170c03e878d0f5a1e8c07a8a1d1446043460e832b1436224c514414186aa0d3c0b883b8821b0cbc34280410b0610840398075077204340a083508843193c67f432b8d22307453d8a7d14b61e0c6228b3509a508363b3820c85871bdc65c420d943a0fd42e1807d03aa30743d687a301ea0ccc5118a291432288450f820d018f1dfc2ab8cd10ec624ac494892f115a22e444088d3183e1c6c14c8ac10b2220a416186030236132444e407d8ece288c64e83f50b86008c07a832b0ece01f40638a1880fb32741fa85c301ea0cac210876503aa1a043b38c4317ee286443f8a1f1bf21ea40df88b9125601f2063ca2113fa272428b80c688431d946478c9d065603d41fa85c3004610846218767139228a450c89fd143e1eac566442197ee0fd40ea8c9d065603d42e18669192a2bcc5ca80d3112622ec25d87ab11ce19ec0df842089a72a0c52487ab178912ee53f8a4f15421eac44943eb9412292c54489c113a90cae1fa895681eb0fd42e1837317021ec42628d87074a28841fa85c30f622e0426283731b0e0e9451183f512ae30cc25d83f50b86008c3d88b81098a0dcc6c38395074a0cac2e2814d07da0aec269892b01ea0faa269c0e70a2e12fe456878489770fd42e187b1170213141b98d87074a272461983f50b861ec45c084c506e6361c1ca83a5065617140a683ed0576310c3b28bf7183a12ec49584d3097e23243bf87a114862bec39644bf897e2992269ca83097f1e941f544bb8a2e22e472742f186a20bc4259c14700b112864f68a710c42198431c41df84d6077a246c9df14ee1594533446d8ba2297a145cd63051601be1d4835680db317c3cb406b80d601bc036835688c32afc0ea8c1d144a305462f8c1709a62ca2187c25b057d09ee1878a24827b1b5c5a9400383761d84001827b05ba04f426b427f8f2e09fc3cd423390961f1c08c8232885f19f45a040c58a2e177c0624375806a08162de852a83f3149c1fa8a210c421d7c28b8a1f0ab210ec6728a170f0e256c39c85df178106fe36681798c8e13044b041699452197451240c38b7a3312060c82d0c42289200ac015198e015c4d480c301820ba449f826b00861e443b68cfe8183331c02b80c319e61dcc67f401582d2331c05c89a90046030400a8d7b0086073c174832113c616b42a08c1d02f21dc43c841798d5e1b5451281bf17c60814396892d121228a432e8720818305a406089a908361114663817905d224fc13580430f221db423b41798836008c1908cf313c611dc491865b0eee13c43c88cc50d5e28a44b48be502f105a64d4802305d60bbc2d6854319e6331c2e0841b108e073c3bb80150db2038e039813101c5008e1bc84610f5e1ec43d68023001e00440fc848d02d202e43b282eb18ee0c3c67987770ef2015c2a18375085e049c36c844980ea0ee20b4c1f9091a0e54230836d0f621ebc3d18449097e027c0b443eb8f3e0fac3cd41698ece1d940b484b283f30db40118011001e11843d687b10f5e11241bc81f90942010c3b2846d05b20d4404d86cd0ece1db43b783b90c8e01cc36c8b7c88db11841bc8023013211b204dc3790976026a25fc36d0046003c23087af06f231dc25dc05700a61712259ca7b0efe30742af81b3119a2c143cd44a180460de45eb81db198d1236011800f06f22c8404c87d318ed05a62af8a1d1442289460c875f02d10fae3bf86f7151d008e230844906f21e241b68cab0046331c12e83ea804723740d8825d00460544236c77105d5008e011805905d631dc26087770c8d1186236836d08c111b61bc8791098a0f740078469198a01644778099108d11a60298c8288c30de43c884c507ba32ac1308cc700b223740a881b118ed11261bc832713460ba417583f5017602cc21c825d00b21124262879088930de419382eb0176268c1fa80b308720ba40d8825d0f621d9c2248071048a1b4c00a805900e61eb424887150d49112609782d907720d4221cc3791aee))) (q (q (ReplayFast.packedGroup 6 0x1b649a883d0561016e26f87630056284c0c58ab11c1e2aa4191835d033a0ef426f87630056284c5588e0f01361bd40368a9100b617921aec4df0056383c55887631426062c1ae436998b60f721aec6490647113429542a3856219320cec02b1562383c0ce852b0056383c26f87631426026c55880af03161c6432687c112c9067601584df0ec6284c0c5844c83330d1c1f585968317026c37b809b0056137c0578a9b0f4a06643b18a131562383c3a6874903162aa4366829512da2a4423e8448831700ac0cc8a41033a137c01580af153626144b189bd0ec6284c5588e0f01361c643a7874d0e961d2452a87c107320b9c0c58929152221a444088f10ba22e3c34f8bd9067d067601584df03321d8c5098e0f03b62ac41de806d159e2a42036c09b0056137c0578a9b0f4a29044c28963137a1d8c3a687490b1217441ae806c833300ac70784df0ec6284c0e981db015e2a6c558809b0e321d343a5874907ba0de415186cd0dc223bc554819d0e22043c54882eb0f820f442e886f50332164c42988f6854700ac26f87631426383c55883dd013602bc15187190f810a8e26f802b1c1e2ac43b18a1303b60a8c43b8a2a854700ac26f80af15362ac43b18a13159e2a442e88e0f07ba1e8c04d874d0e92043c0a3859300b2220425b89290f2e2edc37881938d4a2aa2057c02b09be2ac43b18a131c1e064c52083dd0f6e29543d18379013612ec55486f512c626f415185a7184a2a4412581db08ba193417782e905fa0c8c4fc82a706d624a449888f10fb6336c05783c302760da2057c37905de0e545158b21013202ba1b5c4df0ec600ac5098ab10326290470785a715220f743d184bb1552026c3368572854700ac5588e0f09be1d8c509819314821e241ee4193894e137c015876314262ac470781930bf619320c9c02b09be1d8c5098ab11c1e14ac27982a3072a0e6452a8a2b0f6e064c59142a389be00ac3b18a131c1e07644fc8ab10a5604cc370897f0d5e158404d802b09762aa437a85ff12c626f43a58b9109f224a4496886911e2242432b836b177a0a9c33782a30e490dae01584df09762aa43b18ab11c1e26144b189bd14aa1edc5bb8a91090611fc1b544f38056383c253864b09be00ac7078ab10ec6284c29d86e112fe002454884f30ac31e8c10244f380562ac4707852b0d5e026c25d8aa90dea1d2c58884f909e624a229dc39914aa28ac1c1862689e704cc01584bb155211fc241848501361bd44c28963137a1d343a58749110223c432b869f0fd208bc1168c9b0fea178c2c944a780562ac42798c248547129c26482a2864719f419185d889e7137c3b1802b14262ac4707838903b6102404d84bb15521bd446a8a5505ce24ac4568a2b015e0bbc2bd8769013e09e429944bb89be00ac3b18a131562383c04d86910d9a14b404387a314aa12ec2d385bd184a16ec548824b03b6117466b865b0dee14ec52084f313f219f421680111b6114ee235821f09ce156a279c09b054e137c0158963137a1d7c3a7874907320b9c494892d10d224245de8727095e1b0447e87f106be04541a044bb8056137c55887631426383c3c6852c89671ebc259402b8056137c3af8c988967030c136890c8427084c14e437b947e1c4a015c4df0ec600ac64f432788aa12ea015cc890eca00aa096ccef0b2502ee677859080571d9c015812d064e0e0c17580bb0a56244a0f9c67903e504b601181e10582026c38c89e309be1d241fa8df1183a24ac49788b911a604b433c8817178a286a096c2c101361c6401183f5183a00ac1bd81f3025a1cb4074809b0e32137c3a589f11436341450f437b97ee07ce22e832b07160afa015ca1f00460b042af802b1446175c50b8a1903e62722015ca1f0582008c3d88e350a5a288c60e83bd0abe026c38c84df0ec61d343d28ad1125624a449788b910d2220447888d30056285c41489ad167228844158d4509e61cb4513865706d50d764948869110223c441585910cae336c241836a85cf1e9c58c42c18f5e2434102838b0a55026e04d82ad95e62ab204dc09b055905261c18b2b0e62052417542ad89be08063af8ca88137329c04d84df0ec6284c33987ad0dae1e4410089991625080636b87ad0f2219cc1008ce506f635d403e82c084031b5c3d686731842258204dc6d7013619cc48a86468137193c0e981d913f20ab410082e712b606dc36b86470012295472b809a8403137c4ad8a9b0e9a1d242968201001219d449b8a9114ce11f451585d10ac2164446188b91a2a15ba156c6d705ce193c0ed89650f4607644fc8a5512b6074c0db8a2b055a2b3c04dc4df15521bfc54d898512c626f43af874f0e9a1d2c3a48a910ba2186c494886911021644560847f090a120c087809b14820e645c78119022e0cfc65a835d0ffa14ea156c64503b6076436b86690e1a12cc156855b12d912ce1bc864306a21304259466985ce1b5c55c86a516fa2b3c2ad80750a0a0af43a0464f8c9e1b5c33a86488c9f1b5c32784b50c921b5c327891512ca1e8c1738a5512b62a6c4c28963137a1d3c3a68749001224dc54882b1155217441ac83790c3629044948399190d193e36b864c86d71f2449087f110e61d3c3a4836b0682045c32746578e961d2435a82290d3d193e3a787490fd21fc465887f510e608b41b5833e8c4f0c2417485fb83b6) (ReplayFast.packedGroup 6 0x252c0158a31053a1d94495892f14b62fdc45c88e5105a234c10985a5059a0b2c03d402d81fe0db403e802302c6292c0168c5f0eca256c53d814b1511058e03e816500460db4007867f0eca1d9c50c895b183a149c5fb8163119229f20b1c52700562eec3d488a9160a22d41ec816282cb05e464c414b8f52157203ec76701fe0db4007868102f201f45108765183a339462f85df01d50526190838302921e4207fc76706da03fc4274139943e03fe28e8a2081f70f6c0c6832f1c21038e0bc8a2480fb1d940bc8a25143e01f4041800f06da1a0450c89fd13ca285c510851d0f0e0ed203eca1d001e19fc50d8179144a01f4007867f19ca2fdc1b681d5005610446d288a9116a393a03ec179001e1a04071879300fa285a071c179144a05e4007868106da075462f867f01ca07e407140eb94fe28d45038a49076a27ba072ca61140628c44f583b51489038e5388a3313da28141da8a46813b28944fe89e5143a272412c8a1a81071eb407a8b8a80fb28644fe89e5081e288a018c07300e21c5a016ca4b073228da00ec09d00d5003e018802d1656054436f8cc7159e05e43638b8304da1d9400782bb0ece01f40f080e303aa00ac0bc84d3104203ea007c179005a1b1c36f8b83159e1d9466381d500621ccc3948b2b02a205340a3826d0dba1abc3d68767001e0bac67983210eea0af403a8cff0271003e4108c1d03aa00ac0a580e50ef6003c17e80e301d6220c411882f17ee203422c8e13108622dc56987d912de15d431c8083003a328a072ca1f183a20840ea80ff13fa00ac44188b70aaa039454a8a7102ca02844ec40e58056208c56980e51caa1282072c82f0fb2208c5698555177e266c2088bd3138a160c4f5400f904217d460e81d50056153c49982d906aa0f3c1d482450ef60d5c00780130aaa0394251819b09de160c21a80ff178205d20a5c73906a20d541ca82210296289a0bac02b140e29ac53e89d314d20282082c87f1445040e56a81b281c7361451e8787151900c60168b2b02a21b7c6638acf02f21b1c5c1826d0dba1abc3b3876503aa00c40718469057e0bac26981390026010c3ba84311319038e3d680310e8a00b436f8cc7159e1d940bc86c717061d9c5958151029a051c13686dd0d5e038c081876503aa20843b3802b02ea1c5c149828d05b20fa40f18e0d01f71ce40ce40e383aa30740bc882100561eb403e80e31c1a1ce45fb882f1062393a018c02d0dbe331c567876503aa05e43638b8310421d9c0158b2b02a205340a3826d0dba1abc3d68031020a143c03a813902ea01f470687391c0e091c41683e903c624ac07d41758eca07544108767005605d41f6819e82eb1d940ea8c1d10421d9c0158175065a067e106854f1c1a1ce40f0819d98f203ea0bac2fd0eca1d9c19883fd07d20e5470383550442052e3be86ff0f42166c24a413997ee0bac50e827b11f6286a082c02d0dbe331c567876503aa05e43638b8310421d9c5958151028e09b435787ad0a0a038c0818469057e0bac00980430eea113c23b41038eca075460e876701d60d441aa8395044203fc410876701f624ac49488db11e228940818bd313c9040e5078d570d3d03ee3b28c1d0ece259c3d040eb904200ac7068739105a20bc49587d90f0a27dc0f08a230f421e6c3d484f681c700ac03e8c431c1a134c39c882f0fb21e12018c76503aa2e0c60e88210ece05440a6814704da1024018851308c61414233801100261dec23480eb01c601f423089fc81d700ac1f489f70516157c1aa87391c1a266c50e40e3904200ac1988105019203940ba854f0e72078470680c1105e24ac41887a10dfe2a02016c1790f5a1e441ac81530ece1d940168965098201645898d7504be09a4132873903c21d1c39f8c6b0de2038c2d6853d0b6e30742ad81390ef6296435582fd08ce38343d08219125621740e440e3898210cc1fa850d0b8900b63d6879102a600b402b84b710e216ec2d885bf097a1cf414380eb1226008c11b83250ef61554071814b033e01cc07d871712da0bb2071c7670eca008c3d685b118be16ec60e891303c21bc43d0892b143e22e44568325004616fc01585b103aa16ec60e84b70f22054c2a58549019210d464580e3013e2ecc64e40e3850e0bb44b681cb04221c5c035810301c503ae3d6876503aa30740bc80eb17020f5c15d83db0ef6317c3b38a250aaa1d9c39c802b0eca188441787d91062287429a809f143e15543b281570a9610d4064819b13ee1f820cdc78b0b0d03ae0a9823700fa0e32016c7650ece1eb43c8815306b205e402c897f162635d413281e10e721d1c39f86f1005a16dc2d3850d0056075462f80c112561e8407586211106238c50d85ed143d03ae0758a8a81831ce40604139833a07ec38b8013161500b63d6873f0de21d9c0f0876502f2296401685c5183a15dc3bd82fd18be1e84495893110ba1f6c141819b02710a0e39c81c993fa28944f281c10ec20b72016c5ad005905e636b86730f5a05e20cec29105061cfa0c5c7a71231050e1bc8be906aa02640a18438815f1fdc2f4409b8cea0722036c4c504da0bc202dcc25070a3552015c02b1562062c707805b0dc219340158e0f15620d7426f8763142606741c1818b015e0f7c158405b80562ac426f8763142606741c1818b015e383c71682e9063e2544036836900b5)) (q (ReplayFast.packedGroup 6 0x21204ec36d0cf21174195844d0cf21174195838b02e21d9c1608679004601d40f98765013905c619087b102ca0baa04ec159020207843c08a290abe0274511892f11a6286460e8607030e272203ac38f0d9a25b4323855b084e107403a89af0181040671e800f13c503ae0b6871481831a9c35584e70939021604281010a1205c43b38765191200d4486836d12c21e440ac81e1145230942de85b70f0227f4106825f0056075406084b91a6203ac49586f10f4e1e842ef8a4a832f0b843934171810a05c42be877b063616040808509032e28b40de83311aea267437489fd04c2078c22d8377144a0bdc49541bd95e6083413680c2832f021448e802b191227f403e815908b634c20c8c34f02e70ec41d7835682e309b402181010a0615f40428a390ece1d940b98477089e06441a98171040a0d220c8c01304da11a40ef82ef137e16dc516417384da14240c881730b8e05c406184310ce21bba0c8c26d0026107420d846903be26fc177417382e616dc160851282e7140c2848173123a05c41fa81bd0b9105ce37286ef05e6127448841018afa065c2be877b063628b42be877b0b021d940428af3063606441368c250b4e16f4662820504c208340a0807500e205cc2fe81010c3d08361a88158832315f43bd820d0322187c316847b08f2100464485b712c2144a0c8c20d0afa1dec0c88cf30632021457985cd145a1d9401a85a70b6e317c0ac802b03aa25844fe8d31055e1e9c4a641918afa0642106c57d0ef6130423d83190b7628b20c8cc1302e715f43b28cfe810b19fc3dc850d02e6021402b84c3046d02160b9825b0afa19fc3dc877b06d60c6c2c0850d001e1d941fa80850b92014c0c882370c3e083436283ab1b26138438b420d80a608dc54984310dda0c5400984e500ea31b410683fa862b173401581d50bfa01c42dc8d930de20aba0b9c62b0f7214342be867f0ef60dac4c681010c3e13a42e6825b00560c6c2c0800f0eca0fd45c38a9303aa17f4009807102ee05cc65d8d930de21c5c15783690d92153a157c1e101820aba12dc36b0afa19fc3dc877b0a1a096c2a180fd1319096e3dc867f0eca0dac2be877b0a1a106c21283a9062a04042d185b50c3e096c1d5c07500e217f212dcd9309c2127436587170e52096c35543a9928601d42758d9286d714343dc867f0afa065e0218765032d0da628687b9141a0fec3a3408f991e1e941b687671442174404788a9160a2eda047c7670f4a18cc396899d0a2e17443b28797125222044b785930b2211fc2428a1f0f4a149c015837b0aae307c0bc891f011e011a066c0cd01962af21aec02b144228743c28557177235142c18041081213c423d4245848a2be46884351944e1cd450c4167819a059a198c7af076d0c9e5148bdf144d0c963be86f519f50c8e16189c318690bfe6638389198e076c17f82ee863f108c32642ff998e076c2e0852b0a821932151c083198e16b43c481db05450bde46d8b5f144d0bc6110835485db2ef4170c92519710b7e1ce8c5685bb0c344d142bf816a042215ec73f18d61c5a158c5e71a250a861d583ad06ad0a463018607095e2e7a147c15914810a2e3848b0083eb178c1ce879a829317740fa403380660522143c7af16350a0e2e885170cba1e94161892b115a0294298427b915214d2133ca410766317a132c417110e13fa12cc2bb0a1a1a0c3a386c70dae1b7c5c1424783ae3092122c39d1859086637e839b0f31084e16480a305c1084622984570a6103b6076853483d7151c0f541ff8f52252204bc04f012d07ee3d28ca481431d8c05041ef8aae07ba0fcc7a90425072e3318b9c8393003c21e41b38c520a3a0cfc75f177506763d483d88337155c2ea412f8ac60b7a05cc65d139501ae05c806a8247048c0354127824e01aa058c0b100d502d605a806a816702cc035412b825601aa04cc09900d50226044806a80230044097417980361454293802b003e14da0bac041156d05c63668c8882d7054466385ad0172097421c4163874a0dcc0b1879082cb0e0c3c881510bee14ac13586d3098a2e0c34585c482c713141f383e5029a099c02c414b933a359419340f581ea05262e08cc4820b0e2c17540ff910a222c42487f50f8a014457385d30a4a20aa072ca230bae287a071c3ed07ca05ac65b409d9722107a041ccc70dc6337203ec7af06e901ee2e8861a807b120c6b9400f8ece003a016c761058a20ba007c00f0f5a35e40168a1c801f00b400780831439003e0168a1d01c603fc1b6800f0d0227945108a1713fa1e1c1da8b8d143100b607f800f0cfe1a040bc8767007a00b4293809c805b01ec01687ad032a0cb402d407b801e1d9c33f81790eca041201ec00f005a1eb40a4402d8a4e0db4007867f005a291452e803d139e01ec0b88a5f08da1ea40c382f70c0e008c4668a31160a0f6203dc00f0d0219fc016836d14ba1dfc0bc80ff00f500f6007867f06da00b452e877f01fe1a040bc803d00f733944ad80e4807b039c007867f06da00b452e877f02f229843108a45133e1a044f5894b12ee149c07f865b0e32297c23687a900f60ccc0ff8a030eca070452d8bf718161944668840d082600f427f8d4511a2233c45688b90e3625ca01ec2ff0a4e00ac45188a70f921f9c150803d0412210c5848b2d0e36309a03dca4514be1ea4530862113d6) (ReplayFast.packedGroup 6 0x89e093815b07e107a60ad812703d10836093815b19350816093815b16f504460ad81270221080e0938cc283e7056c093851e80ff049c03f41e382b626220f0c1270405077e0938cca83ab056c0938cb08313049c0c441c7824e1f3a003c127000d06fe09387cc837b049c3e341a1824e1f2a0b7c1270f8905a6093815b15750566093815b0ff104e60ad81270fe903a6093815b0fdd018e093815b00c503960ad87d0818f056c3f8405182b6014205dc15b0fd902960ad87c8810b056c3f4407d824e247a03ac15b196900de09381c68047049c0ad8b8e802b270c2f6400f8ece28b41b6802302b21e043b38a2d001e28a437b8765143e288409c801508b61e9451185b7010e235450e8a27104228940b480c514360a2414389e513fa1ce431240158ece1d9450f8a210bbe008c0ac8a2d001e28a437b81a1125622e4472801514461ebc01b8a1b0876198c2f6870b064e28944af8a1c806f1d9c00a8a230eca287c51085df0272008c51680370582247433c8739005601d46488a26806f1d9c516800f0eca287c51085df004605640d0892902722894310803713fa1d8426a40378ece28b40078a290eca287c5108a2502d2005451185df004605640d0892b096616dc513802b143a029447640158ece28b40078765143e28842ef802302b206844948881125622e409c8a290bfe173c4158a1b006e289403e89fd002a00ac50e80618aae0a0a00ac767145a003c3b28d810aee005201bc76714421d9450f8a2d001e177c0118159034224ac45c85cf143617fc49788d3115a04e448e8679010a03a41ae40238ece28b40078a290eca287c030805500a6031c01b8a2306da2884161892b117202ec06387670eca287c516800f145201841b68a21058624bc469892b115a008c4fe813300aa014c01b8a23027201f448e867906ba021203eca29128228940b4815b024e1d8431086f70efe0b0c495892d11b62394416856d121202e410382c919a62b1201bc00f006e0cc403e86e8818f1d9c5168061001e28a43d285bd144501863b38a2d004627f40078a290dee1d9450f80610f46116c3d2806d06da0dcc51183951442331410285b70efe177c5128169104228743d08e191256286c14482f680c31d9c516802313fa003c5148765143e01843a4874d00561d84512891d00fa286c51180e51c8902ee2e78a1a80c3049c3b38a2d004627f4199800f14521d9450f894106da288409c80bb0efe177c161892b1252239447880c7144e2bbc648848514360b2416387cb0f8e213441d81bd170200dc50c8a2300c218cc48e8047143901865138a29058624b437b8a2502de0c8c057806103d906f651486f70d5e14ac24a816915ce2f32063c7670eca28b40de836d0272287c51085df001e28a4161802313fa0ccc34883310da625ac5118b8100b2286406385bf143906f63b38a2d001e28a43b2847d06da02ee50f8a2102721dfc2ef80bb058506863c08a14831b063406e8106816702cc175416185020c3a093cced1309048618e8b030cee07641c08ae081f7209c034c1d7198d0176120823d024e0484248805880531b1c00787b515ea284c034802900ba1e42034c6c70f6a2bd40078aa315f606fc589867708a900a600786c70f6a299c3c8800f0f6a2bdc53b84110c421b1c57a8a1300561c641b98a4116e20b1401485170f0e03ec03482bb104a27e446b8bd081f712f4589406982b6003c1b98a410e322c4c5b880290f0e1ed457b8a770a2e1b1c57a8a13058a12941ac865f08221884015869112c6261470886f1069620943ae88e311ae215414586530caa37ec21b81a10386326c11989210681017658987b50d8e003c2858981154601744fc868319b10176007837314821c645b880290f0e1ed457b8a770a2e0b1401586210382198402e8825168501760e08621001e1ed457b8a770e322c4c5b880290a2e0dcc52082c5094a0d6401586910f0201a4542882510b228ac589850b001e0dcc52082c506b21ed457b8a7700561b1c2b382e313be027c2b880fb00b901a60ad800f14821e0433081c1058a29dc01589630e32151428a88df00d220941a5886b0052235c42c88b711c6177c31c87430ace0b8c2d2872f0d7e14bc051824f19ce0cfc0b0884080532a3c0078a908033056c00c80290fd501b61b9806d0f21048e0918058836b07640d6415b82b626f20d6c3831bad05e61c7829508ba1b34323896d00ea331c25a417184be30920afc98512c62af20a5c7b715ed040e2e9822682032bec0df893504a219f45be409d8fa21fb440f87cb07e6057a047c0b50a85004e00980c0810b32243b28679013a0fd40bc872d133a02140a581010206021433c809d07ea05e43b38af308a205c450e8a97011e282a0bcc38f0d9a243c32383b90d5505c63b3858307ea021460e814b020219e40158ad1125624bc45688b911a6287450f8c1f0aae1024301847102ad011e49788d3125622e44568c1f0aae05e441482990e36011c48f4103983a07540218103151229bc4eb8a7d141632e45618bbe82071e5c561855f00561e5c495892f1172234c08186070c061524278843508ea102429881ac829705c404283f5013a19e43d88b810f1e0dcc0df814b0ece1d94371852b072a053439681d5183a1e84142892b065a12fa0b8c085013a00ac0ac87670369021633c87af12e2)))) (q (q (q (ReplayFast.packedGroup 6 0x2120f1c0a51a0d048e0f182c902450a060f681a5000a2e6a07cc97f0b8603e2135c30d12fe170c26b4107820e121a131c34f047a331a123c2c9034105861f383e30f6a058211fc30d164225445f4421b91e21a8a091c5211105017611f823d00ba0d5c2478601024501be1d3806e842f1edc0438af504d62e0a0b5c5790d0605aa104c00f145500e631086f70cd624ac49688db108a2394484863d04122314393840900722f8a0f9c7a31af106360158a770a2e0d820bbc74b00d61a720b5c21b05660d5a0aac247071d050e23f8590826f1be4612411b8592046a098caf918a9042e0bd839d04f9041e0d0889a81fb177c3108af1116a21bc0f985a50e5e34442c8843f02a902f62ef8b0510de1bec05e85931036046a07bc86f1581011e49788d3178a296c0238a0281e3023409b811a81df206c0b440eb80561e9c162878105ce11bc4958929105a23c428b858f064a29ca06ec781059a0cec0de87a10bc605a2060c929110224ac4568535026e164a05ec1f504fe05a205ac4cf027217ba04ac13b011f13f402888a680f3100c323401d814602ac12d401380d60f82004c009171a052c1c18dcf0b5a007457b87a31afa2a6c62f8012803b2bdc2d68cc7047a31740a183d102d62d72004caf70f4635f40a58b8d001216b46b48a9b00272ab453389df1522174414040099afa2e345568b8d002600746be807914ce2bdc3d18d7d150a2a8c1bf827500122a4203ccd7d14ce052c6be8a9b1afa0c3a00ec14b1afa2e344938de500272bdc3d18d7d0ad21e240098cc70b7e16b43c68079003a03746f64079847a11ac10f80c1092e03aa009caf70ad21e240a5808f06e6331c2df85ad002608f403c80b5012a0d3c1ea83d1020d01e62b4841b088e02f45d687c300f203c4239408f8ad2023c6be8a4081bb35f43dd868f04e9007619485ad02962bdc6be85c1198e16fc009878d056a00742a080b5017a03741ab85f91bde2e6415484e301de154a06ec0dd0ea205dc1488552817b112c61d401d856a0ca45d6818d0262007421184030ed21aac4b686870216085a00ec0950039023e2d6814b011e0ca402080bd0da616fc00987c301ee2eb4084841b012903de05a84470a7d023e6be8af70f46052c4a787bb0d9a0a2c21485c1198e004c3c6864d1a76150c047829104c6243c24b84731ada03f407b87151bde0f8a05ec0bd055d09d6366838f0c8e10ac21185ad04ea030211dc7a30f21004e2df8cc70b5a08ec00942af86520be214dc1b70c790a5605e814d18cd08763c186f30b961254669872301fe105210dc041062e0a5402c84dd0836086c0f884cd057d086e10d826304390a56212850108f50a46202844b1c9505460078a90820b0544082428982b20b940f6427584ba331a0c9cb131b6d00f6116822900790626117816e80d7003c0354155852a1222099c8970109022606388fd0d8101e658685f880d701ac3dd8ab1005601e417b87a300560a442db8e5680f30b8454882af08fa01e4533813302aa0222099c06b0f762ac41708a91055e1b3436b872d011310842b9407980f227e403587bb15620b84548847d005610a40be8aa90dfe11fc241848512c60abc23e802b0e9a1d2c3a48cc70b6e092c4488a9b0ba201ec6de892b1252079c47288810ca6164c21a8cb3011201d40b78113010901e60358a130f762ac41708a91055e01e40c489630d5e14ac36686d702660df41c38aa90e5a2ab45208a55090611fc2378117044e16345e64189956200ac2db847d00d61eec0aa807906b22ac41708a9112c600ac3a7874d0e922a6c2e88797125221a444085bf0f1a2c4c6ba895f14aa290455483990511055637886ff032504d62df8cc70f1a2d9203cc06b0f762ac41708a9100560c5453385c1198e16dc29581d70f2201e433b8ae080f30abc3a587491536174414d874d155a1f0437b84fb05020ef43cb8d8f125624a449688e51102242432a859300f2055409a827503110c5603587bb156200ac07dc67d0b8214ac07d430f835e2a12176c6f705d901ae55882e1152200ac3a68a2b0ed22a142ef85bf0b6e25fc54d82dd13be246c0358a551cae061c30388cf119a22045828b73053a2902035c76900562ac42db85bf12fe0b7448d82e115222a142ef82af08fa1d343a58b8d0c2a379c556854100d61bdc6a8840685c30b84558429180560a443c842f78b8214aa157c2af05ee329c29585c100550bde015865b055e329c663800f1682192453381d70cce27e2157c2af05e7003c3dd42af801e2a8c1578ca7005636040078ca7005628ac171c30b127e331a170c5ad0055038e66382b901c50b060078cbc855f19844fc4295913205a206cc0d91bb10a462df8b12851710a4217817c8513008c19f42878c521df437b845f0f2e24ac49488e511e2194c26885ca807f0d5c1d8803e839f09a40e7830d01650a16415803c850706140bf881901090a0637b8b37199101a6034864884db06fc40f426186ce1baa12fc7a5008d096e0b7808482bf04e4042415b8c42260a093c15b02bd0276093815b0139011e0938046819b049c0ad80cc8483049c0ad829081ff049c0ad80fe807b056c093803c812f056c04b420b82b6082a079c15b01e5000e0ad8002817f049c0ad80be846f049c0ad89ba8467056c42041eb82b607aa0ffc12702b607fa0fbc12703ed) (ReplayFast.packedGroup 6 0x6263c883cd1625060e1048633194e2ce419686230d72000410086af0d6e097c06f800f02361df40c485e90456060c016875d0356208c6a687d91062218c46b88e7072a066c0dd81c9069219840e088cb1a3a1d0c0f2801f1b36084c18183228337149c18a8b3906520c9c0cd89fb03a9060e1de8b39062a188c35c86330402046c3be86b70d5e14640dd801d03c2077c432888d010a060c1a481c90f4224ac456885d0e86337c31a83070ac614ca0c1c5150652146431982010cc207043a1885f10b2218456988e7160a234c4658aed1a3a19043d0852903ca110c1ca84cb1b3618140c183228377188c11781bb04820d2433081e7128e1fec4754241845e1ed43be81c90f4224a4434824083930f340e4424197e20cfa115c32d06661df41c082a9040724ac0f8c769070d0626319820102d632440c2c51507d505ae3d18af50701046e3be8517105a3534461839f07420a142c840df858a17a406f81138f6a2bd206fc00f05960824166838106762c6449788d301be03963b483aa81bf0cec1cc8381065a1df43b48527062a2ce4194832703de008421f825a80e7032406f807281b70cec16285e90eb60c5459c879112fe0f342e8819d04e624a2039c08b06510006319825f194e137c5c6800080bf2204478805f0b1e0afa02fc88110d20d1434d8594807f1df43d089291a9a0f8443487030a4a02140c4833e8003329c26f8001079d0056196800f002a0382000c381067618cc653832d04be1ae435b83150ba20cf4007811307361e7c49788d300be06142e8833b07361e7c494888112621f6c478892b065a1df4104832304e20d5c157828f0676137c1968b3902e6090406d85e900020bf41b4876905f60d2419481f10a3a2f6c01f405f862a17441c0833b07361e7c4948881055e24c43ed892f11a623c449588e5051e137c3be8b3900e608ac1918209048217a400082fd06d20d2402f832b0af20a540b5405f8bda0faa000c85d0c46000413080e50176207c101811b00bd09061bc82dc84570e0419d8315030b039c0c3860705820d4a08dc2f91059017e02f86a30456080c2ca811b1059044e0078ca709be0cf418a8381065a188c089828f065a120c2e8877d0f2e24a444088f10b2a1a8c08782210b7e35d41aa4113801e0c542e8838106760cb435c86b70d622ce430d892f11a609041048b390226057e0c2817f02bd044e2e8861b1252220449588e50efa2ce46c783df03c613fc45081390226164c28e83eb8ed20ca21efc65f08ae190219ec31506760f7c19d839906660c542e8832d0efa1ae435b8623167221a444083eb07e201ac34d83e70b260cf46a643f1862a174459c832d0d6e1ae41f588f111021df431182be87d722042e883e287cf1d6c2c78346857f1a8c2c8822f0a460afa1f1c77d0e0a1c1c3498595022e04540af42b58efa1a5415a820487c32204434882b022a1f721efc92903390cf614782cb05c909ce3c1888104e612142c842739102220c56082cb0419097e19682ad0d6232a2124c8f111021d6c3ac87550d420cf42cb41d18cee0adc0e8873f0492075c1484249851a0922025c78317be2d5c47188e511b2220447889070c721a7456f81b319a61c8c24284150346012a0dcc723095e1c9a0c8c57f008211cc0dc85090a0601dc6ba8190812f1d8c12f404b84e6025a024c5d7009100f6025803c80030b1c00042ed8cca0bb2057c7a7015d059e0bd816680bb349402e41438f06050a029c05307f10f6e2c485c48023162400841518b121272095c12b02a10f662d5815087af16bc0a843d58b6605421e9c59f02a10f462ce8150824b04940a84129825205421e7c5ad02a10f362d88150879717cc0a843b98b4e05421dbc49902a10ece2f8815083ff126c0a840ff8926054204ec877194d006e00d809c812f093407f40498dee07fa01ec049012d000e3c1803c8003000400142ed8f4e0bb2057c6f5015d0aa670683cc8183145c06041678bc2059a030c75f00c10a8e33b887c84cb1ea41544193895a09920a1c5170285015e02b8192803b006c00e40cd967203320fac77f03e908de1bc82a284331e9c10c41498f52052202dc7b700b5007e00f823681f30c3407c423b8476329a0a7c30b029d084e3b1821284b31edc12c41b38f0606ca05cc76101710abe3a482ae876316840a843af8e5a0ab41968ca90c361df42cd8ade875b1e043cd400f801e37320c6c00f0319020600780808757003c6dc4127801e049a1d4c00f1cb10e9e007848c8717003c1e940d7801e035a1c3c00f11bd0e060078e5686ef003c7004279801e09e21b6c00f1bd90dae0078de486d3003c4d34361801e18ea1aec00f124d0d4e007891a86a3003c2c24349801e27e219dc00f14a90cc600787c0865b003c554432b801e299a194c00f15090c9e0078ab28647003c4ef4321801e1a3a18ec00f15690b7e16f827f02710c6e13f8232863331ec28e80910fae20bc4298592837f034421f81bf101d0c560078a9a861f045404242f9859205b202ec6a700ba1a9217bc77f0b310b96007896314822aa408c811502d90b8621d851d17810afe1068594807b1a7c01e869c856b045c1a142b383622222157c74d00d61642098c13118310aa60bf839d078905b6242847f04b505060b686ab0d4e0504273819085230adc137428b86b235d41e584a5030a)) (q (ReplayFast.packedGroup 6 0x31e13e8b1106b224ac68182ee81571abc3244069800a000465486af194e02ac034828f058a0bfc2f4406981060cc433b806881570014022875b0156031c10440d187aa03b2063c5e909be0c8c1c0833b062a03944e040ab808a0e2c26f8001194e001419d83810eb61d3c65481d9001e02ac147820916322044495809f120102ae1bc8cad0411027611b837905d60ba44a880e8808b082402287690139011602284df000a0e043a7800119521abc6d58331194e020c21782ff06d90276194831506c200141c0875b065a0cac042c0e115f235aa022c0450a4e01c61608326808b0b04022404787ba036c147401b994e0e043ad874f0eaa2ce435782c5058e0b2400d87191622014449588ad13f5006e1478381055a0cc45c88791125624a46ba88ad11020f344fd8535003614c2022c0e7008e17a400083ab000a0e043aa832d008a24ac0594045994e0eac19480e707021d6c3a78ca9062a22e42a58091008a01c404e854c808b024406483150e9e0e041948085194e0eac29380e706761d6465486af051e08241cc829d061a09ac04e893100421f6c02287190d6a0cc406d4045994e0e0419d8ca916720ab4028813d0136094c12b8351008a2d541e340719172152426588ad07ba0cc429882110e320a640c9404787560ca4002838106761d6c3a78755062a0cb459c8cd1008e22840388085015602cc49588ad11721524265821109fd02ce007879681570b2404e83ab0c060c5204ec3290eb61d5446888cd11722c1437d82b10165021625784b10a9a22ac60f40718d6a1acc0424047875600141c0833b06520c5466882c9058e1d6c3aa8001065a2ce40b7804706ca094c0388879013a0e740bf83c6813b2024068820513d2022a038cb050df60b7a023c3290e9e1d5418a8b39008e0144257840b11561532028c05111fe1b0a023c2cf07560ca418a8047176d00160008ca9000a01c404e80ab194d02ce3ad875506520eac18d854a8157082414782c50bd20c4c16582cd09be039c59c83830c2a06b4135809f03a602cc1f781bd0ed2202c19483ab064e0f343ad874f0eaa2ecc45488b510de339c2c9815d01a10276104807109be00140008315065a1abc3b483ab013a329c3b483290e9e1d5465483730f221e8c3da83cd055a09ac5db85e9008f011c2288096813b0c543578ca706e621dc3c8810f0f461ed4396801c80e300140008ca90d5e02741e783d9015601c410440ab851e08241c982c50bd102760008ca9013a0a3c16280990bd10276104809d04121da41d583290eb61d540008ca9065a043c2c988811252329c04187a30cda2e341564005800a082204cc2ff194d00160028ca680e30e941ec83d706e20dbc02c834f04ba08e418f812a800b000465486af000a0a3c16285e906120e0c3aa831502d6044c39682ff020a137c1c580d911620f3445485d118d10016191831506e60e9443b8791069e043c0a38c3d0f461ed4396801d000a0f344c98160800b0dcc3c887b510ee051c08783a5069e0c2418885e9121e001411c812b0c9a192420e8320803b1d6c3aa85d1025a1e5a002c75b0eaa331c02c84df079a2e5c2e880f7115100063578633194e097c06f828f00021ed46274001800a1d6c06f8001065a1df465386b90d6e188c18a8b3907020cec0388099058e0824588892b125224c445688e511e21f6c07c82d705a602ac00e826507860f140638085040a214457386a309020fdc0af8bf50cb103e631982010a4e03bc29a4099994e000406f85e901320a3c2f485270c66082418682f5030903b61e680588133037c1478ca7065a1adc35c8001000a01c41c08099041103a61aa82d9056502661bc852701de22c44548b05162101c61478633065a0e5410480ed01d217a41bc830d19fa2c840a382e905d60e8c15981b101f201c404c8011079903a619d852707021d6c18a8b39058e0b2407480ef8ed20c9a074c39d073603bc0af813901d2021440f89fb01560d9c58488ad0fe6233c08f85d1004103be3be87050bb61e5c4958929115a23c44fd80c7010a21440b7823109022b6a076c33b072a149c1c0875b051e18cc100831506460e2c0c285e9059200661ce839b138200642e885db01de047a00cc0a90602061c1ce839b13822e5c07685db116600641b3813e830b0de467e8b2112a20bac177830b074500161048001030a18cc65380df051e0004100832d0efa097c35c86230d5e20b4495800516220e040f081c9874a0822002c315065a0a3c00781c90bb617742eb86230efa18cc100888311c620b44798133072a078419d839b02d20564425888f03ce08c40d280050cb22cf432f844283cf05a444c877d0c462b6c5cd800507ee2eac32c8661051107863da806c8393188c319820102661df418a8d4d19220e543d1838102d60dcc2f483d5079a028402c832305720f940c1c313041104ce3be83150ba2145c6a68c91105a0e541c088c306e62da456040df8c660004196825f194e1ae435b86af01be060c09985e9062a17442ed85dd0c6608041968623001e066c3be838106762c641cc835b125624a4416862f10d2146c0e4833e82670c542ed85dd0ba2037c3198201065a1df43118b3902d6044c19d8399001e2c444958929105a18bc43488f10a3604cc0e4c22d045e049a099c33f17360d7c09941bb87960ecc1ab419b8f6a) (ReplayFast.packedGroup 6 0x2ce446a833b017e05cc14783b90bbe029a05fc001194e0ee4000805104be329c19682ad0d6a0b0419488d507520cec37986290bbe32e449488810efa149c0158b390b76029c560828f021e063a04ec0510e5a0cb43be82c1013a114426383290a2a149c01582ad0d66097c6538209000217fc59c85c70c5202fc46a833b07520b9c4958929125a23941c3834b12120b3416585e9029e0d2415386650e4e081c27e80c78342229205fc77d0a060ca428a85270d5e0a3c01a87a30772184430e86170bbe32e4495892911722394440859108fa13bc21a8bab18aa15443328279019205d41a4409d8582014465382ad00020ca41958559065a2bbc47488311a2a0ee2032c09d00c9029e28b877d07321e844948881028609ca03fc517167222041398ac1051e01e6087835480e7177c385405180e60b0403c8ca70c66137c19485150056015c19d871900020cb459c87b3077230941ba878304960a3c2ef839912b617a41ad82c500a201fc0a18699118e215419f407980e6137c16083290a2a00ac02b833b00020cb459c8ca7195220841dc8c250d6e1ae43c185df00fe01e4147839904e60b1416682cb12521e8434a87070e0a0f8c46188c7115a21540538343056a0c3a053c51506be082c05d801f02d2200c29c8167015901fe3c1882d1186164c2c8810f0d2635341ca839912720a3a02bc00100fe015c26f407f814e0004653807f0f7e2daa03fc001194e309415c83b90a2e08240538527005601fc3df832d07d22e941f683a5054217a4189828f0a0e0c8c30f80a90aaa18a40d5827a81570d2c2f440a780022514653407f8002082465389450f7e3094309860f026e0ae427682a107d101e6672800080a3145c028811500f221ac46183470d36165a03cc5170c5e20b431886990d2e08340cc40738002015e2db8ca6808f0c5419d8381179501163328348807f0eac195832906d60b8200cc5911002181a002c3271335000600c84df005600140008ca9065a1abc0228073007e011c1c0805f194e01d4198805703760f541e6878d00b2075c11a829080af19dc02b81250c8e130415140578cee0ec41ea83cd00f2127c43a805909b60adc36d40478d5e0004654800500320114039803f065a18a400784df00561df403f805f194e011c2e383d5079a01640eb8e5300ae06ec110823901320e541a68b11076224a423e821a8133153c324864d025204ac1e9867d080238bc1ab403f84120a3c35780011952001400c804500e607f41968629001e137c015877d062a2ce401f833b07022c641cc892b125224c4317882d10d21f6c28d809d067e0d0404c822d049e08bc35981bd03420a0c088883b078e176c0f6871d1b7902761ac835b137217a204cc51b067e0d04116824f045e077c0d0885711f2207415586c3078e01340bf811c807f1abc0008ca9000a00640228073065a00ac26f86af007e01fe3d18189194d01ce196862909be00ac3be83150a2e17440c68c91116e1e8c1bb838102420aec33b85e9057a0284191820900e62c92022c01909be00ac1968005008a0e0403440758f220f346ba4045808a0a3c1968629001e006426f802b000a1abc03a87a3194e04cc0c44075865a006426f802b000a01a601f820880bf0ca41d58e32808f18a4099819a808b08241968315000a006401584df001e0d2402286af194e011c1c0803e808f06243d1803e808b18a43be8b390a2e1744416875d1a9a046c46183a1073e09541278ac10b220464242848300ea1fec093403f8c521df40f8892b01ca186a00cc019194d006e2118646803300640008ca9065a1df400283150036020c3d187b5079e1744622892911020abc648851d00770b04194401b851e00640008ca9065a001418a83cf0ba2331c1c2824b05fe17a43be8b390d5e18a437f8b8d055a08ec3598bb7125221a444088f1055e0afc441869b0906017c1f3836303a90066000832d000a003c18a8381003224a44408869125622e43148ca719521abc104836100360a3c04183311b560cac1e785cf07d5006e653838106761df46548b390d5e0e6417f8cc7079e17a412582af06b600fc00b833f0d6603ec0eb8221055a0a4433b813480330d8430d4005800232a400c8099065a0c543aa875b000a0e0419d80450646061c00c80690e9e253c147801b0bd2082416482c700860d240008ca9167200ec2788ca701060cc438c807f008e155457f835c80ff0d941b38050808f0c140c3827d02160e6c02388cd10f2181c68f807f117a1b0a023cb0515e202d433380bf175500ee191833b062a061c1c08315001e03946c7401b895e12ac65383cf0ba218244008590803301141918005067601a41a48305062a061c1c0874f00020cb426f838b007617a44a780a90036006425784b10fa9006e12a82571a3e2cbc16d4019862a0cec16483810eb61d3c00c801a8077137c00287590e9e0004654832d0d5e00ec1568331194e1ad4359804680771c64022838b09be0c8c002833b00d20d241828315030e0e043ad874f00020cb459c803b04fa2c4412b892b125e22b4469860d014e014201dc00f000232a401d81db000a0cec18a8381072a0e641478ca71642043c0a3801d01d900ee0008ca9008a0e2c1918005067601a41a48305062a061c1c0832d015619d4195803b018e329c19d8399051e08241ca823f0139))) (q (q (ReplayFast.packedGroup 6 0x81c01e872f1106135416582cd02de071c41988a1107e07140f68aeb053e088a00ac02f011e11441d485ff002600ac59c833b055a137c65483290a2a025404185e9016624ac494892d1262236c47289090fb60c743108641186a081c397843503ca082402180bd002a1dfc19a838701520b242bf81bd107607b415381c10071010e2f48ca90676004c01582fd06020da419183490082064403b8409072218dc35786aa802b2ce419488e5067617a4310872f04120ab461a81e50c8210d446d80b91172217400984df0d2211442ff802b017a018c3aa8b93014a010c14b82a70692005418b804103220854204829a802b137c194851504f20052031cb3911ca0ca4310872f017a081c61a88db0172145419a80a7070e0e7416481bd107607b4153806281530ca42ef877f125622e442e88ad09be00ac13c832318960304054895501960e5c00f40bd87360a7c09d87230d7a010a059c3a919720ee2057c71b03d5010e0dc8042814b05a409c80a501e6104c60440a782d222640ac86210a2a236419a88830246016c20683ff0c6e12ac2454083810600ba04ac02f0de201fe10f8c2480c71c9c0dc8094805f004c031833b055a1cb46548821051e00bc2f480eb077100be009808f00c60cec147882119521cb426f82ad065a01447068451075217fc01582cf063a0e6458c85a9031624ac494892d11b623c44848ba30c722b7c390802f0992068c41b4063858201fc00985ff011e014422883a90056208418e8b3906760cb415684df0e5a32a419485e90efa02bc143851500c624ac494892d11b6029c4848ba3114a2382031c32d0a2a0ab4396877d050e2ce465c8c59043205a40318159113220fc05388e301ae0a24140856d11e5029e46c8883130e103402d407f86f20ea4009802b07723094125832d055a137c3968ca910420ca43be866d0bbe24a444088f102862b7c110807e811f004c1d4808f007501e61bc8078811f0ab419584df0ab20dfc1dc408386f222fc03ccc25047a0502021c08f0e4d006e3c082668033145c64240159a220c8a009c0130b6e0e02009c0150b6e006c00986cd12be36ac1984013802a006c00c833b0b6e0144196800f00860a3c1cc801301f6253a021c015003616dc04180d50661006e2db8315003217a419d801500f21b344af833100860a3c162835b0f020e641e7819d125221a419f82210d561a9c0d3872b0036191c215815080870b042db831500f20f3c2e8877f002a257c198832b00320ca41b5843b0b9e04c445c8395125600cc021814518ba1bc46ba837d0dce077433b8c6280f30cac2db82c1065a0c5419483ab010a14741e7405b858e091a00ac2c1003217a419d8015051e0e641628ca905e60ca40ad83ce80871e6c1ca8262802b0b042db8329075600541e7877f0a3a010c4948881009b03d4663878d0b2608f403c404381ea0f3c3bf879b072a1e3413140158b6e0eac1948ca9003217a419d801505e60cb4410877d008624ac4948881079e14742b6882d059201341cd839d00b61214241812680b71df42c8404d803217a4021892b065a1df419483cf0a3a20b4164833b0ada24c43ed892911e2236c0288b3906661144293800f0d3e1a7424281a102de21344428ae7082a18fc16a82d10785010e196877d0b6e0eac059401585820f3c00a801905e60cec2f4832919520a3c162839902b5005600a8cc7079e16dc3bf832b06520c5428e8c5d072a157200ac5b706560ca46548015062900d606d8129065d006600c8043006900c60bd8030806732e43cb85d114f9006602d80330f1a16dc10482dd06460cec18a818700b61a4459c82ff19520f3c663877f0ba21a341a486210cc21da419483530a3a0914303801911a2233403588b9160a03f418c819d009a02f202dc5b7062a0cec1048cc707120b741918187065a0f3c2e882c106a6181c4668b0500f5010e4ad83a8806b07cc4f140318302089a011c4df0a2e00ac3c1869100a22ce4411882d11ea230c011869e80230e643be87a1014e24a411488f10929000e008833b0dfe18a41dc85b709be145c612824b00561df43488051167200c4416886b11e61a7424a848519ca0a3c1cc80a7045e178c0014031984a1b7c3d98035184a0a3c16283bb0bd100463d986ff0d220144314805b00220cac1dc85b7184a251426f83a70dbe145c47d8ca919ca07441a48667018a00ea008c05b04b2010c1a4850d0f661df437f869100a218a459c83b90b6e30944a281370b7a00ac26f824b05721b7c01885170e8e235432d8ca901d21864008871704e20a4c146826f036e2bac46b8b0515e22b744128bab128e1a7424a81b307ee03745a6828e802332a426f851700561df437f869100a218a459c84c709d611cc2048513130e15d41f7801111ae2c145788add0b4a251c24a820901ba21dc14740e989be145c015850d0efa1a440288b3907d20e5448b835709c215542b583290392177c14787a11a9a0b341658929018205b4124405b832a060c02d40e7862a0ddc03d4003851e0cb4028869f045a1a7459c800309060b941af897d024d036e09280db0d5a04aa06fc6f70559036e0ff86a481b3069c037c23d08d601bc1e985ea817f188437b8afc813b03ec65340518002329c02885b709bd0146000820900a2097c653832d055a1ad41608329013a1bcc31485270056) (ReplayFast.packedGroup 6 0x137c28b800d062a1744104838100560de420c88a9119a14d4023809f0aca0c8a003c001000e00540068381002600ac008800f0bd20a3c00b8677005f0e3c0eb80d0801f14b40bc8675126e03fc25a87df001d001e0008015001a0e04009802b0676137c6548209005e0a3c3c08399000e17a41628031075a18841014031801a03941044007802a0004104802f051e32a419d8719001a0e04009862101ca00c4252876907320eb449788d312561e0426f8315167200ac1938329070e14540f7855d0ca20b34165843f000e229c27f81490c16061c1d6892b11721e0426f8315167200ac1938329070e14540f7854b059a0b2c0df4031802a0004104802f051e00341c0833b07320eb449788d30026137c363897f07aa011c02c8323061a0ba40e781ff12d900461e68001002a1b1c01a8010805f1b1c01a83cd002335d41aa823d001f0f5402c4001801a004c038832d001a004c00084df062a0cec59c8381005600bc2e88517006e17a4007807b00223244494892f006200e64698102806f137c28b83150ba20cb43be802b001e18a403d801119220074494828f021e23c41bc82f10d3d00be104832d0efa0034009800109be0c540178633070200ac00787690c520ca41d580e10a2a24ac49480850ca222b4478869d15ca307a018c8810f06145c2c8801f090a016c40e401f8a2e2c2400f402f801a004c038800d062a004c26f802f19520054000833b0e320e0401585170ba20cb43be8b39001e01ec64888fb003a24ac494892f0182024c45688f111a61f8c29881b3092a040c301840d03c606a41128126805f00340098071065a0034009838109be00ac017875b00d100be009802b001a0e0426f8001065a2084654800f058200863be831516720ca41d5805f016e03843288091125624a445688b911e21f8c0ab84950d3a10fc0d48106803f220429a80f11581006e6d380d0802b00341c0801306620c5415684df01be007c00a801b0efe17443cb81fb004200ea00ac015001a0cc400f8afb02a614b41c0801300560db4017838c803f0b046548621063a037c00984df055a003418a833b16720054198838100560c9c19483ab0a2a0184600801f087e11042f48cd1066e012414788db017200c4497893111a61f6c01b839d0736029201bc2ad1952004c26f8b39067601244728c3503ca22e404580c90bd208240d7832b00c200dc191803905fa0da417d834902e601041db807707aa225201cc0491172022c28a88ad0fc6236c05c88e50c4202bc0bf8149019e0f2438f81e8806f25d40fb403198b2083c052402f84d20402013c6cd0d4e1a9448784b51269007e1ea83cd12fe331200ac00d06620e04009833b055a137c00f82c1065a18a43be8051062a0ca41d580e110261454010892906560a3c10480150155007e009800d07020cec160831d19520cb43148051055a0c540158329075603846de83af179a23b4494892f034a0a94469801e804318cc1ee80970bd1007e3be84df062a00ac1938329075614541bd80211106024400f401b80ea0f54295400d802600ac00682090676137c018802f1952009c3b4895b0bd20a3c16283990036188436387b306520e1c28a892b06960ed445b8349006e0ee2008c32d0c52014459c8010805f00bc1dc40378efe177c03987a106561bc428686830e7900c60068003065900be4ad86c70f66339457d8031184200bc61240318f6605c4061402f84d2069c355825102a1009e672800d8582003200ac32d0efa014437b814f069201145de8905120623c45828495180a0b9c110839519fa0a3a006c015011e0ea4009802b0412009c17e802f00621b3419d82ad09be0a3c00d83990dee1e64495885d006e0db42f4867d00ca07341c786470646075c20e857f0082003426680b1021100de0a78349060a0c8c2dd826a80630ea4009833b055a137c1948051065a1cb41478515163224a44968909006217a4314834a8063053c1a48305177a0c8c32d845d04d6015400640278412005404783a9002600ac19d82ad09be0ca428a802f051e006c1cc80310dee2c644958929125a24c442e89090fb60ee401c85e906b60b140138c0d069611bc5da8119006d00e637b8691051e0e6459c863302f2053c32d8349054e0bb409d81b91a1a0222018c33b051e0e6400984df065214541568b39075200ac028832d0e5a2e444958929125a24c447889090fb618a424a846509aa0e1c1a485e90672242c4dc83c3078a09e4191897f0ca21294018402f8026137c1948515055a0cec59c8209002a18cc0478451075217fc015802f0d221b341dc803900f2177c1a480450bd201fc37b82c3054e0bb44958929032e21744728881095e081c02184fd098e132438a82f7021e0432017c3330026137c1948515055a0cec59c8209002a023c22883a90bfe00ac028832d0e5a1df41dc85df19720bb46488929125a0d2444088f1121200bc0a185cb092a06cc2f4848503520b240b781c71142214427e8ae70e49010e45188a5117a016c5e186c0807319f40aa402f86f226e200ac2c1011e11441d485ff002600ac00a801b16720cec15684df19520ca4147851501be0b9c4958929125a2394484802f01020d2415387270372188410389470e5e220c27e82cd018d00be15682e7125a242449588e511b624a46548b3908a207f418e8621186a)) (q (ReplayFast.packedGroup 6 0xd24196858b11ae2b74002877d0e5a2b7c11080090a2e0ee2004c0070692162c46b81ab041200541474003800200a41968003000b08240008009000a0c2400580010f6a006c0898105098a0f6a005c00107061ed46e780e2800b00240008b8d0012003400584df00561da4194851d0bd200043da86d7001e0a3c1628011065a3834314803f000a19d426c401180021ed40038afb08aa2c4a007cc4f000100361798001001200a42f48ca910421da400480010f6a003414783a500d9003600683290a3a0c542e88009000200a4196877d058a13540d5802d116e22a44298b8d09be008c007803901161c1c38280a31696045c119400d801600263b48315001a004419682ad00a20ddc00985d1176e1cb43be892911e205dc49588ad0012000430a809f05fe003e194851d001e137a009c00d001200040d681db01a100460068377001200040d681db03a6185404f830907060c5417f80d10056137c018851700221da4454800f864e14d2006c3eb001a0cb43be80510e5a0ddc0048315000e0d2415680010a221c4c1958929110223c40bb836d10ee00bc0878b4a801b0ddc2f48009000e0d2415686cd05820ca41d5800d0a3a003c1b6828f0e9600ac0358275003e196c48786f705861a9c0d3892b12521c54472888104e2251c103872f05ee046408b8126801f1dfc1d5832900121b341bb8633062a2ce400083a510ee317402e810f198e1bc400e84df00fa00ca006c00700320f3c01b40098012001c00081ad0746005414787810c2a0ddc6548081055a1bdc1f58621013e00041c18315000e0d242a285d70f2e24ac45688b911ca16944a382070e5e00346e783cf06a60c8c0668c4a801b151401583271766137a004c03b0bd232a418a800706920ab40048b45065900261798ca906ee001c1b68315055a004c28e877f0002175c43b810f0dee007405f40078002002446a8001000e002436b867719b21ed415d8045145e2c4c3c8400b80021ed402140098412002426f8ca900020c441608329000e00a4196805705761ed437f881506561a0c5178b1316c20fb41508c6b029a2caa004c007171a0002003c209000200240da85e900161cb41968051000e137c31982c1065218a400685df001e1edc1ba828f058a008a007c5df0c521df4156831506ee039c0e58096801b000400481b50bd2002c39682c10652001c26f8515005623541d58377006a0cdc147400b84120024000802506ee0b04003832707560c5426f863306520ab40da85e9004e1dfc161837f012d001e00482c1002e027419683cf000e0ca42ef832b055a0c541bb8713125e234c5fe400984120004004800b001a0bca005c00b065a0144004852719520c741608329001e16dc2ef832d00a20ab437b8ca90c420c7459c831506ee039c0d78dbd075e012c4768287179a24a449681a504ee093421f888111e2242410e400f8a4e0ca415685b7062a0eac1bb81af0e2623b4143892909520102005c009079e0b04000800902960eac57b87a319520ab41048621065214743bf82c31252220400582af1105002e16083290a3a00040a583ab001617a4006c38305c5002e162804d051d002615686f71952188416083290056137c28a800900a20cb40108ca9055a1bdc004832d0002082418886210f6e058c14783b905820ca400085df00460b142f4821703590026160832909be145401582ad0dee32a4310831d16720004004800d062a0eac193837700c23004007843f051e1e0419b8797017e17a4495892d125e0b34165800b11b622b4472890911a6068419187e31a3a00f409780ba80430c54193837700c20082004c329055a0004195800909be003418a83ab01a5011600087b50dae31ac5c4404383121b7c068404191e20c9201cc517014100de015836c806b00041d28877024a00542e3852b01a20f341e881d71ca608e404c40198d9a000406883cd003100c63668243020a12dc1ed402f800221dc00a812901a20f4c11a823906ae04ac2228c64804f004c013867d005d009e36680d107aa0f3434484b5085a1a9472589e109da349c1d8401f800224d42148008803301bc1db8052802f1b34000842f0011005600083a51699004e00083a510ee317409280ec8023145c20c400f80020f541e686d300b208f406c400d810e0002003c8d50003004c0068381002a00040038209001e0cec077831509be1dfc2e8802b003232a400b877f0ba20674008828e802f145c363892b125222b444085310b22102423e86470cee05f2008c6c70f2e1e6c37883950022005a00cc5170efe17a418a8b390e32009c00c828f12b2067200cc77f0ba20ccc00c8929125e00e400f40198666145c3bf85d103ea09fc3cd801f10f6233c03386070c060b7c1e080b5009e00644548419077e0a2a00fcb090e36007a013c77f0ba2067c45488af16122c1456988cf04fe019c30384f502be188432f81c315d9007e58485170a62103419a826d003d005e02e818e8023026c6318677004d003e104800d002603bc00080110a5a001c00984df0a2e1dfc00683150ba20cec00a800f051e05e40ce8937125211f469040119952001c00984df0a2e1dfc00683150ba20cec16780010d2200ac007828f033a07e44958929125e0304456888111a614d429887e315821644023840d011a132424480ad100e227a007c0070026) (ReplayFast.packedGroup 1 0xca70002001446a8209000a000c00380010f6e18540b281ac800f00144ad8003800a16dc0008005010e000c65484df0bd20bcc41082ad000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h51 h60 h62 h63 h110 h122 h123
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3412,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z964,Z4050,Z964,Z964⟩,(R u65 Z1670 65),Z2444⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3620,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1139 71),Z4127,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1864,Z2691⟩,⟨⟨Z570,Z3823,Z570,Z570⟩,Z1387,Z2038,(R u51 Z2818 51)⟩,⟨⟨Z751,Z3969,Z751,Z751⟩,Z1519,Z2268,(R u63 (R u57 Z3118 57) 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3454,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1004,(R Z4068 u27 27),Z1004,Z1004⟩,Z1725,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z424,Z3689,Z424,Z424⟩,⟨Z1174,Z4149,Z1174,Z1174⟩,(R Z1902 u69 69),Z2725⟩,⟨⟨Z609,Z3868,Z609,Z609⟩,Z1414,(R u57 Z2080 57),Z2880⟩,⟨⟨(R u1 Z795 1),Z3992,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u63 Z1550 63),(R (R Z2328 u105 105) u125 125),(R u63 (R Z3237 u59 59) 63)⟩⟩,⟨⟨⟨Z187,Z3508,Z187,Z187⟩,⟨Z1048,(R Z4087 u60 60),Z1048,Z1048⟩,(R u51 Z1763 51),Z2567⟩,⟨⟨Z466,Z3735,Z466,Z466⟩,Z1213,(R u110 (R u70 Z1949 70) 110),(R Z2778 u62 62)⟩,⟨⟨(R u70 Z661 70),(R Z3909 u27 27),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1451,(R u110 Z2161 110),Z2908⟩,⟨⟨Z860,(R Z4011 u62 62),Z860,Z860⟩,Z1595,(R u110 Z2374 110),(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3569,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1093 70),Z4106,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1833,(R u51 Z2651 51)⟩,⟨⟨Z512,Z3784,Z512,Z512⟩,Z1293,(R u71 Z1994 71),Z2796⟩,⟨⟨(R u7 Z703 7),Z3932,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1486,Z2234,(R u57 Z2955 57)⟩,⟨⟨Z895,(R Z4030 u62 62),Z895,Z895⟩,Z1633,Z2395,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3422,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z977,Z4054,Z977,Z977⟩,Z1693,(R Z2459 u46 46)⟩,⟨⟨Z368,Z3635,Z368,Z368⟩,⟨(R u71 Z1148 71),Z4132,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1875 u5 5),(R Z2695 u115 115)⟩,⟨⟨Z577,Z3829,Z577,Z577⟩,Z1402,Z2048,(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨Z760,(R Z3975 u62 62),Z760,Z760⟩,Z1525,Z2276,(R u110 Z3198 110)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3470,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1013,(R Z4073 u27 27),Z1013,Z1013⟩,Z1733,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z437,Z3707,Z437,Z437⟩,⟨Z1184,(R Z4159 u60 60),Z1184,Z1184⟩,(R u6 Z1912 6),(R Z2750 u125 125)⟩,⟨⟨Z622,Z3882,Z622,Z622⟩,Z1418,Z2119,Z2889⟩,⟨⟨(R u1 Z809 1),Z3997,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1563,(R u110 Z2359 110),(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3517,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1056 u69 69),Z4092,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1777,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z474,Z3756,Z474,Z474⟩,(R u57 Z1226 57),(R u7 Z1962 7),Z2782⟩,⟨⟨(R u70 Z670 70),Z3914,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1456,(R Z2191 u59 59),(R u57 Z2915 57)⟩,⟨⟨Z872,(R Z4017 u27 27),Z872,Z872⟩,Z1612,(R u110 Z2380 110),Z3320⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3591,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1100 70),(R Z4111 u62 62),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1839,Z2659⟩,⟨⟨Z550,Z3791,Z550,Z550⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z2002 71),Z2802⟩,⟨⟨(R u71 Z714 71),Z3942,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1506 u62 62),Z2253,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u51 Z905 51),Z4035,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1637,Z2404,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3433,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,Z4059,Z989,Z989⟩,Z1707,(R u110 Z2464 110)⟩,⟨⟨(R u1 Z382 1),Z3651,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1155 71),(R Z4137 u60 60),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1884,Z2700⟩,⟨⟨Z583,Z3835,Z583,Z583⟩,Z1406,Z2061,(R (R Z2853 u115 115) u127 127)⟩,⟨⟨Z778,Z3982,Z778,Z778⟩,Z1530,(R Z2297 u46 46),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3486,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1025 u5 5),Z4078,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1744,(R u57 Z2506 57)⟩,⟨⟨Z448,Z3713,Z448,Z448⟩,⟨Z1194,(R (R Z4165 u60 60) u62 62),Z1194,Z1194⟩,(R u6 Z1924 6),Z2754⟩,⟨⟨(R Z630 u69 69),Z3886,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1422,(R Z2138 u46 46),Z2898⟩,⟨⟨(R u65 Z824 65),Z4001,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1572,(R u110 Z2363 110),Z3303⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3524,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1069 6),Z4097,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1799,(R u51 Z2606 51)⟩,⟨⟨(R Z495 u27 27),Z3760,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1271,(R u7 Z1971 7),Z2786⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3919,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R (R Z1477 u89 89) u125 125),(R Z2196 u59 59),(R u57 Z2923 57)⟩,⟨⟨Z878,Z4021,Z878,Z878⟩,Z1620,(R u63 Z2385 63),Z3327⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3602,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1110,Z4116,Z1110,Z1110⟩,Z1846,(R Z2673 u60 60)⟩,⟨⟨Z555,Z3803,Z555,Z555⟩,(R Z1321 u122 122),Z2011,Z2806⟩,⟨⟨(R u71 Z726 71),(R Z3950 u27 27),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1510,Z2258,(R u123 Z3085 123)⟩,⟨⟨Z926,Z4040,Z926,Z926⟩,(R u1 Z1644 1),Z2419,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3441,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1000,(R Z4064 u27 27),Z1000,Z1000⟩,Z1720,(R u110 Z2474 110)⟩,⟨⟨(R u65 Z399 65),Z3663,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1164,Z4143,Z1164,Z1164⟩,Z1892,Z2707⟩,⟨⟨Z599,Z3841,Z599,Z599⟩,Z1410,(R u57 Z2072 57),Z2859⟩,⟨⟨Z787,Z3987,Z787,Z787⟩,(R u63 Z1538 63),Z2302,(R u63 (R Z3233 u59 59) 63)⟩⟩,⟨⟨⟨Z141,Z3498,Z141,Z141⟩,⟨Z1035,Z4082,Z1035,Z1035⟩,(R u51 Z1752 51),Z2563⟩,⟨⟨Z457,Z3719,Z457,Z457⟩,Z1204,(R u70 Z1941 70),Z2760⟩,⟨⟨(R u6 Z644 6),Z3904,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1433,(R Z2142 u46 46),Z2904⟩,⟨⟨Z847,Z4007,Z847,Z847⟩,(R Z1585 u127 127),(R u110 Z2368 110),Z3307⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3563,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1079,Z4102,Z1079,Z1079⟩,Z1820,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z504,Z3776,Z504,Z504⟩,Z1283,(R u7 Z1978 7),Z2791⟩,⟨⟨(R u7 Z694 7),Z3925,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1481,Z2225,(R u57 Z2927 57)⟩,⟨⟨Z886,Z4025,Z886,Z886⟩,Z1626,Z2389,Z3337⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3614,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1124 7),(R Z4121 u62 62),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1850,Z2687⟩,⟨⟨Z565,Z3810,Z565,Z565⟩,(R u123 Z1367 123),Z2025,(R u51 Z2813 51)⟩,⟨⟨Z739,Z3959,Z739,Z739⟩,Z1514,Z2264,Z3097⟩,⟨⟨(R Z949 u115 115),(R Z4045 u60 60),(R Z949 u115 115),(R Z949 u115 115)⟩,(R u1 Z1655 1),(R Z2432 u127 127),Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3415,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z966,Z4051,Z966,Z966⟩,(R u65 Z1673 65),(R Z2456 u46 46)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3623,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1142 71),Z4128,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1866,Z2692⟩,⟨⟨Z574,Z3826,Z574,Z574⟩,Z1389,Z2042,(R u51 Z2819 51)⟩,⟨⟨Z752,Z3971,Z752,Z752⟩,Z1520,Z2269,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3458,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1006,(R Z4069 u27 27),Z1006,Z1006⟩,Z1727,(R u57 Z2493 57)⟩,⟨⟨Z431,Z3690,Z431,Z431⟩,⟨Z1176,(R Z4150 u60 60),Z1176,Z1176⟩,(R Z1903 u69 69),Z2726⟩,⟨⟨Z612,Z3875,Z612,Z612⟩,Z1415,(R u57 Z2081 57),Z2881⟩,⟨⟨(R u1 Z798 1),Z3994,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1555 u27 27),(R u110 Z2356 110),Z3264⟩⟩,⟨⟨⟨Z188,Z3509,Z188,Z188⟩,⟨(R Z1051 u69 69),(R Z4088 u62 62),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1768,Z2579⟩,⟨⟨Z469,Z3737,Z469,Z469⟩,Z1214,(R u70 Z1950 70),(R Z2779 u62 62)⟩,⟨⟨(R u70 Z664 70),(R Z3910 u27 27),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1452,(R (R Z2167 u105 105) u122 122),Z2909⟩,⟨⟨Z863,(R Z4012 u62 62),Z863,Z863⟩,Z1609,(R u110 Z2376 110),Z3317⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3570,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1095 70),Z4108,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1836,(R u51 Z2653 51)⟩,⟨⟨Z525,Z3786,Z525,Z525⟩,Z1294,(R u71 Z1997 71),Z2797⟩,⟨⟨(R u7 Z704 7),(R Z3933 u60 60),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1487,Z2236,(R u57 Z2956 57)⟩,⟨⟨Z896,Z4032,Z896,Z896⟩,Z1634,(R u63 Z2398 63),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3424,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z978,Z4055,Z978,Z978⟩,Z1698,Z2460⟩,⟨⟨(R u1 Z370 1),Z3641,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1150 71),Z4133,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1876 u5 5),(R Z2696 u115 115)⟩,⟨⟨Z578,Z3830,Z578,Z578⟩,Z1403,Z2049,(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨Z761,(R Z3976 u62 62),Z761,Z761⟩,Z1526,Z2287,Z3199⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3472,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1017,(R (R Z4074 u27 27) u60 60),Z1017,Z1017⟩,Z1736,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z440,Z3708,Z440,Z440⟩,⟨Z1186,(R Z4160 u62 62),Z1186,Z1186⟩,(R u6 Z1915 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z625,Z3883,Z625,Z625⟩,Z1419,Z2121,Z2890⟩,⟨⟨(R u1 Z811 1),Z3998,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1565,(R u110 Z2360 110),Z3284⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3519,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1057,Z4093,Z1057,Z1057⟩,Z1783,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z478,Z3757,Z478,Z478⟩,(R u57 Z1234 57),(R u7 Z1965 7),Z2783⟩,⟨⟨(R u70 Z673 70),Z3915,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1457,(R Z2193 u59 59),(R u57 Z2916 57)⟩,⟨⟨Z873,Z4018,Z873,Z873⟩,Z1613,(R u110 Z2381 110),Z3321⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3593,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1102 70),Z4113,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1841,Z2660⟩,⟨⟨Z551,Z3792,Z551,Z551⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z2003 71),Z2803⟩,⟨⟨(R u71 Z720 71),Z3945,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1507 u62 62),Z2254,(R (R u123 (R Z3050 u115 115) 123) u127 127)⟩,⟨⟨(R u51 Z911 51),Z4036,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1638,Z2409,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3434,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z990,(R Z4060 u60 60),Z990,Z990⟩,Z1710,(R u110 Z2465 110)⟩,⟨⟨(R u1 Z385 1),Z3652,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1156 71),(R Z4138 u62 62),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1886,Z2703⟩,⟨⟨Z584,Z3837,Z584,Z584⟩,Z1407,Z2063,(R (R Z2854 u115 115) u127 127)⟩,⟨⟨Z781,Z3983,Z781,Z781⟩,Z1531,(R Z2299 u46 46),(R u63 Z3219 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3488,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1027 u5 5),Z4079,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1745,Z2541⟩,⟨⟨Z450,Z3715,Z450,Z450⟩,Z1196,(R u70 Z1935 70),Z2756⟩,⟨⟨Z633,Z3897,Z633,Z633⟩,Z1428,(R Z2139 u46 46),Z2901⟩,⟨⟨(R u65 Z830 65),Z4002,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1582 u127 127),(R u110 Z2365 110),Z3304⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3531,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1073 6),Z4098,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1800,(R (R u51 Z2615 51) u59 59)⟩,⟨⟨(R Z500 u27 27),Z3762,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1272,(R u7 Z1974 7),Z2787⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3920,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R Z1478 u125 125),(R Z2218 u105 105),(R u57 Z2924 57)⟩,⟨⟨Z880,Z4022,Z880,Z880⟩,Z1622,Z2386,Z3328⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3603,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1113 7),Z4118,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1847,Z2684⟩,⟨⟨Z557,Z3805,Z557,Z557⟩,Z1354,Z2019,(R u51 Z2807 51)⟩,⟨⟨(R u71 Z727 71),Z3951,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1511,Z2259,(R u123 Z3087 123)⟩,⟨⟨Z929,Z4041,Z929,Z929⟩,(R u1 Z1647 1),Z2421,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3443,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1001,(R Z4065 u27 27),Z1001,Z1001⟩,Z1721,(R u110 Z2476 110)⟩,⟨⟨(R u65 Z405 65),Z3665,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1168,(R Z4144 u60 60),Z1168,Z1168⟩,Z1895,Z2710⟩,⟨⟨(R Z601 u5 5),Z3854,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1411,(R u57 Z2074 57),Z2869⟩,⟨⟨Z789,Z3989,Z789,Z789⟩,(R u63 Z1543 63),(R u110 Z2304 110),(R u63 (R Z3234 u59 59) 63)⟩⟩,⟨⟨⟨Z161,Z3500,Z161,Z161⟩,⟨Z1037,Z4083,Z1037,Z1037⟩,(R u51 Z1754 51),Z2564⟩,⟨⟨Z459,Z3721,Z459,Z459⟩,Z1207,(R u70 Z1944 70),Z2765⟩,⟨⟨(R u6 Z647 6),Z3905,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1439,(R Z2143 u46 46),Z2905⟩,⟨⟨Z854,Z4008,Z854,Z854⟩,(R Z1586 u127 127),(R u110 Z2369 110),Z3308⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3564,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1086 70),Z4103,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1823,Z2647⟩,⟨⟨Z506,Z3778,Z506,Z506⟩,Z1290,(R u71 Z1988 71),Z2792⟩,⟨⟨(R u7 Z695 7),Z3926,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1482,Z2227,(R u57 Z2928 57)⟩,⟨⟨Z889,Z4027,Z889,Z889⟩,Z1627,(R u63 Z2390 63),Z3339⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3615,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1126 7),Z4123,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1851,Z2688⟩,⟨⟨Z566,Z3811,Z566,Z566⟩,(R Z1369 u89 89),Z2028,(R u63 Z2814 63)⟩,⟨⟨Z745,Z3961,Z745,Z745⟩,Z1516,Z2265,(R Z3104 u122 122)⟩,⟨⟨(R Z950 u115 115),(R Z4046 u62 62),(R Z950 u115 115),(R Z950 u115 115)⟩,(R u1 Z1656 1),(R Z2433 u127 127),Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3417,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z975,Z4052,Z975,Z975⟩,(R u65 Z1679 65),(R Z2457 u46 46)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3632,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1144 71),(R Z4129 u60 60),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1869,Z2693⟩,⟨⟨Z575,Z3827,Z575,Z575⟩,Z1392,Z2043,(R u63 Z2820 63)⟩,⟨⟨Z755,(R Z3973 u60 60),Z755,Z755⟩,Z1522,Z2270,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3467,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1008,(R Z4070 u27 27),Z1008,Z1008⟩,Z1730,(R u57 Z2496 57)⟩,⟨⟨Z433,Z3691,Z433,Z433⟩,⟨Z1178,(R Z4151 u62 62),Z1178,Z1178⟩,Z1905,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z616,Z3880,Z616,Z616⟩,Z1416,(R u57 Z2083 57),Z2883⟩,⟨⟨(R u1 Z804 1),Z3995,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1561,(R u110 Z2357 110),(R u63 Z3272 63)⟩⟩,⟨⟨⟨Z190,Z3510,Z190,Z190⟩,⟨(R Z1053 u69 69),Z4090,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1773,Z2583⟩,⟨⟨Z472,Z3739,Z472,Z472⟩,(R u57 Z1223 57),(R u110 (R u70 Z1951 70) 110),Z2780⟩,⟨⟨(R u70 Z667 70),Z3911,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1453,Z2170,Z2910⟩,⟨⟨Z866,Z4015,Z866,Z866⟩,Z1610,(R u110 Z2377 110),Z3318⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3582,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1097 70),Z4109,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1837,(R u51 Z2654 51)⟩,⟨⟨Z526,Z3787,Z526,Z526⟩,Z1295,(R u71 Z1999 71),Z2800⟩,⟨⟨(R u7 Z706 7),(R Z3934 u60 60),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1492,Z2238,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z898,(R Z4033 u27 27),Z898,Z898⟩,Z1635,(R u63 Z2399 63),Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3425,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z981,Z4056,Z981,Z981⟩,Z1701,(R Z2461 u46 46)⟩,⟨⟨(R u1 Z373 1),Z3644,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1152 71),Z4135,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1879,(R Z2697 u115 115)⟩,⟨⟨Z579,Z3831,Z579,Z579⟩,Z1404,Z2054,Z2835⟩,⟨⟨Z771,Z3980,Z771,Z771⟩,Z1528,Z2291,(R u110 Z3200 110)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3479,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1019,(R (R Z4075 u27 27) u62 62),Z1019,Z1019⟩,Z1741,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z442,Z3710,Z442,Z442⟩,⟨Z1190,(R Z4162 u60 60),Z1190,Z1190⟩,(R u6 Z1918 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z627 u69 69),Z3884,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1420,Z2126,Z2892⟩,⟨⟨Z814,Z3999,Z814,Z814⟩,Z1566,(R u110 Z2361 110),Z3301⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3521,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1060 6),Z4094,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1795 u115 115),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z481,Z3758,Z481,Z481⟩,(R u57 Z1235 57),(R u7 Z1967 7),Z2784⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3916,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1468,(R Z2194 u59 59),(R u57 Z2917 57)⟩,⟨⟨Z875,Z4019,Z875,Z875⟩,Z1614,Z2382,Z3323⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3595,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1103 70),Z4114,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1842,Z2663⟩,⟨⟨Z553,Z3799,Z553,Z553⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z2004 71),Z2804⟩,⟨⟨(R u71 Z721 71),Z3947,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1508,Z2255,(R u123 Z3083 123)⟩,⟨⟨(R Z919 u27 27),Z4037,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1639,Z2410,Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3437,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z998,(R Z4061 u62 62),Z998,Z998⟩,Z1715,(R u110 Z2472 110)⟩,⟨⟨(R u1 Z386 1),Z3654,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1158,Z4140,Z1158,Z1158⟩,Z1889,Z2704⟩,⟨⟨Z590,Z3839,Z590,Z590⟩,Z1408,(R u57 Z2067 57),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨Z784,(R Z3985 u27 27),Z784,Z784⟩,Z1534,(R Z2300 u46 46),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3491,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,Z4080,Z1032,Z1032⟩,Z1746,Z2560⟩,⟨⟨Z451,Z3716,Z451,Z451⟩,Z1200,(R u70 Z1938 70),Z2757⟩,⟨⟨(R u6 Z635 6),Z3901,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1430,(R Z2140 u46 46),Z2902⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4005,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1583 u127 127),(R u110 Z2366 110),Z3305⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3534,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1076 6),(R Z4099 u60 60),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1801,(R (R u51 Z2616 51) u59 59)⟩,⟨⟨Z501,Z3763,Z501,Z501⟩,Z1274,(R u7 Z1976 7),Z2788⟩,⟨⟨(R u7 Z688 7),Z3922,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1479 u89 89) u125 125),Z2223,(R u57 Z2925 57)⟩,⟨⟨Z882,Z4023,Z882,Z882⟩,Z1623,Z2387,Z3333⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3611,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1116 7),Z4119,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1848,Z2685⟩,⟨⟨Z561,Z3806,Z561,Z561⟩,(R u123 Z1355 123),Z2022,(R u63 Z2808 63)⟩,⟨⟨(R u71 Z729 71),Z3953,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1512,Z2261,(R u123 Z3088 123)⟩,⟨⟨(R Z947 u115 115),Z4043,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u1 Z1650 1),(R Z2429 u127 127),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3445,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1002,(R Z4066 u27 27),Z1002,Z1002⟩,Z1722,(R u110 Z2477 110)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3666,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1170,(R Z4145 u62 62),Z1170,Z1170⟩,(R Z1900 u69 69),Z2721⟩,⟨⟨(R Z602 u5 5),Z3861,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1412,(R u57 Z2076 57),Z2872⟩,⟨⟨Z790,Z3990,Z790,Z790⟩,(R u63 Z1544 63),(R u110 Z2306 110),(R u63 Z3235 63)⟩⟩,⟨⟨⟨Z163,Z3501,Z163,Z163⟩,⟨Z1039,Z4085,Z1039,Z1039⟩,(R u51 Z1758 51),Z2565⟩,⟨⟨Z460,Z3722,Z460,Z460⟩,Z1210,(R u110 (R u70 Z1946 70) 110),Z2766⟩,⟨⟨(R u6 Z650 6),Z3906,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1445,(R u110 Z2154 110),Z2906⟩,⟨⟨Z856,(R Z4009 u60 60),Z856,Z856⟩,Z1587,(R u110 Z2371 110),Z3309⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3566,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1089 70),Z4104,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1825,(R u51 Z2648 51)⟩,⟨⟨Z507,Z3780,Z507,Z507⟩,Z1291,(R u71 Z1991 71),Z2793⟩,⟨⟨(R u7 Z697 7),Z3930,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1483,Z2228,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z892,Z4028,Z892,Z892⟩,Z1629,(R u63 Z2392 63),Z3341⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3616,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1127 7),Z4124,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1852,Z2689⟩,⟨⟨Z567,Z3816,Z567,Z567⟩,Z1375,Z2033,(R u63 Z2815 63)⟩,⟨⟨Z746,Z3963,Z746,Z746⟩,Z1517,Z2266,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z951,(R Z4048 u27 27),Z951,Z951⟩,(R u1 Z1659 1),(R Z2434 u127 127),Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3420,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z976,Z4053,Z976,Z976⟩,(R (R Z1687 u105 105) u113 113),(R Z2458 u46 46)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3633,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1146 71),(R Z4130 u62 62),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1874 u5 5),(R Z2694 u115 115)⟩,⟨⟨Z576,Z3828,Z576,Z576⟩,(R (R Z1400 u27 27) u60 60),Z2045,(R u63 Z2821 63)⟩,⟨⟨Z758,(R Z3974 u60 60),Z758,Z758⟩,Z1523,Z2271,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3469,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1009,(R Z4072 u27 27),Z1009,Z1009⟩,Z1731,(R u57 Z2497 57)⟩,⟨⟨Z434,Z3696,Z434,Z434⟩,⟨Z1181,Z4158,Z1181,Z1181⟩,(R u6 Z1909 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z618,Z3881,Z618,Z618⟩,Z1417,Z2117,Z2884⟩,⟨⟨(R u1 Z806 1),Z3996,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1562,(R u110 Z2358 110),(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3512,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1054 u69 69),Z4091,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1774,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z473,Z3741,Z473,Z473⟩,(R u57 Z1225 57),Z1958,Z2781⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3913,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1454,Z2181,Z2911⟩,⟨⟨Z868,Z4016,Z868,Z868⟩,Z1611,(R u110 Z2378 110),Z3319⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3589,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1099 70),(R Z4110 u60 60),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1838,(R u51 Z2657 51)⟩,⟨⟨Z527,Z3789,Z527,Z527⟩,Z1312,(R u71 Z2000 71),Z2801⟩,⟨⟨Z709,(R Z3936 u62 62),Z709,Z709⟩,Z1493,Z2241,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u51 Z902 51),Z4034,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1636,(R u63 Z2401 63),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3427,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,Z4058,Z985,Z985⟩,Z1704,(R u110 Z2463 110)⟩,⟨⟨(R u1 Z379 1),Z3645,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1153 71),Z4136,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1881,(R Z2698 u115 115)⟩,⟨⟨Z580,Z3833,Z580,Z580⟩,Z1405,Z2059,Z2836⟩,⟨⟨Z777,Z3981,Z777,Z777⟩,Z1529,Z2294,(R u110 Z3204 110)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3483,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1022,Z4077,Z1022,Z1022⟩,Z1742,(R u57 Z2505 57)⟩,⟨⟨Z443,Z3712,Z443,Z443⟩,⟨Z1191,(R Z4163 u62 62),Z1191,Z1191⟩,(R u6 Z1921 6),Z2753⟩,⟨⟨(R Z628 u69 69),Z3885,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1421,Z2132,Z2896⟩,⟨⟨(R u65 Z821 65),Z4000,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1571,(R u110 Z2362 110),Z3302⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3522,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1067 6),Z4095,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1798 u115 115),(R Z2593 u122 122)⟩,⟨⟨Z487,Z3759,Z487,Z487⟩,Z1269,(R u7 Z1968 7),Z2785⟩,⟨⟨(R u70 Z676 70),Z3918,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1476 u89 89) u125 125),(R Z2195 u59 59),(R u57 Z2918 57)⟩,⟨⟨Z876,Z4020,Z876,Z876⟩,Z1618,Z2383,Z3325⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3596,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1105,Z4115,Z1105,Z1105⟩,Z1843,Z2666⟩,⟨⟨Z554,Z3801,Z554,Z554⟩,(R (R Z1320 u89 89) u122 122),Z2005,Z2805⟩,⟨⟨(R u71 Z723 71),(R Z3949 u27 27),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1509,Z2257,(R u123 Z3084 123)⟩,⟨⟨Z925,Z4038,Z925,Z925⟩,Z1640,Z2412,Z3376⟩⟩⟩,⟨⟨⟨⟨Z35,Z3439,Z35,Z35⟩,⟨Z999,(R Z4063 u27 27),Z999,Z999⟩,Z1716,(R u110 Z2473 110)⟩,⟨⟨(R u65 Z396 65),Z3661,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1163,Z4142,Z1163,Z1163⟩,Z1890,Z2706⟩,⟨⟨Z596,Z3840,Z596,Z596⟩,Z1409,(R u57 Z2070 57),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨Z786,(R Z3986 u27 27),Z786,Z786⟩,Z1537,(R Z2301 u46 46),(R u63 (R Z3232 u59 59) 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3496,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1034,Z4081,Z1034,Z1034⟩,(R u51 Z1749 51),Z2562⟩,⟨⟨Z453,Z3718,Z453,Z453⟩,Z1202,(R u110 (R u70 Z1940 70) 110),Z2759⟩,⟨⟨(R u6 Z638 6),Z3902,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1431,Z2141,Z2903⟩,⟨⟨Z845,Z4006,Z845,Z845⟩,(R Z1584 u127 127),(R u110 Z2367 110),Z3306⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3545,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1077 6),(R Z4100 u62 62),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1804,(R (R u51 Z2618 51) u59 59)⟩,⟨⟨Z503,Z3775,Z503,Z503⟩,Z1275,(R u7 Z1977 7),Z2790⟩,⟨⟨(R u7 Z691 7),Z3924,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1480 u89 89) u125 125),Z2224,(R u57 Z2926 57)⟩,⟨⟨Z884,Z4024,Z884,Z884⟩,Z1624,(R u63 Z2388 63),Z3335⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3613,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1122 7),(R Z4120 u60 60),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1849,Z2686⟩,⟨⟨Z564,Z3808,Z564,Z564⟩,Z1365,Z2023,(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨(R u71 Z732 71),Z3955,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1513,Z2263,Z3096⟩,⟨⟨(R Z948 u115 115),Z4044,(R Z948 u115 115),(R Z948 u115 115)⟩,(R u1 Z1653 1),(R Z2431 u127 127),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3446,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1003,(R Z4067 u27 27),Z1003,Z1003⟩,Z1724,Z2486⟩,⟨⟨Z421,Z3670,Z421,Z421⟩,⟨Z1172,Z4148,Z1172,Z1172⟩,(R Z1901 u69 69),Z2722⟩,⟨⟨(R Z606 u5 5),Z3866,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1413,(R u57 Z2078 57),Z2875⟩,⟨⟨Z791,Z3991,Z791,Z791⟩,(R u63 Z1549 63),(R u110 Z2311 110),(R u63 (R Z3236 u59 59) 63)⟩⟩,⟨⟨⟨Z164,Z3505,Z164,Z164⟩,⟨Z1045,Z4086,Z1045,Z1045⟩,(R u51 Z1760 51),Z2566⟩,⟨⟨Z463,Z3733,Z463,Z463⟩,Z1212,(R u70 Z1947 70),(R Z2777 u62 62)⟩,⟨⟨(R Z656 u46 46),Z3907,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1450,(R u110 Z2156 110),Z2907⟩,⟨⟨Z858,(R Z4010 u60 60),Z858,Z858⟩,Z1593,(R u110 Z2372 110),Z3310⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3568,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1091 70),Z4105,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1828,(R u51 Z2650 51)⟩,⟨⟨Z510,Z3782,Z510,Z510⟩,Z1292,(R u71 Z1993 71),Z2794⟩,⟨⟨(R u7 Z701 7),Z3931,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1484,Z2230,(R u57 Z2954 57)⟩,⟨⟨Z894,(R Z4029 u60 60),Z894,Z894⟩,Z1631,(R u63 Z2394 63),Z3351⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3619,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1130 7),Z4125,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1860,Z2690⟩,⟨⟨Z569,Z3817,Z569,Z569⟩,Z1386,Z2034,(R u63 (R u51 Z2817 51) 63)⟩,⟨⟨Z749,Z3965,Z749,Z749⟩,Z1518,Z2267,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z952,Z4049,Z952,Z952⟩,Z1661,Z2435,Z3390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
