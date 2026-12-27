import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2438095 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131957033582820) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 3408153) (lf 12013854883) (lf 12013854883)) (node (lf 864792845495992488) (lf 98966247473176) (lf 864792845495992488) (lf 864792845495992488)) (lf 1744981)) (node (node (lf 1433745) (lf 69826572574827) (lf 1433745) (lf 1433745)) (node (lf 89464347790445215167578120) (lf 3375433) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 69823216705583) (lf 12885491776) (lf 69823216705583) (lf 69823216705583)) (lf 1794139)) (node (node (lf 47830433718291) (lf 2007251) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702699) (lf 3506547) (lf 11879702699) (lf 11879702699)) (lf 55531042021443) (lf 14967070879)) (node (node (lf 120409073868947) (lf 1139544861982818492) (lf 120409073868947) (lf 120409073868947)) (node (lf 134702591025317) (lf 10201653272) (lf 134702591025317) (lf 134702591025317)) (lf 1679437) (lf 130307497681093))) (node (node (node (lf 73733) (lf 131407546245291) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 3211559) (lf 95119098552483) (lf 95119098552483)) (node (lf 103916399648923) (lf 102265856147496) (lf 103916399648923) (lf 103916399648923)) (lf 121510330671253)) (node (node (lf 1450129) (lf 132507192058031) (lf 1450129) (lf 1450129)) (node (lf 8560118005452542083208) (lf 3490133) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 140200551866551) (lf 16107044936) (lf 140200551866551) (lf 140200551866551)) (lf 122610245001371)) (node (node (lf 100615985488019) (lf 2023543) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751783081) (lf 3211649) (lf 106114751783081) (lf 106114751783081)) (lf 47833655337027) (lf 14967087265)) (node (node (lf 14832378013) (lf 1148553160883421374) (lf 14832378013) (lf 14832378013)) (node (lf 93696104703966975552176150) (lf 14362402902) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15906480325) (lf 57731273252903))) (node (node (node (lf 1630343) (lf 68726792478765) (lf 1630343) (lf 1630343)) (node (lf 30239321546787) (lf 3326257) (lf 30239321546787) (lf 30239321546787)) (node (lf 68723570860061) (lf 116560312827956) (lf 68723570860061) (lf 68723570860061)) (lf 103367511432038389123694614)) (node (node (lf 12013723795) (lf 1974385) (lf 12013723795) (lf 12013723795)) (node (lf 129205167055019) (lf 3318163) (lf 129205167055019) (lf 129205167055019)) (node (lf 106115691421857) (lf 138552827412566) (lf 106115691421857) (lf 106115691421857)) (lf 12839492372788972978204)) (node (node (lf 84628054252200188107210760) (lf 16577650871) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3691405347) (lf 12080685108) (lf 3691405347) (lf 3691405347)) (lf 44535120453701) (lf 6778806339)) (node (node (lf 10671579287) (lf 3326211) (lf 10671579287) (lf 10671579287)) (node (lf 9076653868811560468630) (lf 10201735192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040714443) (lf 127008828350631))) (node (node (node (lf 1417361) (lf 139104127639725) (lf 1417361) (lf 1417361)) (node (lf 127005338427555) (lf 3440955) (lf 127005338427555) (lf 127005338427555)) (node (lf 139101174472877) (lf 126456051843126) (lf 139101174472877) (lf 139101174472877)) (lf 1777753)) (node (node (lf 99516071190675) (lf 8892402629997261095088) (lf 99516071190675) (lf 99516071190675)) (node (lf 11611234469) (lf 3391851) (lf 11611234469) (lf 11611234469)) (node (lf 6644342851) (lf 139653412798566) (lf 6644342851) (lf 6644342851)) (lf 139103053717709)) (node (node (lf 7969822190145161560200) (lf 8255266875) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339638579237) (lf 15301910628) (lf 31339638579237) (lf 31339638579237)) (lf 58829979639883) (lf 8634112179769926238370)) (node (node (lf 12953329821) (lf 3326221) (lf 12953329821) (lf 12953329821)) (node (lf 3825639465) (lf 14362484822) (lf 3825639465) (lf 3825639465)) (lf 5704933395) (lf 7047274569)))) (node (node (node (node (lf 9518817198302440767492) (lf 1925227) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8338730055520019054755) (lf 3277083) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 864792845361676440) (lf 10201137176) (lf 864792845361676440) (lf 864792845361676440)) (lf 46734814781461)) (node (node (lf 1695879) (lf 69826438324327) (lf 1695879) (lf 1695879)) (node (lf 97318121824421) (lf 3539273) (lf 97318121824421) (lf 97318121824421)) (node (lf 96114251527134608588390430) (lf 125357211287616) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 52232909905947)) (node (node (lf 47830836371475) (lf 2023603) (lf 47830836371475) (lf 47830836371475)) (node (lf 11745452199) (lf 3187075) (lf 11745452199) (lf 11745452199)) (lf 55531042086981) (lf 17114587343)) (node (node (lf 1286173) (lf 8523735135) (lf 1286173) (lf 1286173)) (node (lf 9002857885867424759972) (lf 12080701492) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 5436448837) (lf 130307766132901))) (node (node (node (lf 1122437) (lf 1071986469458690250) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 3408169) (lf 125905692565667) (lf 125905692565667)) (node (lf 105015911211163) (lf 117659019165736) (lf 105015911211163) (lf 105015911211163)) (lf 8117540287063797563540)) (node (node (lf 1812111379) (lf 131407411994831) (lf 1812111379) (lf 1812111379)) (node (lf 58827831877675) (lf 3424599) (lf 58827831877675) (lf 58827831877675)) (node (lf 140200551833759) (lf 119860995244116) (lf 140200551833759) (lf 140200551833759)) (lf 999920078253801626)) (node (node (lf 6715326495144419672198) (lf 974903) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030833321) (lf 1105925) (lf 132503030833321) (lf 132503030833321)) (lf 56630687899719) (lf 14832836817)) (node (node (lf 8117414157133615939732) (lf 1040449) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107957927) (lf 15301927012) (lf 101717107957927) (lf 101717107957927)) (lf 5436465223) (lf 108203214782563847118569510))) (node (node (node (lf 79791760605864921497911300) (lf 68726792429645) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540137507) (lf 3424565) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115557187765) (lf 126455917625396) (lf 106115557187765) (lf 106115557187765)) (lf 122610110881943)) (node (node (lf 1220629) (lf 132507192107241) (lf 1220629) (lf 1220629)) (node (lf 1053944579064430763) (lf 3391845) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 106115557171377) (lf 128657491050586) (lf 106115557171377) (lf 106115557171377)) (lf 16980353243)) (node (node (lf 101715631349911) (lf 974905) (lf 101715631349911) (lf 101715631349911)) (node (lf 92484965266054652776169490) (lf 12483338298) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 57729259986953) (lf 6913024035)) (node (node (lf 14966579351) (lf 3482023) (lf 14966579351) (lf 14966579351)) (node (lf 31339772813337) (lf 12080783412) (lf 31339772813337) (lf 31339772813337)) (lf 8781650092566125297862) (lf 8781695141208057757862))) (node (node (node (lf 1679493) (lf 139104396091597) (lf 1679493) (lf 1679493)) (node (lf 8486285992611741450374) (lf 3277117) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7084401006900703232156) (lf 139650191573046) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 5973401673)) (node (node (lf 117110136283283) (lf 1007735) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685025453) (lf 3244397) (lf 12685025453) (lf 12685025453)) (node (lf 14161584323) (lf 138554572243056) (lf 14161584323) (lf 14161584323)) (lf 52232909938767)) (node (node (lf 50031738707987) (lf 8389501021) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339638464533) (lf 15704563818) (lf 31339638464533) (lf 31339638464533)) (lf 120410416455883) (lf 59930162520101)) (node (node (lf 2617548835) (lf 3260687) (lf 2617548835) (lf 2617548835)) (node (lf 4362543129) (lf 15302008932) (lf 4362543129) (lf 4362543129)) (lf 6107586627) (lf 62129454227529)))) (node (node (node (node (lf 1204359) (lf 58830516477995) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 3244321) (lf 29140078338083) (lf 29140078338083)) (node (lf 94905178124558541550665770) (lf 125354526933016) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 12544182333624451366932)) (node (node (lf 927837191354318982) (lf 69826438291503) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521160359) (lf 3342667) (lf 128105521160359) (lf 128105521160359)) (node (lf 140200686117051) (lf 138551351017536) (lf 140200686117051) (lf 140200686117051)) (lf 104576584816600607743361050)) (node (node (lf 84023517438318590189256710) (lf 1108019663920054450) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452263) (lf 3416479) (lf 16040452263) (lf 16040452263)) (lf 125908377182403) (lf 122610245099679)) (node (node (lf 6241361941) (lf 140204310388927) (lf 6241361941) (lf 6241361941)) (node (lf 9002857885867424645268) (lf 12483354682) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14027432139) (lf 130307497435301))) (node (node (node (lf 1105927) (lf 1071985919098699946) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 3162411) (lf 125906229469349) (lf 125906229469349)) (node (lf 846779546229620890) (lf 128654135607336) (lf 846779546229620890) (lf 846779546229620890)) (lf 9003002018649834291348)) (node (node (lf 5570224147) (lf 140203773452495) (lf 5570224147) (lf 5570224147)) (node (lf 96218878664867) (lf 3359067) (lf 96218878664867) (lf 96218878664867)) (node (lf 9371806279240076607646) (lf 131955623329876) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 51133398294605)) (node (node (lf 7896026205551422750854) (lf 7986798679) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8855234388183685070992) (lf 1187845) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 127007486173379) (lf 999920078052524192)) (node (node (lf 6375596059) (lf 1729451534465237056) (lf 6375596059) (lf 6375596059)) (node (lf 105015642841255) (lf 15704580202) (lf 105015642841255) (lf 105015642841255)) (lf 7449731143) (lf 128108608643239))) (node (node (node (lf 368657) (lf 132507057873125) (lf 368657) (lf 368657)) (node (lf 88859811120685952352403462) (lf 3359031) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 103916399665325) (lf 139650057355316) (lf 103916399665325) (lf 103916399665325)) (lf 118211661586583)) (node (node (lf 46732801122323) (lf 132507192074417) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234859) (lf 3539301) (lf 7315234859) (lf 7315234859)) (node (lf 869299194305118384) (lf 126459138850916) (lf 869299194305118384) (lf 869299194305118384)) (lf 121510733455517)) (node (node (lf 119307817394325) (lf 8523849851) (lf 119307817394325) (lf 119307817394325)) (node (lf 12148170899) (lf 1089608) (lf 12148170899) (lf 12148170899)) (lf 99135164195684672269221896) (lf 15772459235)) (node (node (lf 10625612834976808796176) (lf 3178761) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362543159) (lf 12483436602) (lf 4362543159) (lf 4362543159)) (lf 14027448525) (lf 1908841))) (node (node (node (lf 918828892453732484) (lf 9298240007368016167116) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1384489) (lf 3350935) (lf 1384489) (lf 1384489)) (node (lf 1564735) (lf 117660227125306) (lf 1564735) (lf 1564735)) (lf 48933972287513)) (node (node (lf 117110136348821) (lf 1007715) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906349229) (lf 3309935) (lf 15906349229) (lf 15906349229)) (lf 15235342531) (lf 69825364451359)) (node (node (lf 102815008792731) (lf 139104664527069) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464594523139899412) (lf 16912523388) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314784459) (lf 13134568226422340206660)) (node (node (lf 3422904355) (lf 3490067) (lf 3422904355) (lf 3422904355)) (node (lf 101717107974297) (lf 15704662122) (lf 101717107974297) (lf 101717107974297)) (lf 14295916739) (lf 57731139051561)))) (node (node (node (node (lf 1597587) (lf 109412288176133265261412394) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 3178789) (lf 55528894308389) (lf 55528894308389)) (node (lf 94905178124557991190806554) (lf 138548666662936) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 121510599237829)) (node (node (lf 401425) (lf 132507192090831) (lf 401425) (lf 401425)) (node (lf 128104984289417) (lf 3375445) (lf 128104984289417) (lf 128104984289417)) (node (lf 140200686117039) (lf 14630469704) (lf 140200686117039) (lf 140200686117039)) (lf 122610379350171)) (node (node (lf 118207768879251) (lf 16443547861) (lf 118207768879251) (lf 118207768879251)) (node (lf 91880723694654925561987088) (lf 3408255) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1026937276495052932) (lf 140202699579551)) (node (node (lf 12684861595) (lf 140204243271870) (lf 12684861595) (lf 12684861595)) (node (lf 31339772698647) (lf 1105992) (lf 31339772698647) (lf 31339772698647)) (lf 14027432133) (lf 9003056068993060733092))) (node (node (node (lf 581639) (lf 68726792478821) (lf 581639) (lf 581639)) (node (lf 8412526037914533249156) (lf 3391789) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 33539064504365) (lf 100067638165556) (lf 33539064504365) (lf 33539064504365)) (lf 103367511432038939215151174)) (node (node (lf 10403094675) (lf 8855513644349823500462) (lf 10403094675) (lf 10403094675)) (node (lf 129204227498147) (lf 3277149) (lf 129204227498147) (lf 129204227498147)) (node (lf 4362575905) (lf 125358687682646) (lf 4362575905) (lf 4362575905)) (lf 68725718605853)) (node (node (lf 31337759301641) (lf 17114783959) (lf 31337759301641) (lf 31337759301641)) (node (lf 3959857203) (lf 10201636888) (lf 3959857203) (lf 3959857203)) (lf 1035941177349128326) (lf 120960776274080)) (node (node (lf 10805829787) (lf 3219847) (lf 10805829787) (lf 10805829787)) (node (lf 9076653869361651925158) (lf 16912539772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14966989007) (lf 135805324288199))) (node (node (node (lf 630789) (lf 139104127639781) (lf 630789) (lf 630789)) (node (lf 100617059377319) (lf 3506487) (lf 100617059377319) (lf 100617059377319)) (node (lf 139100906021021) (lf 116560447045686) (lf 139100906021021) (lf 139100906021021)) (lf 9076798002144061571222)) (node (node (lf 46732801187861) (lf 132507057660081) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234853) (lf 3457383) (lf 7315234853) (lf 7315234853)) (node (lf 869298094524989600) (lf 139653278580836) (lf 869298094524989600) (lf 869298094524989600)) (lf 16980353237)) (node (node (lf 7969714099905612644488) (lf 8523833451) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550824099) (lf 14362386518) (lf 12550824099) (lf 12550824099)) (lf 99135754527527676485861384) (lf 15504007363)) (node (node (lf 10805829785) (lf 3195149) (lf 10805829785) (lf 10805829785)) (node (lf 35737953542185) (lf 1187912) (lf 35737953542185) (lf 35737953542185)) (lf 1728595) (lf 57731273498665))) (node (node (node (lf 253959) (lf 9298226494919463764140) (lf 253959) (lf 253959)) (node (lf 31338833174537) (lf 3547567) (lf 31338833174537) (lf 31338833174537)) (node (lf 69823350956087) (lf 128655343566906) (lf 69823350956087) (lf 69823350956087)) (lf 119311441764505)) (node (node (lf 7822230220957683957892) (lf 679987) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449485359) (lf 3359091) (lf 7449485359) (lf 7449485359)) (lf 1613893) (lf 12913288357382309134366)) (node (node (lf 120409073885339) (lf 139104597410012) (lf 120409073885339) (lf 120409073885339)) (node (lf 99517816152213) (lf 1187847) (lf 99517816152213) (lf 99517816152213)) (lf 129207314768067) (lf 13134568226422339960868)) (node (node (lf 11476967587) (lf 3162391) (lf 11476967587) (lf 11476967587)) (node (lf 106115288703145) (lf 16912621692) (lf 106115288703145) (lf 106115288703145)) (lf 14430134419) (lf 132506789404901))))) (node (node (node (node (node (lf 286725) (lf 128108541542568) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 3490073) (lf 15235080355) (lf 15235080355)) (node (lf 864792845495992472) (lf 100065759117336) (lf 864792845495992472) (lf 864792845495992472)) (lf 48933972369477)) (node (node (lf 1695889) (lf 69826572574823) (lf 1695889) (lf 1695889)) (node (lf 89464347826474012186542088) (lf 3408201) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 69823216705567) (lf 116561118134336) (lf 69823216705567) (lf 69823216705567)) (lf 52233044189211)) (node (node (lf 30238650343447) (lf 2007219) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702695) (lf 3539315) (lf 11879702695) (lf 11879702695)) (lf 46734412161093) (lf 14967038159)) (node (node (lf 837756402579759250) (lf 1139544861982818492) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996881045) (lf 11274616839) (lf 103915996881045) (lf 103915996881045)) (lf 5167996997) (lf 125909316706469))) (node (node (node (lf 172037) (lf 130307900137643) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 3227943) (lf 99517145063587) (lf 99517145063587)) (node (lf 103916399583387) (lf 105564391079976) (lf 103916399583387) (lf 103916399583387)) (lf 134705007206549)) (node (node (lf 1712273) (lf 140203907735759) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034123400) (lf 3539285) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 140200551866543) (lf 16912449608) (lf 140200551866543) (lf 140200551866543)) (lf 999920078253867210)) (node (node (lf 118208171532435) (lf 1040503) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030849705) (lf 3244417) (lf 132503030849705) (lf 132503030849705)) (lf 56629748359235) (lf 14967054545)) (node (node (lf 12684861589) (lf 1040509) (lf 12684861589) (lf 12684861589)) (node (lf 93696104730989123407757334) (lf 14630469639) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15906611405) (lf 108203214782563847118798918))) (node (node (node (lf 1122313) (lf 68727060930661) (lf 1122313) (lf 1122313)) (node (lf 56627600613411) (lf 3309875) (lf 56627600613411) (lf 56627600613411)) (node (lf 68723839311925) (lf 117659824472116) (lf 68723839311925) (lf 68723839311925)) (lf 119311441748119)) (node (node (lf 14161207443) (lf 62129856946257) (lf 14161207443) (lf 14161207443)) (node (lf 129205167022243) (lf 3342687) (lf 129205167022243) (lf 129205167022243)) (node (lf 106115691389105) (lf 139652339056726) (lf 106115691389105) (lf 106115691389105)) (lf 12839492372788570325020)) (node (node (lf 84628054252200188107194376) (lf 1144050110474928310) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3691405331) (lf 12214255621) (lf 3691405331) (lf 3691405331)) (lf 48933166964805) (lf 6778806307)) (node (node (lf 12819095707) (lf 3350935) (lf 12819095707) (lf 12819095707)) (node (lf 1515577) (lf 11274616849) (lf 1515577) (lf 1515577)) (lf 14966972615) (lf 131407143297191))) (node (node (node (lf 1679505) (lf 139104396091621) (lf 1679505) (lf 1679505)) (node (lf 127005875298467) (lf 3522875) (lf 127005875298467) (lf 127005875298467)) (node (lf 139101174472861) (lf 128655075131446) (lf 139101174472861) (lf 139101174472861)) (lf 48934106603593)) (node (node (lf 117108257235091) (lf 1085498367919390896) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992683) (lf 3441003) (lf 12684992683) (lf 12684992683)) (node (lf 97322144410151951708749891) (lf 131957099724906) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 139103053717661)) (node (node (lf 1269787) (lf 8255135803) (lf 1269787) (lf 1269787)) (node (lf 31339638579221) (lf 15435874309) (lf 31339638579221) (lf 31339638579221)) (lf 58829979607107) (lf 1876069)) (node (node (lf 12953329817) (lf 3162383) (lf 12953329817) (lf 12953329817)) (node (lf 3825639449) (lf 14630469649) (lf 3825639449) (lf 3825639449)) (lf 6107619411) (lf 7047274537)))) (node (node (node (node (lf 1204357) (lf 61030211084363) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 3490077) (lf 1351717) (lf 1351717)) (node (lf 1531963) (lf 116558433779736) (lf 1531963) (lf 1531963)) (lf 48933972254741)) (node (node (lf 1433759) (lf 61030076833871) (lf 1433759) (lf 1433759)) (node (lf 101716168335525) (lf 3162443) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115691405495) (lf 126456722931776) (lf 106115691405495) (lf 106115691405495)) (lf 52232909840411)) (node (node (lf 47832446984211) (lf 1859795) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819226795) (lf 3219847) (lf 12819226795) (lf 12819226795)) (lf 97926681079912863791333380) (lf 17114587295)) (node (node (lf 1946378261) (lf 8523604031) (lf 1946378261) (lf 1946378261)) (node (lf 9002857885867424759956) (lf 12214255623) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6241787981) (lf 134705812644037))) (node (node (node (lf 1220741) (lf 1071986469458690218) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 3457321) (lf 125906229436579) (lf 125906229436579)) (node (lf 855787295844221098) (lf 119858042454056) (lf 855787295844221098) (lf 855787295844221098)) (lf 9003002018649834406036)) (node (node (lf 3422724115) (lf 131407411994799) (lf 3422724115) (lf 3422724115)) (node (lf 58827831894059) (lf 3473751) (lf 58827831894059) (lf 58827831894059)) (node (lf 7084410014100092207262) (lf 125358553464916) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 990912328639266970)) (node (node (lf 7895918115861830975622) (lf 8523800679) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607917) (lf 1089543) (lf 132504104607917) (lf 132504104607917)) (lf 56630687883331) (lf 14832836769)) (node (node (lf 1302559) (lf 1024113) (lf 1302559) (lf 1302559)) (node (lf 105015777091735) (lf 15435874311) (lf 105015777091735) (lf 105015777091735)) (lf 5302214727) (lf 108203214782563297027211302))) (node (node (node (lf 684626317392527492) (lf 68726792429613) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628540203047) (lf 3473717) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115557187757) (lf 128654940913716) (lf 106115557187757) (lf 106115557187757)) (lf 119311441649815)) (node (node (lf 29138736029715) (lf 132507192107217) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944579064422562) (lf 3424613) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 106115557171361) (lf 131956025983066) (lf 106115557171361) (lf 106115557171361)) (lf 14832853149)) (node (node (lf 119307817394327) (lf 860217) (lf 119307817394327) (lf 119307817394327)) (node (lf 12282405043) (lf 12885426181) (lf 12282405043) (lf 12282405043)) (lf 48933166948361) (lf 7181459523)) (node (node (lf 14966841503) (lf 3514795) (lf 14966841503) (lf 14966841503)) (node (lf 3825655861) (lf 12214255633) (lf 3825655861) (lf 3825655861)) (lf 1712209) (lf 9076843046387410583718))) (node (node (node (lf 1417373) (lf 139104396091565) (lf 1417373) (lf 1417373)) (node (lf 8486322021408760414342) (lf 3162431) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9298023808194401632412) (lf 105565599039546) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 48934106505241)) (node (node (lf 99516339658901) (lf 974947) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906250925) (lf 3309933) (lf 15906250925) (lf 15906250925)) (node (lf 15235326147) (lf 139654083887216) (lf 15235326147) (lf 15235326147)) (lf 69825364451415)) (node (node (lf 10404224882845128286226) (lf 8389500989) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608782372) (lf 16107044869) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206509478091) (lf 59930430971941)) (node (node (lf 2885984291) (lf 3293455) (lf 2885984291) (lf 2885984291)) (node (lf 3825541145) (lf 15435874321) (lf 3825541145) (lf 3825541145)) (lf 6107586579) (lf 62129454227497)))) (node (node (node (node (lf 1335431) (lf 109412288176133265261609034) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 3293473) (lf 55528894275619) (lf 55528894275619)) (node (lf 94905178124558541550665754) (lf 126454038577176) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 12544200349672429617172)) (node (node (lf 1187857) (lf 110621361578709332299202606) (lf 1187857) (lf 1187857)) (node (lf 97318121808009) (lf 3178833) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115691372719) (lf 139650862661696) (lf 106115691372719) (lf 106115691372719)) (lf 104576584825607806998102042)) (node (node (lf 84023517546408279781031942) (lf 16980549861) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040583343) (lf 3441021) (lf 16040583343) (lf 16040583343)) (lf 125908377247941) (lf 140202699612367)) (node (node (lf 85837127663781805736280084) (lf 140204310257855) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1499191) (lf 12885426183) (lf 1499191) (lf 1499191)) (lf 13758980293) (lf 9003074085041039229124))) (node (node (node (lf 73735) (lf 1941613) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 3195179) (lf 125906229502117) (lf 125906229502117)) (node (lf 855786745484361882) (lf 131952670539816) (lf 855786745484361882) (lf 855786745484361882)) (lf 1761367)) (node (node (lf 5570256915) (lf 140203773452463) (lf 5570256915) (lf 5570256915)) (node (lf 102816082665643) (lf 3391835) (lf 102816082665643) (lf 102816082665643)) (node (lf 1581121) (lf 138552693194836) (lf 1581121) (lf 1581121)) (lf 68725718605909)) (node (node (lf 1253401) (lf 7986798647) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497287824) (lf 1089553) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 127008023044291) (lf 122060556402848)) (node (node (lf 4228112407) (lf 3162371) (lf 4228112407) (lf 4228112407)) (node (lf 105015642742935) (lf 16107044871) (lf 105015642742935) (lf 105015642742935)) (lf 7449862223) (lf 135805726957799))) (node (node (node (lf 630801) (lf 139104396091627) (lf 630801) (lf 630801)) (node (lf 96218610196643) (lf 3408183) (lf 96218610196643) (lf 96218610196643)) (node (lf 103916399665309) (lf 102266795671606) (lf 103916399665309) (lf 103916399665309)) (lf 122609976533143)) (node (node (lf 29139004497941) (lf 132507191877809) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703013) (lf 3359079) (lf 3288703013) (lf 3288703013)) (node (lf 869299194305118368) (lf 128658162139236) (lf 869299194305118368) (lf 869299194305118368)) (lf 139103053766861)) (node (node (lf 119309428007061) (lf 8389615723) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550856883) (lf 14227767301) (lf 12550856883) (lf 12550856883)) (lf 99135754491495030974873608) (lf 15369789635)) (node (node (lf 106113677910173) (lf 3211529) (lf 106113677910173) (lf 106113677910173)) (node (lf 31339772715033) (lf 12885426193) (lf 31339772715033) (lf 31339772715033)) (lf 16174948559) (lf 62129454243941))) (node (node (node (lf 253969) (lf 9298240007368016167084) (lf 253969) (lf 253969)) (node (lf 31338833174565) (lf 3375425) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738356244535) (lf 119859250413626) (lf 35738356244535) (lf 35738356244535)) (lf 5973385241)) (node (node (lf 6641530511650192507012) (lf 1007667) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8707709976289488486564) (lf 3408241) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14161633475) (lf 69825364418639)) (node (node (lf 120407194837147) (lf 139104664527037) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608667668) (lf 17046683653) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410416439491) (lf 13134568226422340206628)) (node (node (lf 6644129827) (lf 3178773) (lf 6644129827) (lf 6644129827)) (node (lf 106115288719529) (lf 16107044881) (lf 106115288719529) (lf 106115288719529)) (lf 14295916691) (lf 7584161865)))) (node (node (node (node (lf 1597603) (lf 109412288167125515646877738) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 3195173) (lf 55528894341157) (lf 55528894341157)) (node (lf 105016045559987) (lf 139648178307096) (lf 105016045559987) (lf 105016045559987)) (lf 134705007239381)) (node (node (lf 663569) (lf 132507192090799) (lf 663569) (lf 663569)) (node (lf 6789194545579406164104) (lf 3391829) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 140200686117023) (lf 15301640264) (lf 140200686117023) (lf 140200686117023)) (lf 121510733373595)) (node (node (lf 100615985504407) (lf 16443547829) (lf 100615985504407) (lf 100615985504407)) (node (lf 91882494649641645491191824) (lf 3441023) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8412670172895966150788) (lf 9371950412022486253726)) (node (node (lf 14832345243) (lf 140204243140798) (lf 14832345243) (lf 14832345243)) (node (lf 30239992635415) (lf 14227767303) (lf 30239992635415) (lf 30239992635415)) (lf 14832771277) (lf 9003074083391570215076))) (node (node (node (lf 1122439) (lf 59930565189709) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 3506477) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 33539064504349) (lf 102266661453876) (lf 33539064504349) (lf 33539064504349)) (lf 103367511432038939215151126)) (node (node (lf 12013707411) (lf 9372026984762365821102) (lf 12013707411) (lf 12013707411)) (node (lf 129205167038635) (lf 3342685) (lf 129205167038635) (lf 129205167038635)) (node (lf 96716463925156082222497824) (lf 126458199326806) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 68725718556749)) (node (node (lf 84626873552489231146975240) (lf 17114783927) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3557187619) (lf 11274616837) (lf 3557187619) (lf 3557187619)) (lf 1035945575395639430) (lf 1859683)) (node (node (lf 10805829783) (lf 3227907) (lf 10805829783) (lf 10805829783)) (node (lf 9076653869361651925142) (lf 17046683655) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040730831) (lf 135805324288167))) (node (node (node (lf 630829) (lf 130307900350669) (lf 630829) (lf 630829)) (node (lf 127005338443943) (lf 3522871) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115557138605) (lf 117659958689846) (lf 106115557138605) (lf 106115557138605)) (lf 9076770979996205891734)) (node (node (lf 83417800140907063963435012) (lf 132506789224625) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7315365933) (lf 3506535) (lf 7315365933) (lf 7315365933)) (node (lf 1597507) (lf 128658296356966) (lf 1597507) (lf 1597507)) (lf 14832803997)) (node (node (lf 7969822190145161576596) (lf 8523833435) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550824083) (lf 14630469637) (lf 12550824083) (lf 12550824083)) (lf 1663051) (lf 15504007331)) (node (node (lf 12953329823) (lf 3244301) (lf 12953329823) (lf 12953329823)) (node (lf 35737953542169) (lf 14227767313) (lf 35737953542169) (lf 35737953542169)) (lf 5839167571) (lf 7584161895))) (node (node (node (lf 385031) (lf 9298240007367613317292) (lf 385031) (lf 385031)) (node (lf 31338833158153) (lf 3457347) (lf 31338833158153) (lf 31338833158153)) (node (lf 34638576148527) (lf 131953878499386) (lf 34638576148527) (lf 34638576148527)) (lf 14564384921)) (node (node (lf 7822230220957885309060) (lf 13651140118577370775602) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228243499) (lf 3391859) (lf 4228243499) (lf 4228243499)) (lf 46734143692867) (lf 14967070935)) (node (node (lf 102815008776339) (lf 139104597409980) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447589) (lf 1105937) (lf 103916265447589) (lf 103916265447589)) (lf 981897982156300482) (lf 130307766132963)) (node (node (lf 12013838499) (lf 3211543) (lf 12013838499) (lf 12013838499)) (node (lf 106115288703129) (lf 17046683665) (lf 106115288703129) (lf 106115288703129)) (lf 14698569923) (lf 128108608659625))))) (node (node (node (node (node (lf 548869) (lf 131957033582760) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 3522841) (lf 12013887651) (lf 12013887651)) (node (lf 833265998702641304) (lf 102264782405656) (lf 833265998702641304) (lf 833265998702641304)) (lf 48933972369429)) (node (node (lf 1302663) (lf 62129856897103) (lf 1302663) (lf 1302663)) (node (lf 89464347826477860678582280) (lf 3457353) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 69823216672799) (lf 117660629778496) (lf 69823216672799) (lf 69823216672799)) (lf 51133398278171)) (node (node (lf 47830836387863) (lf 2023651) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819243183) (lf 3252619) (lf 12819243183) (lf 12819243183)) (lf 55530505183301) (lf 17114587351)) (node (node (lf 981871590655615122) (lf 2089087) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 134702859460773) (lf 11275395112) (lf 134702859460773) (lf 134702859460773)) (lf 6241755211) (lf 134706081112293))) (node (node (node (lf 303109) (lf 131407411962027) (lf 303109) (lf 303109)) (node (lf 125905424130211) (lf 3309863) (lf 125905424130211) (lf 125905424130211)) (node (lf 105015911276715) (lf 11274879016) (lf 105015911276715) (lf 105015911276715)) (lf 134704470204565)) (node (node (lf 1204243) (lf 140203907735727) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034107016) (lf 3359063) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 140200551866527) (lf 17046683720) (lf 140200551866527) (lf 140200551866527)) (lf 8191345281055680184474)) (node (node (lf 118209782145171) (lf 974951) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607919) (lf 3309953) (lf 132504104607919) (lf 132504104607919)) (lf 47834058006599) (lf 14967054497)) (node (node (lf 14832345237) (lf 8523849793) (lf 14832345237) (lf 14832345237)) (node (lf 93696104730988573316399126) (lf 14630838362) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 8707854109071898132676) (lf 108203214782563847118798886))) (node (node (node (lf 40134926082057) (lf 62129722662989) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003282983) (lf 3375413) (lf 56628003282983) (lf 56628003282983)) (node (lf 68723570810909) (lf 119858847760436) (lf 68723570810909) (lf 68723570810909)) (lf 122610110881991)) (node (node (lf 12013756563) (lf 7584211025) (lf 12013756563) (lf 12013756563)) (node (lf 837765199746654370) (lf 3514795) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 106115691389089) (lf 125358956118106) (lf 106115691389089) (lf 106115691389089)) (lf 14832853205)) (node (node (lf 88520954929301) (lf 974953) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959840803) (lf 12214902838) (lf 3959840803) (lf 3959840803)) (lf 40136939708425) (lf 7181492323)) (node (node (lf 14966579355) (lf 3416479) (lf 14966579355) (lf 14966579355)) (node (lf 35737953558581) (lf 11275477032) (lf 35737953558581) (lf 35737953558581)) (lf 16040714439) (lf 9076870068535266394310))) (node (node (node (lf 1286277) (lf 132507057823949) (lf 1286277) (lf 1286277)) (node (lf 127005875364007) (lf 3178813) (lf 127005875364007) (lf 127005875364007)) (node (lf 139100905971885) (lf 131953610063926) (lf 139100905971885) (lf 139100905971885)) (lf 5973401685)) (node (node (lf 99516339626131) (lf 1085498367650955440) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218155) (lf 3457387) (lf 15906218155) (lf 15906218155)) (node (lf 13356277955) (lf 138554169589866) (lf 13356277955) (lf 13356277955)) (lf 9298154428528259072156)) (node (node (lf 50031738724379) (lf 2072701) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661834773) (lf 15436128358) (lf 33538661834773) (lf 33538661834773)) (lf 12175256455500821782594) (lf 57731139264549)) (node (node (lf 7084274890716363292816) (lf 3211535) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35737953443865) (lf 14630920282) (lf 35737953443865) (lf 35737953443865)) (lf 5839151171) (lf 57731273269289)))) (node (node (node (node (lf 1335429) (lf 61030211084331) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 3178785) (lf 29139809902627) (lf 29139809902627)) (node (lf 33539064487979) (lf 117657945423896) (lf 33539064487979) (lf 33539064487979)) (lf 12544200349672429731908)) (node (node (lf 1695903) (lf 61030076833839) (lf 1695903) (lf 1695903)) (node (lf 128104447402149) (lf 3244363) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691405487) (lf 128655746220096) (lf 106115691405487) (lf 106115691405487)) (lf 104576584825608357357961290)) (node (node (lf 47832447049751) (lf 1859763) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040452267) (lf 3375485) (lf 16040452267) (lf 16040452267)) (lf 117111747289283) (lf 122610245099727)) (node (node (lf 2214830101) (lf 115457101795695841518534718) (lf 2214830101) (lf 2214830101)) (node (lf 9002839869819446395028) (lf 12214919222) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6241755205) (lf 134705812644005))) (node (node (node (lf 1351813) (lf 1071986469458493610) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 3506473) (lf 99517413531813) (lf 99517413531813)) (node (lf 855787295844221082) (lf 125355600674856) (lf 855787295844221082) (lf 855787295844221082)) (lf 9002984002601856041108)) (node (node (lf 5570207763) (lf 140203773485263) (lf 5570207763) (lf 5570207763)) (node (lf 58827831861283) (lf 3490135) (lf 58827831861283) (lf 58827831861283)) (node (lf 9371810785588751483038) (lf 126458065109076) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 999919527894007962)) (node (node (lf 7896026202252887867526) (lf 8523800663) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132504104607913) (lf 1106053) (lf 132504104607913) (lf 132504104607913)) (lf 56630687948871) (lf 14832771233)) (node (node (lf 2214846487) (lf 1024065) (lf 2214846487) (lf 2214846487)) (node (lf 101717107859607) (lf 15436144742) (lf 101717107859607) (lf 101717107859607)) (lf 6375989323) (lf 131407277777123))) (node (node (node (lf 756683911430455428) (lf 110016382146554406048989228) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 88858040197222780681601030) (lf 3506485) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115557187741) (lf 131953475846196) (lf 106115557187741) (lf 106115557187741)) (lf 122609976631495)) (node (node (lf 46730922074131) (lf 132507192107185) (lf 46730922074131) (lf 46730922074131)) (node (lf 1417261) (lf 3457381) (lf 1417261) (lf 1417261)) (node (lf 106115557105825) (lf 138553095848026) (lf 106115557105825) (lf 106115557105825)) (lf 121510733455565)) (node (node (lf 88520954912905) (lf 729145) (lf 88520954912905) (lf 88520954912905)) (node (lf 12550840499) (lf 12885991488) (lf 12550840499) (lf 12550840499)) (lf 57729259970569) (lf 7181459491)) (node (node (lf 8191210140627843104918) (lf 3547567) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35737953558569) (lf 12215001142) (lf 35737953558569) (lf 35737953558569)) (lf 12396576851988690042896) (lf 9076870068535266164902))) (node (node (node (lf 1679517) (lf 139104127590605) (lf 1679517) (lf 1679517)) (node (lf 8486322024707362447494) (lf 3244351) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 9298010295745849426076) (lf 12482838586) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 5973401625)) (node (node (lf 117108525703317) (lf 974931) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992677) (lf 3342701) (lf 12684992677) (lf 12684992677)) (node (lf 13624729795) (lf 139654889193596) (lf 13624729795) (lf 13624729795)) (lf 52232909938719)) (node (node (lf 10404368998033204142098) (lf 8389369917) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782356) (lf 16107217008) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 120410282221763) (lf 57731139018789)) (node (node (lf 6644080675) (lf 3326223) (lf 6644080675) (lf 6644080675)) (node (lf 106115288719541) (lf 15436226662) (lf 106115288719541) (lf 106115288719541)) (lf 14430150867) (lf 7047258185)))) (node (node (node (node (lf 1597575) (lf 109412288176133265261609002) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 3391779) (lf 29140078370853) (lf 29140078370853)) (node (lf 94905178124558541550600218) (lf 128653061865496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 119311307530437)) (node (node (lf 139273) (lf 132507192090855) (lf 139273) (lf 139273)) (node (lf 128104984289445) (lf 3211601) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115691372703) (lf 14227767368) (lf 106115691372703) (lf 106115691372703)) (lf 122610379350227)) (node (node (lf 87421443301523) (lf 16980549845) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 3359103) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 954875284410613892) (lf 140202699612319)) (node (node (lf 10805813403) (lf 140203773386943) (lf 10805813403) (lf 10805813403)) (node (lf 31339772796951) (lf 12886007872) (lf 31339772796951) (lf 31339772796951)) (lf 14832738507) (lf 9003074085041039229092))) (node (node (node (lf 188423) (lf 62129722712165) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 3244331) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548349) (lf 138549740404776) (lf 1548349) (lf 1548349)) (lf 48934106587207)) (node (node (lf 82814444134824463330082835) (lf 9372026984762366017742) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129204361732267) (lf 3440987) (lf 129204361732267) (lf 129204361732267)) (node (lf 35738356260913) (lf 139652204838996) (lf 35738356260913) (lf 35738356260913)) (lf 51133398294557)) (node (node (lf 31337759301653) (lf 7986667575) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466419) (lf 1187973) (lf 1466419) (lf 1466419)) (lf 127008023109831) (lf 122060556337312)) (node (node (lf 6375596055) (lf 3187075) (lf 6375596055) (lf 6375596055)) (node (lf 135802505322663) (lf 16107233392) (lf 135802505322663) (lf 135802505322663)) (lf 14027448523) (lf 131407277777095))) (node (node (node (lf 237573) (lf 132507057873101) (lf 237573) (lf 237573)) (node (lf 100616656707747) (lf 3424567) (lf 100616656707747) (lf 100616656707747)) (node (lf 139100906021045) (lf 105565330604086) (lf 139100906021045) (lf 139100906021045)) (lf 9076798002144061571270)) (node (node (lf 46731190542357) (lf 132507057856721) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094042157) (lf 3408231) (lf 4094042157) (lf 4094042157)) (node (lf 869299194305052832) (lf 131956697071716) (lf 869299194305052832) (lf 869299194305052832)) (lf 139103053766813)) (node (node (lf 119309428007049) (lf 8389615707) (lf 119309428007049) (lf 119309428007049)) (node (lf 12282388643) (lf 14228168788) (lf 12282388643) (lf 12282388643)) (lf 99135754527523827993837576) (lf 15369789603)) (node (node (lf 10805829789) (lf 3326217) (lf 10805829789) (lf 10805829789)) (node (lf 3825655849) (lf 12886089792) (lf 3825655849) (lf 3825655849)) (lf 16174948557) (lf 7047274597))) (node (node (node (lf 385041) (lf 8855504637150434525356) (lf 385041) (lf 385041)) (node (lf 57727112241189) (lf 3408193) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356244511) (lf 125356808634426) (lf 35738356244511) (lf 35738356244511)) (lf 5973286937)) (node (node (lf 7822122132367603810436) (lf 811091) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1433647) (lf 3457393) (lf 1433647) (lf 1433647)) (lf 15235375299) (lf 69825364418591)) (node (node (lf 102814874558611) (lf 139104664395965) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447603) (lf 17046741118) (lf 103916265447603) (lf 103916265447603)) (lf 129206509461699) (lf 13134550210374361710628)) (node (node (lf 87650737709102135901454371) (lf 3227925) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 106115288719513) (lf 16107315312) (lf 106115288719513) (lf 106115288719513)) (lf 14698602707) (lf 7584161833)))) (node (node (node (node (lf 873787397950718084) (lf 109412288176132714901618730) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 3227941) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105016045559979) (lf 98967321215016) (lf 105016045559979) (lf 105016045559979)) (lf 121510599237781)) (node (node (lf 1187977) (lf 140203907735783) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034123428) (lf 3424597) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 105015911309487) (lf 15435874376) (lf 105015911309487) (lf 105015911309487)) (lf 122610245066955)) (node (node (lf 118208171548823) (lf 16443416757) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751783085) (lf 3473791) (lf 106114751783085) (lf 106114751783085)) (lf 1026937276964839556) (lf 14967087321)) (node (node (lf 10805813397) (lf 140203706269886) (lf 10805813397) (lf 10805813397)) (node (lf 93696104730989123407855654) (lf 14228185172) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15906513101) (lf 9003074085041038983332))) (node (node (node (lf 1237127) (lf 59930565189677) (lf 1237127) (lf 1237127)) (node (lf 8412526040113757855876) (lf 3178801) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 68723570860085) (lf 105565196386356) (lf 68723570860085) (lf 68723570860085)) (lf 103367511405016791359471638)) (node (node (lf 14161191059) (lf 9372026984762097385646) (lf 14161191059) (lf 14161191059)) (node (lf 102816082649251) (lf 3244383) (lf 102816082649251) (lf 102816082649251)) (node (lf 106115691421881) (lf 128657222615126) (lf 106115691421881) (lf 106115691421881)) (lf 68725718556701)) (node (node (lf 84628054252200188107210772) (lf 16577781975) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3557187603) (lf 11275378728) (lf 3557187603) (lf 3557187603)) (lf 1035945575865442438) (lf 6913040483)) (node (node (lf 12819112095) (lf 3260675) (lf 12819112095) (lf 12819112095)) (node (lf 9076626847213796245654) (lf 17046757502) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 13893198023) (lf 128108608413863))) (node (node (node (lf 9887797121271134814212) (lf 130307900350637) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005875314855) (lf 3359035) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115557138589) (lf 119858981978166) (lf 106115557138589) (lf 106115557138589)) (lf 9076798002144061472918)) (node (node (lf 83418980732527781374738436) (lf 1085498367919587536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 90673421238059478307651620) (lf 3539303) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5033730115) (lf 131956831289446) (lf 5033730115) (lf 5033730115)) (lf 16980353229)) (node (node (lf 7969822186296669536392) (lf 8523833403) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 6863008549520194945170) (lf 14630821978) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 50033081294923) (lf 15772442819)) (node (node (lf 106113677893785) (lf 3260685) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362543157) (lf 14228267092) (lf 4362543157) (lf 4362543157)) (lf 6107603027) (lf 62129454243913))) (node (node (node (lf 9961593105864873607174) (lf 1957999) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 57727112224777) (lf 3490115) (lf 57727112224777) (lf 57727112224777)) (node (lf 34638576148511) (lf 138550948364346) (lf 34638576148511) (lf 34638576148511)) (lf 14564368537)) (node (node (lf 1237015) (lf 2023669) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 3424627) (lf 4228243495) (lf 4228243495)) (lf 55530236715075) (lf 14967070927)) (node (node (lf 120407194820755) (lf 139104597278908) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916265447573) (lf 1187975) (lf 103916265447573) (lf 103916265447573)) (lf 1053955576194228418) (lf 128108474425541)) (node (node (lf 15235063971) (lf 3277079) (lf 15235063971) (lf 15235063971)) (node (lf 101716973658265) (lf 17046839422) (lf 101716973658265) (lf 101716973658265)) (lf 14698569875) (lf 132506789404841))))) (node (node (node (node (node (lf 286739) (lf 131957033566376) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 3244315) (lf 15235113123) (lf 15235113123)) (node (lf 864792845495894168) (lf 105563317338136) (lf 864792845495894168) (lf 864792845495894168)) (lf 51132995624981)) (node (node (lf 1433735) (lf 62129856897071) (lf 1433735) (lf 1433735)) (node (lf 89464347826477860678565896) (lf 3490121) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 96114251527134608856825886) (lf 119859653066816) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 51133398212635)) (node (node (lf 47832447000599) (lf 2023635) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040468655) (lf 3449251) (lf 16040468655) (lf 16040468655)) (lf 55531042054213) (lf 14967038111)) (node (node (lf 981886983952629915) (lf 8523833455) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 6936804533563976614036) (lf 12080021511) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7315497035) (lf 130307766132933))) (node (node (node (lf 565253) (lf 131407411765419) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 3375401) (lf 99517413499043) (lf 99517413499043)) (node (lf 105015911276699) (lf 116559507521576) (lf 105015911276699) (lf 105015911276699)) (lf 9003002018649834406084)) (node (node (lf 1543675923) (lf 140203773485287) (lf 1543675923) (lf 1543675923)) (node (lf 1400875) (lf 3408215) (lf 1400875) (lf 1400875)) (node (lf 140200551833775) (lf 117661971955796) (lf 140200551833775) (lf 140200551833775)) (lf 999920078253867162)) (node (node (lf 118209782210711) (lf 974935) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751766697) (lf 57349) (lf 106114751766697) (lf 106114751766697)) (lf 56630151028807) (lf 14966988961)) (node (node (lf 14832607389) (lf 1040497) (lf 14832607389) (lf 14832607389)) (node (lf 105015777091763) (lf 15301640199) (lf 105015777091763) (lf 105015777091763)) (lf 1695823) (lf 108203214755541699262988326))) (node (node (node (lf 79790579942186610048679940) (lf 62129722662957) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540153895) (lf 3391797) (lf 56628540153895) (lf 56628540153895)) (node (lf 95509714830349899919622172) (lf 125356405981236) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 135804653084887)) (node (node (lf 7748434236364146507923) (lf 111225344864161882050265136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1053937981860438178) (lf 3375461) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 106115691323553) (lf 126458467762266) (lf 106115691323553) (lf 106115691323553)) (lf 14832853197)) (node (node (lf 101715094462613) (lf 974937) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840787) (lf 12482723845) (lf 3959840787) (lf 3959840787)) (lf 48933166964745) (lf 6913024067)) (node (node (lf 12819095703) (lf 3449251) (lf 12819095703) (lf 12819095703)) (node (lf 31339772813353) (lf 12080021521) (lf 31339772813353) (lf 31339772813353)) (lf 16040845519) (lf 9076870068535266394278))) (node (node (node (lf 1417349) (lf 132507057823917) (lf 1417349) (lf 1417349)) (node (lf 6715398561535624495238) (lf 3195197) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 139100905971869) (lf 138550679928886) (lf 139100905971869) (lf 139100905971869)) (lf 48934106603545)) (node (node (lf 117108525670547) (lf 1085497268139327664) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686309) (lf 3178861) (lf 11879686309) (lf 11879686309)) (node (lf 13624713411) (lf 139653681234026) (lf 13624713411) (lf 13624713411)) (lf 1826911)) (node (node (lf 50031738740763) (lf 8389615725) (lf 50031738740763) (lf 50031738740763)) (node (lf 29140480991253) (lf 15704342533) (lf 29140480991253) (lf 29140480991253)) (lf 113813212455107) (lf 59930162520133)) (node (node (lf 1335331) (lf 3244303) (lf 1335331) (lf 1335331)) (node (lf 4362543145) (lf 15301640209) (lf 4362543145) (lf 4362543145)) (lf 5839151123) (lf 7584161893)))) (node (node (node (node (lf 1597573) (lf 59930565173291) (lf 1597573) (lf 1597573)) (node (lf 55528088969251) (lf 3211553) (lf 55528088969251) (lf 55528088969251)) (node (lf 33539064487963) (lf 119856968712216) (lf 33539064487963) (lf 33539064487963)) (lf 12544200349672429731860)) (node (node (lf 1695919) (lf 69826438291535) (lf 1695919) (lf 1695919)) (node (lf 128104984289447) (lf 3293515) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691405471) (lf 131954281152576) (lf 106115691405471) (lf 106115691405471)) (lf 104576584825608357357961242)) (node (node (lf 84022336846697872777953286) (lf 1728691) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226791) (lf 3391869) (lf 12819226791) (lf 12819226791)) (lf 125907840311491) (lf 140202699612375)) (node (node (lf 4093878293) (lf 140204310388959) (lf 4093878293) (lf 4093878293)) (node (lf 9002857884217955877012) (lf 12482723847) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7315497029) (lf 128108474179749))) (node (node (node (lf 1613957) (lf 1062978719843958954) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 3522857) (lf 125905692598437) (lf 125905692598437)) (node (lf 855787295844155546) (lf 126455112319016) (lf 855787295844155546) (lf 855787295844155546)) (lf 9003002017000365523092)) (node (node (lf 3422740499) (lf 140203773485231) (lf 3422740499) (lf 3422740499)) (node (lf 10994736874783114616866) (lf 3539287) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 9371810785588483047582) (lf 128657088397396) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1810525)) (node (node (lf 7896026205551489900678) (lf 8523800631) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7084346957107568115856) (lf 139269) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 118211393151171) (lf 122060556402896)) (node (node (lf 2080595991) (lf 925761) (lf 2080595991) (lf 2080595991)) (node (lf 135802102669463) (lf 15704342535) (lf 135802102669463) (lf 135802102669463)) (lf 6375989319) (lf 128108608643271))) (node (node (node (lf 237585) (lf 110016824881924623630434348) (lf 237585) (lf 237585)) (node (lf 88859811084653856798556166) (lf 3522869) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139101174472891) (lf 138550545711156) (lf 139101174472891) (lf 139101174472891)) (lf 122609976631447)) (node (node (lf 29139004465171) (lf 132507192074449) (lf 29139004465171) (lf 29139004465171)) (node (lf 3020251173) (lf 3506533) (lf 3020251173) (lf 3020251173)) (node (lf 7121298999747529801888) (lf 139652607492186) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 139103053766869)) (node (node (lf 101715631349909) (lf 64878166081592) (lf 101715631349909) (lf 101715631349909)) (node (lf 12148170915) (lf 589829) (lf 12148170915) (lf 12148170915)) (lf 99135754527527676485877828) (lf 15504023779)) (node (node (lf 1318945) (lf 3383707) (lf 1318945) (lf 1318945)) (node (lf 35737953558553) (lf 12482723857) (lf 35737953558553) (lf 35737953558553)) (lf 12396716465226540220432) (lf 9076870067985174806694))) (node (node (node (lf 1679533) (lf 139104127590573) (lf 1679533) (lf 1679533)) (node (lf 8486322024707295297670) (lf 3309887) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9298023808193998979228) (lf 116560715481146) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 5973385289)) (node (node (lf 117110136316053) (lf 974899) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218149) (lf 3285391) (lf 15906218149) (lf 15906218149)) (lf 14161600707) (lf 69825364451407)) (node (node (lf 87421711769747) (lf 14020088513050138345532) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363446580124630417428) (lf 16912449541) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129206375243971) (lf 59930162274341)) (node (node (lf 3422871587) (lf 3391763) (lf 3422871587) (lf 3422871587)) (node (lf 101717107974313) (lf 15704342545) (lf 101717107974313) (lf 101717107974313)) (lf 14698586323) (lf 7047258153)))) (node (node (node (node (lf 1335443) (lf 109411845445267746617638954) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 3522851) (lf 55528357437477) (lf 55528357437477)) (node (lf 94905178115550791936065562) (lf 131951596797976) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 121510330785941)) (node (node (lf 270353) (lf 140203907735787) (lf 270353) (lf 270353)) (node (lf 128105521160357) (lf 3342673) (lf 128105521160357) (lf 128105521160357)) (node (lf 140200686117047) (lf 14362001480) (lf 140200686117047) (lf 140200686117047)) (lf 122610379350219)) (node (node (lf 100615582834835) (lf 16980549813) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450033) (lf 3383707) (lf 1450033) (lf 1450033)) (lf 1026932878448541828) (lf 140202699579599)) (node (node (lf 10537361557) (lf 140204243271902) (lf 10537361557) (lf 10537361557)) (node (lf 34638441930775) (lf 589831) (lf 34638441930775) (lf 34638441930775)) (lf 15906480331) (lf 8707908163813707907236))) (node (node (node (lf 319495) (lf 68727060930667) (lf 319495) (lf 319495)) (node (lf 8412490009117514285188) (lf 3309867) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738222026805) (lf 139649252048936) (lf 35738222026805) (lf 35738222026805)) (lf 48934106488855)) (node (node (lf 10134659219) (lf 9372026984762366017710) (lf 10134659219) (lf 10134659219)) (node (lf 102815948431523) (lf 3195229) (lf 102815948431523) (lf 102815948431523)) (node (lf 4362592317) (lf 119861129461846) (lf 4362592317) (lf 4362592317)) (lf 68725718605901)) (node (node (lf 31338296188951) (lf 17114783975) (lf 31338296188951) (lf 31338296188951)) (node (lf 3691421747) (lf 10200743941) (lf 3691421747) (lf 3691421747)) (lf 963883583311200390) (lf 122060287901856)) (node (node (lf 6375858207) (lf 3195139) (lf 6375858207) (lf 6375858207)) (node (lf 7010591510958326464662) (lf 16912449543) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14027448519) (lf 131407277777063))) (node (node (node (lf 368645) (lf 132507057873069) (lf 368645) (lf 368645)) (node (lf 127004935774371) (lf 3473719) (lf 127004935774371) (lf 127004935774371)) (node (lf 139100906021037) (lf 12214403126) (lf 139100906021037) (lf 139100906021037)) (lf 8191327264458147414166)) (node (node (lf 46732801155093) (lf 132507057856689) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009381) (lf 3424615) (lf 4094009381) (lf 4094009381)) (node (lf 869299194036617376) (lf 138553766936676) (lf 869299194036617376) (lf 869299194036617376)) (lf 14832804045)) (node (node (lf 6789122479188201341064) (lf 8389615675) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12282388627) (lf 14362001413) (lf 12282388627) (lf 12282388627)) (lf 99135754527527676485877768) (lf 15772475619)) (node (node (lf 106113677910169) (lf 3178765) (lf 106113677910169) (lf 106113677910169)) (node (lf 3825655833) (lf 589841) (lf 3825655833) (lf 3825655833)) (lf 1080978823360118928) (lf 57731273498697))) (node (node (node (lf 647185) (lf 9298240007368015970476) (lf 647185) (lf 647185)) (node (lf 31339370061863) (lf 3440961) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823350956091) (lf 126456320278586) (lf 69823350956091) (lf 69823350956091)) (lf 14564384981)) (node (node (lf 7822230218758660702340) (lf 811059) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288719399) (lf 3482023) (lf 3288719399) (lf 3288719399)) (lf 8338874188302428700867) (lf 12913288357382577569822)) (node (node (lf 120407060603027) (lf 139104127525053) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996995733) (lf 139271) (lf 103915996995733) (lf 103915996995733)) (lf 129207314800843) (lf 13134568224772871192612)) (node (node (lf 11208532131) (lf 3277077) (lf 11208532131) (lf 11208532131)) (node (lf 101717107875993) (lf 16912449553) (lf 101717107875993) (lf 101717107875993)) (lf 14430134467) (lf 7047028777)))) (node (node (node (node (lf 1089541) (lf 131407546245323) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 3309861) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105016045559963) (lf 100066832859176) (lf 105016045559963) (lf 105016045559963)) (lf 119311307415701)) (node (node (lf 1319057) (lf 132507192058063) (lf 1319057) (lf 1319057)) (node (lf 8560081976655523119240) (lf 3473749) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 105015911309471) (lf 15704342600) (lf 105015911309471) (lf 105015911309471)) (lf 122610245066907)) (node (node (lf 118209782161559) (lf 1135041811574325428) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030849709) (lf 3178881) (lf 132503030849709) (lf 132503030849709)) (lf 1630279) (lf 14967087313)) (node (node (lf 12684894365) (lf 1148553160883421374) (lf 12684894365) (lf 12684894365)) (node (lf 93696104730989123407855638) (lf 14362001415) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14832738501) (lf 1892455))) (node (node (node (lf 1368199) (lf 68726792478797) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 3244337) (lf 1368103) (lf 1368103)) (node (lf 68723570860077) (lf 12080185396) (lf 68723570860077) (lf 68723570860077)) (lf 103367511432038939215052822)) (node (node (lf 10403111059) (lf 9372022478413690945710) (lf 10403111059) (lf 10403111059)) (node (lf 129204361715875) (lf 3277151) (lf 129204361715875) (lf 129204361715875)) (node (lf 106115691421873) (lf 131955757547606) (lf 106115691421873) (lf 106115691421873)) (lf 12839352759550854397980)) (node (node (lf 84628054252196339615170568) (lf 16577781943) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3959873587) (lf 12080021509) (lf 3959873587) (lf 3959873587)) (lf 8486466157489704943750) (lf 7181475939)) (node (node (lf 14966595743) (lf 3293443) (lf 14966595743) (lf 14966595743)) (node (lf 9076653869361651826838) (lf 10200743953) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14966972619) (lf 131407143526599))) (node (node (node (lf 1286289) (lf 139104127639757) (lf 1286289) (lf 1286289)) (node (lf 100617059360931) (lf 3391803) (lf 100617059360931) (lf 100617059360931)) (node (lf 139101174472885) (lf 125356540198966) (lf 139101174472885) (lf 139101174472885)) (lf 9076798001593970114710)) (node (node (lf 86321931657363) (lf 1085498367919587504) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686315) (lf 3359083) (lf 11879686315) (lf 11879686315)) (node (lf 5570601027) (lf 138553901154406) (lf 5570601027) (lf 5570601027)) (lf 16980353181)) (node (node (lf 7969822190145161576584) (lf 8255266907) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1482805) (lf 15301640197) (lf 1482805) (lf 1482805)) (lf 58829979623499) (lf 15772442787)) (node (node (lf 10805813401) (lf 3293453) (lf 10805813401) (lf 10805813401)) (node (lf 31339638497305) (lf 14362001425) (lf 31339638497305) (lf 31339638497305)) (lf 5704933443) (lf 62129454243881))) (node (node (node (lf 1302673) (lf 62129856929895) (lf 1302673) (lf 1302673)) (node (lf 89464347826477860678582308) (lf 3342661) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 69823216705591) (lf 139650460008506) (lf 69823216705591) (lf 69823216705591)) (lf 119311374647448)) (node (node (lf 30238247673875) (lf 2007267) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449468967) (lf 3473779) (lf 7449468967) (lf 7449468967)) (lf 46734412128323) (lf 17114587355)) (node (node (lf 120409073901723) (lf 139104060407996) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973625493) (lf 10200743943) (lf 101716973625493) (lf 101716973625493)) (lf 1053962173398221003) (lf 128108474425509)) (node (node (lf 11476983971) (lf 3375385) (lf 11476983971) (lf 11476983971)) (node (lf 106115288604825) (lf 92369177608216) (lf 106115288604825) (lf 106115288604825)) (lf 8043744303020015894674) (lf 132506789388457))))))
set_option maxRecDepth 524288 in
private def p2438095 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x268c5b58b6f0ba60cb422f89170e060e2432f828d1af623926c0c91b04621ffc3a888510f29260e6e88b431bd22d2c07e8b3f16ae25046fc849716e638a401180211346260c5b78143039e36026f4c3e916ae37445a189411c52377e4d48b731bbe24946f54dd19c522cfc6e88b4b07ae2d5c59880230042007c6f488fd121224f449c8b6316e637cc4c18b3b02860fe40e789a316de117c4bd897d09b20e2c2d18327034a01c26f4ce291ba22d2c1eb8b5716622ca47398b731bd22d8c382899713360c4c458849b012139d61fc8df49ce738a459f8dd116960f5c4948b57004600844c18143039e269c4d18b6b16de117c7068e7187f237ba4c1c027004628044e28a9b134e268c5b58b6f08be245c4c18b530c261abc4be4983922e2cc400f85ed0cee1b64315898301e2394a737c86900e137465ab8e6f12723742737cb5713522dcc7378deb9bd62d8a737c3d71bd1377e4a78deb1bbd154628f85cb0aa139b61a684490711368e1fc832d099d27b63098da30d81270e03e89c313d939ae21e84129cd32b4c58b8a809af32cc40138025003e35e44bd897d033620cc2d180710eee21bc5af4e358bea38d2733c9c9159a1dda732c4e50a71398e36c8e61889e25f272fc86500e1397636c8a2f88be25f24e6c9cd145d396e6e38d929b6b009c0128db49cb321944734e5790c625ea72ac48b0859394e4348e2e9ca324ec24b8df89c9f343c5244e4d9a1e2a72725c73d0f4539262948e478e7a1e9a70fc48b1c3d391612e87c69c871dd4720ce31145138fe2e288e49c7b1c5c71dc8b1132d380e01280231c0538e6187809094cb29942234e379622291a6ecc7e1129d36a611f8b4f129e36a43f087ed16762d8c6ec8b5e9c6b1bec32c4e33950638c65888ac89c5f21ac0384e2d9a4e289a501cac5140538ae44487aa94e7294458b8a729c5319d45a74e2586a63892713c56709ed3896227842c9b032cc45948493092a024400f845f0696245c1f684d907120ef417381f7051208dc198826910c6174c3fc8d8111b9388e22f83ed09a5388622a842c9c3f0d4c1dd4e1d804e008c70a4d799662007c6bc4e1b914638662e988e29c2f144c0384e158bb61842709ca4b050628ae4e48a2a9c0b266c4cc87090e16024445988a51c0a2d8a708c9390e0a266a707c50d0c4d37de437807093f324e46fb4113822627e44da8a0d03a1383659d8da9129d382e44e89989c1314cc32f4df3924a37ca703c6e112f138165b587db129d2c3e5888b0e9b47009c0118da29c070ce41b74e018bda196a6ffcd27148937f62488d1c9bf7271456a4df986960fb41dd4df78bda19dc38286589beb0cb426b4df38fc6253a6f4c9291bd137c63ea894e9bdf0cb426c4deb8e0a37aa6f6c6770cb137ae4d78ddb16d537a66ea894e9bcb17bc6f24de78af21ab26f2c6c50d4d293e4e68a4e9bc70cb41514de1927a377e6ea8b629bbb1c146edc89d132d37663e88027004a008c010874f0f961f1c28f8b4f0fe62dac196889d1b762dcc59f836f148e271454189a30aa22dbc2e58dd790c6239a6eac7e1169d374e23080709ba326a45b94dcf924a253a6e6c34b07de0ef26e5c6111b93272c5504dc78c2237165668af7153d370e5508dc1958a29326dfcb11153536f66a98a4a9b770fe4118829c9b731c3c32f4db78a4e1e8a6dac73d0ee935e64be843112f61b7c2d18d7894472c145114db3939e29726d8c927129d2a1e4e58a869b5f21644bd4dad8a5a18e42d987a29b5718e44c68aa9160e2c6a6d4c7f7169d369e49885e30dd214b431c4da587da36726d1c5dd0c21368644e88e49b3f17745a94d9d88be13626cdc91708be25ea6ccc339087a0daa6cbcb1715a536562cf80709b27141c3ba4d918e7a1dca6c7c5130c3e0e3c22e845b00e136364af85dd11f535c62ca8d709b171e643ca85a110ce01c26c4c7990f2a168428a4d7b8b8a35ea6c3c8b30b8a02426c2c2c31061360e39f8835102936061898d7f913e02426bec89510612b7e58b8ade9af70c4c0484d7985ca01c26bbc2bd086535d63518d73920e266a6b8c59712f135be213899a9adb1d544884d6b9146265a6b4c10d021634526b3c39d0f4a359652b8d6395ee2b626b0c0c90c1d357e49c84a50e3226826aec0c906dd356e21681cb0d4d35660c086a69aaf123c2164d558a021dc26a9c9c915993546083839e9a9f091c1ce4d4d8c76183c69fcd3f1549352e47e89989a9325ec6a3c8fd1335351668b897c9a8710b448489989a8324dc3ab89109a7f273c54c4d3d8da601c269dc4591a4534e6415883105e2165c0384d37861e08224f2c9e513b301744dc89d89a6b21fc3d24d3393660022698c75d0af220ba697c75d0ebe0072696c0d91a57002402e89b31612275a694c00915262c244d94d27962e2942692c7e70ee5348e430885f00e134862bb87130d45347e48a89809a3b0d34224842c9a3724344848d049a3315cc27b4d1791fa265a68ac2490496344e004807d136e2c2c4f24d1193ca01f2687c9c71625343627584e71051342e2fb85f90039342612b87ca9a0f047c32d4d0584ba1f2a681c0ef07193406118879899ff0f7462a4cfd98aa33ee1f38c1e99f3315c3348c5a99ef0f0c1c48cf599e631541ee8c3899e70f2c1e88c3c99e333c466887db19a933c63ea87e719b933be0c1800b00e1) (ReplayFast.packedGroup 6 0xd2c1c6838901de2f041f48bd509ae117c24b8ec117f1340e1e1808116fa2f3413783cb07ae08045e48d0317813b663308dce9d570f0c6e7461b8cc2186c48b891317922fa47558bd507ba3b645f68df1924a37c2770c3dd067210dc1b54edf86722f4276cc91317d23b6476ec7d10fce2fd46d08edb93522ff26d0c0a30142368276cc91717923b6c491892717fa2f8448b8bc90146027c76c89710e0a1cd276dc3dd129d3b661ee80a30142253c4d489af124a2ff45fa8bed1d9f22744714eab8c36244c5f489171792198405180a10106020476789731daa3aac5fe8923129e0f845e289a717ea239c47187fd117d275e4eb805c9d5723f476c84971d560f2c5e64ed98142027c26b899b0786253c493870517c13b5605180a10fa21f9c7624ecf8c36244c5f480a1013e3b3c76a84d89daf1b9c4c64ed5878619847558bfd12463b4e4a78ed18fda2f62755c0a30142125c5e68929129e1f443ea87e71d553ace4ac89611d662ff2767c0a1013e1352766c5db01ae183a765c7ed0a0e1dc2764cdc70ee1186e5fc8ec10c363af63e880a301422f643f987e11d572fd46d08bec8c37198430d8bdd0cee247433e8be117922f044938d3387c6253a4dac9b51a65186e30d80a3013e1cd45f88bf91d561acc5f286ff1d813aae3308ebd17c21c145fe8bd912463aaa75ec661124e2f64755ceab17d2246c75e8bc89d6314a431c461b97f21abc30d8bdd1d622f6275dc0a1013e253c4d689a307860f5c75d4ec79d6e2f32762c8e717e939be3e880a117d239bc761c7e717e93ac605180a11d621f443f987e117ea2fb4472889d1d83268c5fe4eb197e2254c3308eb11d562fa4330891b17923ad458989c7153a3af447689270c1e2f8406b8ebf8cf62f0275ec0a1013e253c1e183dd0796268c75dcbd51d732f345fe8eb7892e135a75ac0a1013e26b45ea896f134610d421e8bfd09aa3ace2488bd09d632fc405180a1106620dc5fa88e70cc22fc47558be90ff2246c3ff8bed17922f144928eaf87c2253a756c0d706d93aae4a980a1013e1cfc41c85070ee22b2c56689c713922c4c54f896f0c1a26b421a88ed17aa3aa64a783c309b13a9e28387711d4b37143064ea385520ab4347868d02ca05a42b1855f1a553a866de87729d3f23bc06b821907be0dba545cb0915153a7627385930a353a6e2f786a69c0f245474c8dd310d2381a74cc91512fa25ec3718e529cb3175472c40c1818204a274bc3f31d2b09741514dd388c6374a749c59d0b321e4a748c5f50bda1b92747c8a104c21f1a746c3f307713a267448e8b8dba21b44bc4e899bee3a12743c1e10dbe1cca742c97912f61b7c6e94e839ae215ea740c9971336126c6bd4b3b8a6a2cea73fc5a300e21b7c43c4e7d8b3e145273dc93d0bee14cc73d87c50cbe228444f8127012139ee00d85330f8a1f2c45082669cf3167c28d4e7791422392739c89d17d939be0308063014621e44734e1d9c0a21b44378e1c9ccf1f44016802f16a21f943f88b6516c238be3a787989c53381443588691c3b34f40388e0d88c625f2702c97912f6118469e4e0387be01140a14e019c0232743f88c2e9c031f5c3ec8c249bdf06ec0e384d49a7b1b5469e4deb892e266a6f4c3ff03c6057a6f0c45f0715377e491894e9bab24a44a74dd18cf238026dac7030e5d35fe4508d7e9b53078c6f74d798342168c7174d0b865a13425a7c32705492d1e12a83bc950b2bdc5424b3b913e1f12593c7f7129d2b4e1768070956f36fc3094aa9847e0ef2533c9cf15a61e9a523cb071551283e58b8aa493db365c5634055941e2d8a000c0fd0002041c5a1805507c60fa459f8b4b1ca227b2507cdb516bd01560008107168638a4012802300aa23f4484893b16e6283c59f89a713462dac5b78a4716a6387454f8aa11392272c5668a4d06de0dcc70188f7086a35e45a34a0f8002041c02a8b43127627b65b989a713462dac4f68b6e80af172c39a40558002041c5a18927020a38a45988b29156e2d2c02a8b73092e381202ac05700aa2cbc01280230042269c4d18b6b16de27b459f8a4716a6387454d8aa1138a272c5008a4d02860dcc70181d1088e283c5858a66948f291c5b74ab7800238a40128023004226b44d78b6f16d627b459f8a4716a6387454d8aa1138a272c5008a4d028612e41b94a4793da2cfc01380250046245436c897d12f210d4419886310a60dcc5af8b6714961cfc73349ed9662007c48b89ed0dba1b7c038886b08ca25ea4f6c9171662007c4be89791373119c2328e6e9307249c3a287db0aa314a43d1410390a60166364897e80032d5c714898300b22d0c4a08103169600045b98113892e3842000c0fd1c522d5c4c18059168625040818b4b07c6015459780230042000459389230aa227145008143035a044a2a8c941148e380c5a38e1f07e63832081c3e31bbd01661f18e29004a008c0108929066e0dbc5228a47149a273c4e289cb14a228045418aa10286253c6f08e291252040c07e8b3b169601645b98e1108e236a41ce4059839e016402a8b2f004e008c4d18b6f03a2283c4dc8ab70aa227b45a94551804e00842f686770db2196c39c8551169d2cee4d48dd51bd62dca4c1cdd1168637a45a580fd167e2d5c4a08df9092e2dcc5988b29092a124c048834b07da0ef400f898307d62cec12a8d0b134e)) (q (ReplayFast.packedGroup 6 0x249c332863b154a273c54c860d1e4604bc0b083c307fa3c9a791cbe10cca249c7918351022e2f047948bd90a0e2fa448d838d04622f141f58b269e530f0c1f78f27929e2f14792c7f717b13c8e04f809d00fe2df4095813107e20582790c0fd17c203243328d4d8bb6249c6a64f1f8fea2fd278ec927020e18ea78dc7ed129d3c6654c8935020e3c5e4e78aa50c753c3e787836c9e2b028c050889710a6238a789c6ff0e693c462ed860c9e1f283c5224e6f8bfa060a4e4c6cf0d45271e5f88093138e2f0433e8bdd01921cfc330867b17c22f642ed87ed0a0e396a4e3c661138e27247374f0d8bb6183a785c55117d939be5fc806300c21d8c43c80a30142027c4d689a3135639bc5ea8bfd17ea136447183c31e0f22746e78bec93931d8c09989c71392186c330806300c2017c59a897b12fa21d430e80fb01ea005c00c80bd06a23c1c488893b126e2f345f68f0987ae37c2783c9050ec22274782c71d132d3c0e13187ce9dff098c3e549c98c362fc439f89c713923bfc5f28f018d9225f277fc0a3013e020c03f86811dfe187433b871b0e693bfe064866117ba177477f8bd89dfb15f43514ed18afa1ab24e4c61b138e20cc5f8883912f62fe24e3cbf10cc2271c41c8bf913920e0c1be8f011df936e649c8db893932fc44e3883917f220cc099861b00be2cd407d861d12f1271e21a80c901262fc439f8661138e2f241f18373149627245668b319da21dca4e3c43517e21cfc1c1837d1e021dcc56589c716263bf45988bf90d5e254c4b74efd88be2f541f48efd129d3c06050809d0fa21fbc1528bc49dff3b2c2838dc69dbb22243d14e4d9c9a25ba687c33f073d27166878aca8edf1fbc5e240938cc2024c4e28a5315aa1dbc5ea820b17e21cfc050809d1dfa3b745f687d5129e0f0c1f483e717822f1414d867b047e2f845ec8ef98a521e9a76ecedd129e0f0c1e883e71df22f3277ec921124624944938bfd17da37745f04ef99df22f126eec9af1bba2fd277cc0a1013a097414d476f84162fc4050809f0ede3be45e28efd124624a45fe8bcd07e63ada77ec73f0142027c04e8efd07860fe41f9894f17922f343e887d50fce0cdc14f8bed17ea08fc6d0839d17fa11c423f84d5089e2f4277ec0a1013e027414d82a5047e1f444a784d908be2f241e58eed179a2ff412e8bed1df722243d24ef98142027c10c87ef1792117c754845f0142027c4948bcd1d730fb426c476f84162fc439f87630142027c031806117f221e475c8bc504321dbc5e4892312522ff45e6849707da135a75cc0a1013a3ae4492892917da2f3412e83f305353ae676a80a3014202744a783c313560a6c1528bf5047e1ff44718bed10fa1e923b7c0a1013e1fbc4a783c307aa268c75c40cd8fde3bda049c6610126249c3b78bc50fde033477bc3c3129d3bd628287709de713f429085549de317944da40cd819a024c49386330ede2f143f782191792082c30d86611de2027c04e807f16fa03bc1c6815706a20d2c0984b318ec6028c050809f00c601845fc8879135a268c4d58bd517fa2fd439a84d7132a238a066c0930ede2f1410c8bc915f62a6c1058bf10c3619845ee8b31019a141c5ec4ef197823b161f5894e96631dbc5e287ef01260f0c3234ac98cc2253a323c6611b61024e5f0867b15922fc439f8ef117ba024c5fc88391d7d024e564876f178a086410b820f17c2024c7788bdd17922a6c5e08bc50fde2fc439f87630c36198405180a1013e020403f8bd91d96141c41988351d8a2fd4357873512fa2cc447186470c921c141ba845f08aa200c25684070f6e0f02778c67717c13b8e12387a69d7f3b2c5ec40939d7e1dbc5e28ac91536186c5f886770fde08645e4820f042e082c5ee8eef1dc62df459a80c901260e3426d834f06a20072777c73f107614243b84ee38cc2028c04f8bd90a0e184c30886af0bba1cd437d8be49d8b1cfc3b886130c1a20ec2ef809294a3294458b89fe819b1cfc2ed80cd0c222de6064838c9663028c0508833106a3b12066c34b1dc624d45e6409396f22cc404980cd01aa34aa773c961067e23ea771c335069a23ec4b08bd08edf1dbc5f68ac917e21cfc7718ee71dd62fd47778ed10ee13bbe05180a11066239a775c73f106a1f9c3b84ee78e7e1f443fe8771106a2fd2771c76f17da082c3b68ee28a8b18f42a2813e9443002451089b7961626da4f2c9e500f93b8e57d8661014202747718bf50ffa0a946d083c31bbe2ff2771cbf10e7e1d8c30d806300c223044d589af134e21d45fc8bd517fa24dc4bd897908be113c36c86c90e3a2f245e88bdd17ca37ac19c8bcd125236323b7cafb17e21cfc3b1861b00c601843b78bf510ea24944d589af17f22f544bd897908be113c36c86c917922f445ee8be506723632681c337073d161e40e88150b0e15923b7c79f04162fc439f861b0cc2028c050809d010602043ea8ee7106620e43b788e317f222fc4bd8979124a3bac14d8dcf1a063bb45e4845f17aa0f441f48bcd17823b8c33d8bdd0bb62f82776c0a1013e0f741e58ec717a9340e3578afb1536082c3068bdd0d9e340c5f28ee312be2f241b088fa9dd71f543308eaa9dd3034c1b64e1581ae3852773c79f1592082c5f8873f0c36028404e877117b2141c5ee8ed907860a6c6818ee317923b961f1867d17813b8e1e180a1013e) (ReplayFast.packedGroup 6 0x18e43d18f6d9ac62aaa7b5c35d1221017e40880a300be027c39b4f6984ae1f1a7acc75112213d0e05180a11eb13c2e28f863895eb2bdc57a4f078102020c3a8874f1171370649c8654959b0d44488476f8bda195202fcbe51022017c03186af0cc21dbc5f086770cf62f743728bd9178217746d28acd17d23c2c7a18f251e0e1abc330867717ba2f6433d8bc1102217746d28acd17d23d0c7928dc117e93d7e3a782310ff61e626e0c94f135e3d7c5ea4aa1954237041b64f4397fa3d0c7b2c9a717e93d0e4918da5014602844318f6311cd3c2e5ec8f0b0fa21fcc7a18bf49ec324e44cb4f0b978236944088f0b129d3d267a4879a9e172484491899717f92b3633087ed0a0e183454f8af7159a373c4a78bed1242248c5fe8997113a229c5fa8bf101261fa4776c8351b393af6793839e9537005c00d85fe8edf2f94408805f00c61abc3b786eb17fa3c2c54d86e49b3b1cfc3b94a9b9536265c49d8937179a2fb46ce8dd79dbe1f6c5fa4d9d95b2191a6b4c39f1ad20e7256cc3c31dda36745e44a9b97ba249c2f18661013e02747b08bd91e4a3d941e18eed179236745e68f5717aa26bc5fa889d1bae2fb456a8ad90a522c4457b8a9b15563c3475e863c9ecb2f647928db093cf279c03e4f618c6619fa785cbe50ede1bac5fe86610146028436c8bd917f23d844d58bf51b6239ce3e88e729baf21f444e8f671e1525de294863c8edf375c5fe89771352268c5ea8bf90db21dba7b1c7d1129d1dbe31986610ede19fa795c7f90f2525de6eb8bfd0cc2028c050809f0d5e0f0c79486d917ba2f644d389a917ea2f5426c897708be239c5e483e1178a1ffc3fe8f2a9b4b0fa41eb83e317aa2f346d28bc89d7b032407e81569baf375c75e86469ce723943f08e729baf2f942f1866110220f0c7768bc91ec236745e6893b1eae265c5ea89af17ea375c5ec4f6180be018c5fc86e5135a19f45ea8ec71781267e49b889d092e267a6ebc87d0146028444e8f6717da24c4294863915562bdc56c87a30fa21f5c6eb4f5f924224a46f58bcc9dbf028c05087d11dbd3d6643188e29e4b1f443f087f317da36845fa4eb5803206047684aa587160e3c1188406939f24e432c49cb89422662408cf5917f23d7c7b08be113961b9c35780a1013e018402f8927135a26ac5ea8bf50d8a2f942f1895510223ad44e78aa515621a3c0b18f25179a0fd424b8bc109aa19b431d80fd1ec60fb42364f63927602040308353133210cc44b83c103fe0b1a792c9550bc6249c7b28f689d6b0f0c49380a301422c347928bc91d6a20cc7b188e69e4b0f0c49383fb07f22f045e2866d1e493da65588af90d1e23ec0b18337067e2f246fe8bd09ecb3d947b3c89d112e2fb43a28bf09ecb0f0c49380a3014223947b1c7d117b22976334894e9023255437380a30142027c26b84d908e226542488497086a238c5e88bcd10660cfc4b78b0d139e29745588af908221a3447d82a71022156c39d883117e13d863828f5f97fa3d647944f5d869a10b27adc0ef02c13d6636c89ca9eaf028404f8eb69eab21fc7a9c7450f453d4619b836a9e9f0d4c2154f4d88e226627a2c0c91e893d2e074838e9e9308c44024f47823e3742200c40101de101a7a2c4f90c59353610c8d909397353438289ca904b20942194f43814602844724f4190661dc279fcd9715313cf606b836e9e77091c3d24dfb848e23ec3d28dfb15f53ce658d8f33960e2952797cb1b15af2c1c56b4b1584320dac6de8d9293971abc5ee8f2f17fa353437d8be50bba256c7998bc90dce1c744d48bd5162a2f341e5833713962f043b7866f17b13cc647d8af9139e2914563836f0c161dd23b7c9230146028404f894f0fa2269c5fa88e712ee218c26c8be907fe1dba4e5c9230146028433980d71e6a183c3e88a991542273c4e58af9149a23ec1b789a70eca2fd46ebcdd717d12c5649186af0146028404f8f311e722f0433980d71e6a183c3e88a99139e2c544d38bf511ce23944bb887d09aa11c44c64f39813e027479bc11f07ea057a798c09f013a0f0c1f18f309e672f74797891717fa248c050809f1e662f346ce89a9134e2f545fa845f1ce225ec26c8bc510c60fec5f48bc10fde3cd6339894e9b3b028404f83c307a236745ea4f339b4a26a45ea4f319782047c0af4da58142027c6d24f2f9a9a018c02f86fb0dc93cb61e18eec9e572fa469f8bec9e4f2ab45628a589e3f005c00c87609db72a9c5888afa9a7f24c42ed85290a0e18e469f860c9a9b2f745f0871d1db635345ea86651e4e26a44d68bfd1e3e2fe2793c09f013a0f0c1f4815f17813c7e49380a30142253c3e889af17ea3b7e47288e7113a218c5f687d517d135365ee8be10cca249c76d86e70d5e028404f806300be3c9c5e08f2b0dfe3b1c372894f1e3e2f2406b8d4d1e1a041c5508bcd1396125c52684d5086a113c76f836c9e3f1f4405180a1013e117c26c84d507f226545e288e51e3d3cae041807f17fa1c6c3648f2993462fe2763c0a1013e0f0c1eb8ec69e4f1994493809f013a057c1ff83c31e4d3c96792894e9e4711242584f2184320dca76dc0fd17ba2f8437386af0146028404f809d1e422f2449386651a9a032406b8bc102c20f0c4a787d117b21fdc3f987e1178a2fd45f683ff11ca2f5444e8eda9e433c8407e8be10bb6027c04e807f16fa))) (q (q (ReplayFast.packedGroup 6 0x14f6020853c8a73010429c4519805e1462026c03b0099175e05185d681e700ac07940f7805603da07ac02b01e903e601580f886630284198432f81420cba199c0a10665079604f81e4809700ec0254d7b808235ea094c03d025104ae01e812a825f00f4097412d807a04b2136c03f04d9099e01f8266826300f40984515805e145207dc02b01f508f6016823c84d700fc135426f807e09ba134c03f04d1146e017851a8a2f00bc28b451d805e147211dc02d047508de0168236847300b411c4235805a08d2801c02b20053e962c98fa49d3b00bc74e49b38e7a1d1c3a48009043e26cc5848a18a02719b478e4feb86a63f9a52acbdd16aa3fac2488cb514aa23f480989a31966113c4be897b0dbe394a6bfc5770d4529567f58b9d17ba1234247809114aa404c1968d7f0ffa174c472504d8a6a1f3a825c1e30e713b5e39a872f03c619fa52acfeb091631642488cb5125e2e745ee848d091e02442388cad20260cb482583c307fe13141fc8c0b1882268c19b8cb30ba63b5c5838a55073e041c65387030e6a1cdc36f8661209e253a76bc9a3196641344978bdd16aa2c6c8288e5310a61b7c657873512b23b5a828c3c3125e239c3e890351929413643e888911c6214c657504ba0260cb46568feb092232d45ce8bdd091a123c0488b550ba6412c826904f134632cc2278e5309b2239c471897f12f6078c3ff8d7b0b8e1b243958901181632546558ca90caa19d439e8ca70a521bac2f18f6ea09f2f745aa87d10faa410c4398caaa09b2f745aa887d1112238c8178caea09711340f084d8a093214c4bd504783ba1362822c5c70b722392821c8df0b76239a809cfeb092232d44d38cb0a01b15dc3ab88a910513fae7f59013065a0c9c6588bdd16aa1f9c4d58cab1966113c489900ca0272f745aa9043208a23f449b8cb5134e268c8098cb0a08b410c7f58bdd16aa41146558c950fe632c47058cb5134632cc22789131af21352822cfeb0fda3252821ccad2086325272bc9131cad2b9657b8ae4967724f459d50438fc23faa820c8230d5529265838a48a07f24f44884ae196222b8281ec19509a540ee49b8998a0730acc18a503790b620a42c98792a04f06e42164fed838a10b27f5cfed18b2325449490271fd60f0c1ff8c0b206b19d44a750338bc6329a818c5d50e6935e64bd8d7912f940be42a885700e140b615d842aa057245c4bd49e393c601f2814c56b1051409e7f68c591252325465a8e11194e19a477b8c95196a384465386691fda31644948b9d17ba2d548138cb3135632c419684d1089240246205027889e13442698321064e076c7e8809112fa1c246a3502585ca0b1a7a9c5291ea5408e0c8836ca04307e421549df80ba2b044ef501f8dd640762f18638a03723d43b8501991be16744725017837e135a809ccb3089e404c4bd5015934632ca809c44f1ca640460f084d4a01f1cf46554e1d922638724dbc9b700113a264898e88a01b3f444be500b889e25ea804c3cb129d401e1eb894ea00b078c26b50038172065c07c500183f208ea7ffc20103fe10aa7fec90d0ea21d547fdc2c708553fe6170842a8f3b24cc12487490f491e5e3cb88ff0f393fde161842a8caf241c32b4ff58462246c7364ff38e1e26827f6c3f31fda24ec7f58cb49fe315d427b4fed87e60d4c1dc82591c3e2e745ee8fed196a26644cd85c7039202427f7c5e319513fb61f98feb934e268c6588cb3065a113c2684fe9847e03f41db4e5f886610ac0cc8d3890e7219c72f487190e201bc4394fe784ba0ee27f2c33f08fe104a7f1cfe3125e24d46614fe398b624b46344fe1924e24a462d4fdf99c224b465d4fdd84c60f027edc06d00d621d21dfc6a305e206646b88070876f0efc48483b69c8b24fc7224eff8eb624fc77f4fd9820e19ac31e4fd7893e35ea7eac30d058d3f4e37186e100e13f4636e86df00e13f3e036806f08d13f361c68389034603d27e5c49502360eea6c4cd891f9300bc3cc4ea78e7a3a9a7e3c3cd1f8b0cfc7e1c47307392bee57d88fa9f8308943ca4fbf9c6615527c8c933048e3e443d14e39807e38e27dec8a5094626627ddc323114a23927dcc02b005e18b27dbc4a913353ed62fa86a69f670ce419b8c529b1b141c6c687711aa62bfa7d8c4a90e32266a7d3c2191f4e35327d7c1c70cbd3eb600c801b1ed53eae35386a909e615f2773c73d0e7e336a76dc9351dce3b6c78e4fa99c820a0a4f1cb0913c53e9e6de836a9f4b139c2be4fa38f4627b43b84fa18056068c7294f9f91f63b6c31c49b996c226e46234f9d805600bc3174f299eee2fe44088bed1e522ff449b89ab132e22745fa4f958a3e3e527cdc07d021e27a457789fc9f330ce41b54f5787862b647ab8bcc9f2f18346e287749f2b03f431e4f9389420f027b7c9311edd3e466b2839c9f1f055c5e04f8d866e35427c5c7d30ee12a765838a9c9f130d4c4884acb960e2b2a7bdcf7b16393aee5f08ebb17fa3ca67bb8f289a5f02040308b3516fa34ba7c3c38f1791296e53c8a5a9ef7358c3d14ebb80be1b245fc8f7b17ea2044051809f0e6e3d84330867b113a2f645e08bed124a1f8475d4f858786055a697c2071a5e0b1a7c1c23105353e0606281829eff1d3c7bec34b123624427bdcf7713562fe27bcc3ff099d3dde364805e9eeb18840ac4f73913a3dc649b89969edf) (ReplayFast.packedGroup 6 0x436e3fb8c9a9e8b38c471b87751e8a0dba86cc0c90c59435e2f6867921ab047c32c50d392821dba868c74b219f17a453c50cd8b96238a865c6790c4d43263cc879305de08d2863c11f0775431621c821506d542fe48c8859217e3f4c4bc50c3848e3bea860c5eb0bd2059c68950bf90de24643a8897b05da0b8c3cd882b105e14442e08e82a17b008c012836ea17714a47b750b988fe0e7a85bc5c50a6d42d60b48d2aa16727d44ed50b196ea2ff46738c931d0b42a437186e11a463a125f2cbe5002a00440098aac8013142c0048a7ea15f296c1ce50ad8e7a1cfc66388a7199142ae19c8a78a15325e44be84631a45429e6b884f70b42167c4bc50a58e7a29e2851d0a307ce0f7460e50a398460f8461e50a1a1420f541f08c38a14330741e58c1e87b310dc1ec509f92ba256c639509d867e0e7284dc2b51059426638b87190029425e83784f10cb542561618e5ea12726b45815091923a03c422e838aa11f041c31f508da11a307c1f58c02a11b0f5c1ea8bfea117318c41c8c5ea11307140c2508787d60114143508599b21fbc61b508390e601c4840c5130f3541fe1868311041141f613087cea0f70b0c817882aa0f340bc4145077811e16fc83ac831170a0b12839c95712a631e2838c5c30b7e13da837c041007a196a836c95512a6332277dc74512563bea23bc47708fe3152832d06520d7339c41c8cd8a0d321fc4095067838a060a832cce720c233624e3c9c717d1418e77388390ee1418639f8770906f20dc671883919a93f260168fc89dc7336461b8ce118d21cf44998ee2a0bf00b4015838ca0bb1d7c82dc34f122141664ab895118fd415e2f8875d122140060e4812a9fbb07240984fa78eb21f121f2c38b07220d3c11b404d813a01321e7c3e5183e0f3c5ff43e587ca0f346014837906e210c6694e7b801600341ae4e2b981e041c62e4e25803608142bd88309b1f18b40d286269a7f0d442f98910977b04941dd4bb992aa255c6394bb585be20aa5d2c4e70a1a2e925d8c06d03052eb6016802b07212ea6020803f0f9d2e964148b8510f52e863cd8b8183f22e025cec2191b312e661c6838b05da08da5cac5ef0af215c434b8b918a2e189a1ecc33907b22e3610c836a971315e427b4b8590520b944184b8185c208d25becd0d0ea2144c2bd882896f7085c6c84b71923a363a5aec7d91f4d2cb63ac8e7a9653198c69f4b17925638aa00ecb6d00392c1e5ac8b06960b2d545824b03969a2c0a580cb4516012bfe5b88afe95fb2dd457e4afb96d22bea57ccb5115f12bde5a08af695df2ce45774ac596ca2b12560cb6115812ace59e8ab295632d245584aad96ba2ab2588c93f1fb92c2e2458e2481232cd40484a8f966a2a3a53ecb3314f900ee014803a80632cac0184a71803e29c2584c02d20010136014804c809700a40254047812a011a024c0950091011e0198046809300cc0244091965a024200ac0150121004e009809080230044048401d976a0072583cba100392c165ce801c96072e5400e4b01971a007257fcbb900392bf65de801c95f72ec400e4af99732007257bcb8900392bbe5c0801c958b2eb400e4ac197520072559cb8500392ac65c8801c955b2e9400e4a8f96fa007253ecb7b0039021e043801c810b021400e40418082007201fc03f003900ee01d801c806300c400e4a7196520072044c089003900f601e801c80bb29c402e400994e20022520ca711481275653889d480fb2b0403e49bf958226fa53dcac1151d284e5608a1293bb2bbc4ee49c195de27024decaef137926ee58289ba943b2c1450e49f5960a27d2519cb0b1465286e5858a1a94d72c245354a31961228c250acb07142929e65888afa93d72c444f541f5962207d205acb110169298e5888ab294bf2c4452f4a0b962e282a521cb17156127a653c89e8947729e45314a0594f228124f7cac513dd064e562819293c32b144f04a39958a2ab2271caf709c523ee58188fa942f2c0447d4a1595fa23ea505caf911f527c657f88fa89c729ec27149ef94fa138a1a4ca4306910b7651d82dc93d728e416e41f5942a07d24f4ca1703e9064e5058192816b27bc05a49e193e202d203ec9eb00f927764f4807c80bb278402e49db93b601724e0c9dd00b900264e08008937f26fc00449bd937a00224ddc9bb001141563ed87e1194136163af8d849ad324cc6b44ea392c23a8a6c6c73f1b19363e0178d8e962b1fc458a4fa38e7a3e8a753c7d71d4d39ee00a8e7a9b5b24c46d64d15806e34526bcc09f1af1414e1f18f349d6b17f475a4ddd92723772740c0411d0126ce01289b2a06f1d4481b4fd9926a3f624dcc8631371260e43f89829c571d147155051922e28ba827c9371c153f5e0208fd69fbb0d547ee4feb927e3faa7f3c93f1fcd3f2e1fa8fca9c430d347104f7f927e3dfa6a6c7d91a993a3e3ad8e8e9b6319946d84d878082361a088c03502210c6e04c831a9afb1d5c6be41d1812e074206ec02301b90c6604c8318843b009410e421f804a087a087c035021d093e01b824e849b00dc1264251806e0942285c0270a15173604d85cc808f008402345cf8136173a024c0210091036e01180daa0030b848004ff587f23fd27afc91b1ebd39960208e649cfb00bc73e4deb927637aa73cc02f1cf1030601e80c08a7f010429f4537808214da29dc0410a75)) (q (ReplayFast.packedGroup 6 0xac014801f00d22d6491f899b132e227445288a3112e2b140488b690afa06ac24d81bd038e070c4b086ad169a055c55683d115de178c083866d073e294c52c8a5f14721044209863d055a0aac0b49210a47f2d6491b834b168a00ac014800b0dce3f7491c8b3902ba48f63928156a47722944518090a473003c006800b12520cd44878903005e00ac08383d7073e296451c9013237a178c5828aad0d8a18ba91bc34b168a0d345a4890908e211fc5ba92359332266c45288a324671c2c04852318f8a1f2c4508266a45f1d043a189b4956f2adc56a51818a0e364c1b788f5230148b6484890f0e0a47a289bc02b005244da8dbd1b7027d44d689a836e9e1f176c33380d71e1e3c72915c9351aa148a6580834b1681489e1238ab29f2314a47c852258b821ab2911c5090a0234aa910c8a920e9487e2df86aa86bb0034005845f089e0d7290ec1e50e4a06f44cd4eb192623ac28c3c677230d367610d8d9c90bb217442d8070a437091c3a383a1021626ea90cc06d00d621e290bc9310c7a48567b687a6a42739a42ab52118a5614b4689520f88ca119c0384d9592f625e423284671b292b4e4bd89790f2a069c569520b88ae1164905520d94b623ea905cfd300e248262d08978a40f176c33380d715421842902cad50f49480e0cd8430a4032424216843305c611ba8ffc42d05c610ca8fec62d196947ee7ae8431061640928fcc91b04621e52776c73f23363bb28fbc8f706d506fe0df81e4a3eb128421551f39206402a8f8c5070bba47be8cd8770a3db08c442e885b07120e340d18070a3d7240435386ad034e165403850eb8eae43aa8f4ce810ca9479e21e86b31b870db46e1860e9cdb0fec73651e5838204a217ec39f05fa0e828f1c5e50a4218f28f0c0cb067a0db270bc62b0c5a069c70b4d358e8a34d28efc7890f1e169283ac90d20e9477600980150079476e0f18160a3b322543e351d7841636628eac02b005e18c26dac5d31b69474e3a888bea3a313e431351cf8a263caa7a1c083010222fc7a151cd8baa1ce28e5cdd3005200ac5a28b392393078c1fa8160a38f0cac26a51c58bba1a3a8e1c0b701e545e648a9178a3830cac47151bf83c6134a8bac6fb22e946f63329100a3771f9c61651b981ae04fa8dbca05155d46d648c91a8a1c7078c87151b382d2059406e50e387ea438a8d8cdc9142d3ab60f1873287b70f6c75651af8bb6309a8d6c2f108d146ae2728516a35317bc362862aa34f1fac77651a589da16f429b51a38dbe25f28d0c7330e7216e42eb4eed84323bb28c0cdc30c2142a685486df2301467e383870321f946760648610a337354c4f85199806600dc5d3919784320a0a75dc09f01463aec39a4df790da37da8cac5071dd5464e888821917cd46460f183f509a5463e0f1867d0db21cca0d6c1ad03a1462e281854ea2e3244c8b8875110b200b4017879aa2fb462c8be518d805600bc5aa86d90c61462e04f80a310221ce28c4c9150db2461e2f6862aa30b144c2eb517f83c619ec79b51759d0e1b242fa91750d4e45fc1df51838e7e282a8c0d0a921e211847e8517f83b623f40c180bf1c6945f604f80a30e6d45ee47e89010ca945e636c897c85ef00e401a863c850f0a1c14182f7063545de3a28a78a2eb1b2437d8732a2e71a4c346816902ca1ac469551719b5e118c744516f9ba625f28b6c6b10c1902c633480b0a2d71e8c47a8638a2d3091c84e516789ce45962c98516a2c714a42a751618bba18328afc74b137504460538110a2731d3c40241f383e644e28aec5930d55456e1ef8eaca2b3176c31c515794f217647a251558b7a15f28a7d14f0d45454e42887929e8f25047a351518ff21d3c4318794a29f0714355514d81fa04fa8a5c197017203ca811c3392045452648988591301408e21d9022a28f08341b74ee9867210ec774448189061204688514590962dea85cc33f2171450e5e48011002a004c57b5141823e25041dd513f8e7a1f643ba513d88260db45248a608d7f1afc4e08ab8a277004c55950b3a1660372058c63f0c7202c40875139901e0aba010c0230042000409f50d79282435a89bc11f02b944d65268a03027d44ce1068d2aa263144431345e18bc20344307512f9ac627c2896c5b10c7113fe4f184ff1a2143b648a86cf12f225f42f790ed077d44ae39f8c4aa25325f44bd886f1a7913fe4eb84ff136d449e27c8798a24b07fc16251238bb6330a890cc9308e631a288fcaa11e1944765058ac70ee5446e6a98772a2330d541ab8afca22f0da46c95115928217d488982630cbe1c3487e511384c614d487e5111812a026414342f985f20bfc13f44e189c229e227fc5df09fe183286ac94121a9443e306873b09f21e6a886c5070ef1442e6468881191d442639f8cbca20f141c30951058daa3832881c75f057220aa880c5db0c7543fe19c843b01b20db287ec015002200fa87ac74f10a243d287dc75110ba1e6a87cc0450ab143de3a790f58ff21e52879c2190ef143b62318dd31ae2168435590ed0c5d0efe4be8979077e1a9a878cd2312f543be2df8fa4a1db02e483350eb912a1f126d7c9131b5d43a61f090c586724312304c36f11ea18243ba50e7953a1832872c5df0bc226d2871c11f02b543862f589ba9d0b2454742484f909e017457650df855a07d2683c9411a0d43765f58bab13c9) (ReplayFast.packedGroup 6 0x269c5818b7506ba0ec492b8f6324ce21d424c849b115a02421d8c35d16c2003c006800b003e00742218b55134e2dd44d78b0324860ec419a890300ce01a41a58353239637ac57b926116921c1438486ff0e16496c5ac8091155a48e433288af1166258c50b8a0b16d221d45628dc9158e20d44bc925f1b220da46e7435d801e0034005801f003a269c5ba89af1606490c59a917116d20d741a58deb24c21c24385887d012222cc562841b15f10d76007800d0016007c00e844316aa269c5ba89af1606490c1d8833512062d141ae892912fa1b2455685dd12be3d8c9338499093639ec0488bad11620fe456292651565499e7b1890324860034007800b003e00744d78b0306ba25f44d38b751212266c384870b0e42024418384d49ec7003c006800b003e00744d38b75135e2c0c4848f631331499643f87451bf5106e007800d0016007c00e844316aa19bc4d38b75135e2c0c92183b1066a24943a2926515aa373c20d8b0106a637ac5a4870512c22d6491c8a78a4cb1d14007800d0016249400f801d134e2dd44d78b03076224244878b3513061e8c583851f245a1c14708865f0cf637ac0e380c0a4c70c1c1985261921239ec4cc44438886490a92fc00f001a002c35786c9155a49762ee860e8b1716242c58f109c1724244878e0aa4b7003c006800b0e7e1cf457d88a716c9495e921890306ba25ea20dc3932486003c006800b12060f0c20d83cb16062d041ae8bac9ec7490c4818e7b06ba3d8c5d65253960e1c3c5565243801e0034005924315fd492e484849124931bfc4cd5243801e0034005801f245326ac00e51cb8696003c006800b1212248c492892716ea2d945838deb1cf61c6438b8999116602427e4c25909260eda1d8c00f001a002c00f801d120624343e887e70761382e33d86588837003c006800b07ba0f4491443a78c5a2c121bac2c11055007e007800d0016242400f83750836248c4948b7516020e9c4cc441b86ea382c5a6801f07862424486841b16ea265c4cc81cb1f922d848e587d10faa1fbc5b28b3d24a21f1c12d8090a473243c481802f0056003c006800b0bc6176c5568b050d9e18ba8e5c00f001a002c481894f135a198457f918d0e0a19945ac4fc99c162d34007800d0016240c486802f005a1e6c4318f05935a2bfa20dce0b16650dd67058b4d24b2007c1e18f051c162d3400f800f001a002c481806700ca26b457f897b24960dd420d84689e0b003c005800d113a2b144928903121a23247e48b610faa3c144a75017a48a2d527b1c909001e0034005899713321b9c0e58471074e39ec24c8b4507f60244577871724722d62705d01716ea382c782801f0786240c486802f005a472c5b08f630f31472e007800d0016472c559901716ea382c78280cd003d48fe3f7894ea397405c5ba801f07f239ec9255017801e003400592411206243c8e58f9d16aa405c007800d0016248c00f833520a225e44be8af71066218c429835d16c22da41f98ab323e71fbc92b51cba02e003c006800b1246007c19a89a315fe1b643648b55155a17748f98b69239620cc4318b610e7e282c5638ecb15f1472e007800d0016240c486802f005a1e6c8e551f3803e003c006800b12062cd44299171239725ec5b0837506ba2bdc1fa83f315de2acc3f79052a02f003c006800b12b225444ae8afb15fe2ac442991f29e0b003c006800b121e240c017802b0cc218b49218b548ecf36fc53c87670c190ec67e48b60803f003c006800b003e2dd4920800d001e002c1d88b050887240c017802b121e1b64317401f803e2424925924924a6240c017802b121e002c007800d07622c143178fb91212228c78243b1803e242422183b116ea472c73d89991336229445188cd202e024273dc491092e39ea8e5c44307622dd4705923f2395382e007800d00162424494892516022d9424b8e0aa47f240c4bd835d092e492a8e5c3b116ea4914221800d0016003c00f8af700ce01948e583e107962cf4580832d06a6125c23684d0a39748fc4a743b1888648fc007800d0016007c57b8903166a01a449189a315fe0ec455983e124b625ec1ae839320a6253c33091caa4b7248c19a883310a62da44ac925710c62d8292bc3e104321cfc3b98ac715a2282c527836f0c0a253a1d8c00f001a002c4918443247e007c57b8029005a0cb414d8b510cde253c007800d00160f2c1f18b0116720ec48025247805200b491b523f92062434014802d0fa23f245b087ef247d110e007800d0016007c57b8b4d248e10d4221843715fe2ac492b925993522dd292ac1cb24a9495e481897b10a62424033800d1f7a0b1c9288091094a266c92ac1c5085d491e007800d0016007c57b8b4d07ba24244d48b752496491c59c924f24a2494e0488fbd094e39ea928c7091ad5493e015802903b249360e38156a497242491a5247801a002c0078af712120cd492389971ad622940489249894a12a473d5247801e003400586e70e0a1c243858b5901223c3c2538b00a48b003c006800b248719bc57c401f803e2dd4599801f16ea003c006800b12062eb422f924193462bfa91fcb3d246f0cb41524b3393522d3200fc01f0e0a007c0078909121e266c4cb889d114a228c04881c7165714e432f401fa46e003c006800b06962d144948903175a10d41a68b4912120cd44878b331656)))) (q (q (q (ReplayFast.packedGroup 6 0x497e39f876d942e23ec6e48a4f0c220dbc3b6894e8ecb2d54005800f001a2ab42ee80d70ce6497c8298a991546282c527876506dd460e5aa800b001e003455685dd12fa25ec92f885310c62a645b4918316c1491648a802f00561b3c534c5ef0c5d111e22389c114d147a61ff8e67089e00ac014800b03c6345c26981570cf6123c0984e67968a0d745ba892f001e00340058b4924da2bfc92d8af723d20f2c59c8e6712262d849228b3d07fe345c33092719e362d42922c00b001a003c57f8e6712262d848f48b3916ea496c57b83cb244e24bc3f79245129d399e8f48b3916ea003c006800b15fe496c57b83cb244e078c4ae833f125e00ac014927114a649cc583867b02c20ffc559800f001a002c733894f24862be2939c02f005a19942ed894f14f2269c3e8873b16da1e645b087ef167a0ffc923527183c60034005800f24b62bdc1e5847f067e24bc0158029073e03f40ab815907fe19845598e67129d489e005800f001a2c1448a867d231947a6007800d00162bfc5ba847f067e24bc1eb927123d22c148c686d90cee3e745ac85d90bde041c556839f0dd6296451c9012a3d32dd4005800d001e2bfc93883d724b62bdc23f833f125e00bc016867301ae49cc1ce927723d22d8443190f70f2e2b143ff9226a4ef003c006800b16ea49d64d3801ca4e7294c6df8e3706da10d492f897ca4e30f5c006800b001e24bc489891516c22d54339894f24df1fb457c51e9805200b411f894f0fa21fbc8f4525b922e496a7dcc5ed1f7149b61ae91db93462dd28ead1d5120218a2776c39f1bff37fc1b64d17805600a48ed435d9a2e3bb41ae5239871a12f41c7435d86ba352c91c526989ba159291ccb4506ba48e44948999120e49a2935ca5b07413af675e8f1c9ddb126424d87090121345e1ae8b451a2e0e9c4cb8f6112422d6491c8eeca4d324e45ac8eed99de3bb220dc5dd08350e9e483899686bb2d14007800d00160d7424d8e110e162d644cd88fd120e24dc6779239074e494e6e78ac4a01705fc80586aca3d32cf4196829ea39738bc5b24cef801e00340058905126e33bc5624dd5879637528b8c7150d45402e41384329ddb253c1d3c02f0056003c006800b0cc219941d34cef805e00b43e887d50f322d823f5c49b0a7f1c2c4cd44438fd63bb220dc0d723cd0ec624d899a86bb2d14007800d00160d7404788a5061a126445788b3060e0c44221841b076224645aa85db1c222c1a1d8c00f00160034562801d168a01a42be8cef076214fc76cc939133533be91c87db0bb2003c006800b23d22c1476c8fb888372da48e58cef001e002c0068ac512660074014802d0836402c3bd829f15661f7c932500b801e002c0068ac5003a00bc0168797001e003400589ab20162bfa20dc00f00160034562801d083600bc01689130f32402e3e88913126648e44a7924316a1110e1ae88af16d2003c005800d11662b14452801d00d2126418680670ec221d4221900b168a0d74452830d093222cc1838311001e22bc5b4800d0ec2110c8e58cef131e45c28e5c01f001e0034005895312c22bfc9338ab0a2e32d84007800b001a2b1400e8b45239624049298b050bda45c45ac52538fa624cc014800f001a002c0169265167a48e414d894f07fe494a8e5c00f001a002c00e8b61158a1f4c499801f005200b44889265167a472c14d891507860ffc5aa894f24a719cc5774443801e002c006801d003e17642218911133647a45828915239547a6007800d001617742ed9252a397003c006800b1ec7106c00e4443931e110a1aecb4500ce003404888a30b8e17142e088b1115a09bc163835d0762003c006800b003a2b148f48b6910fa007c033806919de472c43b891324ce2d244b08f62a3d3003c006800b0fba2be27b1c00f0016003456289330e8a00748f4899b12723d8c5ac51e9926621f4007800d001611c44c8923911f629e452d8ad5073e1e8c4a780fd0c6e198432e8b069acf24cc12391e91acd499e2489261889e10aa92dc01f005600b492bc45f071d490e330866f231948e600f83c30796417a8f4c01f07860f1c82fd05f1681472e4998745005e00a4007800d001600b43cb87d113562bfc489879b12f62414227845f13362d2457b8471097e12f414d8ab3048e0f1c3d28d65213933be007800d00160cfc677849115610ec600f806700ca00bc034800b005a0ec40c18491133610ac48288fd089e21dc3cd43b18bb2003c006800b07621ab449c8aad0bc62d621aec091115a2da4007800d0016228c00e88b1158a01a40338875058e171c1ae844320172d14007800d0016266c47e893916b233bc8b8895312c22bfc8058ab0a2e324cc3a28f63801e00340058a7915aa260c57c4e7ba0a62bba677c01f001e0034005833f066e2ac45a08bad889210aa221c5d9005e00ac007800d0016266c47e893916b2176c2f18b05155a18bc367841a86bb024445688a300d2019c43a88b1001e00343b08b6116d209bc0058ac5003a17042e38b45166a01942488991169233bc19f896106ba106e4d58afe8763176459a800f001a002c3568aad0bc617745838b0523d2197c33c812886bb20d43e98933001e0034005835d120224543568b55155a363457c435d9266007c014802d122225ec2ec84bf097a499414d8b3c803f019c007800d00d2002c00f801d135e) (ReplayFast.packedGroup 6 0x2ce41fa8d1684eb198436c8274a4e71d5c4558374a4e3229c4cc50f9808a43e42d48554a4df0704095525f91961cd2929c915122149163f885071b8e1d926b3c471133511160348941003e003404581271acd0dce09383c081a7111406983729a2f19f468b52438bc6490a3b2c2190eca23dc6c9474189fa1d043ba4091812201a2921c6eb0c75472e2e988dc93a32744023518d80d2007c25089990772266c188918c96cb01a400f892512462d945ba84971fcd2d062ed863c805f003c006800b005e244c57f8b4124512d6635185c710512d2647e92349683003c006800b005e244c57f88fd00d226b44d18b0316ea125c91a4b3587ea047c70f49b9823e19ec71a402f805e003c006800b005a26e457f89ab16da2d24007800d001626e457f89ab16da26b45818b3515662d048e58b5924a526e6007800d001600b49028b6d1372218c55990f723962d045628b51124a490c4a74091894e12a4048520580d2007c007800d001626bc4d38b0316ea24ec6f58497231a1c2c382899906220ee41e083f5025547a60f2873680af050c2ab81cf00ad460e1878268a0bf0c441344fb987ea078c2674d6784d20f025acc00f001a002c6b38b591e0b19a457c4d678cc201a47dc8b550ce62ce41fa9136968b01a400f802b005a0fb41c64b41803e0f0c1f0905e8e63076c3984b3580d20fcc3ff92469373218c8f4435d83de07a41b54069803e2cd4015800f001a002c016835d169a01a45a0926f16da48145b0891b071e2d1459e91e913723c125a4c7f91c5d2d16007800d001601a45a0920516c2246c8e5926f16da497c8c1835d169a2d14017802d135a26a457f8b75248a218c5a4879b21ee25e419f873b120a2b1438e899710fa359a902cb451252460c330920524e116a62d485cea4df0d744d78b4ca4bf003c006800b00d22d041ae8b4d168a11cc55892451e09493e8c6899ca3072d144949182a48b007c015802d122e490622a838ea467254c8bb518d8e1248ca8c1c0691682007c015802d240a49041c7835d169a2cd4017800f001a002c4d489ad135e2dd457f8b6d231a2ccc4a787d123062d844dc87969667003c006800b0ce6199459c8b07166624e4382923b132d49060348b4106ba2d34007800d0016245c782520586ba2d341e88b44a3ab1774359860ea2671ff43e350af93b6287410f4b338cf600ac01481d9023a0562034c06916662dd2677c247215d052618984ae80d301a459c800b001e00346778b070cf624e4382899713360c4c89991d5029204749028736a3ab19ec59a802b0052056432e81d91af544ce0348b390016003c006835d169a493c91d9089935e00727cec2c1094610ca677ccef16aa2d1449a863306ba2d341e2866516662dd47ce894e842b08548994f9d96a2003c3e887ed0fc21fcc5b08b6516da24dc44e874f0f8a14dc77ec709132d3af637985250c7133be0348b3906ba2d34007800d001618049138f04896f26b45a64275805e00ac8ea406986ba2d345a283c504ea1abc19b892906be2d340338065005e00ac007800d001626bc4d489ad16da2dd457f806908d212dc47e8907127233bc3178b5916aa2da6332894e896f49447de8091094a14fa034c00f001a002c034897d12fe2ab448a891310a62d545b08b6901ae19cc2ee895f24bd09d6007800d00162d14494835f06ba04cc2018337169a0f14014802d1d7a2d5406b86731dfa2ab42ee90530c1e1f4454c8aa31a4e293c1b6836f096e0e7411f827505422cf277ec00b001a003c1ae8b4d168a0f1419b8ebd16aa26b457f835f00ce019436489af13522db45ba86ff00d210d42348aa1160e17d4708841f0d4d01a637f86c9001e01a4780897f1a8a240442988a31df93af6007800d00160d745a68ebd155a49147824ebd801e0034005813306be0d745a68b451d7a11e45ba924121121b9c7ce524186ba2d345a2847916ea002c007800d08e62ac42388133003e019c032802b0cc219b458389f923124794237842ca1130d745a68b451d7a11e45ba800b001e00342398ab108e204cc1af8f9d0d02003c006800b168a24a419b801f00ca1c24382870b211202445ac84330bc60c341608f1d20762da451c8ac512be1d1450b4ebd968a24a419b835d169a0f149378b3316ea49043828b590cda041c2f18ebc96670d74599526f86ba2d3437392592483003c006800b02660d7c1ae8b4d1f3b3c14300806700ca245436c918d1f3a25f448383a708d248744cd873509461294902c5bb012115162ed866701ae481c1b68a45149a283c50185449543035c3338aa11d99441e33891069e3317743338ecd0dd63c628c0c2191d420dba80bc2472409399e2de865e8ecb08643f8918086bb0d745ba800f001a002c3b28b4124b649023b2ce67168a0d745ba800f001a002c3b290172481472e017802d0fa21f8c8e55017801e00340058ab3202e2d842278913001e0034005897b10c649d280bc3cb125e003c006800b0fde268c57f844f202d49b62de87cea02f253c8bc901682d702a40b5476586ba2dd44d18764a3d300bc01687ff0f2d1d965a283cb066e399c1ae8b75125e003c006800b15fe113c8f48aef134e2db48bc8b550eca1b24339897d122649c45b05183801e0034005926e8ecb2d5406b8673001e00340058aad12b617748c1891316c21d944bf885316d2)) (q (ReplayFast.packedGroup 6 0x20ba941c38d0712068c9415289869a0e24943c45108a601c2942c91b069e1d541c683890f2a1e640d185a125070bc40384d378ebe207c1778d371cbd4a061ac835b160149fe482882aa4fb24242168433034e0b8c038516b9b2e283c8b54ecd8cce3b3293dc66b217549e63aa879aa4ef17f42fd8b00a4b7168c0d38070a1c317a48705259832a0612927c89f0e061722923d23b0dbe3a24703923f88ae25ea91dc97d12f2116470352358cde253a913cd2308ce25f290fc62f0f220e3a907c7fd2417096c3e34ef590923bd2902ce3d23ee47b438c83b0a3ef22cc24c8998a3db2f340098011002a2c028f5c32d11cd47763629186a3b7467c64889a919d9467e4d189ad19253f0e6488c7d1f86319a83ac3510eae24241a78ba906960d3483a859709ce13b43e287cf04ce3d7c1c8c7fd10f50e1e1c88903070d4646077891d07152bb602e8aed10991da63b491f6a31b17bc90f8e9aa2eb030c8004aef9782004c00a801115dd45be19b83c5073945a661f8c4d18861f742948f6f226f21fc6255129997631c44999168a22b258c53c4ec38a0e3b2205ec38d017a39ea6cacedf1d85002e0058d94a227002c90550fd801647aa878c00b241d43b6005919ea17f002c8ee4df7801637da42ec00b10b942a600590f09d0b002c7425097801645d284ac00b23d92b4e0058ad29c2f002c70b43bf80160efa841c00b225138160058e04a0f7002c8895079801643f2837c00b222940be00590ec9fd7002c8414fd3801642fa7e8c00b20f53f360059094810f002c0434f83801641e2042c00b010900f6005803c8113002c044403f801600fa79ac00b20dd010600580409753002c5d44f138016425a6bcc00b1af13a660058fd290e7002c4394e8980163f4272fc00b1cbd38760058e1c9cff002c8174e7b80163f32729c00b1d3138a60058e7e9c0f002c7294ddf8016381a6e9c00b1d11362e0058dd29a7b002c7144d3b801634f269cc00b1b1501c600580709a67002c69c4d238016348a68bc00b1a752db6051809f1e252d360d3819b085d00be48186d912fa345c0178b4d121e19f45ba862f03462db268bc02f0db22d3448789030c4e2dd62d08516805f1b645a6886d10c600bc00e4b6d86ee03ca5b2c90312f12d862c9857a96ab06640c14b518a2618ba5a6c903168b1b644bc4b3985c20b12547c00b1672245c22f8087168a2a3c1fc833105d625ea547c00b168a2ce448b845f010e2a3c828897b04ea0bac2d1833100e221d40d2823107212d2693a8afc968b245c22f897d0016117c5a484d9122e2a3c5a290f1167225ec6fb85a310ea0bbc1c881e30db203d25a4cb39003a0f0c1fc83fb07da2acc5778b0112521fd436c8f3516092d160058a8f00d63f448284b39922e117c59c886b12f52ce648b845f167225f259ec19d09a92ce60058a8f1fa12cce1fc8f82933f1d5c49f87ce8b5f1d5c49b87ce84eb214c00e827500162a3c4308fd0896f24f43e74445801642a217cc757112a1f2213ac9ab135e2bfc8288b02812318f42d7863a80d3091417c87a480cf085c1078d2a805f002c54789ab135e2bfc581891322dd00b61f9848b1fd500ae005803f007a0cd419b833916022ac449d8f928053084c19d836e803f125c007c3f3076d0036083813c8017002c5a6806913520034016400b8052007c913800a801b24ec5ba400b801a002c007801f24b62bdc57783e3005e2d842228b5104ea249c78d402996a2007c222802f16c201a4007800d0016249c3f6802b12762dd44d48b0324b62bdc03380291cf5019e006800b001e007c034802b12762dd44d48b0324b62bdc22285db04ea00bc5b083c307ea0fcc5778065156500ae0178b610fda111449382751dee00aa016d205005a2db2015d20516da00ac5a6802d93522dd49288091246900ae007800d001600bc5b087ed088a249c00f827524b62bdc0148d3315dd00a6006800b001e007c92d8af7240a2db4015802903c6055c0168067156500b60348029005a0cb414d83b309ad019e0178b610fda111449382751d5d007e007800d00162bfc00f84b680cb035c922401f801600340078aff23b6003c006800b133e01a424b800b001a003c2228275005e2d845a48b45124e007c1e183f3247e2aca00fc069092e24ec2228633003e019c032800b0776463423684d3232206ec09544458016003c0068b07001e00340058445133f481400e444584ea01a4014800f001a002c5998b0322fe2bbc2228b3d07e6491c3e88b65133e125c5ba89a316722bfa4cfc00d001e002c5998b0300d2111459e83f3133e00a4016832d053609645aa8aff13462dd491d924e96ab0034007800b16662c0c0348445167a0fcc0148b65248e1f448bf8aef04ea2ce692d8d3315ed267e0348941003e125409383ba888b2ccc138844516722dd2222c00d001e002c5998b0300d21c1424b899f088a48ec4ce4b39801e002c006802900d22c0c8bf8aef07d600bc5b087ef04ea377a4cfc00d001e002c5998b0300d21c144cf4b33a4b201a44a08e1124a2024213ac069001e0034005866104ea2ce45aa8b07226e0fd45a689ad135e26a457f8b6d16ea2ccc9134b55801e0034005827516721994582922715fe26b468b8b0284eb09d43398b5484eb002c006800f04ea2bfc034866d135a268c5838b0302262dd268bc0690cda) (ReplayFast.packedGroup 6 0x253c05180a11ce5017e03f8bf900be3b0204fc6bb0a06183204ec3d10745018e064806181fa056202fc07f17f24a9475d917d124e198403f8bf901460284030806300be1f4404e8bed113a1fe43fe88e310f22f1493889ad17aa253c24b83d51799027602f809f22fa2f6475d85db0cc201fc5fc80a30142027447188331d4e07c45f4874510a22fc204fc07f17f2028c04f86af1d421cd20f8c0a10146238c41985290fa2249c2ed8ea717d21e1442887ff0f122fc45e281f1154e2b5475887a71b9e1b9c12383e7133a2f3424b8bd483e3254c6df8b0f2466183c4b7833501920d9421a8f86813b186c8be8bd91d7614a402f87d1124e176c33080a3013e027443e8f671ede1e8c3738ad515b61cd46df8a390d5e18f46e7860f01fa0f0c064815680bf3aec8be892717b2176c330807f17f2028c050809f11ce2394419887d113a225c7b38bed17e214a43f089531ede1e8c3738ad515b61cd46df8b0f15c248cc51c86af00be183440a88130c7a373c307896f0d02140c27d81f1081a16b42b280a71e5a0e5453d83488c37180430d86330cfe45f24e3ca05027d20461f98fe68b6716cc89647798bfa3562323c22b071d186e03f8bf91d763b02302c90f0bf2024e07a838e810715e4351407f9eee028c04f809d22fa1cd433086e70c3620cc03f8bfd1246020c1e18da5178219ec33e8be117b22f742ed89a717ea218c4298be90126271c28387ed02ae1de407e85ff9e2e2b1a041c07f17fa248c8be866101063b4c5f4408380fe2ff430d88631ec90206162883080ff3ddc8be8661010201fc0418ebb124e17fc4be8913122e2fa48a18d951dbd17fe75d8f7716da028c04f87350e0a186c8be860512e6204449b8dd70c8e0f0c56c8da51eae3cb45e68bc117aa2f2433e83e706962f14488825d1fce37344ca81170f9e13bc2ff464797d236543234d058ff634126ebc61b10c62fd475d892722fa19845ec8f25129e3d5c4d78bd49023186c75d807f0102020c7bb8b6d17ca178c051809f0e6a1b9c5f68dd710222fa4431885917ea2fc43a2887f1e0d20465f68dd722fa1984408867d1dc920465f6873d1d7601fc04080831eee2db45f285e30c3620cc051809f0e6a1b9c8be866117ba2f6475888111d953b965e08da51b9d186e7bb861b17d23b5648989788c373ddc76a8bfd0142028c4d38bf511ce1f44471897910fa028c04f8f770e6a1b9c8be89150c362f7444a8bed0e7a3b9437d8be10bb63c1e6ee8bd89dcb2ff449180a3013e3ddc39a917d00fe020c38d867b17822f646d292349dab3ddc8be8661010201fc04189791d76244c48b892717d2450c76a8edf9e5a253a767c38d016e39ea75fc4f10a713ace41c87729d43020403f80830d661bfc5f24ddd8cd242ea6d0c4eb0a3534be0c086aa97a3283c7584b5d89d6145a598c3c716b920467188aa68ef713ac5ba46059d9e2fe43028bfd134e2fd43bd874f0ea23d0a3bdc60517fa26a45ea89a717ea45f44918ecf17f223fc39d808100fe020c5f48f7712fa25e48288435089e20cc429914317a2024c4ae881115a21dec5278be11f3219ec1f18bc090231cec598477b86722b1c5688a0b149e176c7cc8ee517b918167678bf90c0a2fd44d78bd51eae45f475d8661124e1dec5f48d95129d1dee3028bf51d76249c4d78bd51d9e2fe448288ff01420274040807f01061d3c78387510eaa2fb44cb899917e2375c40886ff1d66125c4be897920a22f945e6826f097a1dec8a185e3066e0a8c9328bc48c0b3b3c5fc88ff0c0a218c7bb89788c0b36845f689251d9e2fe476f8f1511fe028c04f809d010201fc0418be91eee25e4419860517aa45f433089c7012636445b68ebb0e6a2b1c5f286e7141e178c31d8dcf01fa0f0c1f48f8e8c0b3b3c5fc88ff1eee25e4419897d086a3c546d08f1f1a5e2fa45f68bf11dbe2434485873b010201fc0418f5720a2499c8a18bd112c20ce430287710ee613e404986271d7e2f72302c925121623fc39d8ac715a2282c527836d06d6373c06480930c0a18ac5ee4da19d9e2fe476f8f15121a23fc39d80a30142020403f806101061e7c3a7875b1b4222745f48f29058e1ff4471897d178a20cc21a8f8517c237745ea8f5720a2499c8a18bd104323a847cc4f858142028c44e88e31066018c3ac874f1d9e2fe478a85171ee61b9c3cf8f291dbe45f45ec8669124e18cc5f4890b11fe1cec04f809d138e024c317877317ba19fc5638a0f2202253c07e8f849d9f028c050806100c625944d18bfd25461d5c3a7887913563b3c5fa52a3a5464a964d58bf4a5472fb44d18bfd120a1cec4d6892517aa45f475d92a3178219f45ee8bd90bb61f8429492a51336265c248849710fa225c5e88bcd0f4641cc19f912ea54b3aec29485db22fa198439d80a30142020403f80830dce1bfc7b78be510fa1acc47288e316521dec5f44ebb97c21c1475d52a3a2fa19849518bd89aa329e45298d50a5473b1c950c9251bb1451e19d91468f9b24143e6529f927e244294ec91d01de18aa94dc48b2536065c68e529b87da0e2c48d806b09160fb41c5838711fa0ee4215842d03fe065411b8289099d4a6619688de87231fec1c8529788c6348a94ac7f104323a841ec529388aa0d342155271926e49c28b2cd0d22c94a461de918307754a3e0d28e7d251b006407a528b8586))) (q (q (ReplayFast.packedGroup 6 0x195462186eb1bba30fa066c05f1226311c02c8c490faa1cf448a8c4112462f1c59f8b871206240447e844f12ea25cc6c58c3b0b0217544ae80cd03c6076c26084cd09963004471867310fa4b7496f8c39077208fc8c485650b822b542d286a31c6236fc27c8c450ee21dd428c85dd05b2136c53c860d0c220d141a381911a554b7e48a8c410ce6244c7848c46a5bb240c47e85c723120ee461c83d71b9d033602f8d8b0baa25cc4ba8913188e016462487d50e6a1ce433080cd11c6171c75584d70c920c4c8a140cd80be362c2ea89750e72198439a89731226311c62487d5064a0cb426480cd25a6450c2e3880325b503368508dce80b3017c4898c4712460164450889f2286076c066832b065a23344698e89183a25fc39a87390fde13249698661233b42844a740cd80b2228444f91430c92033461f4ea983961cd2324c05f03b6136426b89751b16072c81840cd9226311c3f68915188219bc4918ef680b3017c48a8c41124601643e88c3f0cde03344b98e0711ae078475440cd80be248c48a8c4100b230fc3378913188e141c0668e330ffa01343e888e312fe0c9422784bf1b1613342648c3b0b021cd439c895d25ba372451c864925be310c33f85db233a055a96fc7030e0e450a324c6e701fa19248808c42a5bb1b9c61d85070cde30745e38b87120623f447f8acf129e42841f592d307760ee41318c01228603f4324811720ee310c0448c4b0bb618ec26d873f154e285c6c98dbf068e019c78881910c2138ce02f897123823a22066c05f0fa223542ea88db1b1625fc3968ea880b3017c4898c47122a310447e88ff0f8a147c96d883312e6381c4b881e100b2214c6218c4b0cca1cfc06685cb187e141c3f68e331d9503364728735065a4b0460e80cd09a5016602f92db1c0e07844b88973106623f447f87c50a3e244c623891518822cec2998c3f0cde141c3f6805918961cfc3b88acf150e153c4a785cb07861cd496084d2a5b7017c46f88dd065617547448d8b12fd016602f88ff10a620a446e85910af6362c02c41238246021296cc83325af172c46e500b9206240480552d588fe0cfc1d24115822a0212969c90311fa07240e583baa5a3017c39381e11cfe238a967c2591d194b362ed85dd18861c3c6224e339c66153a965c25705414b2613287c6a58f29e458c898ca58b1264961c70922854b060e588fd11fe1f1c3e285c31c714afe176842a9a6f017c2bc857102f206040388d37010d4af62e3870b1166450a95dc5c70e1622948a152b98a0e198c2ed873d1d622a9c95bce311b7e1dc44b4860ca56b141c29487d71f454ace2ed86631d4d4ac661d833f18714abe2ca857ca55b071c25552ab92024aa635686a30336060a953c0bf03054a9602f899b237a265a951c05f002242fa89bcc4d226e3122945c5190b4934b62ef82131a5949be08e8658a4cf44bc7aa526584b20ee2921c1a308dd484625391e6a41f1c5c8fac8ad132d479e4578998a3cb0c4c45c4dff9bfe48aa8e7c05f002600540088afea37b071c6bd518986223ca28bec1270cb13ca602f8f28a2e7258c8b951458fbe45f2892c5dd228918162f686049e1f0cdc78750639012418a7c6c3c91f193c4e48c91249b3b20f46ce4edd92563b725dec9051e2522de1ab8bbc8f9b017c0cb80708f931f343e448b5916a023c45b51738bba45ca8bec93324c902c649380b08ecb1fc43b24067804a019a8b5c0392421451619c91e69bbb1f846ee512d926245aa302c9010c09437648e897c88370ce420d4f0f87923c3a03fc4eb00fd38964868e2496c72d8c86e4f8d926a3e3275ec92d1d79449643291ce96f71f645bd50d192be434283bc5c720ed421e3fb9086a11f24d48474edd8e8a3b72858c91521613c4e4858f12a0fb1f648a24e3d927238f283cc8a1241d406e3328f0c9fcb24b49214fc9924e46f27c7c75b20f934fe48e8d3e977b25045de4f8992ba3f927c3c75f251516be45385ae937325044dc4f8587e63f227bbc67723110b461a991f483e70b440f94f67861244921a4c5bd06911dee3c0877a967307e459c4f65817e47927abc05f0026004400a8ac49ea3017c0098011002a2c0a7a1c0bf24dd3cb602f8011002a004c5d44e3980be38e2794c01320f13c96605891518313c7e5028aa29e2f082c27c87969e2b125c49d83b89e0f0cfc1d04ee587da125c1dc4edf88fe4272769c91b002e08ac73d43c5878a3d42763c7ff23f13b061ac89109d7724e42f689109d432e0421544f389e615ea739c93b06a612841dc4e138696250408f83f10779375e00b80f29b7301147098f3c9b4b035c1e4836c9b2b03bc1fe838c9ab308c41fc83889a1f24dc48842d785ae0b5413f4bfd8402099a5fcca0302852fd69358adc97e307e411b4bed922e11544c04be9823e39425f0c0c9070d2f76161882a97b317d46dc4ba59b7e38c45d24bd584aa0ee25e6c01701f12f262398d0e978b225c24889989783176c90b4ba5a03618325c8c33707412db63a181e90ee52b6624b8e8c94f70e8471682828f0b00642f98b908c37006407945658e7a1e92206c5f501450e560fb823686cb0a9415181f704750d26276853883e3214c4bc40a392823e22050c5e30dd63ac203fc5111749017e02f8bdd00fe2fe48be86610cfa19dc5e08be117b2268c4d6892713562ff45ea8bf51d8e) (ReplayFast.packedGroup 6 0x4d2e483890b116226842e187cea693122c1dc534798520f9c64253458bda268c4d389a9198232fc6ef8c84a607241c2ec890b0cc2174c39188d5119614dc1d387c5268a4c0c773934718a2324c6528ce107ba1fb46e75347a68e310c6428cbb07ba37c29a3c9a9190e320464586eb111237729a2d2f919cd4d0e36c89150c6218ac2f88516a68326644cd830d0b8e004299fc89911360042700ce01185a1f8c668529799ae1fbc61a405f80be4a5a92dc05f24b549f602f927ca507017c941528980be4a22923c05f248d48ee02f923aa50b017c942444580be1112005c05f0015444e02f9112a1fb017c87e50f180be43c2876c05f21d942fe02f90be9bef017c6fb485d80be2172854c05f21513a1602f8e84a45b017c916509780be425a84ac05f21292b4e02f8ad29c2f017c70b43bf80be0efa841c05f2105381602f8e04a0f7017c83d506f80be41ba817c05f205d3fae02f8fea9fa7017c7e94fd180be3f427e6c05f1f993e0e02f8f828027017c009401180be004200ac05f0029426602f90989d33017c74c487380be21ca7ebc05f1fad3a2602f8e889cbf017c72f4e1d80be387273fc05f1cfd3e8602f8fa0965b017c5964e5380be394a714c05f1c51381e02f8e069bbf017c6ef4dd380be374a740c05f1d01362e02f8d8a9a7b017c69e4d3b80be34ea5b8c05f16e1361e02f8d869a73017c69c404b80be012a6bdc05f1af501c602f80709a67017c6994d2380be348a68bc05f1a2d4cf602f8f290022005400980410f914cee39e87d50ee14ce6429882ca66f017c36886cd00e14cd62f686790c5925de334897684a3249449482509d671cfc759533385da08ea998c45f071602dc0958a8f0caa13dc30f851d00da03d2997c3f7218d4cb6177838ea65726648c483c0a65316842d1862ea64f017c118891b23f21e642d09282a64b1ccc39b859b0bad4c8e4998f551aca0e7a990c05f0e0a38447b084a51af6370432e931f8bf204a2943c05f250d4c7617882ef070d0f9607583fb07c94c6e02f8d2310554c6602f85fb00e234ec2b686a2a62f017c22c8457083e01c469d85710d5144ee02f8015227546f602f893f077a1f2c8de87c6a62b17042fa86ad17b21a8c989c19b254d4c464d589ad191d3fb67d486590bda17e407a4fa9816e04a2532c1cb1fd912d67d4913e85ab0f1c12389330fb21cf410c8775158e2b446cb8d27139a293c2b287a7073a0e84034827f06d60dbc2d881b305aa12d40c789e314c94c3e1888266a61b145c317530b80be1b5c36d8070a6131b343555307a60e33b44aa8ccea60f25444ad8ccca60b33a44a88ceaa60732244d48cd8a60320bc414830d05894bfe02f80130022005455852fd905220b43af92fb86160b12913c05f244e25e297cc9a919194bde4d48c6aa5eb017c02c89a3088a313a979c2470fca1e9a978c5290cd624c44c192ef9eda18fa976c5bd09da15ea975c01b0aea0b1a974c05f0ae201c436581730d4d4b9e09283c0a5cb089483f52e386b60d6457b52e1803204aa96fc8b313414a9e0e092a6a49f174c92752dd833a0792961c1cb25854b363fc87c6a58b19bc3f685070a9d4b0e0e186a6a57b065439a52bb920645a60bc84309b0719d461f4ac99112312a324c3d7187106c60f1873682d71a4434681b102d5016647e805918a2192462789ad135630f462692bb0936126492891428c93016462888fd1226311c3248d8322d2265c18992bd189a22746b58c49228624943ea849b037a12a461e8c3907a22b2439952bd9b06016462888fd22d2265c18986491226311c4d787e7187a125c24d8c39228624a42dd87350e5e078c3309007180145a66c18913188e0164628899522d230e449492bd0fa21f549608c48a57b01646288d8303964b1402c8c511b0645a461c8915188233cc3828b69188545a60e584a72585360e47e805918a2266448a8c4113364b342e386e71226311c95d8e110e164af4621914318921994457873d22d125d648188fd1dee0ee2324c05918a223f44ba92dd189a26bc61e8d8313362664324870b0b8e0c1c8a14d8380be245462092dd189a1b2462285dd1d1226bc61e8913188e1f9c4ba897100b2314447e84970936124424c8c391876450c494833f12c61c244cb887d115a22c46258c491dce20d48a28a0b13e230745638ae5064e36446c1820b054e0bca96ec05f12e2244c623891518820164628890111fa4b7492886c91d1231142ee92bb08e24b7c4cb8f7310fa229444b8c491dce450c62589250faa1294254895f187630e4679833f14f2294c56a839f0f46253c28f86370cc2195462152df8e161c7c4ca9143063e238a95dc05918a223f44cd92bb13314b7602f897500b2314447e92511d120cac3248ad7893612648a1464991fa266c39084d480b3268c4d389a9189e313461e89151882040c02c8c49019a0f0c4898df1188d040e3378c3e819b017c06681031226311c02c8c490faa248c32486e725ba25fc41988531c0e312c0f0888909b2134c19688d908e2307439c898d0cc22c6c5658ad71b221594139894ea5bb017c74487211c670cac26c410392b2256c625810318891926066864900be381c4b881e10e6a236426c464980be03344898c4700b2312439e89151882240447e897f0d923a24622832b0bba136432484d10e561cb4719887d1af6)) (q (ReplayFast.packedGroup 6 0x24849ca8c3707d64f5c9ed80fd024e04949d593df1efe244432a8cd9210a247448b8661196a33b49ea83ad04ca098c9518afd23b626ac675924f194a159c0228507270a4adc2698a01039e05029eac34b27aa0ee29efc1252756049c1a585f715fa098c9eec3b90f9e0fb49e893cea7b72c4432f93d98bf217dc57e53d7869614cc9eb8df907822c443e08afd0bf2244448b91daa7af14d41a58127024a4a8c32893ab04ca24441dc891727ab0fb48ed53d3915622a495153d1913e228495153cf99264f364d78ceaa797239446e82eb065d287650e89daa17f42fc25489210a7d4f164d58cbea77322744ce539586960fbc7f350bf924a249c4909395094e42fc65d939f278142fe9ca84a7217e394473989210e0a4ee49e193c92132197c2fc8b03278a4f262998535002201029e2d0990cbe242c2fc8ba9113a42229e1c2630eb6004c458904ca7731c14492892119163d5c9e2865f278624042fc89ad19be265c2dd93b926ba3a2439a897d278f067c0f253c58e0a24846bd8996a787426432f85f915894f0600a801100262c1a9dfc34b07de19723d7d33d1e5a1ebc485865ea72b42fc1a58925124e24841e093951c2232ea9dec9ad19bd4eee132907b0cbd4e8e2b385c90b3213da863c1a505de168c03850bfa18e049438293a3217e3d829dcd2dd0e6e1cd433b93b7834a03d285fc8a5114642fa2d4c5550b5215629d1d3a3218e249466e89251c22125c4d78c8aa76b22b44d053a99356337a932c34b07de49929d1d0c7024a24849d193a927561f3c29a86532546129c4ce53b380e2144c31353ab8eb61d6401e53a9a746431c09283b304ca42fc38b899c9cf739ec07a806b046d431e86393a9094e4eaa9d4c927124a32ec9d193a8a76326b466053ab8e124a8a9d3c2e706614e8624b899ca18f2484493892519764e8c4cb506f8b6e14da739c34b12420fc48378e73218e4e8408d93a3274e42fc9d5808904c61d6c3e785c3132d4ebe33e930b0c554eb648d822b07194eae9d0811b1ce624841a583f120de431c9d390bf27461d6429887cf07664ea64908998a74f09949d2c4a707714e8e45888b32545378648b8de0a743431c83783f1069624841de83bb095238e49cfc8b11df94e7648d823325061e6a9cdc9af197d426684c85f70cbd431e83783f10696249449389211976431c08f84a709523d5c9cd8925124e32ec38b867b0cae17141d3539b924a249c65d906f07e20d2c49090c70952129c7ab8717273319ec86a4e73a0de0fc41a58925124e248408b83bd077612a471c8e73197617e438b865f0b8a265a739c92107e20d2c08b83bd077641bc2548e3901c239cc12e88b1273201340ae81570e4a0e9a9ccc92107e20d2c08b83bd077612a471c88b104ba038400b80c7132e12a43898f7f030e01ac0cc8237070d41be73983f10696249449189271242330c67090c71c26047c132825d04c64e5c01f85f901c2031c02681c302ae41bc25681dd030d4e5e491892519c2249c661811f124214cc9cb4e7387e20d2c4928923124e24847398cc319c2431c709811f04ca098c24f907b27322bf49cbc5f7272d4e6670983f10696431c24f826520f6047c2fc93978cf6196a739c3f10696128473983bb218e046c65d939584ca3ca4458903aa72712844d052e98e024ba29c8c3ff03c6056a9c7c351069e2bf2804c7d52011462e2ed892d1f3d081e4168829040e0b122c5c58b23154e363fe91eaa71722243a28ddca71303ac1c5465d84ba24fc1de46578cae19729c3c6b30d214e1622e845b00e14e069c086a6a70717bc74d93818d4605e42b880709ad33ccc50a87471ad14dfe5c28f66a6fb17ec2fe8ac4a05b115c816537b924a24a46305379a6ee301c1e88c02a6ef0fa41eb8c54837f1ce40df872ea6eb25844af8c72a6cf394c48a936726e725ec4bc93718dc243c29b7c2e305914db60ec84a90236073220ac419082a0d141a38441087e34aa9b5c22307114da64be897926cf21a487850b78f8e42dc3e5534584561e6a731c5ed1cc64d146614e638bda398c66085f30be22c1c9b389ab197e4d864839361114a228c3f58012a6cf17b4731936599824c0e4d68c84a52b0afc0094e638bda24047318e85190a26bc65f919b90a62d12731c5ed268a330c2f78e6318e217cc2f88b07120e24044858cbd233632fc6ef8e53190a1b6492889791066218c4348e071f4232e4878819f0e7e310c9a183dd0cc24c0c64b87350fda4a543858c29002641e46e78cbaa33717b49a28cc30bde32dc7318c7112c617cc2f88b07121e241c2ec8901121626bc64286d912f225f4828883308c6362c6218df70b3a0ce465c873f0fce4d849b1899b0b8e1c2c009907f23ee082c65d8773124a466a9b1c4c1132a1cd29b0c907074e26640e587090932004a9aec90f1202089c232838ea6a314dc3e7508184c6095440246178c2e119423390808c2f243c480838f26ba185c6fb89809cc717b44809351197e26bc4d58c851cc633029a8c5ed268a330c2f985f1160e241c480936126a233029b0cfbd135a321424889991336228c3858012a6bf10c40e18184a6bb243c48080f1071d4d6e226844b00e14d6622c935788ae01c29aac97d12f211646fb53538abe2792840c901121601c46fb9080a6a348ec729934f88ae3a62200c38908020e3a9a6ca4506d5) (q (ReplayFast.packedGroup 6 0xeac27b81870b82244c3e28ced0ff2271e4d58cea875723b427c8611194a2a8c02289c6830f248c5dd8bfb06fe31445b98927198613dc2b9818683eb144448c86770c59028e26d8bbb17f62dcc47788eb04320eac7188e370eea1dcc74f836b06de13e42c78cb512d60b6c0c780cb09ee275c6768575136a245467381f501460ab463f43ab94520a0c0228ca484a3248c4938cc302aa047c60d8125124a33849d5812701fa25244a3894517760dfc6288b7311da24841d58ceb27a21f3c3e3851f0a6a14cc32587f9194a4a8c57e8cd9008a0bd40f3821900ca32d438e80cb1b7228a454182830aaa094427e8a209b7323bc4758e311c6e3d143b9836b122a25ac676471d91de44d21d5c923124e330c0aa811f183604944928ce1275603f44a4894706fe314447689af1356324c6768f77196a035c1d58cd9248a32921d5c92317762fec1bf8c5116e6249c66189131c3a061e0518ccf18fe329406b8949128e23bc4768045027e28046df8e370c1e184477490c5228e1ac427d89d7136a05a405a415584e225244a3837f124631444928ce1124e330c4908187121a0d5c1aa8353223231fc299865f0cb61c743e787cb26ba0edc6dc840902aa0eaa6dcc5c707ea306c37d87070cee1c946678015196a2284183841b100e135467684631ba51c761aa93d4830f09c4491892519c2249c661837f1242061c38e8db908120ef4132826321da382457e4db9924624946708927198624846dc82630eb62c4424a8493002614d48fe865e9b73248c0c3892519c2249c661892115fa14cc32f8db927cd1f0647584f90a221f026dcc9271246330c24a84930e0600523e0ccd90432390c141471d9246249467089271986248402683ab07ea0ef49cb924e8757324c8ed89af19d619ec32c865b02b21c0c383853303be1c9c57e8e071622004c769830511c5061e1388923124a33844938cc31242005c06383ab009a19ec4dc86590cb605640e293c903be09940c3849d25cd0eae00b827112462494670892719860dfc49083ab0e3a4b9c0e18493075b00449e4870307591c76490892306fe249c661892519c2306c00c8949128e251462888ef11da08fc38e865f27761ef43e0817b02fa329463f8ccf1bda32d406b8db9083649141058ced19b239ce4898d888e3b099400b90ec8c8b23fc4be43ab88120eec1de81c304ca43b49dd437f924a248c4938921069639cc85f8c1b198633841d58f7f27b21c7429a86450ca614cc79a93bf194a30dc33a87f727ba072c9ef8e392792324c1de849d0df626bc8ed8ceb122e0dfc0638f77030e32d40cd819927c625fc4318cd886ff245c491892519c232943fb867501d20dfc0728cb51c0e4f8c87b8cd8a7bb194c1a593e68e3b248c85f892719863dfc1d5892519c20d2c490871d27ba2bf49ea92e6a7bb42fc491892519c2249c661871d075624843ac93e903924f7438192a2a7bb33841a5826527b94fa64918925217e33844938cc31efe1c741d5834b12424f9e1e093d584ca43b238ec923217e249c66183ab03961c749b9c7031c711c7649190bf07563dfc9ae892519c2249c661834b12421f3c47f890b0eb22bf4092865b077a0fb464989af19d6476c38e9368a6bb072c2e383132663004400a8afc9eff0eac4918925217e33844938cc31242098c3ad8f7f277e4e5432991fd9da61f3a7bfc923124a42fc670875b04c60eac4938cc31ce6306c1a58921186e2aa46528675008a3dfc28f85350c8a194c32683c1077a072c009830b0412082c115838106fe33649988acf150e155427c850723f94cc647587751b2613e48fe4f7f8eb6098c1a58eff0f9e171c7698b1103924a8c9e8907f0456201a769c5c703960c4c0094aa98fee32921d6c1250bf2197a1d5c3ad1246249485f8ce1124e330c739834b12424f5448b83ab186e0fbc12e93bf038e04949d591bd0ff61ff467589af1926117c9ef83890a6a088c3e78afd0b8217dc99843ab9242248c85f89271986249467083ad27aa245c4a48947128a39cc60d834b1efe1d3c1d5851f0a6a14cc652804527be324c4d78ceb0ff2218c3c9879509f2082c11582330aaa2bf47448a89024a25fc4e6837b15520a0a1d5c74f27aa245c1a5935d0cbe195405181c7024a0eac1d991bd0f9e0c4c95184ad0b82117c33b83891da61e3c27b8afca6bb0d2c2f685f90bee2bf477f8ed30ff20fb49e74f7f84e2248449190bf124e330c4928ce1075a4f5448b8e7306964dcc7bf890b0bf217dc57e82631dfe1f3c9ae905112f2324c46493cca6bb0d2c66193d51efe17e42fb8afd27ce1b7c74480f526b93dfe32f81c7024a0eac1d98f7f2756201c8de53e7922e0d2c731876f1d32197c30e846507560e2a9b9d0bf1246336449089271986249467083ad27aa245c4a389451ce6306c9f18cb50db24dca9efc49527bd4dce49390bf124639cc60d8945128e2484661892519c20eb49ea891719b24f8c65a8e630a664f945ba9372a7cb19dc31353e392463294022851f11da23ac2838555150638c46df8ecb0c1a20cc9f0c6af12f137b67318deca7bf38e41a583ed09264a8c1de53d5869633b48ed89ab07da12542498ceb27aa4f6e29a93d780264f229eacf7f0cbe0ef42fc85f7249f098c57e4f7f824a0ecc9e893ab0f9d0eb64918925217e33844938cc31ce6306c1a588ed11d6) (ReplayFast.packedGroup 6 0x1f06250899a8f5f4ef46454785802a14bc84c4651a24e1842326d0891ea10dfe254837382360eda128c89d226506b6299804082ab19cc3378c08827b12a41b940a39246249c66180a30bda17dc9ec8155027a30da0aac37f124631444938cc3124a338405193d904c6243c4908155078206b40c38c930c9a1e1463f8437194a0ef41e185ed196a240448588ef11d62c5466c89af23b633ac43187f915a63f3c4bd41ad9242248c4928ce1124e330c05193d904c6243c0aa83c112161f3c3b28657035a19ec60d41ad924e248c66180a327b217b42fb813d0266249c4918cc302aa249467080a327b2098c48789210782242c3e787650cae17b4652837f18a232d406b866106260ef41e185f5199e23b461b8409248a06b424584c519b2004c63f85bb08361cd467686df1ba505564918ca5124624844928ce1124e330c09380a327b2098c328825119d6242c1bf8c510bda32d408f8c1b0ce61f3c321864f02aa33644d789ab192633b47438dd28f0b14d47eb849d093e1eba3b2ced326b91c768c487ca875b1d3c68242518eb61f3c44f88a1002506b609384950781061e29a849509264f5a07bc5330f9d028e491892519c2249c661837f1242028c0d6818719d626bc64980f7002e04941ab82510c8a03ec035819d03461c7419884d5092a0eb238ec35704ca124c97340f781ee03e408f867b03c601b40d2865909731ce438185d6830f06b40518949128e248c4928ce1124e330c1bf818719da476c25c80f701f20fd40f1917f03461364196804c8973400c06488ed002e0064092835704a203ec036806b0346069425c864587e6197225cc515194a32d46288c37046a491466c874f0ff22cec3cb88510afa1aac66791251caa31fa128c357024a0fd48bf865d0099061e49181ad196a028c0648949128e0dfc628892519c2249c66188ef11da061c35781a50c1e03e407d8aa3003204941ab8a4f06de082c1288cd9043230dc1fb865c84a31d3c3fc8e72830f248c0d68cb5014603244a48947128a0dfc628892519c223bc4768187186e12e44bf843503460db407c8a4b149a005c6a98dc9194a1d943088cd909f21d3c3fc89132191061e49181ad196a028c4928ce1124e330c1bf892104ba1ff40c39119027a2bf412892e707ee03ec0ce81a312fe1c7432287c68e3b4d7492f41ad814603244a4894506fe248c6288927198623bc47581ad1926476c4d7891519d619dc36c92470c4e31fc27c843706da292c6a9862512fe20cc431877119b118967d08978897323bc475883310c6460466c43ab84ba0fcc3fe83aa835b248c4928ce1124e330c49081ad023e37441fa917f0a66013488c865c835b249c4918cc30cee028c4928ce106fe24840d6825d07e612e4312911904a220441de8017038e124c0798013033a069438187328c4b006429980f30caa1f2c036819d034a1c0c3fe85d70e71094688c8250897324343ad875904a30ef40928afc835b0dfc49389231986249467080a30cee03244a4894518a230dc0d688ff0eb61d5c3ac874f15fa1f0467686d912f2189c2d08784835b248c60d892106fe249c661892519c2028c6528c37008a19dc0648949128e251462888ef11d609440d687f919b208641b7871d1b72292c07e8a291506354c32d90870ee6147c3da8317106643342ab41ad918230dc4908ca51836452c33b80c918a22cec25c87cb0f8e147c0d6889519da18943e089190c4e43243cc822926151f0647788eb19b241ac8c04625912a011406488ef09f21894310855515062a247188e37140a41941b78e030416073c87b88cb0e7106b602284b312ca245436c8b0b1362189c63f8b2509f2284c2aa8a83151238dc5028ee91c0606b409f44b984ca098c79490ed22f909464918c1b12420dfc4938cc3124a33840518ca5186e011433b80c91292251c4a28c5119d626ac6768e85122a1b6431384f904a212e411f826504c61f048768afd024a196225cc7cb0f8e147c29a85330aaa22ec88c8a89092628148a683c084a3201c3c3851303eb362c4bf40a39246249467089271986028c61b81f504a23ddc67689ab19d619dc3fe832d1d2e438c02543aba37a2042128cf7723b507d6491892519c2028c61b825d12920dfc6288927198623bc49088e9196a061c88c813d15fa049406392e70cba058c23881c307ee0fcc60d8c9323b6035c4d78ceb03ea23fc9238c7f086e44f20fac7fd20f22cec008413d9246446465a892519c2249c661875b027a33643fd82251dfe39146c4853520fe244c00991db092a204209ec923124a33844938cc304ba1d6c6528949128e25141bf8c5111de23b4475850703ea03f408f81271836035c3088a9f1546354c5028a4f0eea04f41b6820b039e10d425c820919260fcc016881109b2124c1968327254633ac164853502aa267a0fac923124a33843ad8949128e0dfc62888ef11da197458883f707e6306c64980d7135e18446758aa30ffa293c77f8e4506da3f5c21b8c7e830f248c4928ce104ba251c1bf8c51124e330c490801b0eb214cc3e787cb194a1fec3fe8cd919d626bc64981550cbe4d7400741558a0e23b408f812727a6306c67380d71b8e4652051c949128e25141bf892318a224946708927198624840aa80fd023e049c09293ab1836094411f826504c63ca483d8afd014633640fa8cb501ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70c74d544ba88e512aa26c5ef002e43343dd862b11fe240c104544b8116500c00d80170a2e01b40c190cca88320dca208cd6a8930c1418988e2a88f1d7ca1c541d8dfe1a8aa01c2c900365074a0187550f1e511c009817f03961aa47d285710a29511e1ac830f288b0af4104544389461294009544199ca20d4674543f883e25faa1ec41f0d5550de009848d0946476a764cced19b232d48358ec8a77b4ef4a1b541d85925072a1dd05912ba31f2a1cc313061620aaa1bd41b19d950d6495892f18c150c666b942f93463362a16c9c719d94cc69988cb4a83b006c28c85150eaa1e3c036859328135024a06c1cb03861aa2a04c017002638e40c1830b0d56243c1044fdf8952129c00947bb832e060a164c7bb283a50247ef878b0f1e1bf42f78d7f0bde023404784b10eaa50b41aa8017231a24440c1894100d60b24a06542d86aa4a7a7efc08d0f76502400d80170a2e01b40c1918c9df33f7c6618ce11df23292a0ed4090bde1eec047808d002e1c4c69086a3231a15a42de85c1030601ac0cc819505925072735c3391cd550762f7801b0a2e1d543c5878f285a50bc402941d286150ce6248c431896260c61f54319222082449d8291051e1364255542f926e1f3c1008910a85b1d543ff87f904da5076484899684db2444104893b04d9502600d9409283950ae2fa89410ca950a64d78c8282bb05740af819d01f11e963a287a4a84f32c42ed8cbea84b17d46e0541d8f761bf4a0e5423a70a50861f68388a83f31c42ed8c6ea83b023400d8017280f501c354540f934e33a2352c01b002e17d43529407830601b428a53e98e261aa23ddc08f06b21eec9f4918d0bde10a4a0387550f161e3c3ff87f9041224441da826c9fbf503c7ef8cc2a80f1bf4a03541b92a225646725419923a0e22a0bc4c311c550561fd9190a80f1eec9f4918d083e501c0bc85ef0d4615a42e085b500e2347ca09d1c123b5502e669888919a1501e00d940727cd4fd61139288a7d31bf43dd940327d2006c28a85930ff21ffc3c7875506b2023c9fa86a908520824136848b23b54fa638988a328164fa29f3c71327cd504619788e2a81b244410483b512850b5666b8bb717ee337c61a8c67189e0cdc16a540599ba14a46504fdf92563f7a9fccee719a61d1466853bd92a2254c67347bba7f20d6404694050eaa1e2c3c7940d231a17bc2898429083e05e4488820900e21eec84093bd05e60c9c402540d8dfa5034a02540f92623f7a45acf87116a1722a06d40b0f1e1d549fc8359003614549f485931f0e1aa445a84290f6e0822a05c01b0bea1a8ca04c5690a29501600d9405280f15a428b5405a80617bca00540380361462a00c6fd0d454ffe1c4838f07fa03d29fecce9134e33b29fdccb9197e3bac65e53f980361c4c9fa93f0a7ef4fdc49a893319754fde62d893118c14fd69fa856926b24f729fac6a30d5224049f9c41f13014fc624893efa62233a49f6c9af19214fae9888c4ea7d31e3c3aa8359003614542c985990d521724214853b0f7a082271dc9371c754f9e35193e38bde14629eec9811a3e1e2c28d53d98b3214529ebc3c307960ef48f653d5927a196a2c2c5850d7d4f3603885711f0545a69439168a787071c0e08432a77b0c3c2575397838202fc09852d5925e4b529c4ccdf0d66331a9bdc5290bb6153c5438a16a6bb01b4037846ca663199437d8cc2a4cf0f0c051894f23b619cc1fd8c1a810717ec041524f88f611f468851a384620fe41c34dd3a346374a6ecc0a307c6376275fc90b0e9e196c32c85c31d7d4916122888d0f4948160f1867b07f6481426c8e71064a0cac92087330e6e17540268071034a0582920c7070e0647f2902c3fb0cf6078c9c2845b0baa473439b925b0e0e1c0c8fe832509ae1d9447151fd80264cc28c0c5990b3e1ce28a6c74524cd451e190913d8926135a89ac32d0ffa0a8a696c5071c6236fc7778d930bc2184c696860ca16b245c4bc90b512f944ce232886b2055449e48b834d248143362f7918d1f4a1aaa862c6cf0bde24648418ed510b237dc0cc81a3231a1aac7d2862ea17f26bc4d58c931c3a33b285ad05121e2324c43493cca10f226444d92a29fc3238c46e830105be1ffc1974fd79e2218342ee8cb69eff01c49c293889dff1ffc9934ebb868e282a74fc8a7134139ce47f890d071929be3a787c50f9e1fec13349498e9e1fec1128d88925308b41c349279b82196429a811d2545122603e8a6f0911248e382899c814724a40518fe11242248c634937b124e2522721c9ab18cd382648e8e08924f24a40518927135e3192704c0ef266937b63a787fb0f8d36e60b290b49293481462a4927924624a40518c6926f614fc7f04925923a3aea326c7190c9905160a28fa88c9b1c5c794453f8e0a3dca051c9271242028c492864d129222c445993c1095214fa4a4c999132e129c25487092781193649280a312421c1471e8deb13363d844a484a7095222749e180110c9924966dc8925124e32ec05189211c2237ac2538c8b1bda26bc66e4e03823e19ec32b8e111ec212a46bd4ded933635ac2548f569b73028c49289270e0a32ea682c97912fa118c6fb4b25823e2c561fa83b69513354c3ba4a21914a2662509c04b0535252625384a90029251e12c83b6928b0fdc1bf48ed989a26ac62748eb935e3132474c3210535) (ReplayFast.packedGroup 6 0x2ec48b2c6ff288d2d76062831322ca2d726d0cc5f07ae30425d8ce9d281a2d745d8945d0d4641dc2e38da100de4bf25d8ce9d17620054355851b121644b6037930096bb0c4c59bd09b25f903165ae8ed505922d743c780c5225a527c59b945b0ef251dca03c779295d2cde2488b36a25b023c1858305289a3e9469786ab010e107c0bc850f293534be2fe8d2e9e972bf45828b0715f62be4a5b8ac4966f527c2518b370e2651aa59bc4a3293e1de4a3f946c818b2d7476a940727fa2d7406285130bde1444a038b37293e1e3c3c582c90fa21ffc3fc94b909620c4c1828087290a1b9c7a586fb2912238c31587270192038c20284d9086a44b46528cc30cd2499a7a5d38506a23d2aa42d49f290a12c2a5cd407166e527c249945b05922cdc5ae80c50a2617bc35190cd1f4a17042da947f02ee52d68e08070a963313ca0bcdd91831499e6528c5119c248e66ec8c1a966733946338cdf218630d2062d407293e505c258808f1f4a0b24a26830506262cdc5ae878f0f1613e406289090d461aac3dd923924cd0316a039417293e12c4182831316ba0b2427c80c51666499e9fe86e7014651443e887f90df6238c2e592672807268ca5c8ce4a4cf521ca584b3385922d7459b9407282e0314a4f84b1011e3e94a599267289a0c14187878f0f1620141fc8b33296a012c9c2850f010e0d440709238a4cf1b9ca03949f282e12c40478fa50592513459b8b5d0f1e1f44a0194b50df6499c6728ced297332cc6608cdf194652de2ed938aa4cf268c9338cb4a96b0e1c3dd86aa818b527c258944d0efa1e2c06254b198fe339c65a8ca518a2338466183390e8a4deaa0bd407166e527c2499417120e516ca565417a80e505c9fe48bb91763cb2a0bcb5d166e501ca5882c90df61b9c24987ff0ff209a4a0b85d90bf617f49be8b0715fa2bec9c58af8a82f52ac249949f282e0d5c355818300da145437e8014a82f124c37e801527b2505aa58d407059252c42fd85fd28e952ce3fc93fca91b19a43328c94a90f521c65a542b8cb25234a1554b196ba1e2c164877d018952bea3f86a2a94f16ec39a5407966e2d743c782c909320b2ca0385ef0a264334a5389371322264c3518fa50b6a51fc0bb80712382201419382f309821cd2a53cb5d0efa1e2c16494a6a80f527c3be878b280e529c4c994ad8d4652ae2c984e70a2944a662d9129185152a69c2838ea80f17ec2fe947f0dfe501aa53c6ff018952968d88f10966f2d7476a8b36a9370bcc0385487994a198c6614b37a90e476a010c021166d521e5ae877d0f160b24a4385ef0dfe526c49d80c4a90f1bfca4354a3a83e31c48098c04a94332146408c8b1306323aa4fc08d1f4a5032a4ec339086e104aa43c2c9290e526c2fd85fd289a0214255549b8d4e1a8c0e18fa52933023c255548796ba1df43c582c9095224ec06285fb0bfa51fca0340c592221a9c35180c528fd2d76164943d0bde513c5ae90cd0302107c68f947f0d46521c246849128b5521ea1e8b5d059243340c0947f083e347ca4391daa92f22244c654878bde5072a3fcfa509ce02225aed43d16ba3f8e48a897896bb51ec5ae93fc9fbb0d2c1c64f398cee523a792c9a718f52b265648c4896bb50f4a27947b292e12c40478313061e521c18294890df651fc471859916ba526428b80191fba1c9c373945108e21f444018f2501923ce426c843528063f8c896c9a318fa33946338c4f1982337c651833f079622243348529225a0db27f1cfe32352526a79ccfe307860fe41ff949b134633946338c4f1982337c60c88891f1a3ce44c651a998d20f2c6284f259fc6513c25883050c0246a49c890cd0306066426c83c32936268c7928cc1194619ac4a7549b998629746525499a90617bc3e788fd219a1eec3155497a8fe51eca1e944f0926516ca33549599be30646ec8ca2a92733646768cc3194a41ac6708fa38a523e8aa48c3ed1731523e4a086590ede4a8ca46c1250a5e0102a45c73f18f144b68968a44a9131c8c4715487a87a52162f7808f1f4a1a8aa41c4e50a6d520605f812aa8ff51ec8ed547d99ca222466f547b8dfe519aa37c3fd0715519ea1e94478bde459c351543da88e3a74a33897912fe2404a1e5467a8ce511c164946ea8f3004400e546fa8de3a74a06945b1d3a1de435194778bf651d657f947393462bf2a38c01124e951be74e940d092251b6a2f946b9ea251a64d691ce9a6b091c69a5467a88e3a74164848d09465134355841f12fe476a67fccf319fd518664183d118b1511e164944728c151961a58de0a8c724044bc54619d3a5034a308bb128ba5002a30ce9d0d5617ec28c545f8e261a8ca2ec5fb0bfa02225d8c01500222ec428d5417a54622fca0b83bca8b71bf4a2cd1fd28af268c8e754479d3a0b24045944d288e1aaaa2ad45512ba256463c545598fe258467354538dfe4ff23ddc0b90f7551468398c7d12c23392a26c5fb0bfa021aa25cc9f0cde32baa23c5190a3a00645d854098b321472a01c30506264e142cc88e288d701b4037846a85930b24a01944f0026511ca045435a86a31a44998ce0a86f089c1795409a812500c866841f1a3e0b24a279436a8130b24a01944f00260c2c1898e390bde512c3aa878f105651347d290cd0d4650240cc8d1f00260c4c18286ff0e46238c9fed3fd138f268c4e3544f8396)) (q (ReplayFast.packedGroup 6 0x1a8aa8ec6ff2a26546e44b899ca07b066481e5519935a3d42a8bcc571d6231828b1cc5722c63182a56c0c50dfe35cc37f94ac967b068c59e551580d605dc04382c4aa273e9467f871313393cce7998a60943b287410e55119e5a3e3c5d450138bb6404aa51d4a318a51ec605b803c8a371ec428d550f87f20e32a85d5090ae2541c41582b52a015426414830d105d540e1e583e3180538566608cb3189e385460c5477915e0ad4415417d82fa021274fc9371d3d146e9f1851a91071bfc4d08cff0d45146e28d888327f950761169418a5f71bec3b751658bb647ba441d2fb22ca220a73cc8b3207533fe2e08fa488d70e341c7846b09961ce2441ce791d3a507228dc88319fe51dc28d890103e1146e67f94771106540c47f89150a363a7403686a30d56453c414933f20cd540e4418cff28ee07c223ccc6b08f2314aa6bc8971a9625e267fd3e325f633fc8b3914e99ff33fc44194d72a1623fc4419167105153fe4d18c7ea9af540c441950929ae0cb403685930a32536435594ff20ce18ac99f9488aa1b10f420b550b91362264a2c5509a9fa220a79ac65b016e3cd2a83c75f252a20aaa82c75f057220ba881c17302fa440c038550399fe476aa80c071058a039c04354ff8d4653c435554fda2ce200c44a87571051440e8818084a9f7330466f8eb1194553e62398c66a5633ecc9584883a7c6220aa7bc90f120e0f041dc83f122e953ce1ea8dcea9e307143dd488391061ec6a3b8fe30a310a363d8880307de524414683b68f6324fc48887b10781220e67f94d90df6028c37e870125f61b9ca2a80c509f21f4428b806d0b3253c4a7987fd27f2220c8ed832d11c621f44d18f2f9946337c66094ef0aa23cbc4c654f5981a19a460448838146524c8fe887d110553ce380880323b6516c9f3c8a127cd53c637e8fa50e0253c440186ab254e4c247c291daa9e324fc35592a71f024c2413283c0a9df31f423f8c66a9db31f46518cdf18ce330460c833f08fe15441eb8d65245553ae846894ea9d3028c63490071835539662f8c6321164182a6fc6771c6953668b385170b3e1a8a67fc0c519fe241c92454c18432313aa3bc6cf1cf14fae45293e7864a238a984c01103054bee3628e7899ff031482791670a2e1464401806d0b32167c98493e722e2060c00888a511070c8c4714425884a220c4408cda884b33744448ce285331bf42e440c5884a0314a6f878b299a51dca6f85110f1e1e2c21285fb25f622f427584e509ce03142cf94c10d9601c414c93fc86670c2c18282f285331b2c2fd80190fa2128c250849129ca00543568429083e109c179891106660a64490899112724ffc2e4813127d603e4394872d02b233fc9888cb302aa253aa60d4df0f1e1094a3b85fb25f622f427284e7018a167c3658071298217ec3568429083e0bcc46d94d8a5f713ac27385fb105e50e468684290d5a072c97d54e7927a1952a72c4a30e260052a71cc5f0796311aa6fc0c50d8a537a94fc353253d538615d882ea9bf0314a6ec59f0a39536ea6e89a329b632caa6eccb529b751b44a754d985e6512446885c90029535e3ff8516917b072c45e5109a21232e2a6acf650cad509638794251af63d82a69ccc1189e319c7c68c18a84b1c3ca12543d869a50f2a68c1c72545533e20284d8a99b34eca65c4572105532630c8e7ca98f1b1473e4bfd8efa1e2c49b900d0ff63504453948317fa1f3a164c5fb059153169eb894ea9870f9c4a754bd922241741a88084859300642bc82c8884b52f4a3b8425018a1b249fe81cb29831bf438f9449002952fe3658070a97b1bfc21254bb9966176c66054b9871e0e241f880f4884b51dc2fd84e7084a0312757cc351d5e313a933c9a324cd52be2608736a93f508c8ed549b834a069c1c74b5d811a2d72a48c3ef1fb952160838c04a86750cc626498399ca328c6608cdf130633a2a3dd385234551de06286c51cfa0312a39c4c50e6d508e1a59422a8db19cc3328c0ca8cf26ac6588c1720a631328a2c33f228951361f88fdca5f7171c00a515d869652428a4d385071544b61f6838a96bb023c25848bd811a070c7d286ac8d3b269c4d48c8e884b0064164c6ad0336070c0c140c5859203145ae915d0f161df43c79439225a1a74288944f084a516c21285ef28721de49c18e9b01120aec20f842710560bcc7ac88d10f6622f2212c5ef229226544c9882b084a24428a4c5ef27063a6c15d8427105626447ac512da292115c22c841d00e2164c417469da25a072c062915d0efa50e4a2d915d0efa1e2c5ae80c5225a26544c992fb10561a742128f58a25b2d7406294ab225950f6943838ea2bb2d74a1e85ef289a347c22b8459083e4574038544da8f650f4a33944d289e516aa26cb5d018a0c4c8b392fb905220b448584290d5544b635186a9121610a44174b5d96ba3b545ae912d0a220b24a2780c50efa50e428992fb28b644b4a2780c516ba1df416485110a261bfc97dc5ef28723a6c6bf818300d606640ca92fb1a3e20ac57f94730d4615dc44b94478bae1cd2896c0c516ba1df4a1c82c9225a072c83b8015176144b60628b5d0efa0b240418bb09aff17f46bf8010976352ac896851496bb03141648bb11fc62d7416480c51762513ca23944d0bde1a8c2bb9458a8d7268c8fe544d96ba0b240628bb1289e516ca23c2c9018a) (ReplayFast.packedGroup 6 0x1a7c210846b110653648b3914f051a1ff428c8d2f018a413c889851700de08f479f5113810e516c4bf8d75922a444a441c4210d3e11ac0629171219a05fc0c088831692201c6ba94d8a53b170c2e387ce9aeb095c3ad83590dfa004c6ba82bd052a0c543d98911122a4ff2441c937110545c621085189e7f1bf41ac8d758eb65114583c2610025108634f846b0f161df43fc8b07219a144c0bc807108424ff422b8d1e88430604687842106b226047b14b078d3e1e2c3fc94ab0d461bfc57bc97927f9260e4c18f3f1c2922d6a608c348d3f4f8c2fe88b50ff2518c7b1869f116b11ac2f78b072956548c33085fd121e241c14687d1014622d457b803f007a021c04494c4916b11ac3c785ef27b252ac2fa94632a46243c48580c5116a35d4aa28ed723b522d62f794ab08d617d429d8907018a201494e86fd133622d2583c5fd160e1fe4a318f63160e1a7ea3185ef29561fe43c7846b018a3e1c9fe890f120e242c8b8869f1ffe4d2ca22469f921e241c48595010866082434f87b713412c1e3c785fd0bea17bc4878907051a11ac3e880a32956518ca919415160a2bdc01f8af9007a021c0448b070cc65312a0ac46b0bde52aca9185150b3201bc03685f5121e242c14680c5282a516423795451dad5166487842d0d3e1cbaa0ac5ef295611aca9185150b322014a9f929d921e242caa44ff9858610ca146c46b018a0d34a3f891d051a167c3109337250e3fe4a1e437d869a1124a0a428da8fe17bc1be846b0c3e4a74a6c85170b3201bc8b3914f1a5e2fb448e834d018a54f433b9459051a553437f93fd0ffa554c11b8b99071e112420355538dfe1bf400993e723b55546644883919195536062947f0bde2474235837d0c3e4a741a691671a5e53648a78bed100635d4aa982232a1e476a94ec91d0f1e0e16289943c86fb51fc48e85ef0c5603a4078929d08d62fb4062954d06fa55448b3851729b2453c6ba85992aa61bf41c28013064a06faaa8c0c508d651fc5f6837d123a17bc315954d01d2459c40394d9229e1bfc37e8b49069a1d6c111825728890df648e85ef0c565534074929d2aa2459c401804b29b2453c6ba86fd06fa554e043945a86fb0d341118013057a094c191842b06fa0a6aaa8d54d1001553e37f9406aa9b03c42f7834d0a264a1c038842b1eba0aec15982b702fe501caa5c6ff28b551fe73e80c508d651fc69785190f161454036878f01262fb46ba91daaa8b1bf4aa24d758dfe35d2aa4c01304a651128b8c17f0e2a45c21c2c34d0eb6004c13082bd288a0c54219842b070a1ecc34f8910aa8f49c49fe55458026511483f830311c5550e009825f2889548e0bf87010d51540621182bd22e24fa4a805445a88a004aa80c715002553ae64e86691975024e1a684491cda024aa4fc6ff0e5d51fe1a685931d3a4a1c3c5878f08563d74a1e81810f9a0aec15b947ea8b351640954fc784ca0ee26b9c7b125212ec6a36894e94bb091c7e3446ba98e11aa28dc11b254511ae28d878b12f235cc28d878b0fa22ec4a8095230ffe11aca4f85ef23ba028c52e953d29ea53aaaa0cce1186e32946348cc32a770f543348dcea93f527ca55950b8bea1bec351549f8fa235cc5d894510a36548c3fc87ff014611ac35285150b3254ea352cc7f19ce338461b8c6922460cfc12387452a1627c2235cbb10a36548c3fc87ff08d603143c5950123ba1a927c0cc9107ce30d2352c6fb0a2a01b4a5589410bea1a9435492a71f02197c1e08539011e09a2235cd730a36548c23585130ffe1e3c3c587d1293e297605195411346330461a8ca314ba313aaa0c0a3186e32946618c5114bb0f8452e553f8dfa1cbaa7ad4f50cea19b464b553d8cfa4a72235c51b2a4614542cc94ab1ae61fe43ff950117621e3c3be878b018a11aca9c953ba3b63b5c37394029e97004c0088f4aaa73028c61b8ca5290e31441f08b2688d711ac3dd86a90dfa476c1a583ed2a6e0c94471918920fe1ec41db55379e524a8c1db4bd199c232d465294871986448c3088bd1153111ae1a5944d0cfe11aaa9ac5c30a7147768ee87bb219913261c684c9071d54ce1e18386aa2b02fc01e5501976202347d295152a0144868908c7eaa2b17bc8a7550b9ac63be2a80c08d1f4a14542cc952ca8b307240e086a8a247448c65a4bb18a361df45d885131ae6548c3c7878b018a54cc2f78b592a16516441595072a2a3a6ca8091c105c60caca98c72709a954061629501064a5224315550b8bde2d64a2c882b2a0e545474d95310c56542ca2d55318e4654c2a8ad5151fd60ad4984545991365162a99c51b1762144ca979522aa633f84415552f8e023a6c88181b9119e1cd25d8c51b2a461df4a558515176220a4417859911324a54a96c7010d5206e439a552b81da4eba5acc57716b154a615a831d863a0bcaa93cc5107ba324aa92c34b07de0e22a91cd7327f95486174846caa1b0fcc00882591f0a0c8408b8a12a80315dca0054ad99763c746095171934233fc3544d73818a52b438a8d7322e151b6a368ca70cda302a157c41708260bec157544792ae54328b8d4ad0e2a548404691710d4e164c0dc9446aa431c5404680c51336241c8b886a70b263e9444b9102a95b146c3be80c5295a17bc28986ff1d361a8ca8e951f1a42175ca3b92bd030551de008817728ee01c2a8fc6ff2a26))) (q (q (ReplayFast.packedGroup 6 0x32f462d82470f491a8605186a1135a530c61a46a198aa34bc4a74697a7fa051c23584e70bf60a5c3568019051a066c0c181b928c6167c03884e500361e3c3be878b018a1f4434b8d0d1a62234417184d523b51a5e05186ad0336060c0dc808b011a167c03882cb117e1a848ed832b09ae0bcc1e193850d2d1a862cf819b00e24a9c32b87292825051e0a3878b299a0a32210c0a319ea253a0a3c421028e1e3c3be878b28c60a5c146859f018a13e43e894ab0a2a201400c85fb0d5a066c03894e11c221a84943834d27fd1a8605193ef26b60c9c26a81e328ce32cc4c186a11981108614686c9028e4ff218fc72d09a9051ea318297051a167c06287ff028e14544cd801b127649f47fb826b033605fc00a8071114a0c7c81c41478f16518c14b828d0b3e52ac28a80190bf61394356819b00e2051ca6594c0828f1e3c3c59287287a0d34a5c928901ea054c21081470cae250aa60d463051a167ca5582970a2a17ec356819b0efa01c43ff80a30f1603143e891db06564d6ca5b84d1081a3ee41e194daa96f0cac9ad84d509a2078c20254a18f4a1ea42948c9e8533174c14c4e9da87a0d341708e9ca9271cf42a85459a9f231f2a29cef709ad4bbe44b8d0c9fef228c4ce4f6b8e8a1e9a5fec041007a195a5d8c32b26b60bca34ac9310d29247e171882e8d4b4d6c21746959ea614a4977400b922e002a18ec3091fed0a5e14686c928a61bec37f80a3051a167c36580710e421c7ca2c94450e02518c275801b00321a5406287d1063e238c450831d052e476c5fe84d7270a0f0c48f86978d2e0fd45d8469792863daa14bc28d0b3e5164a22871f0d9601c418f88e311421a5c3808296863b516434b86ff277a1bec373878b0d4a0a342cf86cb00e21e3c37f8701063951fe1a58910a8c71b141464697a8b213ac14686972a125112a2cd4c70519511637e8701002950261a68910a80f528464653e783c6306a9eec42b060213429e7c32509a91a86331866718110a3614684e70bf61a8435151138786419e051894e8d430a3427385fb00321a8483386ab229e2d544bf46a58146476c3e8878f0a22143c3fc87ff280654e4a1186a4a0cf514c350828d09ce17ec00c80c50d56453c8338b550dfe06545fe91daa01b0f5462c4d1f9aa641825fec6fd09aa0c9400a46a1851a13ac27284e70bf60314355914f02f21a7c80691131a3e50244bf897908ae113c47e86a10e26266400a88b317f91a86350869d8d3a4f3a350d3dd0ffa1a829eed3f910061b9c37e86fb002a0c8c471887d27ba4d5e97c89a91902320c64294b719152ff64008bfd24751a8692388fd0d42228447183030f9d347e68f850d26ad4f766528ce11986448c6ee51138f16143c9ab8980a01b0a3427384eb0d3e17ec3558179229e0314a2986ff23b6516c192829727ce1664393935b09a90a5e80686ff0df6028ca2d945323b60c9437384f90fa20a5ca0488e310fa500ca494297a01a1bfca2d945323b60c94062850d100601c49ad831d052e1342806c6ff0f1e143c038831da3b6516c9ad831c9ff3041c5c84ff786060bca74ed28708550c76159831c9a87176c7584cfd99fa34be1e883d518452d663348c848d43005419794148d3f17ec8a78b592a120052210c78b0efa2442146c69f08d6031414684210d4234bc9c0911308964fba697d4531daa25e474e88ff11051a864bf93fd0d4249244ce86a31212209c2154421851a1a7c23580c51a8634bc35393812226108c225842123b534be062846b0d3e0a346a18ff71ff23a7469786ab229e220c043842311fe20b44bc889728b53a762c98e9d1aea4d6c37f91da9ff30314235869f051a350c3be8ed50dfe220c8ed859326b5350e57b897f0d421de49c08aff0576268c2108afc8d432bdc3508d2f229e021caa546a195ee1a84216842f06b60b0441380851a86516a7fbcf870d42146257bc3591fed220e3558423105d14661ac8ff88843225c93f89a0851b11ac57b828d12fe35d428c428d88d61a7ca0390ef0d5605e48a786e727ba108480680a311060d640f38af7051a031427c87d123b61bf437d8013057a0c94215844b00e21664471887d100609c4a4989a316de2edc66f8cc11946313c672938b0cd23d4c29485e70bca2b6c4db8a8713a615546ec8046a80f2bdc34f94d8a7c730bc4448c30a7bb2bdc2108800a69709541dc829704112ff647e8a2091071a7c235940721de34bc8a7808711062bf4a2d89a912fe113c5814af79daa10843c5877d0f1e2ff457b87ff27ba11ac34f8359122203149a590ef0d56453c9f182b708560ba4a8589432a8650562dc85c711c54f8e0bc835900e21664aa2534b86b24d2c15b842b0896476a9eec46b0d3e1bfc1ac86a326963e9415b808f04d92bde3c5900d15ed4d2e35186a70b2645c60bc8070a01b1a7c062951e97fb1a7c235940721de34bc8a780870dfe3b54a2d4b49807a00fc1e183cb076e2c02441c69f2a9e11aa210c46b018a1084806927311062ff45a483590586004c79fc17f08652ff63fe94fc969310845fe88830eae1a7c23580c51e7e2d243ab88fd12121ecc4c0902d105211642c9807096932d241ad8d2f1222245474e51138d3e11ac35193810b26115c9ee4f3f88424ff45fec0c524e1220e76a869f084211ac93987570f164a7ca5980c5126e229c7f98bfc8843) (ReplayFast.packedGroup 6 0x2d549c29537233a15a4355410f998619a4294874517762dcc7a98ad515b636fc51c8dcf07d6306c0f18d73196a448c91989771ede0d141a380fd036a043a7becca5186e028caa08c69240a0f5481a8c1a9ccf51443ff804d0fa2268c63e8c351cce0e4c1f6877f1946337c672888919823d4c56d8a3915aa36fc3348745176e2dbc4a783eb1832078c6b98cb32806176c37a89771efa29e2087c10f02ad399e61a8c7d19be399c63394ef15ba0f541238a5b21393df61a280fd02ae0d1c087c0c9021e18444fd84fb136d35ce2f786c52a791dfe1a585f512823df43a987550efe35cc7394fe988e23fa2a5fcc2107aa314aa5cc787028d33be3e880570ffe028c6778c37194a31441f094b9129e19d43348c1b1372330aa5ccced194a1f448ed94b92a821bec2148c1b0cea499a677ccef134630d46518c4f07c2253c33a8669183226e466054b9814652e436294bf19da329465a95390cde26e493354bf934630d46518c4f19660f8495f54b981461b146778c37194a46a495f8cb499df4ac48508e6713462b7466f8c3518ce53bc677405780ae4ff2a5bd35b1ca9463622582e50855015e02b88510ffe219c432887311ae23540bc91db26b652e472a918d069a347418e8a65091a1bf40094e5586a639528c6d35b02f252dc0e5848d297e17bc99b86ab231a00542be54bf8dce1f4437d94032a8152e60bc9495233a1a9c2fa8ed6a96f134426a81dd0809525699b8e9aa8bf2294192831488d711aca2f54758e2635aaa33cca30a523302a2dc8a311c542fe85f8cea80af015ca29c6c91da9504e24f849d00254f3e489924680af015c9fe440d869a06042068778a79b17ec805c6a70d4605e42b680709eb306043bc8375a3fe467202bc0c50ffe015c3a88ddd06ea4f3c8fe87010ea237741ba91fd02fe402c48d834d0f3608cc11594530bea1a9c7ac86ad0ae215e4038927d28262bf2805c7511bba0dd48fe817f28b6146414b879b1202240c80586a7085a47fc0d393cca8b7123c8ed429797020a5c11a53cfa79e516c02b4f7f87f63dfaa2dc7510e020dd4a2d5413838e504a9e7c0570ea203149e7891b0f3608cc11589a3233a1de4a31c08315fd514ea2985fb0bfa0212a29c17f1eb24e0435689430ae2127c93e5413834a031a9e7c0570ea20dd46ee87ff0146476c4d192f5186a328c8e783e102fe379465992bf8cde2c9a940c5db12ed3c16009801500223c149e051c786a64a021bac89b06e9467636394bea2e319ec0d84eafa57e08d2750c3490cbd2cae00a92a3165537762bb88991051015e3ff80c50fa2015c3738ea119c2339c61b874523b61bf437d870123fa550424e832506a637742ec912312321b14313862f0cfa1c94a4484d5061a11248a584329bbb33846528cc30a5219a47588ddd155621f45428d6311c63be46e785cb04f2155a58ac48b16293a8602b80c51d423abc48d86e723b6500c4d186c50dfa1c0422485ef0c4e473c39290bb891a4f3a757cea100ae1b9c3ff940312321f4405186e72806031485d89a31d5d42ee2f786610d8a189a7c8c66321753a8637d80568f1b30d41f58c18851b278c51e831a80af0a3448c85ef0ffe028c06287d10d8a189c31786610cfa19dc02b8c371d8a306a02bc0c90ffe028c3e889a319be339461a8ca319823064444852907d601147a98adb14062a1c02b457391123dba235c5730111109e2b98014881b1ab42ca9287063b3d74218830b058d0a363ff80c50fa2109c3bc91db051a3b5c2ea85d308d63eac0bc80710f1a0c72146d1db084e1de43ff80c50fa217d4a8584290d4e0d240bc817f1d42197c32a828d1eca19842068f7d00b23e446708fb9a47232927c8c9a329293a861a4890511fa25043cd81290cae19847508233045601c42b694749d43028c8ce4e6793462cca3c6c2331236024a235d35b120e1e348b886a6885319ec75644278ffe03143e886c70d9601c48ed935b084e1e3418e891b0466024c21481811a390c768ed831d08e2122caa09403131211ac5d8c9a3189d11ae4d190a119be339461a8ca318ce33043a283371f2110a65d8879b0852242c3a986ad0afa17042e991c0884f1b1c36580710ffe03142fa84270bea1b1c9ad86cb00e2241447e890912821e6c1148233170211aca5b8431091a060434d91c717f938d62e99472863b0cac9ad94b709aa0d4c7dc81db23fe10aca4082b705c20c741e0478d920a23f448489430f36122c1198ea0884f109c48d834d046652a404981811d6a02dc73386ac884f17d436386cb00e21ffc23586551c6a0d24356941303022ec4146878d081a244421394b688d71b1c365807106564d6c235872b0cf6122ca6751c7a38e13daa09c5f50d5a060415b82b30082471e297878a852f0bb4217428d8ea61d5401e40c5828e0a5c062828d126e266a81cd229239d1e2e2fd801502fe1ab2146c28d0d92518c3c594b3028f518c0a3878ba9ba0a32350c8a513391a5e0dc8736863b0c741344147851a1b240a3447788ee4482235c6cb0e56471c0384147828e11ac27385fb00320a5c146859f018a1ab40cd818300e2023404581b90d2e1a843c58d3105c60b7c4c1c4d527dd1e2e45c899c8d43051c23584e7052e1a5c05185fb0d5a0064146819b030606e406287d10ffe266c4ce893b119e234439b866128a61a823becc291976)) (q (ReplayFast.packedGroup 6 0x1cf465980a30fa2215c0418803194654a40db8507189e0ce47d582e3267e076c39a88cf1056440c48586a6a67f328c041885700d6337caa48aff0bfa4cfca0086a71056470429c92a7120a172c32f900ba6f633027d5c32b2a7e505a4e9c9a319be476c55b87792ace0cb465181b713a62b0c7d585d51dae1cd42fa950b03b6402c2cb856915fe238c8e78359057a0c4c2158429089252c27d5c07102f23ed47d585b50d512b0e3bc94c101064e04038935b15fe243c0bc82c30861274e8ed89a32ace328c0db832d156e1de40228cd719be1cf4225953f28c64ef4672947d13a620cc46a951f1dae2b1ca858adf1585274e3bc832d0896518c60c89d32ad33764627546380d639fcaa19462aacf01144014ab78d922adc37386af008a268c66f8cd719661bec6608b291945426e73f889b213534b69ad848d09a92ade36480451006559c35789a301461f448ed8b6f176e2fdc66f8cd7194632cca1d86c7233a0cb40db873d0a0e0b34ab48ce528fa2adc9c28c4f1bb230646968ad50aa2402466089b918cd2ade651953f009630646ec8c4f07f208b4ab18387047e032455b8efaaad3328c0db832d233a1b2c63e8cdf0d5e39fcab48c4f0672376460c83ff2a7e078c26b82e3059255ac66085db294955ae2fa867b137206c45ae88cf0a7220ac4828654aad31b2c73f832d233a1b1caab93851ce20b24aa1954115fd18267188e370c1229e2ab3c9a30d92011440191db19be328c36586c7233a0cb40db935b2a7e012c60c8dd9189e555c1fc822d2ac6122c246838704de559600b80f4aac70fe4116829aaac31984313555f90a653049ac897e97ab0d545ea517b8d8a542c8b386c50bde1bec33b950b0c4e0d248bd555d813602545ef85290aad530e9ad94c286cf0d9c308555ba982555aa97c3292a5d55662389557865a0fe49c284d0a9831754a60552f87f2116c26854fd90ae53f29cec6c5273a247453487bb01e239fca975555923a1144116834d0711554e625843d18f1553e640866f19054ffe9c2953e93a71de4035806f069a114411693ff05e6240415b82b32a9d011e4e98a95008e16a2aa7c6a70d4605fc213954d811215f27dad19d0e5e1cd40ef81951f6a19faaa4c75f1bba5516aa2801297c3082c5f055459136541a6bfc5ef00d601bc3628de5010654bc0c1933f1afe1eec15a930d11fe20aaaa1c22105720bcaa94c22d065201ac03783f9270a548ca9f9529070e35fc07a554183b61cb499f88e2aa7f0ffca9cc1e309b154de3ae85791709548e0ed8e70aa3f337c6518cb30a0e4ceaa80c19f0e6945a61a6916900e14e762ea939ca9fb114419482bb045a0bcaa7cc91729bb43c44be54dba47605e4a67c9010d4d3f363af83591f993d661ad8f58a99b09a41db5383a66e4e0aa1bc2b9286d2cd64a08b34a277004489d54cba876254464891cf26b6531644d8325091a4b4426a54c3885a10ac0bc9452a9832154062939c97131d745c45453857601c29cec8550ae21b1c2d24f41807200dc3d341478fa213e47a0814697e30b845f8538f922e1b249b4537d889e25fa93bc1b9032a0792902c33714f13df610c8eb29df30554605867519293b169ef83ba9ccf01bc9ce4e1d8cc24674399872f03c217540384cef98da19bc6374afd87ce0fa45ff4acd81d229a2022c0451c3a29ec34e4ac5811a1c047d54ac38ab6204a559c3e7191929ee4319452808b01149fe485b9236216a4fec1170079216e3c4885b25051dfe07583868b131d1c3d143af83361ab2058cc3f0796315a02bcc4107963162022c05729721f443ff80b10ea221442c48c7f186e32943bf891b0f36082c119822b260215c42bc8071271e2bf42fe817701ca24440638045075e0e2c22e91da808b03f467080a318d2250c19f824707aa046453d804518351dfe65287ff186e21443a894b901461f4462883e10efe30dc62883e11bba1f445c0882b119e226c8fe894f0e02198433a91db138706c460d477f8f36246491a8cb48b1352e42c4891b016221443a8879b0466015c11593010ae201c42bc87ff0efe0d2c8ed89a307da4e1457f80e507151dfe98085790efe250c4e189fd15862acc2fe8acc95871f441ea91db1346328c0db8dce93fb4df45668ac4938749dc5668b008eff4c042bc857100e218fe2fa89a3233a1bec57f81770d4d12264e18a970911162605887ff01461f448ed92f5134630d465183e1129e06de33a86690cde30646608cb30df61b1421441af887a0ce4208410f8cd2350a084c3e107d63002058c7ff009a230402b80a30fa2514467791db1cce2fec5b98bbb19c231fc6768ce7186e32943a28f7d07260fb43bf8cc30a5219a4087888b111a06dc05885891836078c6b98cb5224618fc07e81b5035e04240ab8eb11f3e0324553834517a236fc52f84fb0a06406c4da84150d7a0aa44eb463f8cd214a43a28977242e2a9c55582431b7e48cc542809f068e373c13c85550aae13ec69485ce8b1319a476240b1994a330c3348ce10a522eec5fd86811386277454b8ac313fa1bdc7628c1b016235cc5538aab196a36fc542858b1b9e173c2ab8d6304f23be2244c5550aae16242e741b7994a330c3348ce10a520fb41a5839317762fec2598471091206ac0db81b30c7e2aac6b18ef91b9e08fc1f583b70772306c08b890703c6135c26983250656) (ReplayFast.packedGroup 6 0x31a2755ccb51986448ca5243b5a1ca3aec4da4397828e32d44ba8e6f008a3364670873d0fa21b2c363919d270a0cacab3952307f239c4aab822d2a7e3294395838700963be428380c901ea0e5cab194e91d92005c2fe950d076a50ac8914975828e39bc0228ce11d5a3aac2f78e9b0d46200c652917b22ce0cb466186691dee3144797897503c648e2797cef718a23294661866919c254fc91c4ef782fe112448e83f909a229a4aaa848d0f9a15a48fe4eab828e01147378ce101461f4465a8eab18a2200c1968ca50cde253c6ec83c32352306c24590049d57051c73787d10892559c19683f92a7e3aac2684ead828e39bc0228ce10d8e4674362935b06563ab462888032a7e329460d8ef91bb13ab60a38e6f0d8e4674362832b26b61f44ab3952f2a7e3aae2458ef929d1270e3308673138539be0a380a30fa2476c73786c9216a2e54a938979122a32d491a8ca49cdf476c70ecf0112022b0a6bfc35908612e5646a95011c0d2b0e364897f11aa2b0c7034b37861610b2561c6c9257a1a9a55bc339141525d6225935b233a40c246bc32511364b4240ec06f0d2a170447182ef263a4a0c3dd94ce8d2b1a8c73786a88c7f03247864397a33a0cb43658e7f2a86556c73895630592550401f41478c7e051c0dbc6cf122a394c0f889791c0e3e840cc90cd14d1051e31f89a3008a028c3e891db19be200c65181b7103a051c37386fb0dfa1c0466091cf11ae4ef4672947d1ea61a546b180fd163a3e144a7898d072e319a46bc7010dfa473c65181b7065a1b14a60889b26b64e149688c4f1bb2306433e83ff11ae1ce426b88ff11aa50e246bc32d11364b44362867d07fe1ce45ca84d711aa2cda0a3c81d23b6268c051863f008a335c65181b70d8a337c46b8ce528fa25d40a38c4f1bb230644e9c67d1d59051e6518cdf0e7a1b143e8891d270a175439a872f03b619dc6608f5315aa38c40a38acd16aa37924bacca30d8a337c9ad84490baa313c39a81e3282d235ea608de526b64e140cc846d1cfe35fa40ed1db1346028c0228cd7194606dc401832d19be1cf43e8881d0dce1bec37e8701239e3bdc26c84d1091a124c189943b1e5e4b44a3e481d9346476c02280a30c7e335c401832d2a7e306465181b719be235ca3e881d2ad251f4672832d2a7e328c66f873d0d8a1f4448e83f91ce2548c26881e112ea3304a768f532a4a124c56a820b045a473c7188d9100e2174c0a388330ad216924bac6c50bde19dc8ee8626903b33949de832d2a7e306465181b719ae337c39e86c50bde1f448bd86a31982156c7a98ad515c2204c40e894f1bb220cc15383c3189e1344aaa900b22d1235e4d1832d2a7e306465181b719be1b142f780831bca536446b939d2ad1235e196877928c62b0a441cd3d120223fc4298ddd13a625fc355914f1106542423193088c7f3aac31f86e7156e011405187d1271e1bec37e870112ea34f447e890300b2387446b8d8b12e6175406285a50ada3eac4018f4b065a512447191891d1a401c0f19503129d401e19691cd09ae0ffc33f4fab8cc251b40f191cc91af2adc755897501461f444bf88d711aa381c0f0873909b2198477b4e1da982214c0fa49758c7e1c0437e86fb1d561b9c55b80451352028c6448c83191632147a8866526ae4e3c4d48c3d0fa207c4429955f113623fc4bf943910560b8c7b389751c393aae31f86e70df6500c8ed863f0dfa268c38091cf064a32cc37d8cc10bb619940228cd719be1cf437389a901465304a65889b25a234b463e8803194614a47cf833925ea4e1473849d390a615c40fa463f8c7e2adc4e98d3d11fa240435386a31d563eac1a4897f089e362c23192a70baa197c76b4eab90d611844bf49d38c7e4e3c55b80451352028c6448c8b0e7a274c4018eab1f5625e44bf8469033243f27d5c8d51f6a381a755cc83190219bc9c78c3d0ef248eca6d88ff11fa24044818e0726321a9c4bf8b030846107c9a58e1da01231524e9d38f187a322c64187d100d621ac4bc897f11fa240422b86a70d464bdc953895d0672274c97c888919020d2432f8c850bb644bc7a949d390d625fc22b806b12f2240435392a705c623f447f80831bba20ac29c88cf1136197c39a872f2612076433f463f956e01144d180a323b6337c66b8cb313a650ec63e8fab0c7e559c6518e1d1d56547c9ae85d51dae1cd421481db0982012c60c910307f2175419687d1018a169447185690ada462414d822315fe22dc8038c66aa3f141c39e87d100e24e140f08c4f0e6a0ce46ec85cb26f630642148cc09d573874651832d19be1f44a9f8c191d56078403885d51dae55a4a58c32d07f2134480591038b2e542a805c5d5018a169447194490ad222fa755c32d1d56136231fcfab1346274c63e943b008a335c66f873d1966476c55b80a30fa2530404180711006328c70e81e11f6a141c39985cb11aa233c31f845d0332313c35383390bea402a31fd1db065a0784a9f84d50cfe4bf42fa863f25d255227d5c9a313a631f4a1d804519ae337c39e8cb323b62adc05187d100de3eacab38ca3036e141c8819385189e0ce46ec8c190852330499fced70b964dea881cca319ca0cac66f953f009630646ec8c4f2a46558c881823f10663bec4f6951ea2070cac0379557045a558c19984b105e609541654fab80de31f40228cd719be)))) (q (q (q (ReplayFast.packedGroup 6 0x15c9ff8c0aaaf317543638ed6872f028c2ed86652466282c5538ad51532253c1eb83971bbb14a46ee8976872f0f0c48488fd065a02c460483972a7e3b5ca94c5d5270953b6a28804527de53b4a948deb2afa55e4abfcc7b135631f2abecce313563392abcd3a90fa255e2abdd50d1ae54ea69d48cdcaaf3028c3a29579135633046598c671946176c19f8529229955e60518cbf18ca4aec6589427280a19945538ad50c7a55de6ee8dceaaeb44bc9795529aa523d82a76c045100252e448c94cf29da54344ce53138d464c4c3565573867e2fd2ab8c75129624672776c10b01a23bb2ab7ca61082551fe49d947eaadb244c43782290f3555ae119879aaad317042be556799ba323c6328a5d18655246118949096ab1b24aa1950d2ace240448385fd1e02266c5aa956923c9559eaa186c92acd55a62e086a8aacf1a8c1df85c111fa47944cd555f991a0f446315499811a5262aadc19900e15526480881f12f1550e3648997074e23f41df55419ea211cc8f65529a62a4794708551f8b8a170427b8088aa1b023404588b8a9db1b1497a54cf8d8a3a6aa65d19d25d21a8a7dad19d120e1a8c2b885d71f6a01c2a4ad4b9292a201298ac5c5262952562f7891921f64cdca4a8a690d4615c43e650fb845e43eaa3bd50728ee021a834c74520d152c62bb8b84a94b217495e52d1a1f61e6c96882f2a8c74bfc7ab801500264f0400891ed12ae2c14560833f0bb6518aa40c1950d29518e39e8a0aa00f24ec4cd8313200d517e1fc8223070d45261fc9148a577509c95d8c64a877126424d91cea85731f46598cc118ce176c19f8a0aa82f32cc6608ecd189d500e452849913394e76294939ca7cf24ec253899aa73b29746b292f2a72712947ac8084a6af1a9c39a93098372065498450418d8a3794534873503721eea768ced11dae1a8c2ea85d320813b468ce86cb0d8e219c1958e1b1da14d2e2b48070a67f16543565129a25230a41ea8c5aa633225c42892bc835f255c0d74e9b9d3629a40e187baa5eb3a6c3dd8a68a5a31d5416552bd8ea250e44158b390f3537761cc87a6875f15dc6ee83af1a4123a62bb88e89d93225c4298ec9132d2cc619f843d1661377673f8ddc9fe724e47f94ab792c22ada70ec6ff1a7a387436488fd1b16265c4cd85d526c54aee19f8a78a507126451050cd8fa2266c4cb849b21993bde6b98ef6a4cf0f845ce52399a5e3152908ccb30cca33028eec013002a2b025bdc83d16f545ee48e8a6917320e341139336a2d324ec9c950ab8d9242aa881cd6b127642d287ecc7718e231b4a0f8eb0a19b21f44528f570026004400a93c115f2524c56050b5811a023c45184ab13393b4698480151da142ae85588fd120e0efa855d475132e266c46488a512f225fc48089171f9e1a8c9619041884e15f2750c5f50e1e24e4737947513362294595cea11655402e49d9475201540d663a8c7918da31bc41c8ecaa05f129c4cc500b9276265c4cd88a5200f12a48e74ea18e1e071c0e186ad12723a82800c6ff0d963ee60f087349f570ffc26b4f4b89463f340434f2f9276484277bc5ef132e1a9c47e87bb0c5d3b2647e8ec91a7625e234fc75d0af21a7a764c06b112e241447e931b05c625ea75dc8fd12120e2a756c49928bd3aae48488fd01d651ba737c70f1ec135ce24d871513392e262fd8b889a87046401e4d03846e526a0a3c8d51cfe215c7da4045808a051c4004bd1922a39848174a7f82f21a9a4e1cd230daa345c4e1897c93ab275453f4b7998760f8c6024acd861207fc1374ac38302022255dc95d2155270e480817920824aea4dccc8b07ba3122474cb852705094e12988e88d83017455d86c0903b0f2c681470d858608221cbc6af233a406c1168b78828f011405187d1028e338466c83970dce207465289b91a7a377c4818917266231444e1870d0e2247f44a78dd9078646a460d84932281270e6528cb50a0e338439e8cc317a2350c5538e311b260da44a749b9903a06dc0a3881d072e028c3e89331271e549c4a74975922a189472940dd815a037240ec1472ace329467683970dce011466c8ce101461f4437d86fd0e02330c8fe8669257232d48ed894f078625d462891a9103a4f9c8a349758d8a17bc37e870123fa1bec48e953d18360f5c63484931f0a556c8009481219a2b32214c97f09b207747034397828e0e5c7378d3d122e31446ef8cb5120233843648ac31b16175439a89c303c63ee21cbc397028e25d4737804501461b144018ca50852314440e89d3183520763e883e3206910a636285ef123a10a49c2845d0baa1cd40ed881d00325364566481d83063792214cca51ae6306c33a83f9123a0cb436287d12a4639c426881e1129e0f5c634834b092650741c591fd00e21eec2b486a8872f0e5c0a38cb512ea31fc67690591cde011466c8ce10e7a028c3e88ca50cde141c40e8c51067226e4214933f198526e665a8ca50cde499a40ec147196a01147378975072e200c652866f01461f444a7881d270a175439a8ed703c6076c26085f529d20d2c4a086a31d1a49942b48f28903b39bc1fc832d028e548c738953f09a2078460d83d718d20d2c24991fd0ba63b5c2fa9401296220740384397828e32d44ba8c7f19da41640228cd919c21cf405186af072e314419c8ca50cde141c6ec8c1b1d56336467089b92012) (ReplayFast.packedGroup 6 0x1924a4c01b129149163a292448aa324c42a8556d8cea37629c3c955270d4bce49992f292ef028c4bb50959236425270bc9191c2d3fae48c8feaa0a7028c829509b80d6426a40ec0a31039416e48d905a9e9722bc7a55563864e558a8eec79f23b93f1e49f8fc6a88f21ac8e052fb8672511a164c67725f5020e164808294bb24cc52e4e6b92ae39aa9b6c70b26d9426649c90988f0b24e43c24251926e09426e9c9131ba53afe4828ebe9e071d6c781413d927204f28a3c3f3228d438e33d90e29c071c147014ad992762b62972c75525c94cbe4a0932ea5bf24dc96f5227922e489a973c94125cd42e649790b8a5370d2c94d507b84ca41ea7e8c75f1fa111de2058476964f246c59355438eaa55b2a32c6ff2a854eb61f69464875b24fc1d652418e0a4902975c34f27594b8e04792eaa4d3160c934528f8c424a3a8fbc93723ed3c4e3a78f128ecb26543b25259869a4b8a8bac1b924b1193e327917496c3139c5b0525b85e2496aabcc88d04961e92ab8c4a925fd54ee4318ed4aa5b52b463055078b2e21d2909d21318a153ce1b68ab7148953b66458c89190a32346408961225d533e9428231054a0a84190826e9de3179c778528584564a12a60c59f0f2537fe06b83c91bfd52e63a28a0aa92b08ac6c452d9aa122ce4417512f8cc6176c498873d225d0f7e45292fe80cb0f7c032512fa25e4b62a3cc90100220054955956900da16540c186a6a6f70bb403852d98bb61cf44f88d530a0e1f5ca49937b0ee221f496c40f58172065c07a54638fb23acaa15c33511f235841c554178e7a141c8d851058b46166c473508388ba069475d4b27a1062c9c87846959e021b248828d8b1ae21674a968694a36346c4306540b8a0e3e5a05dc2ef263a0e2405d80f4a7ff44bc2a8539d92624ad29b2cb0d12dd4b46187826ea577505c60c52298b4621ea909ccb519862a8460d505b8eaa416a8eec42510fe339a8d7c01328f1459690987a2a02f31ec6718745202d458e2838ca4908b0b9c174838e8323176c49885070cc6524c7d18ad5108e21140c850cd80da01bc2b886c729961a5280bcc3318ca4aec80b50ab80224772820ca39142d2f862838e5b066a282c5638a991b262f843084e5b8a0e0e2c1c480c90416396a805c1f7007d3ed68d78c28832336fc78881910c213bde64f888919493b46a058cd89d4332bc4448cb4900b023403686c70ad21a521cbcc7d194630d4648939d18cd051e0228397028e3b24364880110b23b520a3c397028e2014a4a88009c3b0b9c17684d4900b3874a5c814727de0e5c02288051d423b4467b92489da323f487d8fb49d430e5c02288ad0aee55c41d386a29c3b051c4004dcf8cca32c267bc499093650ec0098011002a48a25b4c905132d051e1cb8045112e265c4ce88fd1276051c77b94b9299d051e0228397112e265c47e899d16d2051c06292bd10052e268ce935696d301147508397112e0e9c4cb8905075e14f43ff893b121223f4051899d0fa253040a3851d105650e45c48b391b9e12aca6582e31c3a33dc5b493649c3b32cc6eec9ad1905373e44b832d1ae6238ca1d950728c63d5c00893c10b962a0457c8ac1160a14a496248c98bde1b3c48a83be872f0e5c02288c916a92c9e43686d31da9232602283971c3a42aa1cbc8c9008a53b48058397100652e448c9035119e4102464c7d1008a53b4750900b072e232466f921118ce53cc61a48c9808a53b480583971d42028c4648c2f193a3184a7583d5164d232602294ed20160e5c3e888c92896318ca798c3091930114a76900b072e1f4446494bf19de373a464c9ad008a53b480583971d4251443e888c9190a377462a48c9808a53b48058397100652e475088c1014651443e894032af23b4446888cf11923b5c8ce916321424ac48668c97246a329a866cddd19f231645e58b8b18ae307c2ed90cca2c7246c9c2823325a13b46a0183a71ae63b42866c5290e8a028c4f892331f3e2a146b18aa7248a1e9c4a78dad12ee09e40da84889bbb1d14051833f219a176c33289f12466358c553894f07aa377461250cd984e54ec64a500ba01626b48b14397872e53b43ff80451def17bc36286a322ce3bdc85a9035114a233c9ab5035932e267447e94ce9def1b142f794031dee233c4519356872f53b43ff93f9008a3a8405194510fa243341cb8c7118ee31f4a0f903518da31d44d68ac70a52458c6cb8a0f1416314c723839b12ed43363ff93f91d42028c3e88caf19b6339465e944b193e334c2ed89ad0a52141c8b192b718c62a9c56a89771c8e0e644a74397a9da1ffc9fc80451d42028ca2887d10d020e5c66b8cc116de2fdc8058cb32422319ca158ca30a0e176c19f8ac715321dd4306861123de3bbc16c819183221b021cbd4ed0ffe4fe40228ea1014651443e889ad22c60e5c6688cad197632748668c60a2c724ec6f593e7133651d42548f50872f26b4a7687ff27f2011475080a328a21f441cb8c89190a31546408c83219b20e4283833f22c90e5ea7687ff27f2011475094510fa20e5c67c908b18b2316c62f8c571d964acc2838acf0d5e2a1c76b85cb22c50e5e0228ea12af20cb43ff80a30fa20cfc1cb8c97194e32e4337894f20120f5c62193ff18190e5e0228ea12af20cb43ff80a30fa256042ed8397246651d456a90ccab0332543348dcf07ae)) (q (ReplayFast.packedGroup 6 0x1b1437f85ef0d461a9c46488e9100e24dcafa899713361eb40e180111d6923a649b88b3132d098649b82610eae229c7a589c911d23a7c2528f2c939324dc38987151e590986130889d126e1bfc4cb46cf922a48ea130c9370bde1bfc96f826112321d3c760891106b6272436789971162582c7b149c9926e17bc4888d6f0d4d098637f82610bde34640629167139221c275ac427126e3ad47c78257116249b275ac46b2071346637f92df126e17bc68c93f30d9e265c4588eb5255e05fcaa653f38dfe4b7c13089370bde1a8c353877902fe4fcc4cb88b12a9b3e3c81c53f3926e2454b078d0f0eb61eb4aa689a10b2e4fcab07c359005d346637f92df126e17bc3ac8d192c17565400a560992321d3c2888ec12c162442130c9370dfe376c13055eb926e1d64af542618dfe4b7c49b85ef0d8a3794351877902fe109cb0482612be215f400e88ff1ae258364d591ceac1324dcb04560b86b656dab04d5d70eb611aa7bcc1d71ef1581e3f687ef1849581612d8deca6274c4c2be92af00da4a9ab01c25b0f9111461a6943d08a20b842185601894e39e2affcf43078135b61aa8d6cabfb004400a803aabf7550497f548598e2521462955f9a2ce20b4afbd1670ef620c21cbc39719bd57d63898e3a81e72cf407955f397ea14a447a8fd897eb14a4498824707a6041c5fa92f2a41722ac90555f18a6e5762af7d5d709da576273dce7b173157b645588309f1f006c009853711663e3a130c75b06b2004ca2188b304c14b7e25192deabd722c429887c49d1f3a3c00955e985be0b1a032d12300c9579e2e185c70f8916262c48432abcb0c1c18187c6abc70c2418687c69f1b330c6288c691f1a306aa4eccb5293a330aaf0c2bb10ae20aa75ac1811d6a1de2aefc5c10b7a3c0a99fc2b708613ad699f8eb4abbb17ec2fe95b6abb7576471c8d7b0f8d56de01f80410f9534662988d18a67b005400995b69e7f311c19b8c5e80cb32d46528c51186e306c0328cd88e3b1c74a8842618f8e09840ff8f3f26791a6e36993591a761b5469182bb0d3557663e591890f89575e2e085bd0f8917163e385c50f9557562db8736aba74d6c2694ef79dee3272843d0871cfe20b27c5ccdf19ae33a495d873d1b8a3e2aae8c5d30dfa239419584c7233a1cd2ae7d01110e5573648489050582397aae5ccc11966335c6518c4f186a30642ed8064ab930bbc11d53cda33a4f3293ec90724fa1a9aae3c01b21910ace3bc82bd05664f3404355c5948a0f12ae1c04b05495706adf87930b2e01c26d2c3371b494e068ce93808fbb33046598ca30bb61f749ff55bf8f320bbc3c955bd8922266a4f6c9ed0ce1210e675884319b156ee18888309d433a8465649e596ce2ebc5f789e4ab732d7c5d38be713c956de020803d0cbd56d66278c67066e313c6338c1907930f2479e55ad99be335c39e95ac9d831d547604b37966e10c2ad9c8e711ba0c1c19755b19072312aad7c127254556b63eb8d92ab570c8c15155a990e61e4aab3d56718f5569e50c821ea55f1ab495786a6ab4b08bc3cb55a38daa34ec6fb95a1845e1e52acfcf650d5908f6176823c968f047c5a3451d8b42147234dc69b29c156762bb945d0d5521de036806b10ed566e3a8834d04561c32accc06b046634e28e3c34d250e4a241c5823301d601c27c9c79b018a1e5234dc69b085d27567948015254647b48e38f928b1347fc163450b926214ac2c44049809227542855597993e1f9461855958e2a564e252899aa72700e401a8037242d1e2e252878a9e973d2c1ad81811f391e2e0bf851901161c549c985790f153d2e45782c11e961d742bc8830ab2339fc471558f92ae257467651538ea2454aac6c33f225d27ce4f980daab170edcac4c3b92b0f0d5c0955585867e410478e4397872e3302767c2311d9d560e19288511136237aac0c3f7128d536e7938f8ca9af31e497f91e78932479aa4ececd18354e1e0088015270d524e07e8aa722014f5e008801500262be29c3c0131609456e3a88851287142be2dd83a69c0b10f44ab833901ae3b348ad837112d21aec35e8815059e0ab485746958d2a381295ec851112e265c4ce882911fa52ac95e447588ea52729b4c0d90c1d211e423821b1b21486e3a4921a9bb319bc6ec4fa38fae3e8a973d2a327ad4ae63eb92b89bff0cdc6ff43e588ba0f923efc7d7292519c63ef8670a57f214ca6b529b81464afa907c5dd270d477646091dc9e0724fc78151339272483a862c35725cd3f4e229929a9d1743147e94e6f914e39bc3ab92711c7a24e44cb87191e5a0c2c41894390b2e38e497687ce9ba7245c8998e8926d135a64898dd31d16362a3f4c9351ad106463f48190a43724d490d441592ae10523b6c0a30ed94ffe49893fe872f24c41cb4eed926a3bb291ac0a324693e8e4988fa28efb4fdc3be4401923a10022c5c6630b154f5e79493d6a65724ec99544b58fb212d2066c917019947ce05191f2972b496c5ca428d81320a32a50c93129414f7624693dc863b0d3418e5249a4924ff2a47c5ed291d3ce62f68f38a77725049dd4927927a249a804c933201134de4118d36a64324e499043e580d60f928fdc34d23f52b4e4898ad2875f1c4c1d74cf799ee4fba7a9c9311ea5524e49894929e7724cc79d528192624a0274ec6d529b534d60378e9c8ce324cc69a40658ce2) (ReplayFast.packedGroup 6 0x5400990ab228619940c187d5121e4b9c8334d3b958a1bfc1df899b0d92519478088b9002a48ec74e89011c0e50fc9574695958a519437f95f51ee6004400a8013003a26bc7a88d3b28f21a52780c6ff077e266c36494650b821a8c9f48901083e3c02562c6ff077e266c36492c3038650344808d71158941ce37f9465077e0c4c4cd50178dfe4f9c47496170146020cb0c961b12ca26ac4d6961d202e500c6468c6b18aa320c6428745067e19942ed9233154e2b5464087e10a5255dc94050178dfe23a4b0d896513565874b0c90730106051c9f396170146023c6328cb1197e4fbc67b8665133a21f418383112c4a589c80b906707f20f5c26b81e3182d589e67887e31b7630cab12cc4d0796587e82a9066ac3b3374a0187aeac371bfc474961927ce585c041961b2c3a587c452940328ca319c9089623992258861e892a11945587e37f8b5519d1587666f8cdd114a5192b0dd6190dfe4f9c4749617011e020c46089af16aa32449d48cf718ce48443ed899d060e419c1e183d709ae078c60c56198dfe585c04184a3133626744838909077e2294186842b27de4d6c36386a30b223b5ab0bce1106263d821dfc90711fa1bfc36483beac2b23f44828f92ac270f546f9561183ae3eaa7dbc7d120cd1c5649d87151f6d583e452902eac1737c47ab52a989da14da0c1c011255e4aa400881830af9570639f8812aad328e431e48e190ce23829abc74f0ff21f1299ec25704a13bc62fa81c7038627545ec4d8780224cf267fc577120a241ca58883119fe005c162450b867e1e742858ef126ae26d4125847b02160e92443c8871b0d07fe0ff8266aa9b091c142551d8146339467487db0f49544e19683f91b764a1413754df98b60f2c62154d998ca0f2c6264a07936a26ec4eb8a07055210e40b68416a93f0384a48c91b29214d2e47f875b173135260bc934a9a771244227899b1a9223f4484918d1a763982a3bc2e1058d513e11883fd0711361e1258564928b24dc1d6825d27e625146c353f384ba37b29c1ce3123292d0601c803516822e7a9abc9e3136a042c048532da782004400a801325fe42ac8a185db1f4a2bea989c7f30fea30928ddc7f5237535be6b78cd50fda3282966c74f259935be3f38d6ea6130f4464452f58f761a9a96fcd39045e01c267dc3d119f549e63a79350a4ef450c6e6913aa4db00d47cd49478786251c851524989a2135c9ad938505e2067c236502f927640ba8d6cc6b156e30f281cc9c9206b32747fcc7ed19a13fce19f89351f3d3e9639f8ab6878b10d41e24f8f99423b2c66a42c992fa0b244bc4f63a0aa32743f98cdc9e5b0cac46f4ec1854a0f0c6f8414f89aa053c26849d593aa1ab275acbc723262f0a6cac91d1b29392671c91ab0f9d0886110829f05420c9c2014de5a4b64cb2690ccd71c96337a687ccc11832313c63383e31ff133fe046857725511926a818649180129a6117829c93ab16f427692ae934354340e189a0830701b42b68085030523261159278903333a4626843d18f51eb63d68c7684c3098440c48078eb61f1a213cce50e7e335a1d7c73b1a1e4fe2079cc4d0fce311a062c499115e2672041c6ff01e603142f788c9112e26744cb890511fa0ebc4038147219a40d404186c51bca5364a27842691931bfc46480f30bde4fbc3628de51a421a8c67b8571249226742eb8909115e1cd4a619308884f2144a3b8426900f57849c146a1994633047248cd6884f1e5459c882a85673bc453c415393aa24ec8f640f38dfe031435080f30bde1b143518de528060acc0a381528567500c36289d30bde1a8c6f28491249605fc4ce899b2a3a109c45188fd2ad2004c534806f058e2eb48a540f38dfe1b1435089d31bca17bc35188c9018a55ec07987bb05664ea475a89ab1942305cab68c4c8d4317bc37f86c50d46379446480c527de3b0435085d50ba6051c2be8fa509ea40d445288cb2612109c39981c30cc219f44cd88fd12761e4c9bc87af098b27248334153898a228c67f930926ae201c2ea88d302e6126c03884d508b6054a262c5ef0d8a1a8c81a899d2ba23e92159c91d25ea164ca898cff1f4a4e144cb85b51d76131439a40f38bde1b143518de509220604925899d2a26266c2e088fd1172189c31782b3060e19f4215844901e51a866f2817f0bde1b143518ec10baa174c2be842709461a82760cde50d8a527c39a867d24ed3ad66518c4f1d3f55b460c4e9b865208b4152470f809a055a0a9c1b70bde1a9c4ce899b114623f4984880714d2189c0b9914b02a61c3a114c75504521e524e4c7d50fc2326a40bc329054a0bbc47042bd86b2004c15e944308551eb6624843d19bd1c3e269952109ad0b267ed91ac818b0b24062870f0e250b26062870f126e17bca6f8de5059202fc0e085350a66361c020931328863fca130c8f1102d031606288a7126e09844cb4713914e3dc2130c0c5114e1d5c3898715139209842bc85370b5e38e493842618eae57b41859270818b24dc2f786ff018a098448c8f730d8a2324351874f2bae3e943c988772b81098606286ff04c224dc2f786c50d46459c3d6899a9adf1fcc64d47ad8bde1a8c74d87ad11fe575a68ccce90fce335a403d47925e91eb62f786a71d36070c47f95da818b1b143d680c5126e246437f82611d36266a062c78701891eb637f89371bb6))) (q (q (ReplayFast.packedGroup 6 0x22b437f8d8528ba4e0435695371585142e00a91ae83074a8c794927681271fec8fc40218dfe024c0108183262a3d821a1c9652af9060e04986ff004257d40a383430ef2060c9e2850a8687060c981850a8307024c37f80212bea051c0c183430ef3228cae8899c86871bfc0c18deb01260084afa88050a1625944d593a918ca1de41e183cb07aa0f5c6268c33182e4e14a9f8343064e46723bcc08319621994b0f446b820e0e843d0863c8687023437f8343132e0e9c97a8eba8307024c37f80210a16060c49d947526210d0e2dd85c1011a1bfc9f494810e69060e85a93108043405c37f80210bea24e47088ef11b0d00862858093202e008465e8afb0e2a318c34a87eb0936076c6b989371172060c1e183d509ae0cb4618418395f61a543f5893719b6020c65786650146060c6f98c3083072bec3f589371ae622e40ed849b18f21c54631833f010632bc1968e752c22554c6258c15020e151464f40218106405c74e840d0686008465393c11976321424d957b03b6060c2358c292536325a235d3c103b6126c1968e752c22310c170cc0d2ada325a0c1cc5b29be0f5473a8c288043024c37f8343028e405c74e840d0a162594a28808305c2241c0c18f011606126c0ed8d7308d61de453f86650042419c3f08c568043199405190671be21f8c3f08c250e8a176c6b9887d03b6126c196961109aa135c21a83f9256248cc5058a1514022a645228ae300421eb46048c3f17ae38123d6cc051b4a30ea3bcd0170126020c37f850b1d3a10341a1814705c2241c0c189651e022c0c0ed849b18c2254c80b8e9d081a0d0c630846b0cca024c04186ff0a16051c1708907030625947808b03093651440518b5527f23b9c3a58bd918ee318419f8271065a1de4a899611149a31243d68c131406035c9038aa1020e04fc2c6854500912d5663b833f0bb6076c24d80a3141629145aa8bd9985e2e2694d8c9c96ab0cb4b0884d509ae304c21a83f91b4a3122235d0170126020c37f850b1d3a10341a1814705c2241c0c189651e022c0c0ed849b18b232b45aa846b20ce0f0c1ea84d7065a309a5aac0830fc23252581c0830dfe10340a382e1121224144b287af18d6320c62a8665067e1bdc1e18cf51a5e4c9ca764ac58d9646741178d3894ff0f0c26b88d306562e224a9c3c307aa135c1968c2e8ef3318419695132c2231243d68da51825060e37f80150026060a235c66919290b864b29451132e0b8443e88b90bb619943bc87eb1e52004c7ab91ed2bfa40041e183d508d51de605187af18d631543a2833f14f22b5437b894b1ea6320237bc45120cd11ae6f1913a88a31f84640440d8dfe37ac38a8f50868724dc37f899b0a162594562899685c34e1c3f58c828127405c37f8d3b0f82024c2fa89391c223d846c38d7b284a17045ec867b2b3d024e69d850b12ca405c37f809315f63a746468491133a228cabe40938106142c80b86ff16aa26ac74e809306861244925899b133a241c451840d196232fc8c6844b08560b8416f961509a233c41e18db08687405c28580831d3a024c5aa89530dfe1f044b293110f5e320c64285d328ea228c3a285db0cca23f44838a7f154e0d0c206806f1eb232246f883c327ea33d2206c6ff1a910d0ea3a890711fa020c64186650bb6228c2e986ff0f823154051846b1532282c19b8343068230f437b80890ef2060420686c708a23d640708c89157b4de46f846f796962e4c0418c830b4e261434084db13761bda235c8a328ea174c37f87c108d62af43bc8cf5233a37c47ac8c8894ff51d43a288a30ba61bfc3e08c550106320c4a980a31c6236fc53c8337187a2af453f8c8910723b2c6404abda8ea241c47e808319061bfc23587790302103435786c71ac21142235c8a328ea174c0418c830dfe2c0c23593cd0d5e3d64640860d0a0e322253fc9070dfe08ac7ac9615233a29fc43946f799022af437b409396aa34ec37f80831eae4f049c381530022004c7a886650922492c4cd858911fa05e404991430796400683387e127ad024e224809328ee10aa74ec9ad0a151f0649d87c096ab34ec37f89372bea266c00a8011002612448494afb802a00440098afa8def043c94081b50ded1f76657866519791a564d68c8c8a17405c37f850b0bea24e47088f611de2361c6bd85c1284a4c545ec86ad0cf612847b2450b8d2a339480b86ff16aa337c74e814728a2142c04687dd28ea228c49d899d2ba212aa3eec6ff18fa1d140418ce927de21fc6f58c67067e1f72285c6951d3a31f4a28901701062d546728cdf0e8a32cc66085db24222edc5b78bf7014626148e781ab0e2a319c19f8a7914a62a9c56a8f011182588464889b11ae62c7c43e850b0fc2328a780d57b27dd3a7634a901701062d5466f92111a76473c7808e9c9f1737c466b4f5990ce585417388e29e0351d449d8c670dfe228c4ce84912c453a7680b8d3b239e1bfc04193ef0922492c4cd899d1eb2241447e89070b8216ec35190010d5e1b1c8ce935b231a10ac15b82e105be547cb0a809309aa13e4a2081e31f1535268ce86a31a921a9a69dc6ff094a05fcaca927d120e1b1c3534b558dfe24dcafa899713362b1644e8cf68d2b405c37f94650d920efc4cd8ac51af61a545ec950b0b824a8a34acac5077e405c37f80830d2a34ec5aa925114f64e3c7ab93872782) (ReplayFast.packedGroup 6 0x361c177872311cd3b6e00e93c127ae1fcc6e88015002600449518f29134e007e8fe9241003e2ff48f6867b15de2ab61eb9066803b374400a801300224a8c7948aad23fa007c8f68edb003a3c248a183cb20ce49d600980150022010479487d10fce1f6c8558f570e9e24dc3e54f098026004400a801d151e583276dcaad23fa4a8c794801f23da374400a8013002200ec1968edb0ffa1ffc7ab8ac124ea450c1fc829b25ce3c2457752e787f2078ca9f838302ad49d676d87d1155a47f49518f29003e47b46e88dd49db70cb455691fd1e52004c00a8011008200ec15183f907fe450c57793d72ada3d5c44e87c8955b4f5c93a8f570fc23b6c556890311fa374400a80130022419c4d183c325ce033457f5275955a23f447f8013002a00440208f290f961ff493a4edb802a004ca384aad80260054008945d1db6514455642f98ffa0be276dcdd100260054008804100763ca42f186eb1692269c4d1850b15fe1ff4196913521d6491c3e58e9707fe2bec558873b23da3b6c577545da7ae3d5ca288be50bc61bac9c58afb088a515aa28c015002600444d389a30a1634f457f49e18672178c0b48101019647844f08a4ca87f08647a25435892e0eda1e2c33711f646c452784f90f2e082c1e2897aa84b218c00a873b0e8a1e4c57d8e7d03e1503612383c7066e041caf98f2717214fd6305836ea7d303b40ef8158a7cf45e436c82f112f13c1648a86d90c5537463308013002a004402092a327ae3c14337867517fa2c145779241169237427bac7211ee92ef65de893d0f954f2e4d68aff278b218c4bc538f9d0620a29c0c06b05764c6a5a4c8fd0022005400980411e52269c4d489a30a163d4457f93811ba61114582914315f62d2443e88891eae24f449f87c9278247b43e886651ba92d264d3850b0026005400889a315fe374c4d48f51270223f469e8be5160a17744909143248e2ac419c909f088a2bec6b48ac10e7e285458d93871602250449f93c11eae19943758df1131a11c45a453879f164f5a9c0c015002600444d389a30a16377c57f45e58bca1d2c53c5373834e1b9299fc5990b3e1cd298bc67d22614c561a593269f873f0c63e833f18cd4c3e08e81191d1e00f2981c93d0ca60724aec50cd86960d3c06081ad21994bd698787caa5cb23e41f1836ca18b0eb4299825d0ff624f43a785c527e64314adb835516224b94ad752c398d626bc4d68c7b1ba631f295ec909120a0fe4993521f9212241c48d80f1243d4abe22f886320554aae0d081e4923f398c31544e7a4b6069c3ae879b0b3e139c48f8070a4fb17c448c85110c5e496c3cd52778fde419a898c919226148c61fc9554a40f2f8c0108bfaa24731a40108c5c9cf70aac20840b7973202dc73d51218eb213949184fefa246008423c4d3b8a6e41bc047920688f33fbc69d8ca688ef448423b8478a117422c633506ba0d633b2925ccc5199a20e46644e2b9c5632da921d1d50c2248be651850719ad481e44f93ca9fdf34ec7f74dab8dd6178c6d551cf99221acc6414e77abca39da8d7c7050e5d458e12c8ad8a1ab47fc921842ca19b072432a509386b24cfa839d41d00e140fe6348ce1286a091c5c85017846601c2800c1f7216d149e29185271a253eae4a08901120643541de83bb0e0e4dca7c5c3cb1eb31fb491a445792f625e422b8e889e9748bc3a5884c9e031d3453c4ef18a2a14dc30f91869dcf13b42bed5d70af93b267b395ba9d3b0a8c1508327047538963a78e45075a12546bd4e05921a243c27b4de3aac601c2022c021008935ce22f84d29a93117c48b89809a7717742ed8cb69a63096c19082a299ff4e144948070826300640984bd18932135a5dac9790b3a1ce25aac5bb0b8e1cda595d1db1607374c34e4af98bba333a561c6dd21e129fe08c93ab035a12da4e1c659023a361a4a9c34d07164a24078881f85de01c23d6c205121a3894415859710611e8645688a70a711e2e3a8885d0f3608cc11593010b2a01c23bcc91522f225e40d18df68e2b1d3c81f46ff88e2078c7d5440d8fce419a1dfc6c917a109b664286651905020e65a916319b1008601086ff0106023c456877919fe265a041c6ff00421c4c04183bf0f5a103438a87a1018a207c13688972a36265c6b98491120a00548f692ff0022004c7ab93c1270e051c95e8957067e2b048978af884db1bfc1df80c50e2a1c4c3d68083196232fc66e8c650a1633dc332878b0fd6076c48288fd120e2424a6590cd099238741369615189a402466a47a18042103438a86ff0e261eb404183bf0f5e4fbc44b8997074e24143d08147257a254c4d68c8518d6320c62a8c891902255cac64953a422324463383d11f151e8644b86ff0f41207e674943b2a351c5637f893b1e5e1c544cb88970a15201642b8bb511bd1e86af09380881b1bfc01087130f5a020c1df88c10f4226bc20689ab27de33dc9d4921118ce03144cd87db239e241447e8907121243341368dd5189d132617582f109a909b637f94cb03b603143898083270a1354269832705ce0b7c17584c907f609b469887b101ea0732206cf2f08191eb637f85f512723844b0b8b2a8f430efc7a58d3b2c190efe37f94650d923b241df907313361e843d680110a1626bc7a8844512024aac866881f03e91eb6364946525865524a0647a193864c5c4bf47798aee)) (q (ReplayFast.packedGroup 6 0x245c22f8a7ca23f228444f8008a21f19fc39950c3a1da197a859c1c9133542ae33b86548c63362c26946298c52240431850898eae227c49b8713178a16fc94e937f1af93fee3ab91d89f23134c26b903d2a413d5e16f833089d713ac00d806f0b424c027a8c3f122813ca68d789f90e0a1b6c09391e8828b19dc4fc87050e6606ec0a24f238d6e25ba784c10724563c9c7f24edba5561cba741c66d20cd38860fb82669beb19d48334de981de373633e8f049b0f430c6b282749ae7084c003802906d6063c8594bfd92ba258c6498021190d2fb601a803717222e2a5f2c3fb1ae52ef61ff8df4946728cc4db8b4982d20aba582c5e327fd2c060048aff8e1247d2577c5dd0dd63e42560c4571bee1b7c22c897c8ae71bac2b94ab18ea2216476a87931543167c5694a8f8952002253ec97d0dbe42a227ac82d1a66238c27a85d30af529c6a4c89990b8e266a45dc5a10c4d1fa62838c088e3b03c4691450b869a11549af9292863b0d3422a902b12fa36bc6fb886f0336526c115831c89ff42dc27787ca80831c14b0b403b922a4f9a008c4652055002600891fd02a6002489d8dd127ae004e3fb90668023002489d8dd10026005400889851692268c4d48aff1ea22a3c8a183e1007613fc93b8ac08077269c2858b4900763d5c0098015002201043ab88952a2113fe01d8f570e9e004c00a801100821c743fc88ba888f1fbc7be42db86de0dac0c782db088d00ee1e28f51007626a48fe43c5801244ec3f18dd1002a004c00883c515fe2a3c8a1841d87c2419a1e2c03b28d509d605183d5048e3b7a0a9c00922764a8c00a80131e5200441f381531ea1060e4bc8ac312f505764af91768077002489d87e31ba24a8c00a80131e52004401d8f5120ce054e1e183d5286a2c0201dc00922763744018c3e720cd00766df910f14f100260098015002200747a88009160a00c485589ad135e2bfc36c803b0a1500c600e8f5128d2004c00a8011003a3d448448015002600440048b0526ce450c00e8f5107ba37441e2402b8fda419a004cbbd23fa00845f2801d1ea2374400a80131e52004400486af0d662bfc4d780310a16450c1ee803b158200ac0a98bed2482057447f82512c15057600a801300222b0405181f112f22bec99688330e7e2b1c76593d68077244c9e5402b803a00c49c39142801300747a880150022004c5de91fd0012054c5588b0104e224ec0c1843700560f749518f291b9a18046e8803b135a26bc57f850b17da49049e0911f1542032457783f7247a0572004cbbd23fa00845f285dd003a3d446e88013002a00441e880091562258c4d689af15fe142c6e9914304ea2b041e2d0670fda4f5a13ac9ad15fe028c489886327961ffc36e83c50e762b4a004c01d177a47f400a801300220024015914300633d4400a8013002200c2004c01d1ea2005400980110012450c018c9ad135e2bfc6e9850a801300747a88bbd23fa00845f28013002a0044004895512be107457f4009803a3d44a34801d1ea20f445de91fd1ba2004c00a801100823ca40048f57126e419c3e892750f96142c47f924680132ef48fe801d1ea213fc0108be504ea374400a8013002229c40188009083b2bec844802110a6225c3f4899914fa23fc4158829083a15ec2ca897e94fb225c01088530fd22664741897b083a4ce23f4c90511fa4e3a004c3d10bba028c3a28a1511f6285c8d88ab514b63724346916f0bc2419c804855f09ba09243f0800889ff2ef48fe801d1ea2374400a801300221b9c5fe8aff135e142c7b98dd31eae450c5f68edb0dce004c00a801117fa2bfc00e8f51135e142c5de91fd1ba6450c5f6839300560f747b98f5700422f942ee82750146374453e8a7100622ac42558963086e38444ce8de906da4f0444b836b21fe034437486ed15f61fa43a28a61156e104454c81eb059e0aac27f4bed977a47f400a8013002200ac00e8f5107ba3dcc7ab802117ca177401d8f291602054c49d8ab1132e258c21b8de907b60dac577820b07ee0a84468829a84eb2ef48fe8275278216262388e1084eb11c45de91fd004200741388015002600445fe8aff1b0e09d4afd893b030509d68a18015002600442c48e2104ea06140cd8bec9b0f004c00a801117fa2bfc2388d8715622ef48fe801d1ea20f746e88f091eae419c93a904f0a153c265de91fd02a600540098011003a3d446e889af0a163b6e923891320122b026f4c3dd014637445228a0b0e8a1cf44d7906715f642ac28587d112263a2ca124d87977a47f400a8013002200ac00e8f5107ba2ff457f802117ca178c23880a325463ca4aa08963086e24ec1db83c107ee240c0178aef160a2a841ed89af0d5e29144bc89990a1607c45058863113a4fe25fec01d2a31162600a80130022450c92c8589030a01ac2298ffa977b00744d48f50803f08c4a87401d9ba24a8c00a80131e52004400e93c127ae2ef47ab87e1003e00749e093d7177a3d5c3f082711ba2005400980111b0e2ff433d8aef1692419cab683d703062c026c3cb49003a4f044c28bbd1eae3b6c28593d704e2361c33d872515de55b48a181831ce23c8c73a4d87977a3d5c9eb80150026004401d92a31bd22bbcab69143151e515a5decedb0a160cb400e93c100260054008804100764a8c79487fd226a24f45de871d053e0fe4485874f0476) (q (ReplayFast.packedGroup 6 0xfdc1b94e9d84ba1ff419683f31d3a125438e804b26663de292cc3dd20cd42de00d875b216d49362e287cb216e520cae3489b9132226c004514fa5d2453a91ec915248d48de19c914c8e2b463438a5229869a10c2910cd651e7547f63578fb8a3eb0cfc906909ca3d320ac2e0882ea09b22a482651b7905620c42cb857aa31b17e42fb8084a293072c004514381da069c3154d1b9a361972443c933110d4406218842b038612ba867cfdb12f5433625284a300111c6638c8008a0e710b48c6819b00e1039e073808487930cdc1e446678cce46dc8804de78bf6379a6bfc2c31afd3ebe3a390ce878b126c24c83c49e67241c9284eab89824f1a754cc170cda32fa398c7070e613a6e3ac85331c9b539c38193d52606539a698d30b276506b677c86611a6206b4a7a4e05923a1e543c982330a2601c26bec91d01e21b6c31541ad927a1d3c48e87151a7e06b2698c5ed29e92d3e744872f244e25e4584c59d10e9283674487389157579caec405f8ff6017a0d6d0cd035902f6480890f017902063ab808f1152020243dd1d50d663932430c8fd12120e22214c48f08550a5645488ab00110a4e2478008810f01b4035845d01d6468c43d407f87f2117c48b807f0852283442f8d2310c2077458480eb1efe0e1ca2f834d06a2021426c84d306420a54149924d010d10a622f83f9065a381c73881a10851283603f845f20a2168c4a981a523463f6a4a9c071064e54fa03fc91708be0fe44a983511bc20e2407282ef00fe01c24a9c3f912a64c74744905092a700bc9db90508f87306c1eb8c68835b24f4487834f035a196a2fec5fd0bf602123d9cc650aff0f5c60b41d383963eba043c757001257bc910405f8e9e4c9a017c3f9005e00fc2d085970b3a168c2bf805f08be50648c88223010a1d642f884f7009614c40438d310012076c75484d2810f2474043405f805e00fc2d085a30afe3d7c1fc81d300be095c1118d950e3a21c4025829b097e551a38ec7fd065a0a722bfc91d01d217cc317405f83a600bc01f85a11ebe24741fc80850be235f407783830096017c3fe9236872324fc9ef939483a700bc01f85a10b2e24741fc838b283203a411180850eb217c427b81d3010f1ee44884085810a021a0e9c02f123a17c401f85a11ebe0fe48c885970eb213dc0258d310a620024a91805e811328340e8405f90e235049fe403f87f242449c29072805f0fe44868909069e0d4401795b703a600fc02f85110b42486467f80ef06f2254a02fc03f005e074c487891d07f23d7c438832d00be168c31780ef06f2570a02fc03f005e074c7af887124320fe467f807101de012c74d403f805e074c4848351069e2434adb83f91bbe00fc7af8fdb00fe21d467f82ef01de017a03fc5a320a1017e3d98874807f0fe428885a11fb621d467f82ef01de254a017c3f90ffa1fec01785a1007e017c7ed8cff01de4a3c828405f8e3a017a01fc7fb0b42145c3fe8871072201fc02f87b701de012cab1402f8ff61ff41a8834f1212243c486891d005e01bc2cb85a30c5e03bc1bc804b20a221c401f8e05297a021e0448087001100fe3fd87fd10e20fe43de87b505360c8483a402f8ff61ff41a8834b069a0d3c1fc9385007e21c47ed8875005e33fc19380ef0096558c3de87b71c0a1f0c5a783bf0afd2d3e5ae84d08f872424487890d004215fc8388996807f1ff41a8834f1212017c07880ef1a4601c4025956304b61ef401f8e050aea00243f593fc83a7017c1bc834f121203c469180ef01d21d5c1fc95b712a6074c3e149538b421f0e03887b380962d3a0e9c9090eae482c487806f0b2e41d427b87c300960a8202fc757123a1ecc4a98d7d1212482c02f932903a535f648e83f90716452492d8ba98b4218ba4a9c91d120e243c2f985f12a1e088cadb41d387f24c74a3d914910f6225483a405f8f660fe498e8757123a2164691805f10be3a646f083871d76517c4a9890f06a200bc59c862f09ca57dc3e588a9051246240e981a90386133a3d9ce851afa1fec3fe83f9263a1d5c48e922910f62ea42d088a90f6618bc0048d3f121e17c4a878223010935f63fd87fd07f24c743ab891d011e22ac12d8d7d245221ec2d0862f120e17c42f693509afb4c743ab891d00be217c74c8de11d76243c3e791ab0c5d2ea63fd87fd07f24c743ab891d245221ec83a85a12a1e18bc11189070be617c45d44b0980da43c4755499f9e66104217cc757133e4ff48ed88950ffa0cb494c901911ca214473f88570ba607848a182f90f8e24f429b801b09da35f48f4800906162ef473a804b16120a7a8f4c08b23b20b128a1c99f27fa476c44a8ca50ffa4a644288cd90fda39fc0f0832d11ca174c42b901922de096c00491d91ece47a422e925b034646a48a188fd120e24f4afb8cc30c5e47b66d88cb4a28722543fe92991cfe095c42b832d2032078447285d304b600248ec8f670eae1f148a18d7ca3d30cb4a91953f235237d460d51438eae4bb4aee9142a3b34d6c24784d4a2874ba4976499f8eae267c44a87fd10a620ac41488dd100a164474481f112fe23f49ac8f671ff5267e34e9143133e33ac6b491a91d0a33643f38cb522ef48d4652499f888a240c47e8e850eae09741f986451fce124c24a800927a64a744cf85350b7a16dc41489711dad45be49f825d0ffa3fea8a1d3fd2277) (ReplayFast.packedGroup 6 0x319ca91cf2f25d154861e583d511da021c61a55178dda04347e455139966255465453f7ab6a32ca9c4c19f032a35fa8d0c1e123414d0664385dd190545d69fb952d2a2e18ec758810718112c0679784a916010f3e1e78c0718460f4c62a514f8456082269fcd3f20ae0212863d389195922de4a088b717aa021282cd19d229d05de0bb80849da7563c82c8c7c9bc300849fe485f8a323b4c6c2469b8042216442893fc86b70d641ad42df85be378462642df866a0ce419b8c7b18ca02fe24592611616113c9ee84d109a640f47ab82df00e2431c47f88fd1c3e2f5405f8085058e45d442f869b0d3d431e2278e612a2225ea6f0d3411bc2319419a8917275a117c8634de1866a0cfc19b8c7b189a113c48b8de1218f414481590c707114d0619a93fd0042544ca908c65067e0cdcabf8c4d1a3a1124269842b03b645d49a080b91d7554869fe9513066a24ec1dc899906224ba2a8fd46d20cd546649d83b906064ba2a89c4970922319419f8c7aaa23168c26984d103420bac038550f88be01fc8154f9ba0a2168c8154203920a24341de82032521198e07593ac873700bc04940af91ee198c29489310bba2a9c56a810f1b4e18f42a887a70dda02bc1cd82ff1f353eae08f8faaaa171ccc39c87090bad4c166748955260a0084665543f81de51323ecc3370e7a0f1c3ec943ea32f091c1e387d9232d53b6347868d0316137469554e792fa1b8c85454cb866e086450595c4a23b0cdc10c911ca7571244269411982324eaa2e2d5db0b8a579c1d993baa97b072caed54b9a23e1f22a4ac5331f4d4d560d182ed070611a2836d06d292a339291fc431166e0b1a22cd3551d3221bc91f42d186a612843e089990b8e543445c932b061a0b442198459017e0612a52c7051ec13b6e5aa85bb1db5526e0de9324a92f1c5c4518f60a92b257c6665493915a22bc00454819fbe14d478144b989721ccaa3cc1c70cad4d4e2b09352a8eb0ce450b52158a524854758472b8e5638caa38c6dd1b1551ae6bc84d8a8d311cc8fa50df8486437aa32d1ab0b912fd647c88f50bc632646158c0f18ba2fd4663545d98b6178c62e54579986178c6675451a7f24dd453c44f585c60ba427a46259ca61b643128f04a84b11fc91553d7811a022c45f53d1a4a24f2e9e3960f151d031e0638084a78f28849e0d119133544ae8958c46a77f26640e58996969b126c26a420583362d342168205058d4ede63b8c6d1d4e31ba090cc7f0672314201ec12100794dd69ba8c7912c6332257ccaf91969449e23f9496971b30e462f8b8d183d2a865508ed48a170c4418188de832f0d3422a9127086202e40cb850aa767266c9cac49b00114d662d182ef1cfe21cc43c4fb5840e3ed461b89a3134e4d627dacfb515fa308c84682070786125c9c78c33135630d422f933909a14e3eb0792e89f6b081c7da8c23135a26bc9accc351ba630ca7dac2070786078c7da8c371346269c61a8c331c664cb44318d489f6b081c0f1894b129a0f0c0519359183e3ed461989ab186a117c828902b09b24e1e1758e889f6b078c5e89119270e126c00485d311461cd47da88e324b613627dac4bf1f694e1e0f18bd1223230940108c2b1ba630d44aa84d309ae546c4ce93b9089230c443e88d3185e30843a281b1067e2c1433d8c2897a30c945e84fb5804230ac6e98c3512aa078c26984d90932126c248832b001230842e9870911460cfc39a8f73132e3d84357930b185e309447e89091d76420c7da8c27282e3dfc0648c2d0b3e183ca528a99297230c2957d2af07ca381a969cc31107230b2839c5a324b641ca719ce331d11081e60e83e317fe428c0f190a10786028c4a59359186e268c4d38c35186644f496980090ba6081c2458c21067238cc74493870e6938ce2308e32a70f377c6138d69185a174c37e85c71856511c7448c2526fe20cc4298d8d18614dfe4bf84bf2829081e1e190a1214630741f18bff26b230dc4d38c3303c644f44d18c3525a600242e9894d0146134c318844f08c21b7443491cd18421cd433d867d184a1b9c2df85c71852309c7da820725b630c49c58c2f127e1fe461689790e7e240c55d949307754b4e0f184950c621b742ea88690e6a4b4c4bc513d864a44f29afcd9306d218429acc1e326a3125c99c84d6a5d324ec6f587eb25d14ce649d84971bd61fac4cc8709060e0022996c1e307f6245c22f8e7109b20f941958e071d123522994c74914f207bc3d347e98fd2302a97ad2f50f894c0e3ca87970ea639f44c0477f87fa1dfa976c20125a14aae70992aaa19f119c86752e98e1200227d8d1331e5e3ec400452e780361d54a4a52ab9536416a795c74f1e550d461a7835101091e2e955846508ce37dc18ece8912f1002e18e8859244e36bc00581a70f154aae815897d24eb21bc74440e581ca021288cc7092231496626984d9060a0cc288cc70b00110d6e1ad80849c7f14dc8378e3e9fcf170c0e480089d3b55a450b48179d3a446492c811707ee306c1e18cd90543329433a802a822f09743fe8fe70cba071c8de93d127561d6c3e48125022e41bc025881704760a8292cce9d223209743fe83ef277e4e548de93ab022e2cac02591349d3b09743fe87591d3a0fbc1a591bd27293a763fe893f04ba1d643e58533198632943e3911f003633646288e9d192619a43f6925886e7))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f9e6358c7f18ee1fac1ef8d4b132e1c241e243df91460f7a9f0c1e317794ede4d18c7c9f570fd47d55375a3ee4dd29b8c9ad18d54afe62988fd284a17fa8dec90311fe097440883f323794ad60e3812a9e3f1cfc72d4e238c223c7c09f4d7ba62a52449428aad8ea602123e9d4e726e2489a2ffc5ff0fa6244c63a891518de245c55683932aa52ab661d94a318a517fe3e9891318ea245448b890311fa536c63d85ff25d244649ba93e1133635ec4cb45ffa9b631ec6378c3b23ee010463b8c71155a458c2ff8c20955b199461d900918a51f4e95f94db18f635a463a92b523ee31dc3e9804118e21264045808f27ce2ab46299339127640bc8c48be5180a19b4711872112fa132cac494349c47388c98fcb7920cd2f960f183f509ad2ab695f92b523ee31dc0208c711262008463985e329b631ec6b48c750fa6126463c88350e7e2bfc5568c0503c62f949db8c3b06424c7a9f3d2bf1ad231d495a91f718ee01046388931004231cc2f194db18f61f4c24c8c79106a1cfc6f5899d18a60c1ca0093b795fe078c5f284d718760ffc98fd11d18414ad695f8d6929b631ec974911918a64dd49f092b518e238446bd8f60a56b31e463b94db18f621fc4998d6918ea20d40108c730bc62ab4602931f0cfa31b495a8c6ea63f078c6b48c750e661abc36c8cef276d35ee63b8c750fa6023462980211af616ec4c8931f18e24f9c0d89401980a2ab63368aaca7cf31cc2f18c7518f220d43308aad180a078c33e87350d5e4eda556cc7518ee1f4c556531f98a64c7c330867b155a301298fc1b10caa4c7c32b53e1a6ea31dc88c83c5133a536c45c5375a23224dc71d87eb25fd4afe95f92c318da31aca768c6b18760f740208e110e0a4f447b992ad18ee27e43f0923518dd4afe63593750db245e49f3897925863f3c23481a3257e218c9a1867d27c14dd69618c6d18e219a46358c3b07ba427c49b937514e226bc63d93c71ee6289444e870b184238e493b92cd18e94dd649b9601223238ecab8899aa13f31bc6368c771e4b1f8491a4aff9e4a2bfc82cd45526e93c9663e8ed300422ee257fcf2518fe2bfcabd4f25a5ee2bfe792844511fe240457f8c7f213e1b24a00897f1b1611842b890592a124bfa57fc44511fa202457f4f259012214cac2844511fa3c9463f8aff8fd62bfaac6c93b2849561642992beaaf713d495fcc7b135e31aa27ac02110a64f4444b92bf0dbe3a2436e957b09ea29f2abdd3d1257e3a2444b885311fe23f441593c7277e0ad425552bf912e214c0f892bf11fe23f4a1c93bf095555e624b83f309a155a633b8732a60755a4981555599de31b463789a718f6268c63e95552536419c61087d10fc21fb41968c7718ea55de72c891310c6362c87b956992fe08bc744555598a60f2ca5f83d718760cb4602845f2a7d185e30b822b01f1536e6e993d118a630ec6ef8d6918de31d4a51cf8b18d94f8660284b307d24b0c61d93d127c231bc48a86d922f200ec4bc8fcf08d2068c4318c752686198493b8c6d184255b45128c76a7c312cc96193d1256230ec60283e927c224dc63b956d18d94f8660280d70ce618049e88c53278e11c49f086e70e0a31c4a6d94a2a7c3008463985dd01463dcc4cb8c77112e4dd463c87450eda285c63a8dc91226218c9f0860ea7a324ec9e8555398d6535ca76c9af18f5535e62988fd2c1e44644cd89970952228c97f549f98420eac63d545580425152a12cb011e5e4f022ffc0a318de26bc4d38c6b18fe1fac6f5849725d2044c79786e70e124cac638941f18f203f433285ff234d2bfe57f94d6944b24dc7b987fd113a413c53893bf0e0a4464a5e8e391f761d6483787c8849f2894127540d83b61cd29ddc02f23f139ee19f89bb136e279c9278e7aa66300f490dc16f018d485633e862b0be6038a8bac5d70b6e1c0c3b751218e7a4482503c961140d3d2e01194ec85a300841684005800a3d2a8a7c9352b0944c647b921aa24f18cc8ba5121926248522b9c7450ae5343e0518d0ea187256489350ada31a430a805c01b224126860e289a09ddb0cdc7764f51867e50926c3c7e31b0d353e4998d4e9e6b24cca064947928e33d25a3c355168d211e3e988469db7463479a4e9b869e453a2fbc5f71d351de636c8778910f1f4c4434785926655e2327c021266119361a58f508be717c48984357804242b207cc5f106ad03a61aa80f8810b03a4042417582ea02120b7c16f010905ee0bd8084824b049404240df81be0212071c0e30109038607080848303060404243578be6021205cc0b9010903e61ab80848187030c04240a5814a021200cc01901f1061600c8184825b00640964017802e0612094c017025104ae00b812a8c87473c64345f9869617e44a08f51023e384c25484a70f0a19349dd905b04d2527c04245f9a31a243c4a08643077a0eec7ef85f90bee402c8c685ed1202242c79990811b11190e093811f0c9e190c4a08edb133555260ae8ce29db746344a084971fbe3b6c4cb5429935e32c2944d429196112e648d9288813b028c04e419d8db6461c0ce84b8aa43548442c885127fa44cc67b8e10aa4321644288ce919be1f6c6609521183219b49f79547155a319aaa0c7db20cd548642c8cdf10a24fbcaa09520aa8f548c9fe5541998254b63348ca2aa4321644288ce90fb621749fe90672a42) (ReplayFast.packedGroup 6 0xfc48c847198e2e1c622d4c78d106e25944d1906b12ce054c7008e5b06560c9488c85a91f2e23bc84592351a51422e98589d29f2f16a44b2878d12ce38047cb4e5b92ca20cc41b878d134641ac4b3901f1c36002424d8e0102a616a48bd8e111cb5407e452880311bd259e4b289a320d6008492589670f1a4fe441b8833065a4dd424c93eb2806175437387050e4e34b42d48e5b228e2ef480f86690bc6422c8a788eea6eb20cc41b8965134641ac1968e1b0f1a00240ed849b2c22135c47783c30b5219d4987cef320cd4b5e3309066a5a719b46f852bf9f7a3c5688c89969bab24f46ea478d9e02259441b8f150f193b160ed88d30baa47623c6cec50f19472e3858ab29d8b259441b87d10ffa4b4c0a985a91d8a259494d89a320ce34a483586610cd219d488c8e631cb6249c4774ec592ca472c24c8ec4a39725947628837114216a44b287fd02a61f444918e5b22f719a4833501f98f220e463a492d925a407a8b9cf03127e04941d987590f9d3fe618280089f7f1ff412e87c89f2f054c6fa4f81a23e38e43e44f15913a3b12780c9ad2aa13bce4e48ff8917f237c82188be9a130cac985478d8f1a396c4b28833106e16a4334929902a6004c9694a47a23e472c523478d906e20cc3c68535148e34244b288371d8a2ace24d93b88f1b2acc41988371a1224f43c6865e9a131c0c3838a46956720dc4b28d088f1b20dc4198ab30f1934268c693611d892ace0e48703148d1e3641b88330f1a227c8e5478d906e20cc3c68a47a23e0024455c32511bd1e3641b8965038e4ee4762434186823c0208cc93d04f64f5432a811d023222aa13dc93d121634248c6420f8a6614d449e930e82a71e3410792d307aa422c5598a4706960f0c7798fcb28823c5424b81e3227a09ec0a94f159d8a083a779c93b1d8b268c8354e5b997a20e465c4a47841e4b4c1f08a469a5332bc41c8caa8b53327c41c8c9a841f30d410783e1189d083e61a820f07aa422a240c493092a00221cac34b1d890a664a093df0c9909ee45184e2841f2acc78a820f26ea33b2107c78d156651041e18cd7009a3c548bf8cc1069624fc7e5911f19ca20ec21388332836083c7e38df90772002407e826313fa14c413d8cb3123a03bc5cc427b8bb6506c65186690146109c55983c32882174c40585670532172492586e71fca2a9c2408a78841f328c6608669069624fc7e5911f252e028c1e18cd7186a2dbc5db88c109164f7c63e85d32382238c25f9191196652ec9178e5b11fe083c6c98f97159e1abc6e48ed70c224a740648395070d083e1e1820b041e09ec1c380c90c222a6454f8a0b150a0d1c7798d290b513c56026878d156645fc66f944107861e345598cd71006328c94b80a3069630d42138ce51066330433485291f0232cc48e943f232203bc105845b072a3efc89f84f922f6492c2f185731e2a33b27dfcca3198214a45638acf1b2e2a1c350855104f221f496b85569f03337c6518cc10a52335c9178f810d4209cc13c8fbf2b593e0656a8adb1c622a1c89f827b0aa92ace7c092d315660f9c6444ab3a5a620e45594a47ab62311a3c6c78d25a60fac477cc1510723042405d38509a613440f08693865601c2271d119133912066518681252e30d4a2088ef11f20cd44798cd719ca20f441d842716de2fdc5db8833154e2aac5238a631636419c1e183d507c20fac8458c4f1832078c89e93e719be24fc95f8fcb18fa002488f8345068e169c9ba85d320d6238c27183bb0772098c4fe84db1b7226dc349848110162632271c345194623bc47c833511e6335c41e8b6f17ee2edc23884bf131a46444058cb3245e45cc29084e2a7cf23e419a938b224233b411f8f14a6eb24dca20889d1332510466b8833092e50ec8458ca327ce1ff49ba8c35196619bc98f53e7913a23742dc8f72a6eb51046518cd7126e1ff461a931f0cd2330473187031ba94c7e1ea9276a0772274248903aa5ff24dc44e87f921ee4b342858e20a57f3f4c1f6848b1c3e347487ed0fd0382005a87ed5150382061284bc71f2906189a6eac6770a6a19525a6c1db16992a260d893eb22310f7e2cf851686d30f7c63693e7122631d43f689170cde18046ea8c7f25ee0da42ee941f18e6425c33d931e86d3375463f8aff07be31b49f3891318ea141c3f68917187619bc05192bf18a60da454c8a9f1aa6419c9ba8c770e7a1dd41b08a0a86d34afc6298dd518fe269c63d92f707be31b49f3891318ea141c3f68917187619bc300890311fa183430886af0192035c6028fcb07ea078c871913d25fe174c76b86e721fa2aac833937506d231dc39e8a88a1fb375463f92f721c631c40f183f5134e31ec63683df0cde180448188ff1f9243f407e83ab0e1d4afe6ea8c7f25ee0f7c30083932aa937561ef8c6d27ce244c63a87ed122e30ec3378dd5257d4f9e47e8c7d2afe26b44d1940127cd515633d8faaa86b1fec022537598da0f7c337890311fe419c4d392f707c2527a683c67b1a0d0f7e637891518fa0f7ca7f488f911e36da1efd37518ee31bc48c8c75123a30ec48a8c7d18da23f4abf89ad29ae31ac80487eb0cd20f7ca528c70a76f23f447f88971332265c41485bf07894dd6637891518fa4edc63f937526e14ede6378915276d3fee44a88fd11fe3fec4028f66a84b1ff494c5401935a268c635937518fd)) (q (ReplayFast.packedGroup 6 0x2ba633b85d906da4b941f083cb177e2f0c8178bca95cf19dc4338873261607844d187330e0a2fea426c74917b62464051807700ea01cc029804f00a238dc5878957087a0ce453c873b109a25bc4d189ad13561abc5fd8bd317e61da46cc836d041603248c38ae710a221cc4f281e10e8a2fac49b87f9113a1f1471784e50a6e41bcaf3873495cf2f5c5ef86691f6e1e52426c8330146255c19c8a790e922f6c48c876316ee01dc03a807300a62cbc027805114be38dc21e89ad134626ac5e98bfb17e61da46cc820b03da43dc5b18faf02ba21345738a31169226d23b4c3e107960f8c5e18bcb177e1d9e196849717c91d265878957087a0ce48a0896f1066028c4d189ad13562fec9038bd317e6177453c876717ce1d2490990028e932f9c05185dd14f22fcc5bb807700ea01cc0298b2f009e01446df87f917ae2d8c3378faf02ba1d242f0884d13762ba23b3c0a31c6e1d9c4a68768a42701dc03a807300a6013c02888fd0fd6291c5b193b7230705744f250038146255c19c8b0f2282268c90385dd14f21cec21e896f106638dc3ca8793041613e47cc894d2005450635990bf9346481a801cdbf0c1a268c2ee920689c3137c270458d8b1e16344b74bcd864a078ca9c84d724b65122534c34b1c26460c8a0432987160e1c48d8236828f415c04240fb80421b249fe919d14d200840a386c919da03ec4338329233e410c47383f309021cb426b4ac589ee031a534c0210d8a29a20a3c0210d9252cc02240fb8042051c67080fb0d8a1d9665a8f251949051e01081470d92476a0a3c14712361d3c010919d0d921b2c1198f9310e64ff20a3c74f0042051c3b287f90d8a2b14534ccb514d230da3b2c021217d051e010814718d2244c9fe8021123232d44898ced18a20cdc07d86af2b3e4674534832b10ce239c61b88df148e1ca41178ec50f2e31fc73e843d0bee484a0a3c021028e30dc3b28919196a29a601080fb117b4a6c6524765804242fc0a3874f2b3e467436286cb03c656fc19588671a7238744738a47038e1ca40268e7d003205620a3c021028e24044898ced138e1fec1ff802105f20cb48ce81e3045e219c26b8797117a29a20a3c7fb0e9e568c5628021285903ee01095b5235250d40a395b5298e06949f983c300421b145e6900301f61d94a939225090150d6a6381a5004256d462895b7120a23f4a1a86c52b76006473e8792828f531c0d280212b6a0f0c3628bcd01f6549c24095b500421b14a9383c3298e06945e680fb27e61bf40a340fb81f600644fe80e907754fce2f78bcd0bf9051ea63808d09161eec01095b518a256dc9f981a50d5a051c2ca85b500e20c9c47090bea98f531cada80212a4e3144adb95c5078650d448191a911fa0f8c60d8fcb2b8629a6196919d14d24a648219188ab8b0084a63891327f9570e01094c71226467443393fca98f531c01095b518a246a41f18c1b2b76242c48687530eaa27f4063817710e637dc9fe55bba33a0084ada8c512b6e50d4ad18ced10ce271aa63c0212b6a3144adb94c72b763e4aa63c7530e9e0114ae194c70f2d570e01095b518a256dcaddc22f233956de1f08c36ab6b0f0cada95b7123639cc1c3925b1f2556d6ada95b784664672adac1a512360f0c01095b5071224347c98df710e650b2adac91b0042496c7c9874f0ea61d5402280e10f2e306c2cf83e9270a324aad8cc6907aa30daacfc7f9008956563fe8044ab1f10ec157558986960fb4a0c47d3922e1f4a9a7c3451415345e50f821e89bb13749a794e689bb25e468b897c82d727044ed8a09137613740b5451b927e3f1c28d83baab0b038c316557b80361d7c24e557199921acc6574fc59672023c5b04a7394e63f1290dc123243555561ad8910aaa703bca51555185c620b2aa1c1db23b1344e0e18016893b20ac41785c10af50416215849f093a0022080c1050202344aa8ad159154e36fc78852c193324b044cb54ff810a0e2a583c90b231a1f143e38535160d48ae49989669e4f3c9c91551dda3ba3382a76ccdf19d221fc67254db8ec642143ea94d785f233826adcd5b166e1a9c35585bf0011356e0bf8d5aa4c7240c4878626a05f047c41b90d71f0a1c0c00442e9892e0fd40f18be509a60ba41989263205d53463fb83eb20cd4f0649b91f72781528e37182331232385c316838b0a220d42371c919071a1b8c1c35275922625f493a897aa93f1ba437689e6a90714a4640527d8ea649f2371c90d24fa0d42232ce9908ca1b8a556c75515591b8e48e86e31d3237dc1199483071e24341a8949b8a221e6aa41ce9904661b8c6fb891d0c421e6caa18aaca8eb37dc4bf4f6192723d844cc84a30e3150ee3399066a83f4464ac980089acb35946a74edb8c36375c76d54018e0a3704aea9324a7cf01c4985872f0b32189a9efc08d293548866488c6719be30d439e922114b94f5618994d0a7731c1445288a3119e002439b81bd1c2124d62f18934a6eb1cf44b3524b9332265c2519118a3233bf49df902f001135460ed8008926b24d46a8517d9d26175a6e5c73d0a0e372ca3a506b9892331c7ebccad0836304a7cbd2c909c53c0619f8d8c9b8b20644b748398a0e20e47eb8dc520c1396e60780d7195134a62d486b32565259e12394688b5316a478048ef8bc61bb4082863a906f2504383917c85ff1e9c17f87a28f1b) (ReplayFast.packedGroup 6 0x19dc46591ae8f0f190c57d8b0f087a255c467883312de1abc4b2833906be102c84b87052232229424c8325244a352c472934107861e1a9a0c4d126ba49223c3c7d111ea17644198e371c620db4064862f09f21e1c3b89165993645ec65c50978c862bec2ec8b0f087a255c467883312de1abc71b83390816500c84b9113a8064592321cafb161e10f44ab88cf106625bc3578021130a25947f78705135a190ca01911322cb228c6a8925ea227261457d94a51fdd2bee4ab8339119e028c53c89ad08162c3c21e883312de2bec01089652226190c8b290c7126e3c528b2c7450e7a55c44288cab0d663312889c9570672233c0518a79135a102c587843d106625bc57d86af1c6e45949a091d72226500c84bc99d0936125c84b936191fa3c52889d119244a0c9447287d126c21ce45e8866122254d8646b81e110e64fe2912d1190932167446c87230e4e48929a0cc8b0e8a1cf434a8851191148966a584c900e22cf431591d7a6c203e28b2c9570672028c53c873b135a38dc8b287092232413c49b9079297a12643fc8c2324ce32228b2c40b0672233c587843d12ae20cc4b78afb1ee1425e00485d30e5e19f425595031f720db443980c90c5e459c2d0946496cf1c8c84b4afb8d5e008444b889d11462294465911900121cd40ea887301465142467cb6711462294004889d15f6008419c80a3135a233c9ea849b19164d0491989f926e5233e8b28e11119d45960518b6711462294004889d15f620240108e37087a259419c835f081648cca2887af03b642fc1058f9907860f8426b832d040d42fe45291191a8e459445180090f2a48943cd48cf935a2d9c44e8afb00424dcc85f88a3114a00240ed91191a8e459401089851c6e2c3c4ab843d06724e3ca2e83cb23ae3fbc2ec880907960db406488cf0cfa4edc2f18c9927e755b460753b79fde19f417048cf8e6e18ac46786af0f2a16a44b75373a5de178c642534199164d040519232a5df26b464352a3935a2e4a93fc9ad191142fe65d85e3198d2d9e57d89851c6e255c21e833906be102ca528e5b01462d9c78a88fd120e24dc85f8cbb29be48cc1b6927f1fdd42fe78a89371212241c47e8e5b294a00844c28e37087a0ce485f85e31fde517466383cb06da49fe064919122324fac38f87230c5546464ce83c51c36174c19584c726161cd285fc9570672529472d80a3101238dc9198a790e760ebc63083cb1b32082c3ca87d129d6419a78ac999132e126488c4b67814600844d68c87190a178c9198a7919161cfc49b904f1912265c53881cb1c724b3257dc43d06722bec5b386949cb724ec8c84b67912e52944ab8a5f1e2a156c0108a6312ca028c4d68c87190a178c53c873b10560a9c20884711332267427188fd120e1b9c38483010d1a2d84a4486af0c4e190a57dc0210e92297c71b8b0f12ae10f419c840b15f6396c2d48cc9175e2d9c66992a30146499c4b78d9918621adc35c821b13b63d34a28901f8ffa472c5234e5b804226145318a5f1c6e255c21e833906be225c78a8b490ab6484c9e089991c22546c27190bf0146241c373870927d60c941e18b610e3e1c8c80f836d0c4e0ffc7f794f51cb641ac53c868d0e7a1acc655521388e212640d79119054e49fc4cb50bf912e546c27188d717a12bee71b843d06be484c57d820b1f3242fc951d2a307c6078c60a52e58ea2225c41552a386be0f841e583e3040e318c60a84971779484e3b188c100421d2471b8b0f1b7e255c21e891916924e3cab88cc916ce318c657896f0796177487f8d9905b22bb42c6944b0c192bee57d849b0932002488c8e1b0ba6228c19584c70e6a1cdc985921316d21e6a909d4c92956450627285c895f725948a094032a3626744518afb242648948b28794a44b076c99f802111a2233c5a687350e6e18649b952138f364596482899aa283261471b8957087a0ce438287092232028c45293eb064a1c7c391872709ae237c1e187d106da03248a0879b0c521cec7f78a78a283008452f8957087a0ce45b08f15197a45ec64f50bf8ea2225c4158b8121131ffc94c50038b7e2d843cd4ae98ffe0cb41f982a4901f297c868880f15d13d3634290e103d64bea78ac82d10520a9c4828f4d08212ba66dc8416909b579ca5e47499c6e10f419c874915d203241b683dd17a6268c4d58bfb0ed22fca3a4c053009e01d403b805100e62134adc874917b6255c19c88fd014601dc03a807300a6013c02889a3135a26ac5fd920717a62fcc3f58b4913ca1cfc53c85e317be0104a4b92a313f12d2647e87eb1136479c78a4ae99c6e014c027807500ee0144039884d2b72499c5e180a30e922f6c5878957087a0ce4574883312de268c4d689ab0d5e2fec9038bd317e6461c5ef85e314f21cec39e873f17d62fbc84487fd126e472caed927095d310f45878ae917c638dc029804f00ea01dc0288073109a56e49338bc301461d245ed895706722d2453c85d90bc62f7c33b91870c5a1abc2cf896f135616a44d18bf317f64bbc28b4b498e7a1cfc5f58bef134626b44d58bfb17a62fcc453942495d31a0485f484d909a42fa573c52911124592426c84d13562fca426c84d156726b45e9484d909a178c5ef874917b619dc2ec89191c6e10f419c8ae715d203248c3862d26160cac4d18bfb13f21c1449c8e1b28061dbc9518ab31cc9))) (q (q (ReplayFast.packedGroup 6 0x46d465286610025058e2c080fb106620fc3cb8ce7101e1a7c28a40059466268c71b805b186e499c66c8b7d19d6333cacf843d067256dc1b680c906e2083487480a3177600941058749161e255c4eb816312de20cc0028cb5236a246433b879519861cec1594005804a277c57589d7041a43940688a79000a08520b1c371004a38dc51989a300b630dc8748749138228244ef8a3713ae499c66c8b7d19d6333cacf80a9014610f419c95b706da08345dd8a5f12ae1afc87280d114f20854303874719ce0abc670869b02da06ac52340a99466467a02dca33233e28cc5be89a319d60cb437f83710e92297c4ab833906be016c1e183e32352306c85e848108e2438c0d78e6b2b2a07ac1678ccf02d226ca02dca3316fa268c675832d06e2082c71b843d06720db40648ca5043633643ff82a11836012c06b829f196a246402d80a90c5603e4ab6825719c102a648c87ff065a4c2c36d88671a724a64285904321ee474a02dca331346086c66c8e37087a0ce41b682a11836035c65a891916fa33ac1b8820b12ae2c3c65282a70dfe028c012874915c255b467082f921ee339c419896f00b608440f681eb14f2206c342858480b70dc41058a3316fa268c675821b19b21ffc196843d12ae38c45878e3706720db4150804b053e306c652823f01462ba463480d7196a19dc6618107172255b4670825b12321d3c69c81e1054e058c7178619019206a48c28009035643dc419896f04ae102c17c82cb19ce19d452c8a3923c602a437f8bbb004a1d2452f8ec11cf6016c0488685140d0a865198b7d134633ac10d8cd90ffe10f41b8820b1c6e0ce41b68ca501920cb437f8271004a1d2452f8dbf03c60ffc9f090e3053a11c471c81af038e07ac167815b043e198433e867b143e32d47f7809f13bd086e51989a3087a255c1b8820b16fa33ac71b833906da329415380a901920cb437f87490436084c3f689b30542306c0f183ff27c2438c14e8e39038e4b5c0ad42a19466268c15042a79c6e10f419c836d0dfe28cc5be89a319d60dc43a48a5f12ae104c97d8471054e07ac16793e11836478406b8cb51a5626cc0f0847127c2306c196820b194a012c33a82a507e6132c6348afb1986398c33b802b19b22464698887305e526ce13880a31776009471887d12b2a1ffc3fe8ccf19b226cc6524d2b9c6e0db49f08c1b01ae32d48f080c9065a09c40518bbb004a2c3c71884d709aa0fcc6348f23199e329476087d10ffe1ff466c89b399c226cc7d78ef51a553b06196820b1d822bec6614ec1865a461460d8ca5009619d414f90a50d5e1b6c92d896f253246247608cd9123234e487b875127ad3b063b18ec129ae16a2852cca50cee461c39986291232490427c8cd90a160c443f695f720c93c8e19695950d8a2bec66186fb2ad12bee60d81070cda09c40518bbb004a082c652804b053e08fc5c88a591472478c83389b50fda569a37fca3316fa268c6758a5f1c6e255c21e8339233e0cb457d836d1dd2062c60d86ff08252bee5198b7d134633ac8cf832d14be0d7c1e183e32352306c85e8471090239ac87181652b2a333a573c7e50e8a2b9a407c85115f50dc65198e3712ae10f419c8f9906e203248528f228c0f008c35d8607101e276a871c1e3230a54e2852d19f07860d7c05183e107c6268c10391a918360cb487190bd03c654e424091852b2a1ffc3fe945719b2429467051858ba6410c472904524b6497a8afc35f07c2081c1e58c5527c2540a85ec32d17c93c8e51989c696fb28cc4b288c127f92bee3a889191f2528ce4b2864301964fba2aed1e72449031638280c522bd0d0e49b88a71e29032e32180210e92298c52f8e37161e255c21e83390146032c57d90bd1b320db40648b7d22320d0c6f5871322be489448288fd120e26ac5d98ccb18ca337465f8faf0bc629e40f6873d19aa1574456899d08e2484c0d78e6b10660b3c7918db88abb332c2f18bb30416255c00481db230a25bc41982d90f3628cc5b0882f054e104420b924f1b721ba42ae868ca30b1abc35987351962461431752259e2a1fac4568008a2bf24e48998f918fd600221a1c64301960d0a5bec64301962594abe8499011e38dc21e833912ae190c0658afb06da36640108749115e49c406291e700821b9c47e89071f2203240518a63161e36fc4b289ab27522ecc6658cbf0bc629e40f6873d19aa2df465886b30cca1784306896f0b1a0b647a54b7d83c619f49d7862d09922df27c8c64312ca3e444d593a921a355b46504f919356305a57dc3cb1356338ca918c648197190c4b2835f081626ac06583c307c20f2c1f18c3318ca305c24b81e317ca3e442699147064e4db423691190012138c343c1a7294d032e0108643087a2c3c4d58ccb16d6028c3a48ae114be38dc4ab8965067236641b68afb12de1adc35c80cb13b643a410d82cf18663354208841708e21a14343923304c24ea443e904b926e3d36b0284e28197190c0108ccb0d6632c43578b6b1766032419c90d114be255c7a68a790e9a26ec0658c1703c619f4825950b0b3218a257dc0a30c8610f44d58b6b1766008466583390e92255c41f878714f217642f185dd197e32c438289390cee233e7408dc0901f457c53c478792ae1d34420880e8c8700845878957087a233c419896f0d5e2bec3218787212e26b49b95097a94a) (ReplayFast.packedGroup 6 0x8fc5e58bd3127e0ee424b868487cb1ef45f983e507aa132c4ab43e58f7a2fcc5eb87f707ca4a6c5ed8f1313be2fec49b89a493bf1ef45f989a913462f4c5fb89b38db2218c0fa49a58e9e419c153891092af1fe40a183e50e9e0f841ea83e707d62f1c5e58bd3177e08cc7e58f7f223e3a4c43288dc90b7387411a480597e61ef64d589af071b0e345fb43e5923624641f2414380a201dc0298075009e01cc04089e502862f1c3de8bf7103620145f3481b87c208643f784471c824442402c805101f1fdc5eb480582862f1c1f087bd17ee26ac5f987f90e9e026404a89a3135a2fec5e98937113a40ec3e38bcf047e001451482848f7b050c5e3865187c2014403b805300ea013c039808113ca19445f9860912262454adc8bdb04321fbc39f91110f6b28a47188d9317ad18261f0805100ee014c03a804f00e602048a895b904321fbc8888a29144e49dc330924700a201dc0298075009e01cc4f2873f1c621dd427c8e3701462f3c82c8339156e18241b785d921b22f6a328c3e100a201dc0298075009e01cc04089e50fea19443d6c07700ea01cc029804f00a256e48c98e41234d19464d7838d9ad22f4a0a1c1430f5a2fda0a1c7b501920e3404a8097122e1ee42938bd308be0e241fd8bbf028628046df927717ce1d3c5938be30f7a2f6c83385dd0fa219423dec0f108ca51d23dcc91707860f9c1c4845f17a51ed62938bd30f5a2fdc48b92568f5b149c5e989a313562fec5f991cb126e447c78a474797a6149e4d6874717ed0e36293838c859719bc33a82ca8a4f149c5ef86610f5a2fdc4d189ab135a2fec5f98bd32396227438283a728064f6c6e047ad922e1d1c5e9845f07120fec3c3cbbf0dff19d45eb438d871a1bfc5fb8917071e117c5e98747935e374c5f946ff934626ac4d68bfb17e62f4c34dc89d1e290e3647e8937127a0e345ef866d177e0fec595408181021a6a35fc10702811a6e5fb869b15651aee3ab8851112a20aa2c2c913156102060408bf30b0a181e4d78bd28b0b02045f989a70b0916361f583d507c22efc5e58bc70cc6245c22f90a8810302041388214899724fc5e542158eae2254429882b1052237c46e8805060216d42c8832f0012362c038904912fe066c4818d571ff5020610a8081122e24541f2cbc717b60f841b8d29b17ad020610a8bf701022f1c48e8bdb0fa22f5c33786bb20cd0206028805300e601d403b804f010256e426587d104320f848c98a2906e22f3c4d1858d135a2fec5f98bc517a5085635f86070786132c040875704e20f9c1f583d507c22f4c5df8bcb178e117c9d683e506960e246918fcb17e2085415987b526351afe5fb86070d770f9c5e9869b86861a164d18bfa8c330b8c74444bb8132025c23984ba8c0f1f44833858d17e62f5c334866f17be2f6c737919b054116364d789a717a616161a18bfa8a4f19b433282ca89971f4449f893d17962f7c2658bd685f7269c5f942cb97b603bc5df40818fa22f5c040893f127a149a040c0810ff21f441658bc707c2419c5eb8bf30cc219a41538bdf0caa1c144d38bfa859702045eb87d10596419c33081ad0cde19a41538bdb17be03bc6e6865529462fdc38283fb17f626945e942cb87d62efc48d808107860f9c1ea8bd317960d2c42d8fcb05661edc1318265042a00241c6838b046611249c282c50ad620b2159c7570f9e4f4c1de42158eae1edc131826501c200242ba8828810309c40268bd70fa21d5c3dc87b50f7a02041658bc705660852165c3e105f6419c48c866f17b5085648d9409042a13bc1f383eb07aa030c5e98bbf162a2f2a040c7bd0f6a1ee4138804d17ae1fe45f987d10eae0b2c17d8bc7056602041a8834b0a66149e5e58bdf09970f548bd42b3869e0aca17dc75707c2419c330866f0cea19a41538bdb177e2f7c4888533209a0bec3d681fb0d363e4a17dc0e31a8656143158f751c150b2e48982b993562fda159c7d105662f1c1f090670cde0a9c5ed891912210ace3e8891b0456416c153906707860fac1ea92eb10b62efc5e580ef1f264aaa153c66f0cd2398c5ed42a197f6086e4d18bf6810324448c684ef0a6e16f45c28080842b246cacd834d1a7e4a6c5ed421199da51f469041f3869644b20f6c1db0e5a062e44d88e282db0feca9c40a987f211241a6941880b70c9c0384025923221cc433952a800b255c21e8339161e38dc52f874914662df41b8820b004a268c5dd8ceb0146016c61b95b724ce08341b68cd9019202a4002818920463ba487f818b019e21cc4b78c1b196a104c97d8aa903c619f448c82fb236a329402690f7199e05648e48ce101fa31a47d7903f048e11f44dd8a570a4e28d46b181f30f4d00160548e37087a0ce451989a300b656dc1b680c9186e499c66c8371041a43a40518b7d19d62eec012820b0e922c3c6df8957000a05b44ed90e114f207b44b786af0d6632d448c8ca5230e1fdc8bd8cc283db1e1c576416d8d0256dc1b680c90b1a1adc4b78833107e339c0b68cb515f218340f5c66f194905b63a895b7186e24645548ca5009a1e6c28881631836078c33e815920ce19a46618e63123e350c08e93af0db60ae444d832b210e238c2da8b6082c719d4a6840059c6e10f419c8a331346016cadb836d019230dc9338cd916fa33ac1b8820b161e255c667959f000a058c4b786bb196a)) (q (ReplayFast.packedGroup 6 0x44c34244b59ad208e610d807700ea01cc029804f00a256e411c8607121e1e1c330808117862f5c334866f17be40bc5ed423981022f0c1f984b50c1218dc5f9864317be19b45df81e30471190e0408bc312824cbc1dd83b917aa2efc093825921da19cc79c8bda8c6f02045e190bd0f0d182625a849709022fec4d38bf30ba6268c5fb86090e06026604c8bde8c1319840d8872f12ae2efa25ac05100a601cc03a8077009e12d2303d0670b1b1fb45eb44b5ab720f965eb82fb843600aa04dc13b01350a8648b845f1af239c210dc3c301022f0c10d8bcb07960f5c1e88bc7177e2f4c0f182a1065a4f840b6938508be2fdc34282b98baa2f4424d911900121cd42d1945a854302045e18bf313561ef45fb891708be44ec7cd90cf12a5086e1e1821b177e0f8c1f48bc717a60a845f9834b01022f0c17d8bfb092e0ae4a8c95788573117c15c42a181022f0c9c7837105410e4644f8390878f1ffc72c4371865a065c22f822d1d723a240f08e071a910b2e24b916309c508f63f98bd684370f0c10d8bc707ba2f4c0f18081178608e45f9832d27c254e43b4848117f6174c4d18bf71b1621a4719937f0e69086e2938bd303c6086c5f98239934e4d445fd421b8a4e2f4c0408bc31ce24e3c22f82a08277365411180f8813703bc48e8d95045a4eba040c21b17be020404cc66917ad020610d8bdf0132028c039807500a201dc027805301022d8c04a809b027627945738bd6827704ec1f38bd30132268c2c68bf6843704ec1f58bbf07aa2f2c1f08bc7047a0f0c04c808104e2384c53481f70f72086a09dc099047204ec10d428186a64d2211cc2fb013104ee09d8dd3178d065e1a5891708be508209dc19706be0264039807500a201dc027805301022d8c3f1827120ce26a43308bd31a7a11149238be313ca2f3c19c8d87179604ec6b48eb482770264039807500a201dc027805301022d8c3f180a3012a025c5148a27145a05746cb8a030bb2178c2ee8edd17be2f6c28f89411eee341c32d80c9177e03f409d419786be0264039807500a201dc027805301022d8c3f1827112262454adc8eb517b61cf410c8a291c6238dc4d4877520ce2f4c30586610ce619941b78bbf17be0cdc7d58bca813301cc03a805100ee013c029808116c61f8c138823917ee0a045e983e705962f1c04c8913122a56e475a8bdb0e7a08643da409985962f1c1408bd317f6065c5f9823917ee01cc03a805100ee013c029808116c61f8c9e8924717962f3c04c8e2d14b90b2e3a3828184722fdc0cb8bf317f6377c5ed807300ea014403b804f00a602045b187e304e202546e993d11ad22f1c5e590a12b723ad41238337043228a483384b51c6e4fd211cc07300ea014403b804f00a602045b187e304722f1c1f090670dfe2efc11c8bc707c226b45e9819717e62fec039807500a201dc027805301022d8c3f180a316ee2cbc14083f51796091c19b80991452289c3218d971a4e2f3c5c8839d0922121c7088a6d17be44c431b87a6850319844d68bd303c6065c5f98bfb04e22f4488c81b117ae01342e9866902be374408e8bde847326b45e9819717e62fec039807500a201dc027805301022d8c3f1938f17960f5483386ff177e0fec1388bfb032e2fcc4d68bd3271e2f2c1ea807300ea014403b804f00a602045b187e320ce19840f18bd7009a0b2c0b04235923a50fa0fdc93b06963b920cbc2b90c0e0144029807300ea01dc0278bfb03f6245c010920701022d8c828845f088a3a2436e86d912f6279417782e528462f6c4af8197179617748a28bce83f72fec039807500a201dc027805301022d8c3f18bc707c226bc3de8bd30f5a2fbc74280c517b636c45ef409980e601d40288077009e014c0408b63013202541e3954c82872f7caae89310a52299c5404081846a2f4c04089af17e502061f28bc7046a2f4c04086510285020611a8bd30102050e4d68bf681030f94138814303f602043fc890d120643243c88aa081030f945e381431206014403b805300ea013c039808113ca09c411c423587ca2f1c0a1890300a201dc0298075009e01cc04089e504e20a045f98235047356e440d8bf70c1207ec11c423585022fcc0a18909046a218c1b88bf6846b0a045f987f907ca050c4848903121a09c487b81fb046a01bc1b88ad317ed0a061f28bc70502014403b805300ea013c039808113ca1fd43de87ac87cb1d1c1f2814312120204138837117ee117c407902a86e326ac4d1837117e5203e1fd845f20a2203c2d18bf30f7a21d41759538901f240c95743e587ca2fcc5df86ff050249dc3de8be687cb203c14083e517ee4d9c265cef920cd0f960a18909135a268c5e983718d362fea140c143047b0f841ea8bc706962f2a0a1c05100ee014c03a804f00e602044f282710132026c0a1820b07ca56e439f87ef047a2fcc41a8d2515a238c44e68af32222231c1ea83e707d622045e58bd3177e0ba45fd423d85022fdc1f2814304e2132c5e3823d07c20dc47298bda92af19cc36c8bda89970a045fb805100a601cc03a8077009e0f94adc87ef0102279439f81430416149c5e9845f099644445148e310ee649dc419897f265a1b6477c44cb8a4e2f4c1f5932d177d0a06028805300e601d403b804f07ca56e43f78143041602044f28099012a3acc56889cd22220a041e183d507ce) (ReplayFast.packedGroup 6 0xd401c84bb17761bac4d189a70c822edc5d98aab122a1b640f88d63162e2eba25dc1b71746178c498879f006e12ec5db838d122a1b642c68bb31ba64f446ef8863247a07c45c58cf517262e3c82c93f928d1163625d8bb70db245e40db8ba30bc624c401c89af17263a14828844f175e2e1c5c79059246d149e43188691f424d0a25dcb9713562ecc95181b71746178c0058033006a00e4334897727262aac3a2873d150a2ebc5d38555096b2d2427c9152871b24545a242f793462eda0dbc02117761e7c01b803500720bdc5db86c9071a2e5c33489a713522ecc5c98a7b036e220c5cd93f917810f964d38bb2871b1f6c3ea8bb314f62e9a17bc02113462eea022c3dd170d002e1c6800b170e1e7c0228ba30bc61f444988037006600d401c82f7242e419c555873d07c22a146b18ba717061ea43ff8bb3172e23142ab400b80160e363348b9685f74a8c5db400b8f3e01145d185e30fa200dc01a8039242e419c3a2873d175e2e9c48d800b176e26ac4d192a317662eec3ff938f17060f545c542a78eaa1d4cac242a38546271c192919e854726ac49c82a3197e36c465842a3935a0c94136906684734844833421b98b2199462d41458932241c510414395fe2ee44b18ccc812b523464b866f194d020616182bb02f605c42b7807080ef022c0468105220101d615182a504ae4cca039c79909ca3622029c719124d014644e92c0809f0144029807300ea01dc02780952b7216340404099926e1d1a040cbd701022fcc4d78bd313562fdc4d38bfb00a2014c039807500ee013c04a95b904360bec5ed9179122a1b646c589790b3a45ec5ef8677235d0206028805300e601d403b804f012a56e40a2823f01322f2c10d80a301022f4c4d68bf717ae0bec5ed9179247a10d45e78a730975020611c8bfb028a0204187849b223200247b988a30d7e265a040c081178608e45fd8bd700a2014c039807500ee013c04a95b9028a08fc82793e11c222d8ca7a873d028508e6028805300e601d403b804f012a56e44d18bf717ae377c17d8bda812b201411c838d17b602045e187ff028a02641968e5913660f945fd80951c364a642859189113a126c13781f7217d02560408bc307ca2fec5eb838d17b6475c3ff832d1cb2051411f80991796086c0518867004a0a9c9858bbf212e2f7c04a810713fe349c5c883a32ab22f1a1f2c38d17b602045e187ff065a39644ef42a7871a2f6c33a82a7004a2efa1c6c08117861ffc3008239065a39641c689a317ee218c4898d8b26050e360408bc304720cb43ff814517f60e345f5825b113a472c3c388e4871b2f5c33784b4847302045e187ff028a02645e989a9135a2fec5fb88631226491c285831d144a08a41374145828a2f6c1c692070bba2fec5eb82fb17ce1ef45f9866f04720f9404c8bcb0436028c0408bc300ee01d40398053009e01443a38bcf067e1a145e98527135a2f1c5fb8437144a12ec27a8b63230629d2342c08117860cb46b48dbb17ee2f1c20d8bbf03c60ffc9f0953f17a246149ca438d97ae05145ed82fb17ce26a44d1838c828b08e40408bc30d0a1ef45f9814517f626a44ef8bd3065a39620a2c6850f7a2fcc5eb83e501022f0c0a287e117d622746f6414597ae086c8bd86850f7a2fcc48c809917be398c33b87b9028a1b645fb468597ae0f9410d807700ea01cc029804f00a256e43f6868517e6269c4d589af17f62fdc5e99179122a1b6478a89791b1616749b1917b1c222f7a342cbd700a2014c039807500ee013cadc87ed04361a145fb917b17be19dc3dcc3e513462fec4d68bd323ae1c144674145828a18aa342cbd700a2014c039807500ee013cadc87ed0132086c36c917b17be3ddc0a286848f6b17549c647498ba64114397423997ae0144029807300ea01dc027808117861ed43ff95b905f62f6c3a48b630fa2086c11c8bf7135a268c5e98bfb065a45ec5ef8705018a19dc9dc91911246486484b88d526b251cc0d88a1284732f5c028805300e601d403b804f01022f0c3da87ff2b720bec5ed82390d0b2fec4d48ddf17a50bee33782fa847301cc03a805100ee013c029874916c61ed43e88bd707ca02645e5821b278e374c9288747078a2f1c5e78bd30d0a10dc91a8bdf09762f6c731867704711ed63a48bf30f7a20023a4c3e501022f0c3fe8bf3134e2fec9cf87488f5b23fc3ad95848f0f174c00447698dae473227fc90b09fd1d264d78bd323ee3e423a3d2bf1f7a228ca0f46ff955a18ba1f2c3e50d7f01cc03a805100ee013c0298b6301322f2c5eb86bf17a61bfc5ef893917f6268c4d38bf717e635a46ef8dd32b722f6c7c58bc68dff01cc03a805100ee013c029868516c51afe4d48bfb12722f7c342c669096919464348d8a87cb01dc03a807300a6013c0288937127a2fec5ef89a91346269c5e98bf717e635a46ef95b917b619941f24643931e41cc889463782ea01c204bc6b31e21025604c8bcb0436025404b86be8c13241c47e867d275e03b4698460787fe46fa11ec90911fa113c22b907312f9026604c8bd3135226bc5fd93d117e508e619c8a7714ea29243a4836d17ee03247824099847202640408bc307e6086c5eb804b096a2fac12e913517e608f48334239813208e410d808117862f5c25a8beb0ff6389483390bd047a2fca25ac21b2541026604c84b517ee)))) (q (q (q (ReplayFast.packedGroup 6 0xfac1f083e717162dfc5c38b93023e0a64709808f0a6a098c8564033973600cc5c1807917160f540294079972e01e45cf8033170609ec5c382f725362e6a17bc4bb07ce125c5c9427b80662e0c1f0807b9736014e94d8b96806701e45cf8b9b00162eac0198039172e19bc02987d10ffa1fec5d98ba70a0e15545418e311dd639bc5d740539736002c5d58079173e2e5c337807b170e24dc019803904f614cc029890b120246344a4933d04ae2e9c6b78bb30f8e141c3d08555175e4e0c541405380162eac13d8533172e014c5bf83e305ed014e38289370cf619640298d431166096c40342f78cde00845d185dd00162eac49b80a3006600d406b8e23027e141c4ff8ba71a4e1d3c5f690c50952171213dc00b17561c145cb866f00422e8c2ee80a3006600d413d8dc10cf62dfc1f180d71c4604fc28389ff174e349c1d68bec80f72e6c03c8b9f00f600845d185dd00162eac49b803300722e5c33782f70c1a2a7c54285550fa21fb43f98ba717661d3c118891b113a01cc9ab407b80422e8c0058bab0d5e1acc5db87051c22245c4bc88e91c7a5374004859d037a1cd203cc02117462e6c05186330cca2d045538dbf00f62e2c03c83d107960f545c98b8717062e5c17b8f110d5e1acc8288bb685ef002c5d584f90a0e3d7c5d340798c66028c3328b41155e296c0058bab006e00d41d1807908e20b4e73c911880f701ec5c98285935e4f445d9407b801601ec5d5409d892e413a03dc497278101e631980a30cca2d045578a5b00162eac49b8037006a359c1d14045a71e0ba2005c0a300162e7c01b8039008a2eec1b888c10aa62dfc04e84b3074a2ebc3a283e50d7e2e2c03c8b8307fe01ec52b8d63096a1e9a03dcb8b00162e7c01b803517da0e845c3833f05ee2e3a03cc0a300f600dc0198079006a1f8c7a08add139a296c142828305a60c6c51e8a6b07460e8419f84868d7f37ac2c4d60f0e310f960058b9f07ca2e0c1ea83e117162fa45c343e58786002c5cf83a5175e1d140108ba312be028c3cf83e517160f2c5c382f7054205345c78b97176e2e9c2d489c9067e47c47a08b9b15aa382471884f920c50f9608f83e51bd502765c9855316fe0dc40058b9f008a2eec49c80a3006e00d401c87051c061d1c5c58b8f08e602749518a57176e358c35f455386e2002c5cf8045177624e42c48b930e8e1eac5c78b8b08e6154a3d5c04517764f441b84553806a028c0228bbb06e2154c01b83a314ae358c2c4800b173e24e401c87050e8e4a8c5db86bf932e13d443e8baf0e8a1eaa2c4c00b173e01145dd83711272162435f8717a5061c6235fc00b173e011476c8bba8c9b1c5c7fb458986e2002c5cf8045177624e41e287171ad50e9649c88970749154e1eb83e917164e3c5c94371808a2eec0058b9f17660dc45bf89af172638443ed800b173e00d401c8471092e0f142488b8b22662e3c1eb8baf067e4c8a1b8c371172d0f967c2871886e32ecc3ed80451776002c5cf87051c062e2c1b89067135626bc3378bb71726463c5cd437187862ecc3ed800b173e01145dd8939014600dc01c83cb07a22e1c5c982f7171e0cfc1b88f550f522ebc43e83a5a2660f144cc4371808a2eec051800b173e00dc01a8add14b616241d242f7927211241a695bd27ba1c62022c3e5008a2e2c1b88b7f07ae0bdc5c186bf1be50bde1eb864d174e1ffc3268ba7006e00e42a982f68c9b028c01b80390faa391c2a9cadd14b619321b8c04517160dc425a855285ef2c5c5d7858505ed154e01b80350aa6295c96a8b8f0c9a0f0c1e583d107aa2e1c5c98b830f7311246d4464d806a00dc05189a317222edc6e98b868aa7028c01b8033007228ac6b18b171c8e1ea45d78ba710fa214447188dd062e1ffc5c183d505090dc60058b9f0cf601145c580a3006e00cc01c85cb172e1f843268a2b150a358c1b885570aa62c5c72387a70cde13e45d78ba70e762e6c42889191c124c2c3cd8b8721f6082c1e58283170519365c580a3006e00d452b92d5171e268c5db9247122e01641e58bec86e31f84051800b006e00cc01c8a851ac6155c2a98e470cde13e45d38b9b1cc62464313404580162e7c1b880450c9a46341818b83009a37cc1f3917f17251936326800b173e0dc438193988c9b002c5cf83710cf620dc32680088f0f26a45c9430392820fdc5a3404586e20c0c022464d934e26a45d98b9309020c945f243038cc2002c5cf879f172e19bc5cd8e631232435c7a387031cca189c36c82f6808b19840058b9f06e2047c051879f006e00e45d387d51c8e2b744e68b970cde2e6c73190d71e8e20dc3818e65001201147048b87135246645c98f85170501160058b9f023e0024022864d128e2c941818be4808b120471c8b931c2601121b8c37117062dfc1f587e320ce2dfc35fc675172d0dc65bf8371170e55b45cb4371934e268c4d48bb3176e0dc45c944bb87d60f5425d414d923608c41fc832d0ffe4a14152829d0d0a468ca9292d1009605346d1468587f21ffc118832d054a4a1448d845d1a721d4c73980e10095163628880e889772dfc3268b8a8017002c25ac7e1172d06de3758bba801706dc5d185e3001624c431984bb173619945a09393154e1d1439e8dbf175e2e9c25a8585176d12d633289a313564a8c3598bbb176612d478844bb836e2e8c2f18931006e) (ReplayFast.packedGroup 6 0x1c409e83ad0e6607540208008875b198433d83ad1c02190209ec13d1fbe00244528922875b19ec33091db12724fbc44e87c712461f44a408640865f56cc401889d1246238ca24832e87030af49f791db006224e43828227045621e490c85d5235e1cd433d921c857b00c4113822b122e3a249138dd30d3a1c1449c8979169e21d47ed867b0b3a487439a42a39f6a0fac57e8c0680630f640188dd323b500c61ec81fd03ee006c1518031113a1f3c29b87091c7500c61ec82a30e8e00c40108a9b130a3fbc6e981fd03ee08ac111834f12220e0415e8e5b11460efa15ec3690286028c70087af057a324461a8cd718ce33ec9ba42bd935a09b42438c5485470f646e9822b044624dc49d83ad0cc20af4151887d1c024b0c1d789ad1912308c98f8c54875f488466b42a387b2374c01082bd028624ec49b892111fa00c454d89851fde07f411381f7045607e4111834f00360f3c88c8993074a0c541d78e010f5e4b0c1518c91186a319c67d8966879f008485a899d236e0f3c04581bd065e128c4718e290e690f3e0048305079e128e2ea880310f2237a1e7c305079d0af649b83d9044e08ac11182bd0946510c4c8832f0ba60f3e40188e4857b07e415e83ad0cc224ec01083d9044e088c1a78433085626749cb8199250e0dec1c188a5002e175419781b90e6a1c3c88283cf1f6d0af6010834f05790eb601083d903f20d3c1d685c5057b1c2c3848993057a10cc22980168b8b17140108227045607e4111834f0cc6510c219842b03324a1c00b85d50d2d198e04788a30ba60cbc3978e2911c5171601081fd03f2006c44b8fd11b0a46dc1d293890b6a1cda1d6c93b00420f640fe81f900360eb444b91b7074a52644ce43ad84560d3c47e803100422a6c1d7893b126e0f646e981f70446082c1d689ad072d0a8e4d6923905450f6601881fd044e08ac111820b069e4fbc34e89171d12489c0108979153620cc4be947f12220ebc22a80a3126e33c41ec8773158e365c6939407135e559a1eccc5f197212a464d4031844e07dc1158223069e247498580310b8a1a748bc838d08aa43c41bd93550b4218a41ec89070c5d0f666b7867d0cc20f64320c3cf20cd0f661de83d9077117166e980308aa70ef495a83b8897731a466c931f186d00c69f791db044e4c2c48e81fd03ee08ac111834f003600c449b889d0f9e14dc837808d011e1c24799832f0e6a3504a9e88e324320792018d1db27de088c1a7820b045607dc1d684bb135a328c6608669006112ee4d68c34806308ac1118e0100610eb67008021190e322c6448c231922321464085e30cd212a462a893b096a0eb493b8ac70786283c1de80fd12ed12d649d88971e5e2c0427144a98cd2121e697906687cb4c2c8c343d9895204aa1dfcfdf07710eb66458c891846518c64643a5906216fc8db43a3a11a0bda1bbc1d7023a056a142d497006d004622f9259050a00421b8c02107f611241a68dfd09220c6c81e84d103ae0cac0c2801701c20ca2180c3011ead0c6e22493aa85f7373c65f42f7a0ce46ec619927719a90a6600d9300836f32cc4d18cb48263078c1a8890907f604c478a815b16aa0ddc0db4131921248b43f58130850b13641759258836f24243f584d91ff2134a073c91b238d0306382873280a71c0c383800880730cfc8d840339f5203041c7400b80662edc0058bab13462eec4d58937176600cc5db80531726002c5d589a30d362eea01bd403001100d6073816f035100ce01980531ad22e4a019c033122a1b6401b803512f100de5d387ed172d00d64198053172600cc48a86d91cc22e3c14c8b8706720a145c183bf17463a145d7895f174e00dc5c582f7154e0bec18d800b175609740298b930066028c01a80390c4e498c2ec8e6315b206dc320431b80a62e4c01989150db216846c5897c85f700cc330867d20ce0f8c5bf42f78e7e257c01980a31c6229e483085d90bc613e49f28b9e806f1cfc01980a3006e00d41e583a114a638c453c90610bb2419c27c956085330a145c180330db2014c5c9800b175600bc6a4428580a62e4c01989150db239845c78ba71d0a2ebc39f829916fe0a148288b86850b0fac5d387ef00660ce410c828520ce28a4330866d1cc63d1214ccba70fde014c5c98033122a1b647308b8f1d0a2ebc39f83bf1746257c051867d05322e1c1f0833904320a148ab8a28853300cc36c867d00a62e4c0f187391d0a3524077932d07f64c745844285974e1fbc8cc405389660bec0298b8b07a200cc0518035050a295c51580330db2245414c805317160f448bc82f7171e48ec22a8ac117662e1c3fa919885ef00cc48a86d912f2294c71b8299135e2ecc6e98863170e0f645d3429980a612cc0058bab170626a44d78bbb17660264512428597da2f245c38b8f04f711548bc40798cfa00ec36c91791bd2245431391431aea11a2029c9a9050a2eea019c03317761e1c5cd807916fe19cc0298b8300662eec0058bab134e268c5d98bb70ffa0cb45cb804b1d2e2e2c1eb807b00562e9a03dc32d0ffa55da03cc053170600cc5dd800b1756269c4d189a917662edc5c9832d2a7e362c43487b480a7014c3fb8b9680a700cc5dd8b9b00a62e7c3329067134e268c4d483c307aa0fac1f08bb3176e2e4c5c58b7f170e198c22f81e3265a38cca3a405380162eac49e807b07aa)) (q (ReplayFast.packedGroup 6 0x26f4739483991fa1d1a264c8af0e3105165b18b7f09aa19440108cc716c62dfc26a925b170622944918cbb0bc6500c3738d4b028a135c1e184c919be2e1c81a88390aba548c73f95cd18c22cf422e89b518ee31249d7800529d62a9ca564b8799be32ec26b83c309aa496c2648873167a113422e8c77170e1f444728723193a53ac31587f720d64f846174b87936a419c3308e169707446492f84e296ff0c9446684e2936b36c4656483999b6337c5b1802119a2486481a89b51826078c2648071239a198433e867b193a32b48638838936b04cc5bf9097136a419a5bfd43b19592d8e5b18499093600242e984c7114623943e8849718c2078c60983d720ce19d464e4b63892231dc24b8c61067e126424d80090ba6228c0108cc712c6446423887350e6e2df45b1930b0db619f433b91c110e639fc6098cbb27f20f5c49a4b7d8932126c00484bf24b6516a5b1c4990936002445185d322321cd43948cdf0e6e19842488c77092e00845b18c2f1ce20cb4a9f8c492a0641aa5b1c49716c631825bbc9091e292d8e1ea8b8919592d6e24884e3114600240ed8ec50e6a4c2c36b8b4f86564762044c54901112d1e1ff9046968b0c0c8c64ac987da17542e98481101510762128985083a51c40f18ddf168238cc75093e307862d1220ecac912fe10746c54ac9884a26144318e0708c6377c5a0932d1d424f8c56483e1168d107621281e3083a47325a3c985168b4a6c77b4729a88e3a2220ec42510fa10747448729288d1076330842510fa2d1443485d525b6352447187d115920cb420e4b45930a3bdc33084251b1607d44318ef3265a2b245a0841d883a4f8a5a0c32d2a7d2cbe3ff832d2b9e4a62595c23f242d2c9e62580d718292c5e3318a8c962b575c954439f8eb61d64070934a814f029c1cf4b0f834a1ce24fbc0090ba61c0c8b847f18a0e1fc483040db82ca036c35fc6bf13ed2c2652191c4960330fc06b8c0895fb24cca0b4a518c362dd209fc39f14a204fa57dcadf1416204c40a83450ac6157c15487e495f3293c6ae8f0494df05ec21647d9866e1f646a74309a9224a420ffc30903fd191e00d8531126e29ba1a7c91b069e191a579c86529812bb62838dc722192bae0cc90fc81b311c420840d181a203643f2424f8f0e093a574ce9d15aa0e647234ae789365842461d2c511863b2a569cc8f07a23192561cce1156755b46524ab18a5e3fc24c0c45f00fe2602557cc8113523292153c90b054d2a6e0ac8195018d0a9e48c82a6951f321c4d493d1199d29eeae684e294ef2e746de8f7c94eb238c2e985d52a860022101c7550e9e080a539cb811d5d29b6389884d24e129ae1a68bac94d3245c0d284670715288e9138ac3215109362518a230499299e3d294a1197929760ec811502b11ede49b808f116649e20c6c74f20021e520a0cf67105a1edc82f4089827e0504243818d011126ce78989b2910714a42b9455385560aa4441426f811a022c29c801b04dd0d561aa855294af554497e46719aca19c251bc0f90c5d080e3a989fd040528ce1a7875b12211e361a5878c92530ff44944a2d810a18aa513c757144d28ae077955325d603e2513c8a910612886047808b2be1287e15687b48277243c09d4a1d927e03e42f6826309fd1b8e07783fd04621b8a470c90711c203e24ddc5131375238612b90b685cf01ac47082e71a7127d64fa83be941324fc3e34a0787de35ea4ffd0172845129e2538a8e93cf19dc79449e58cc6233a4f1c79b22721e5a4efc0f1295127760788aad2ad601c24edc90b268a03e24ecd3550f35275e59d911f259200221c0c3810821271e07681a893831d7c41749bf8cee33022d5c5ab20d126f63a9875501c126ee4328796936f088c05449b5982619b465d49a5a50e2cda4b3c2bb0d49255e2fe81810d5524c66a18658924f246c1158e6c9243124411e47d98fb2294a474c663094523568078cac8fcb19041d6416b8fca05aa407c5071b261dc416c880e83232d6c0c88cc48cd7121c1d643d397ea14a41e98f352aea1d1460a43d38a522ffc61881070cd61d1474e416b8a52091c083866b07a63f6490b8aaf11ee49aa027c90711fa4c2c45d80708017002c027816a919f002c027949e8203002c0278100918b002c0278e7a9107013c0059352815f002c02780ae9103002c0278f4a909f013c6b9481b8016013c91142db809e0b6a407c04f1439201e027926c900b013c4274191809e06421dac00b07691b0602786c0851b002c1464489809e002c2444415809e002c20a47bd809e002c92747b58016013c6dc47ab80164382033c00b009e019a3d0c04f22d51e1e00589be8d7f002c4de469b801626da34bc00b009e4302331c00b1375190600589b48b8b002c0278d108947002c02789e6890f013c00589e287b3002c02789dc80fb002c027807c879f013c4e0405d809e01721dfc04f13b50ebe02789d8875b013c4eb43818016013c751432f809e345215ec89b1f050756b0390db185904f67c385952af500c60fe822703ee08ac0fc8223069e006c01882bd23b64fbc19781d51c520e0409e83ad113a22941d788032b650ebe49c87470e0a1ca429c8657255a38421d6c031057a52948ed4381811e228c2e99410865f008444b9133236d075601882bd23b61c149f781fd044e07dc1158223069e0e0419785d50ba6) (ReplayFast.packedGroup 6 0x2efe9c3897a973726ac665472b898e12fc182832d18561cac88c8ccf17363314469872910c625fa5cdc9a3199a1ca45cd873891a7268c666472b865a30ac26384c30c26311439b87350cc21cac66688d3176f268c66748d388e24e842488c5d18e63ecc0028a53177e353c93b823f198e2e5c66246138c26268c66788d3175e331a5d3d4f520cd234e5d38ccb0c26268c6678a6d176e22944519119078a00240ed8e7518561f8c83386610e6e1754469938516992ede5d38ccb0c26268c6678a6d1782126c24c8bbb22322edc19684c718561cdc3f192d6976f184c4d18ccf093244645d38ccb09362eec5bb8a6d12ca2edc47190670cc220fc397947319521b6c92d935928312f065d38ccb0c26268c6678a6d09c6248c1928cb7176e2f045e1ce83181d2f061fd81e317a12efe0518471092242746394bbb8ba61754004938528061264192953097730cb41fc84d0976f1f445d38ccb11ca40649c28c9902da1fdc0258b8318552ece07a8e54975f24dc8fb87eb17563c525d6c93716ee47dc3f58bab916200225d3c9ab0c27333489d845f199235a46628ba717561f9c82891790d5e32a441f8c99232a141c5678dc90c26419c0649532975733346e98cca974f2e9c66642efa276245c6cd8a2f05de38a25d3d0511b360bbc7444ba3934e332a5cdc66124ed2e36077809b121e4ebc22d892887130d2c01f86d715922ae48e6872f03b60e242608b5b17aa09544a0812b076d2d6e48e80f91c1e0e02578c91d04460e0c07c862a87130d2c01f832d123a13441c484810446505407c88ba9573078c33e87691eb64e14738804c94db23dc1e189ab13464bbc6658ccf271e31741eb83d5181e30ac0f193e1065a39c452ec2b9270928b6026917e91ef23dc622496d8cfa17b481748f787c6303c1e58c5d07c230ac1ee8c8703c6268c8a392e9199d23a64d693cf1999042e08587a09127247469f48779276266c88184a6907f19bc64c470d8e1a00846438d6919991c366498d6919d91a2e662802119b118e65538dbf1c6e3b344b68da4879f095c11283cf09860a7a1acc3590e1916ce8c6865e8ac321344cb4417a23e4b3220ac3f910ed0f3e11287fb25950676036867703390e0607c891d145909860718a5c83df0b0400441938e9e4eec371937881b30cb42688e71253206f488f407d804231745368c6312be261433080a318ae19f433b8c0318b651745cd88c101b221f40c98a0f11de098403e82f5111a44647b88c6080fb028c50785b31b2e01f457888930fc214a40f787a684c3028c62d802128ba21f439d873f0e8a317c63087f9126e1f1428f86390dce265a0f7c0a3141607bca68824c83272304010945d18b6012c6018c5718ba2b1c54083cf18c21f8429487452ada22344458c391ba6319c36194d120ce307c1e1814d065a317c759820b053608fc89092170dda04de09c848881b32e6c33b8c5b0cfa315c5368c6301b22aac5078d63079e2e7c63040d99736008433b945d18b619f46018c5714da318c62e866101462d0c47780d904c20e040c481371b2e36cc5218b9f18c2227404c8c530326319c703838c832705944af86b908821a4434785630ac21b9c4ce8471082610541a38345055623a209bc02128ba316c6018c5718ba0f3c63091270fc225dcab68b9f0dce30e456d8dd318ce1b0c35c906728062d6c09b813518a60594220819284c30084a2e8c5b1806315c62e895f0abe09841e78c610e8a55b45cf8c3915aa374c5708c67107e204a130c02118ba157c4af8b431b2e2b7c5218b9f18c20264629841718ce1adc41f868d0d22098440986e902d20ab4155874b11d1105e0108c5d12be24541c686d9278a20ccae08c5e81b30084a2e8c5b18ae31744af8ab91b2e2b7c6d98b9f18c224dc44e809918a60aa420b8c6722f22e4c9e3843501b1105e154895f0146210421f881504c223dc39f841718be1a2c785935695730084a2e8c5b1806315c62e895f079e318489387452ada2e7c3738c3915aa374c5708c670d862104a018b5b102a0aa462943818042317433e8c030cc219dc62d8b9b1182517462b8b4300ba2a5c1c08a81079e31843f0852912ee369c2e785570272419a1e7ca45126e22741e78ba28d8726b462a43cf81320e348bc8b9326ce377c43184350c9228945c6438196860f3c55c8b9b004219dca2e8c5b18ae31745368c6312be18046cb8db314862e7c63089370132314c5d38f73278e25948bc8b930dce11c4361843507012e9e5cd8a6d18c6315c33b8c5b1b2e2e7c630889d126e2e8e63389ad1e2a31525cfc7e11ea52e6e6328e4318ae1fcc33b8c5b0cfa1b644d78c5520a219248bd4b93a6ce48f49584a6d8cfa2e4c60f8c5717361fcc3f08c6518c21ff45364b9b980619845c9867717364ddc62d917b18ad2e6e0258c571806307c742834318ce31842ae87e1121255b48338c39078626ac8488c65112e0cb45c19590972f24dc9664a6d8eae24dc5364b93972619f46014b9398ae1984a684b8f89fa1dc25c5c939292e3ef400487192b252e2648d8d00970f367c3d54b838ba61754aab93851ce206f40f08e391bc52dfe337886300563312060c67b03c603024c0c1e307e2112424584d290ef246c11892bd23f24c5499387990b420d44a3d8511251a1394025928f299e0a944c08fa7065a21dc45393fc936b))) (q (q (ReplayFast.packedGroup 6 0x1372055c75f17b9029e05580a6870b2ab448d87830709180e485891b08ca144c37f43098eaa1d3c48289bd13fa0fc418445cd9236513a2d5c75b2679149e3a9949a88c30cf43314403a3ee1c621ecd1f7126e38ec9d943d387b22afa1dcc9131a0908de224834d071e0e2c1fc823687631a6c3de428592721c5c49c83b105090d9622f891720910ae61f6834b0771013e0278c87135e013c66582b9151e3172182cb4527310ae60278c8719960ae44d48ccf107e0c147b98cc7009e321c1e890670fc2326218cc839248d0ae60278319009e321c2308ca90572333c8bc803b071a245436c85ab188a3264182804f01461b3c9e88f73278a2e4c8cd8e07212e2e542938c5d198e41640cf8cb70cfa1cd4025840307a623641b245ab9952013c64389ad135e33349b38cca8b07247494385130f3608ac1c18a368913121c4e88488843f286c10f43078cfa0fc45154305809e321c18383050b0632dc0278c870b5631741e88c990cd2419c3fb87ed0fc230ac6628cc711d228922d5c305009e2a3a2c1c04f190e1c14183454186a60414575843288f3176403c847888c326bc66543578fda45ea18cd2ef19990c1e4d48cce860b332c02789af190d0ae602789a9190d013e15c8ccb060a0c6415c8ccb009e1c1488c8cb71166331c3ed83571786013c18c91191166331c4578cc90e8a0ae466587db060e26544c2887d0c26311425981e317ca135c62e83ff18563cec4d58ad50e1a19421abc04f0632446418389950c2631141e183e30e56135a18cc613188a11846678319079637ac62e431992a6118466782b91996013c4d58ccd1366524c490804f08c2333c15c8953199626ac66689b3292633246b48cc506ae184c6228deb18ba0cdc66387db10fa12cc051831915aa38c453c8eeb0bb2419c301866119523a1c48a803b27cd0c6641a83370fb6028c4438e4b1e76150457285ab0631150628f80a313e2419c2ec86610c6a370465b4319906a1f6c6a98af515ca211c775906924d2160c5488a8b14822a4c18c88c70a821732490d059124256f24d9c49b2a1a351c222495388c22ebc66748db87ea0d4c28d449da8a61272230cba30573013c15c88d308c23332469c8cb119a21a47038d8b0dbe078426a873509830c4c25ec1cb0b8e0022230c04f057223344d18ccf114a228c88c80092226496c5a642b99932234c46d8ccd14da0ae461584610db24a6c654446191a6331415c89ed1006236c6668a6d0fda25fc0fa85d511ce13344d942b993da331c3098c4505724f849f942b991a6236c66689ed198e11844bf844f03ea0cb4027831316fe130447b84bd0572072c25844618c26311436c84611952376460744c191a6236c6668a6d198a13044a9897e96ff234c46d8ccd14da331402784810b8e254c4bf84c111ed29b63098c4507960f841f18c5d1856303c85e81e308c212049bf88f693db013c3098c45223e27b41e583e107c631746158c0f092a42f24f6c04f223e076c46988db199a33143f6895303ea26ce96b91cc92a71fb436c9235195123de81881f491b733143f688da91a7013c47b87f70fc230ac663889d00f6234c66748f78c26311446d8ccd11ee331cab68c0f03c6377c654866f20ce0f0c1f08e33185607d41e3c32d078d23de3098c4500f626cc6158ca907c24a6a46dc04f11b6331c44e8bb691b729b40279067134619a46678cb70e0a228c49c83c51335032e4ce94c509c5013e0278ccd0196326447b87ed11b6331247bca6d20ce268c3348ccf124632da46dc04f199a326406587e10fee331c61589a32096333a395c1e3181d013e0278d691989013e065804f199621fc46d88f70e561c9c46c84d491ef236c0278ccb01961ca44bf8e0703c2134c26a873907860cb433092771855236e0278ccb0c2631146c586dd0baa21a446e88e30fa20cb42668c2b0e720f8496b487f90fe362c36e85d510d21cd426688e290ff18dc3958e0711b24042395c5d525b607d446d831e8c6f1ca44bf8fb91c0d013e31b8cc9135633340658613188a269c66793611cb635a4708899d09c64f044cc8c5d198a1b9c663872b009e30ac4f691a6809f0c841ff804e8e5732dc6078e2b25e23262027c6e71c2232dc3098c4500b6134426b806d00de10d40f18725063a303c0278f0f1951194671891a7198918de4d58ccd088a4d84182408185820aec04080090ad64b8c31b46318fe6419a02dcd8b0c6213440f0805a8197184c62280cb11ee0f2c1f083e3199a31746158c0f092e120466786511745118636f8e890dba11844a94651865a174c47182938ca22d02065c0cb199e0a4c4694305934e333a149c0cb199e269c6658ddf195232645bf866f1f6e4b6a0c8c48d0525032e182847126c2125c248849b093244646398009019625946b48445198a52945d78cc9196e331c3958ccb106a21fc5cd85d11932362c0c8917919512e6e5d78cc7294a32dc6b48cc517361b64654939d19312e6e24c91190e6a13046a2472ba6c2174c70d88e50e522e544be40cb98ba184c6228ccd0196294c40e80fd0e562e6c70d88e50fa2419c330873703621cbc0f08e2b0b4627e4372472b8ba62e6a182c305097e1cac5e093610936446400485d319962f145df8d449783333c3958ba311b6236496d88d28e5712fc3958ccb17822f164d58ccc97832e8c667936112fa) (ReplayFast.packedGroup 6 0x229ca4984a50376032c66b9521038a05c40dc817b108e0b0c09e8f870b221cd20ddc8ff120a242c3af875d02f61f92065c1bb002a013c4aa93070032050ca4984a5115a032c41084af08564f0c21982f1038a401c633849d09ed12f61ad8a6e819706ec06541c1a60e0064a4987eb002a4c1c00c8897009e25549f69304837700540278955260e00640a19493115a12bc0dd84bd002a4c1c00c8897095e06ec0a19493094a4fbc3858e1126b6076c2da41bb802a4c1c0a180192926129457b804f12aa229c66f8897260a1f6c456842b14ca10b415d817b038205c40dc807109de401c63385fb20ce16d433089ce8197005498381430032524c25280cb06b606ec57b8a6e8377032c00a814306b6013c4aa93070032524c45681bb097b12f40e2900718ce12761e883cb1922112462741bb819606ec00a8143260e0064a4984c9038a05c424e806f09ef13dc00a93070032013c4aa88a719be195c3308df0899306ec00a814306b64c1c00c9493094a14648ff84f7127213242d944f7802a013c4aa8423a60e00644538cdf112e4c143ed94931982419c908866d27de1c2c8458c18837700540a1835b009e25549838019114e337ca4993c303820b0c25e8115024630649698cc0819700549838019112e050ca4984a5019620bca7084af0c9e108c34c81c903764fbc4cd935b120e4cfc27b4699802a4c1c0a180192926129444b8699039a076c9f74699802a4c1c00c870b292512f600a804f12aa4c1c00c81432926129445683c3097a319c49d83bb0ca30724803464f802a013c4aa93070032050ca4984a5115e22b42168a65038205c40dc909900e2401c63385b50bf70f0c1e884d3192116d600a804f12aa4c1c00c88a719be225c98287db20ce198490886d70e6512be00a93070032225ca4989090fd64fba218c4c91335032e00a93070032050ca4984a5104e032c21592551212266a065c56f003200540278955260e225c982814326b64fb200cc015260e050c25780cb00321d742184019803212bc00a8143260e0d6c7ce9118803300540a180190196168c482924b260d168e4158081105112be00a930716d212ba25ec3d1079632446fe8c4e895f0054257899d260d12be065882b002a050c41482c1009e2554983916918ce12bc66b84a50922002464885750b6a15ac1e8849d097a24e449b8cdf0faa419c33092110db61cba25ec015132e4c1a257c01501961d44414814310560b0498384af094a00242da84bd1fc24fba257c015260e12bc4ce44bd895e0054983814309222672257c01502864c1c0658751086320ac160911881970054983804f12aa032ca908baf019621449f740cb819610c425e8015095d12f600a80cb0862050c98395cd133112be2719306886300540a193f1260d032e00a804f12aa335c0a193071716330415e8c67257e24dc66f80cb19220f441d2cca306eb1f548bd40cb819639fa15ec93b139503ee53d87468197124422680ca803300540a1801b05861d7c6c283a5236e16d400c8d7f0dfe54046994019802a050c7e68d8500360b0c3af91b70b6a0e94689819b27121cd200ac0211da600540bf801906b60604161875f01f620c472f80ab1a6e15dc0c89413095d03ee0108ed3057a005200cc0211da600540bf80190eba00849fe93cd1136578200cc0211da600540bc86990d3e39fc9fe401580423b4c21885790bf6379c00c86ab12a2005499b864f01f500566f38579002903ee0108431003225442fd85790d5603ec66c94db1da60dd41a9834d2352419a1bac4bd004210c42fd85790d560dd476944bd886217ec2bc86ab1bce1304a9b919c88630084769835b097a10c415d8d7f0bfa46746ad44bd80423b4c25e91db26b615c46c286c712ad12f60108ed306b612f42bb8827086606448ed44bd80423b4c25e86ad0d5217f416189c124b635fa25ec0211da60d6c25e885f233a255a25ec2bb23fe10c418982f1105e242c25e86ac802b54dc2e3875d05765384178842f24aa0c4c00a42bd82fe226c9fe401980423b4c3ae8579057a006c010801923b50af60bc817f057a378200cc0211da600642d185fd2b3a1aac0c885710af20d6ca6145a380423b4c47480211da61d742bc8de7118e07240c885a3002900660108ed31242254c32886a5034a00641a689228ca34cdc32886cd12cd254e49080211da623a61ad89228d4b17f40108ed311d224840108ed30eba15e46f388c7032251142d1c2c12a12168c35248c78042231a491c0211da6476c8ce88c7032247fa490c5fd00423b4c35585710af20d6c6ad935b23b523a61ad80c6918f33b4a0d9307011e17f42bb86ad011a552a45dc67525411936491864d114b229400448b3913a396a443c6730c1a183c06a881a8f7f242c48293d50cbe13c43df8538908f1d4442e849c907f0cfc9068bc888cb119486e44038a523fca1ecc40307b120e66268a7719c50de6010804e828f0de40a34553902a154c409439f921a0e7a12fc25f00a520960028a5283f307e4a3b47e586b62094aaa47bd8b4622ea395c8291a1a15bc6c780708e2f178c820863a8e1b168c2ca882c8dff0b0c92d813c8293524c0a446cf8b2618ba328c5ef032256742bb86cd266e1ab49ad82bb098210c448694b086b31d7c1ac4635a05201c2309c33902ce2854ab7455f8ac6157c3f244dd922a)) (q (ReplayFast.packedGroup 6 0x11e63ab920a88df1d5caf64423923656621fbccf727f90a2e1fb828a847737ac11d44219232149a1f7c89d172d0f7e48a919a876f1d5474d437f927a52521b9d54727dd0cc6703935885f3020417c4303922e1e2a049c74f01250b464898ac0857f13949ec42bd837a3aaa15dc93b27490ad6181918d1a0d008614b89b9191e1f6c61e83e3180e33d49f7869d2b1a008449d8e031cb6323416890590bfe11e4642887d0e8a0ce49ff8c80852f428c67a83c3052e045c34e8e5b2c022eaa14bc3c319ea428c61e83e3180e32041458c850cd20974051811b06e60dfc0e581c30cba11c424f869d2a4e243c635916f0ffa2ff414b8d1b0a3e27546d5804e822f447c08b429799ea0f0c43e811722150a2e08f8303231a0a2a148c6a9009d0a2e4a0825d0cba0edc48680e90a6603dc260865e84d71ab4027423b8f8221da0e0c11f060646349cc8d0700a60964ac081c106160c4c48680e909da20c208bc7fd04ba24fc7df8ded1c8a13c4486811683cb313c1ee8c908383250408f83f70779051614f83ff009503ee07c8085123a0e041ef862c818f2c543e24081912e020425a81150382031c07d904f028a1eba0e0c115063213d2063c0c7022a070404c87ae8383031c44b8115096a52643d7814b80421d5c38981cb223238e418585af2bda13b48db40c7912e020425a8115018e433427a8145a94a05120a1c73d0bc645ec3348529028505160a289c9029606ee6408151a2f632120a5c9c9276245ec4d68ca2828b05143618c66828b00540518021009e27241e88c6b19123204642833f0e7a14a42f18669028729e4574412fa9ea2af2063c115112e5294040808d0e123ccc2e9899711fa04bc3978735018e079433f92dd00da18bc98691672281031e44b8709132e24244828115096a42d479981df029605447e88e7f1f06168c2ba80c6825f225c08a84b50e1242d44cb89052bc2242447e83190ba65294040930b025e06840cd81a70e6e35fc33081a7034a19fc0a1946f1a05050e4e48420825f225c01086e50b2a3e0a08ac12f022a2ebc5b183c50ba6225c78a8993010212d4700880311ba239473f84c3098e3ee4841873721424b5a097c115175e2d8c1e285d3112e3c544c994a5065a386c73f885703c23ee439b8b7d26162d0433f411581022d2444b8f15120e24145bb8baf294a12d4a8d80fb09c6235c384870b064a2f4426a83c3022a426c41888291f063b2415f925b08ba2cf40cc823b025e050c20294f500963edc14f4143a75e1472097c3c30c5e04bc700809520cd04be1ff812f0a7a2b1208ac89709c6546c46b8bd107861c240408baf294a12d4010811510aa208c0a2857b1d5a006c13583ff29ea131208ac3c3064a237c3e8880307fe2e9a040c89700421d444288115105206ec8448b490102546c27185bf0e164fac5b08bbb1741020644b81bb1e2a02045a4875110a220a4a52814316c64c644c99191295506ee3a8889710a220a408a80211fc2174c5b081bb22b644640048997094a23f498c41bb912e214408a8fe10ba61d4441480210baa13cc2bd94a5096a266407d899d09c623f439182b503761cac3e887ff012a33f48334081822a225c42880ab0ea220a40408021092242246fe951b1a960a5c80141bb90a21d443ca8fc522a5050e49b93570ff22c5208ac85125c9032e3e091190116023c250835300420af4995830d0a8100663cb8793123629ca00ac01520da00849de4015802a013c983814312aa0064a4988af114e225c2529305022a006c0658353127606ec1e083bb04d20fcc9f641bb802a013c4aa93070032524c06588ad0ca104f674f8ca28197045400a804f12aa4c1c00c88a70286524c25281bb0196335ca908897115e04f40e0834d12363d74215817103720aec038850f0f3608c4198898283830054027895518ce04549838019114e050ca4984a50376032c66b8cdf112e4c143ed8c4f079607042888ca3246a544a0e0c13d002a013c4aa8c67260e00644538143292612940dd80cb19ae548414581c10f36240c5328d46838300540278955189e045400d93070032050ca4984a5038212bc53941c1802a013c4aa814300324c1ca4984a50376032c66b822f03810a2ea4984a5127210c20e0c015009e25541e58422827b0054027895518ce04f40a1849d038210d408a8015009e25540a18019260e524c25281bb0196335c44b828b0a1e4d6c9f7428b802a013c4aa93071272330447e8c4f0032229c0a19493094a06ec0658cd72a42337c44b93050fb621f447988f10f36082c1b58ca31496358c2a8413d802a050c00c9307112e11249f74115802a013c4aa93070032229c0a19493094a06ec0658cd72a4222bc09e8519022a13241458c67086213da145c35b23fe10b41e083bb04d20a441f7828b07e61e5423790d512024cc227bc015009e25546608143260e0064a4984a5027a14641ad91ff085a06ec0658cd7114e337c44b93050fb612747418c1920ce484407c891901c64eba264c115002a050c9838019292612948594115802a050c98380192926129409e851906b610b40278955114e337c44b93050fb624e449d8cc118ce127426481151d063062264c0150286013c4aa835b260e0064a4984a5027a10b44c78897039a067c2648c4f1bfa4fba264c35f03b6480209ec0150286013c4aa93070032) (q (ReplayFast.packedGroup 6 0x30e1aa80c307790d868b9865e80431d6c3ac834b07e227f432e802081e7100c49b80f3095a313444e87470a7e49449e393d1277e1eb46218cf5038207541b042d3926e0b4c4cd414b914e24dc77e814b24e1100e61f80f3187a100c67a93d111d5100e0798403188e17846248c3d11d637c4330866f0cd2310473186248ae7162411d4403989203cc61e84030ce2201c2b9481b8e8a222c6db480798760204625874506f2257c0798c3d27a2244c4318e572a760c7461c838d1f9e1b7c1768c410bba0f3460e87ff0c8e1e5c3a985148ce3100c18c86708fe71f848bd467181e6178661e8573935a313a256c0f3135e30f220fc2e31055100e07988eb18790ee63a2840281e7107c476841f01e635a41dc441fa71e03ce25680f3047a107c2b98c1d187e1fb43f08c47189224dc44e8f4c8ae712b4079823d0ae6107a11ec64927c24282079c4ad189a03cc708823c81e703cc6b488ec895b12b4324841f0bc231343f98c3e8bc31f4456b88a30ba623941968c1d0ae71fdc61f44ad8932446456b81e3187e12b42e9873516fa2d048508c1d0fee107a256cad70932446461f81e3189a1fcc11e867b16aa0e9ca00423d847a107e25685e1083d12b62b98c1d095a419a20fc41f1899178661f863320ce198433a866f180231040f18e63280115ce1b08c430e0a15cc56b85d322e230046c190668ae730fc9f08df5180112b62568c4d050a310c3348c3e8a5f091cab98f6a895b30e420f89390e0a03141ec8e112b7a312c6248471256219c220fcc43118223b46b480f3047a0d868bd8c3e847b0de446088ed00b21114625895f175e44dc6248d69225603cc62185e3047a124495893ff187d08f662190a106c223b45d78059088a08f456a9432882f428424c832106090ee607984971276044c62183b920ce0f0c72d933925d21fac5f283112b150ee63368c0103c60ba41cfd14725d108f61bc8e111886178c5d78c49014626744cd89b3292608f462592b102b90d8661c911909320c84182836107fe300433688ed1ad203cc8334361a23212641bc85e30dce134426b81e30e42300433688ed00b2113c22285ff077247dc82c93f9229d0c161e190050c910ad638c8127024a3704297800882b70ffc26c81a302b5070671c8416823f0ce4a7940218e9e0e7a003c0a3187a0a5c67a90a307c6322c60382b5000e32140e08305023e1f0464686e70e0a1bec4a3895f0e8a324c640847111121f847bd898c800f320467a802127a2001a126c1b50fc9001e61e83e3180e008467a82971916428c15a881b0cd21f840518c9323b6001c4ad86eb0ae624b46468aa715560f7c6df8a63150a358c641858b26520d843578e891e1a18342f082cd1101001e67a8cf3187a0f841f18297191600848518c07056a476c649881b0cd21f8446080a307861b244108c8306c22aac75889771d7a1b9c0da898901fa001c17a824d03b21cd42e5841f2a76322220fc7df1cd24b12126c6c90012174c39a81df1c0e25e44bf88fd1202240c35383bb083e12b2003c489100e2a040038d97049a1ea21b0d1db1926354c6b18edd191a07c44898c890e7a1f7c6c98989130e0d847cf48218cfa17bc312481b8bb2176c2f18c8306f219f431291da8fcb1e9c17f824d000e201a15ac51f056a520c64247c180a60c120a1c0a302850f361e6922a8e270fb438940038676000a06cc7fd01b11eb69e88a248f17380c4f3471b8bba490a0c9c7fb0325081603582048c4b245431240bb80d602ea2d1c0ab0b4517ee45885fa88531d6421443098ea60c2207bc93d01ed13ae38184ea8dcb24e47d846818d021c6a355c6810dc9005e3408016830b1a040c2457b8d0215ea027c6ab009d1a8e351804e8d4f1a9c027417d82fa013a0c0c181009d05de0bb804e8d9b1b3402746d18da2013a36ac6d5009d05ce0b9804e82f305e4027417f82fe013a2b6c56d009d1b4e369804e8e231c4402747018e02013a37ec6fd009d1bee37d804e8d971b2c02746c98d92013a363c6c7009d1b16362804e8aef15dc02745698ad2013a2bcc579009d15c62b8804e8bfb17f402745f58bea013a2f7c5ef009d008e3ac893d003614cc97a400b8046002a0a1c7d702851cae4b088c48aa7257c2a94723926637ea389c34b2a31000e001884e8dff1d3c92640d987f203620c6c01b0319084605182108dbb35a485f46c3927e3e5a29dcd3b0a75064e503819282170434085438987f20e22356c5e3110504c61a58130856724fc15945b98b722d9a354c7631a511a9603691a0840b069c102469f922e433a34cc6dd176915ce2f1857281770bc405d44e589ca3bc2328c4a72655193e8428ee28c8f1ffc96f45fb811e191a068c02301a117c649f89d682d724cc0b5442992161eb2080c3dd22bd01de21480768003000408045b583964f7a2d9c92b111d02fe1a980be8b5f24cc8614551923234c2013c027103515060298f388a7b124c9674051926e0142184c3510611149e24088da8a3b0fec55c45198eba2ac227fc5ed11c113de48d89fe89eb245c511439b8e9e0e6a07bc75901ed13ce4978ede89e3241c27f410586a60412275c5ed1ba90e561f683948993241c58344c788be3e6a262d25b2a21130e48a94e688b3244c22c44c1927e4b2225ac59309d512be48d92e689430fe467f449f8cfa4fa224ec5f1262d) (ReplayFast.packedGroup 6 0x1362452c91d06a24dac042475d923a24343af875d29fd22162b8882e8b47168c68e437788920ddc9398191001205fc7ae418182f222147e88180910b15e43ae88288eb71d6c7b446238ffa0cb40f18da927c24a64871911f27aa1c1c3114305860a4f8243ccb5514e921de33d810090e319ec029918d00ae24f449844bda4e61d5c05588290aee15e42b8819100124d6c25e43778eae22a41bb48018ffa410a324c9a318a10f2e41495e10ae201c2080c0531385010e02183cb01e6314432481008d4b1b244bf4649a142192467a83c3065a54e402183cb01e631443248cf5047a078c1828bb08cbb2ec4628430ba4b6078c33e876921161ce4038887926b6072c46580ed022a12c4314830b2bf1046649e8119041e19622e5c6790ffa24f42148b3b2bb511be004929508dd112e0f193fd053a112a2acc7bd1b15118e0f1846310e112fe58b926888c70a7443a859d1419112e7448a0d0d4a1674038429d864e0bc4a9f4101934e5362021ccf521420f0c3248043053a319419687ff020231a4573841710c62194924849921c6002220bc32d2532410c45243778aee20a2190c74f1675040632e898521420a746328cf5065a30e432483c30202078c1829538853b010c67a89ab1ad2319a126c5770dfa1a8a0fec9190aa203b41f240b1889611342a840578cf617da021c1fd29b20a7467a832118ce07f4a6c804329c602c432490a10786078c8bc8baf2a7e134c02b8327092219bc74492b1049a314a190c1fd29b2259472141fd808619248508cf5078636a203ac5710d45010e61c8649214233d4021807518ca1ff4630810103c607f48d4865d060b362c231844f1c0e51c42ea8b5d2892452447b41fd8c9233d40f1841722320f142e98b7d0e6901d602188c1100212fc67a4043a9c6010c03a94d91c8633d46c5844f2562314ca3880b10c9233d412686610cde33e462c81fd03c64602126c32118c21cf405887ed049a0c14a6f424d98c202c461c83e301464284138852906ee29e49ff8f9f1d3a2b54442824c86ef178c1bc829c8643258c4ae9122860b192467a80c1053b269c8d44075808631843248cf5214201d44ab85d51b1507f648a887680eb428467a832d18721924633810103c646141e289a32351010e3248cf503c6428467a83c300860c8412d829d266607f400d83050116023c18995db0f9224f429b404380ea010c05894e30fda30e432490a119ea0f0c4b3823d065a46140c8800918a6472c0e591a906ee258439a89d30b96175402b8d8b0a0e319c2ac800515052586719865d9346319a311c32d22e224f433d85d50cb21ccc0ad8d8b1d210dde0e581c7078619843378cf90cd225841bb8c59127a382c73186230cba24424b3ccf529b212fe4d38baf18d101d68508cf5078601d419684bf29b2269c1698c6892c3198467c80530e65255e19691eb10d2381c6c58b4692ab0d7c1f08206908f24ec92943b7a3ba33aa158c0851afa0edc158855082cb1ad40b288470c19254e357925d0d91196e4a08fc712a5097e4a0865b0782195c12f918c92a756bc1dd49519daa476a4a3c9071e664f2a499d34f076913be32b84ef0a7117c63a787f90be124be48c85391cca108431682330c3524ae36b86db0db2250474890aa92471b1c36580709243069c3fc90f715e64dea479d37f09011c864bf8e890e421c7c394832b0b8e120426a45c18ba617047dc94b491e3174c7dc48eb8ad20022188c3250622238a474c7f9148d2386192830d11c5236e0c280b8919305fc38081db0d4e17d488748c78ba61bf439a48c5880a134a068c74b01a122be3fc94b8914f113c4bf8e8906564b6c47390431d8a1cb4451d0bb0011225e3ff832d03b639648ec488188e24f82406c66124de3be23e5d3850baa45c2276c4ed22a903463a680d08b5f298458d87ca891b49d418e82ed00de1d3c49b888113c6123428a448785b216bc3e586ef1076121cad343cd8e8a0f323e5c4130822059c0b2880d05560eb44c686ef090d1b563ff86d48f270cdc10581e310ee4cd498580c91c3a0dbc2388a451a4e353a38ec7450a523a72388c91913b916561958325261601c488c81e10e6515f67a3953521ad12362748fac88671d3c3fc900b0f250b9e13586a70b2a15f20c6c35b00123a3caf184328047008c59687110be1051619681450e3905ee49e874f0ff61f2c299820f0246012c112829e82eb246478987f9110605ec9ad90f702ea123c246911f1c4252e483788dc82eb1fe4441835b123243dc810888306b61d3c539842d02ea38120bdd35b21ee1fe43a7848b127e28840c681f9085e05ec0ba911f2be201c49ab85b705cd223e3aa8fc0910724643a985110f2522063a787fb2b4121de2f690ca906317bc94f46d584623b1c1c2879688131b5441840c383ee089420480c288670604219485f92362322427c91b13b5211e5848a988503122c215828127ba13447ff95e890631b4c0384827830a005c0704823a4522cdc0fc482192f625e43698d8a900f1cfc1568213049227a2372c959131a4b1c58c85e914be104c50f84108ce31a8ca78804e8cbb1d6c3ac80e28bc3257c53185e10ac61a322f0ca6314f247141a287b48b1337c466f45738ae603cc2c486e5288116264198183922e060a256d4f5060e0252201d31318661fdc65043f18cd249da104d36f0411)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x282c47d91f5107e291451d82490c261d8c6e98c51086e3b840b383db023e104408882a9043e27ea309c0310aa732d43db8cd8890f1bbc34e866b0df2158c3cc87790bb6416423b80a3006226a45a58c83191a31ac64585dd1ba649d419f8d8711121d140ae91ad187a10d447d8a1523ea2c6452290ff0c260dac1ae8a3b15c6092c24385528cd719ac377c9a918a919ae3cc93f90ac61de42ed905908ee028c0188b0300864ac44d48b4b190632346448c6b187a322c2ee8ab711121f548fa8ac7148a4b1c6ce8eef049643fc37786f10cd51de636485f50df604bc3538961069223f43bc47998d3a00c43cc8c93196a31a43e9865519b11f4e1e887b79eb232923ccc6550f1300c46e980430f12317c62c8f5918ad1e264d48c83191230f47c58c808f0331a43c08c508bb7176c34e93cf19b2374c6288c69006232d43c0cf8b19491de623a865f0cf63d922edc69d1ba64f3c923803100b226a46418c8918aa3e2c55745638d3a176c4298dd30ac6244c9e787511b5e3b547e78e890d920b8c370c2ed23d220bc273857a8bb71a7401886e10df2176c65a8cc319c2199483387e1155d176e370869d0ac64f3c82c847710c6028c01889a925f24bdc6418c8518aa322c3a2833f0bb6254444492c70dd61b2237ccdd300851b8634e85630cab218c48987f90e9e2a8479546518faa0542312c6c90baf05fc38086a68ac700c45818043012a2abc2b18cb519b2330c3f68db08ac7010c05189a91e363222290c3d109bb315c3f68c5e8987414c60d44758bea1bec32a44698dfa0022233c73f1a4901de22a834d122e3a243648de500ee273c070807886cf38c46df8a7906ce364a22cc73d0fbe14a446143df8e0200221c6c5dd0a1245b2097c6fb0d9217d435140c389f6158c29089ee80f3559407a91fa8063030c26184dd006204bc040803b08d2068cac683551d1601e4a7a82c99ade05460219066825f030c1ef869c818704bc22c803102a21b648bc803b2a763f3c234819f2a16198416480c3008603a67b19066818705448bc812f08b200c401d8469033e1b64a9d83550ef224544bc8e5b018603a2164c6d92a760d543bc891512f245e41698937273e1d3c49b85d70e6a1c2c88c884d1c721e2493e87b683b30754833412f82a20d540ec846700f253d401893d1059203cc1ee930f193604bc64e41d9859205441aa803101e60f7467881d9174d0b260a883550db200c407983dd122a0b4c14b82c908ce1eb403c81d5174d0a5e49b90cd1162492a0a8c1510db21a74431895082a30e3414b80310d3a001c5578ef302a10e3655782971de600c434e923d13523144a938ce718fe04844cd8437071a336436c8915106645ec6618f770cee0324313836d09f2347c525429780621a745578475052e32243f6815188ce3ddc0a844758d3a00c455789a92a4e09ec37040e990de3a640744461867611820b3c96302ce11d230ac3390f561ed451a958f077d16f62de857a8c0731ec7d28ce287a70f4c37c42099de62e3a0c0c18102fe226a0dfc1bf1a46068c26140c381f2006c487890b1f9e24eca85867d0c2a030c3cc907f21020822074c9150c5e14443c080e9108d16766258c3f188631242f186eb271511ce652835719b1119e36c897488cb1d3c94f43dd87ba001a03cc9150db225e433e886d00f10d562f689390cee1c1432542b792c62bfa0ecc07901f2243c33e89150db225e401d8379006221d41648fdb0b3a1a6439781d90e12446400b90cd1aed09ee2f686770c4906fe7ed8a50837717bc0d18199056e18ba018c03106aa2c0c23391788063119436c87d300622c0c1bc936704f619440c194f90d3e17fc2ce81bf0cee01f46b781bb135e11cc49a44658db2180c23246e1935233641ab8cc28ca327040c1446792760d2c87886e108ce24540c18e5b0b4216743c581bf243a1cd4384870b094e19448c494f725c204ac3d8862e8a4b1494374901c926b416466a8c7b19c6305c6328cbf067e1cfc49a49d9994a1fb466c49d7abbe289a15bc04f21de1a9a03bc2b7212601dc00b49d5894a06124e8c59922e9273e00d91fb030a022c8128076938303bc33e8de910db270431446178f56128a301d0f108aa245430b886d0a26180c4ec862e93972d6c03849c189d22dd2325c9cf254a370230fc94104aa0d2c1dd9265024e00245ea8b5b010a187c3258e268577324c1f38c36806327041e1891522f243c437082bb1fba00c407c92090c5d0aee8bc90f10dc2119c4e0834b078603bc6e9869d12760e3472d859d037e487439a87090e1644648c482ba86ab1b6411a878d0cfa00c45ad90f084ab241c2f680f9027609541aa49c38ada02124e0d37919fa04ec6f449bd9346419c62783e31831261e60d8ca519b231443f689869373078c33e87688f9b122c0f18be50cfa47243b4832b0f9a52da4d9c6691949266e731917b194925ee4bd8d8a9333098c1aa4995a7a2339a4c9c33706dd0e7ea2088330fce26bc646818301e6263c0f1906700860e7c4aa498f982a261e1f1906693071f5c6c6497b80de259e370867d03c628342ce8fe292c325e44be82f10d461a9c6b8955a8aef15dc351495d8ba6006c1ad8fd11b0a0b0c9c4844d0b7e480c39a495780363f446c2806d0af5007e48d801e926301c47bf838b0cfe2c3a454c6c712464e14195885703da) (ReplayFast.packedGroup 6 0xe617781968063001c89d845f122e06746b78031275a065c1f6834b0192082c01c89a7196a339c7f78cd9194a20d457640399ade32c466a8ce3284e3c7c6504031800e44ec22f8917033a028c03f86af0d9201dc82c8031134e32d46738c7f18d23fbc66c80830e7e00e2018d0591ade028c6588cd519c6509c0188ca10e7e0fec5f040778dbe001c89d807709cd01fe0038d4900fe12ec4d38cd518ca4c7c619419d800e35a40ce4265994a306c0dfc163186d06761818007122a1b6418e8f77128206fc13286770bda189c0ce89d10e5e1ce438181e31cca3b6a132c6771eee17b436c8915000e35240cb80f10f7a207a0dfc00709d6120433b85ed106e00241328b2512820ae436c89150c4e3ddc0ce81bf23862d941e0431d8036001c74289150db239840d3839f063a4fe46789059134e04846618ce1076e2c14652431d800e3a141cf8cf1063a006a1cfc1a70db2001c7428613073e3144adb83e3183625ec33e846312fd0e7e4d381a70036001c74289150db2398482c80a319d633546718c7b197e313439f83390dd61c5c07e80070db20c0c6b7906712aa0f8c3228c1716ca19f4225431d99d6338c65f8ca10d5a3372181c0071ad2069c16442f198a22b0c60d403198ca15fc01842d19ad2001a0efcf271e3906f62068cd8834f001c48a8e5c833f33640a4d277186d00c66758c6518f611fc49a401b800e245436c8e611d0a17bc4108d6922f20bc4a838d8b0ce22ea2003c01b000e052472b953b034e06f433089130062491c744845705da02543828e11294a1efc9dc8d388307164c2bd4149830606f4018814883070b4400d89130306001c1bc92751f9e077c168819f000e06f401884ab12723844a528a7123c9067e0c1801b000e49d47e781bd0cc2244c018848d1bee496c0cf950a85a30b4400d41bd800e006c0de8e572a76069c431818301e60f7448980311d120bb483387d11a721e5c3a98e7c8437552466e41bd837a060c00380f307ba03a20efc8590ea2158c4bc831d115a0b8c1ed41bd80361d3c4899275037a54ec4318920837b001c169801b05a2060c93a8937094a29c43a780f307ba244c018848d1bee496c0cf90670fa221348be87348037001c0c180f300620f7400d93d1094a33c48338149860612aa00dc00706f200c41cf866103be020425589390e0a3844a5291330c960524480918d037a1a6453e801b0e6615ec744925b2a09077e1cf86610436001c0ef85b512721c14708804114e2186632592ad09dd16d6312839e88af001c384910283bf1984003837900620c6425589390e0a3844a5285b52642192c8668901231a16ec5aa8457235e077c744925b002e424a255c26d0c324a2221bc8d5222a31ba1cfc21b0306001c07983dd052f40e4833421b800e0b4c14b839f0cc2086c020853f0955086e1cf8183000e0a5c95886550cca0de42ee814b20b217fc07983dd014600c4136821b197a32e488484371416047ca658ac70c1630a43d693fa8cab001c0188c830c4a14fca144625806202521cfc0070caa052c14b85ff030603cc1ee839f0f5a07621cfc0f307ba0e7c644840d191d0e7e07983dd0c4a03cc1bc85dd0cd61a7441a839e8d3b028c3018a4520ce1dac770466b935e17740518ce30c061cfc5638f8e8cab00c46558c83000e0a5c0c180f307ba50a493b87ad184d0a5e14b82d28b6b54346af42e592761c2488c84a724c9060e0c182e50caa0c0e00380311c063be2172c4f5060619540c18661000e374c70880410d3e0b94255c5b5095519560c1803104da374ca1486198cca4e6a0c1c3030146001c1bc80311ba6060c41984f50d3e0b9482c85ff2512189430c8e5b094a21f432a89af1696323464582bb190111562ee80a31c6236fc5708a7908ce204c40a8347068a082c154855f08aa3f7232ac0071ba613d43128619094a396c43e803125121a7c17285ff20b2060c41980a306f22dac6718cdd05763282312cc89135e335230cc00706f200c46e984f525121a7c17285ff030620cc0518619135e1f9c6468c55067e363464046199ba62b4c309cd6f20cd13d627a86df244d129672d82d31162129a22ac6b51ac10b960c1891706f211541a6897d1d120b946f29293245212942edc01711b5161e29587a10cc60aac4468a8d0b0d085e39f883d042e1dca03ac6d300e9158e42c891312f236bc0d38751105620a41718d7100e1139e22a902a857717743a287d71306141c7538771068e1ad457d8ac68223014c04a40078062001c65a81eb000e2c0ca93811119c2419c3f08ca482231a7432a8007006232d40f5800719b20444670869d1ba6549c6f84111800e00c465a81110d3a205c84282bb22ed07c64198e070ee206240134007806226a464184e713521a740f886551916374c00386f689cf19bc64044878bba1ad49b44469812a32bc6558cad194e32543ea86ac83e300c458189a91906322400381f0879b1d6471f4167a48e240431286c91c0e25cc0bc8b3708d21a9a088c69d0ac604446e980430f321de40b383cd0c2511deab68c1a82cf374c4298913279e1d446d78ed502ce3f3c3708e8887b720bc2bd82ed09cd0f363c4869c843f320c64481f19eb232020b3c1f10c3229f2088c5630c66028c34e80310bb611dc82c87990ef2121c6498cb518d2339c63f8ce107a2177419f83cd0e8a)) (q (ReplayFast.packedGroup 6 0x177430884fb0ffa24f439d874d20f22cec833800903b60baa0d2c011000e0cb43fe819700860f643db8011076e001c19687fd032e006c1d181a50d920f0637d85f512c10ede003829307fe188a0d2cef903490e8e0038011065a1ff40cb8043003624f447f890120f22cec029800903b6203443b81a712b617740d28b5f18be334c6088f3f188e326c06b82f706d211fc12e861112a613ec47b88d30f8e08fc8fa874d05d6419a17bc007089e0bbe0c884d485d7035c2ee895b000e1ff423f825d0c22121c4a985030a9a23dc09f88d301fe1f1c320823f075a13cc21c82a9133d09763fe8a991546349c52784f300670f2411f8032834f001c0ed86c90d4e23dc0b98e06834b010c4ad85dd034a069c61f8b0118ae0cdc3b641a780863d620d2d12b0e7e327c3f6898e832f0fcc145804b1d2902ee3fe89f123ea354c11f87770067082c0a2401b800e225442994248023001c01d9051017635a417786d9032e006c008946d0745006e003803b08be006c6cd90511d120bac5a68d6905de065c36f84f5175e245c70889390e0a529474091e50b7645c430280330cbd044e20190668177001c01d84c71b36245c1fc81a7022601c414e80ba8227001c00d803b20a2366c1fc84c50932126c004849108be420c53481a5121a468ca2f8fdb20ee524c4cb403b800e35a400d80f3000e00ec12e82e902262554a7a82f684bb001c00d803b092e24ec974933902261fac8b18f8517ca561a01dc007003600ec1db83c104ba198404a8e1112721c14a52849b1d02192c32b91e516aa46340f181288783001c22288fd26c21faca49403b8086006c00383b719e20d548bc803b1b16259c5d343b780362ebc00341dd87f60774075816082ef14440bb439f87c646e216fc4810cb50b26240851a85830f8c60a42b798160f8c62041ef8192128205fc5f50d461a9c1a494d480630d24351401b800e35a40f78031003607ac65a401b83de336467580310cc2001c05184b3122a1b6400d90b11cc2257c05f8c37034e314409095b70886469c10c85d915f22b4205fc00703de3a140188661056e306c3368e63017d016e4a0800707e6014c249853d1f0a22dc02d890d1206243c32990a68213042410342b78db2001c2318fe283df0adc0f78030856f00c433082b70bda02fa008c3fb03c6004215bc9a700620ace65f82958cd232820f7c9a700e901fe00384451206064481692611d1201fa0cec0071d0a02520b8c6c9025e1bec23a872f0b2213b205fc6d9122a001c8bc855912f101d6658866f194100c60038d69006100e645e8c368063001c0188039227635bc05f8c5100ea01dc833407580ea00e205fc031007201d44d380071ade44ec626829520cd01fe0b881ee80eb35bc003913b02a100e6018819d000e01fc05f8ceb19b2339c01c8ce1076e01d46288df100ef56dc1f18269183501d641a873f196a2dcc0518007122e117c03a8077032e0fb44af85dd18fe082c2338ac7159e282c6e4834728561ad457d4039817e336467587e700fe00c401c8c5120ce06f6adb83e30516306a05fc39f134e01fc018819d000e028c6588ce312b21cfc0de8cf119ba02fc6268df1052b0f8c4aa8c1704d3078c8a387c0817f001c03a93ad032e0fb42ee80c904160b7c4f88a171aa6372405f41bd8072313430983e312aa0a2c60b40bf8ee6254c4198d4880ff067403f8ceb19b2339c41a80bf19c20edc3288cb516e6028c03a807712be31fc15d8ca4817f01fc66c8ceb0fce31a40a88007263e543c61b407f934e01fc9fc8cf119aa337467189590ca231940ce8cb10146001c48b845f00ea177498f8c3307f22f84650407f934e335463282c9000e4c7ca878c3280ef245c00380771cc100c60ce8007014600c4678807f2276111447e8903052a32d46758cc31fde33646708c510e7a06f405f812120ce56dc1f1853d18363f2c0048269056e29e45058a8315aa2b1c22c8ca4837b06f4628429580fe00c40ce89a7000e111447e8903052a02fc89d80a319aa509c65f8c4d19ba1cf463d8abb154e37c44aa83e30a7a305c7e5800904d250144964269800e111448086c9049902fe003844f09162c2c05f926115ee0fd41f982c104d257fa14ac00722760976678815080ff00c40ce807f196a33ac6618cd919c20edc6738835273a32920ded00918d101fe018819d134e10949fc8cf1000e509c65f8cdd19c6256430983c305be4ffc65040398072001a03ac917000e1b245174031833a001c018807f00ea33ac7f78c51078211143ab8903037a0f0cadb83e304ba204460d84950902078c14a82b30b8616dc8d28735170a3a221e0cceb19b21f9c0ce80070146339c39f883520ce0f0c05f812120b2020c8f7407580fe00c40ce800700ea184c1e084451206269c1e180a31962335465f8c4d0dd625541f1825d1022305c65084950902078c28382b30b8616dc28f87350d5e545203ac07f0062184c03a83c187b60e7a03ac6c9000e111403a890112060f044aa805887b701fc3098031033a269c00383c3017e028c6589427189a338c301873f158e2a646b78ca10a0e4d7a1e0c93f07e6097432288110a7a0acc2408fe70aed0e7e4d38cd4863b536c8334075800e11144808074860717748194171800e113c247897f085a05c469140758e0201d435381f502e6348a03fc0310591) (ReplayFast.packedGroup 6 0x23f4480805901ba0c0c08187dd24ed040e19b82190fde001c25989650e7e011c5a9911d141620ec52282da81bb001c0f1867b10ee014c2e98b550c6d01ee0338393008601eca25927680f70e4c958800702ce078c09987ef0086256c460801b09661cfc03d8219008e2d4c63792770cc2013464a8063018628a452984f32172090407e8b8702b228fc06489931496354c10b87750a960a1a061c2190e7e38c471b82170eea3e641b78505087627d406e406394f2282c5298a452172018c1b7407b9882040c98f40678036019c6168207184e3d6461240678036019c6238cab12aa4a6c64d4067800e042400d87ef00ce113c92388fd120601ec4aa80c320ce055662c866f18ad030e1fa828080f7001c61c83f50199019e00d8067195e312c4aa8f59193d019e3f780070212078c4ad801b0e7e04441e1804312aa44f47198b3f188230ec0aa85dd009a30fc8bf850718861674375893f02ca019c6c6807b106603f45b288f711e60eea033c5070bba001c39f81e302660cd41a283471f9600242e987350b7e019c5638acf1b92030c308893313e5019e39f8007042e3bbc3ba81f100ce07d426d928a8223001c0f192770cc205540ce8c5907ea44f471981110e650676023866f067231b20aac1031881042600d810902aa309c0ea801b28762ffa0aac01b021206746058c110fde0554833419d82ce311c655801b03aa414a0b3c01b02123be493b403b9bbe00ea02dce01129d011e2ee82190fde1cfc79890668037028c0038d690022016c003801b008e374c0218167033a330a0b3c0470022001c00d805b0086059c0cecddf175e025402a4167808611ca023c01100360af49e883c119c24fe466c8ca50faa059c6e9805b1986178c00882bd19c214a43348ce7054241641c98271024231440ae917b160a011c38e8ad507c6222c37687e482cf001c6ef82c080ab40e44a7404780220a8482c85e3057a33840908f9f0a52329200dc01100b6261402381a51ba6006c91e867f02ce491c48188fd11fe001c19687fd20f2229c02a89710e91059e02194f5052d05469238903000e113c0b386a48037011c0088985034a374c021805b29ea006c65c802b192d006e0ce86eb0bc6006c82c8011000e016c4c28047034a53d419692b105361ff40a88f9f0526147c11f87c9297221f446981db258e4e3423885d51b1613520a8d2b100860544a458c7482a30bc439f8c5f02a23042178cc6302a23052149d2b10086178ca7a807b14f20a4ca42429ba7f24104893419d8022261402381a5000e0cb402d8dd30d9209ec6ef804311fe23f4480867f033a1ff483c87490012069e38081a6834b0694003429394a613cc26e9066833b025414b4055800e113c17b8191204e002200dc047000e00441b280430036016c0ce8296808f001c008832d00b60fcc14982a10536416415e93f920720254160830308d201546688cbb18ee327437583050b3a0bc419c841d008d0c1618f800680ab0a4c14d8011057a016c00382c108d20c0c04a903927f20a8482c83f3130a0c14768841d11123bdc02a831f922e0e32182c2930536004415e805b000e0b042348303012a40e49fc82a120b20fcc1828cb9197a31c464b831f019a310c1c6c45f17c10c7e55b90671b962b1c88b430585260a6c00882bd00b6001c160846920724fe4150905907e61bac5778c6d1ba60bc6234830327f20cb42ce8339008e220496342c1800e0cb41f983b700b61b2413d88fd120614f400485d30dfa3b5a15ec00707e60cb43fe91bd000e0af46c58869220a25e215ed46b000d09ee13d80068543001c1f9844f0916342a14dc3c100210a4e0038ddf002106960f183051681054623f81de80f7256c375871680b7028c008812f02a2016c00387ff0b0a218c844807b063d0546150800680b7001c00881511bbe016a0a8c00703c60a4c1ff867b1c6647340fa405b80220694097805b05e104be142800680b70f240088007034a0cb40a8894107e6016c1db829b0d9204bc2fa89610d4e0d24481865f0a7a0e3495388f100110a6e0a8805b1282069400883c91df20a6c6558cad056e37c214dc007065a0fcc1db8ef9008e0cd429e829b001221fc2e987290c6e0af439a429b800e0fcc19a838d0bba256c81c93f900960cb4138887d052e0b045bc8339068e0d146238b3f187e312428382bb107620f414d8ad51c6236fc40786b50c190a6e2ee8edd1df6148c11f864105360eb410586b528150e36003844f050101564c78c4a808f17744ad903927f23be453c8a0b15062b545638a9920ce0154160804719a23044623956d1935011e4608271008e30fc6248d931df6082c11f8a12808f3be41c68d9d090e0f8c1d78c090fd2011a160c2c1189505460d28150863f001c19688d3117e47ac18985d51b160c7c0fa43c9802206940a883c1800e111448188fd10a60cb41f9853d076e226c70c8008876f076c24a84d682a340e477c81508747177419b8f8b16021db213dc82110d6381c2048e0c834b004413d8011076e001c19687fd032e010c77c81a519560bae0158c94834b004400383b71df20cb43fe81970086006c1ec81a516be336462f8cd318223cfc6238c9b0746035c9238c7504ba254c1e0847f12b20044003893d0bba00cc39d82eb20f2014a019c7fd11f647d4527803285d7001c008825d01ae))) (q (q (ReplayFast.packedGroup 6 0x4ff20bccae7082d01de0f1917f227a1f040264059802a0db4727896e80ab005443d403b800e00ec02a8c41195632cc65687d500b232d404085a900ee419c77c80951c061c145c58c5919de2cc461389ad190645c49f081718ba60f1203bcc4107ba010c4aa8767056d017602e83ad152e19042e784fd0a46153a02ac007002a028c01d807706f203cc04085dd27f205c466b86b30b5205e450a8b13135a25bc644843d18ea0a1424880cb012a08f402a417981e63cfc19c80cb18e905c600a803b00ee02049fc83790bba03cc051903902a216a40b88ef9012a512c7018b8b00864ac467791ef087a182c08f417181e60de42ee90390102054435990530b524fe40518171171602ec701804300a905c61bc80f30102054435989ad0bba40e482985a927f205c40bc8ea71902078c14b83c3008625541968eb682f300542ee80a3193a32ec76191f106c636c20b8cc09181a1aa46094151800e40e49fc83790bba028c651922f19be33943378f8b2ada05446338c19154e2b5470194fb103637c466094670dda0f843f289768177005460a80bb180901de00380772861059e0bc8e7f030101de00380dd0076059c0b8814923b6268c652866f1be201dc0214171800e40e46768ca30cde476c83389bd0786010c4aa81e3227a1f020b3d039014602540b381490e7a268c6618fef194a020c29492b92ada05445418aa715aa15549408dad1c8e419c80481b504f21f920b3c00719da52ec651922f19be330439e8151154e2b5475889890fbd054600a83668293268c670412f800e1622066c3b7113502ee21e8ab726c901ee55b8a45173900ee01d80f3113a033403d8c9519561fb48bd94a5194d01ee01d80f3019a01ec4d680bb02172ebc64440bb81e626b40668f59175e320202cc007202900ee00381b7000e016408580dd007602eca17411193460be205dc0cd13460c7201dc007007601663378ca31346329201dc0dd019a016405d803b285e016406e80cd017600ec088828b13461e0201dc00719ae00ec145811798ce3e2c65141158df617d432c40cd819a0f7205dc10b285e001c00a810b0b520374051805903b21ff408a91db13460cb41ff93e119ce3fbc0418c6921c611c40c8873f066e02ec63f41159346205a088c9a3033d042e06e800700f60794066c04300ce255203dc0070216335a02dc0071761016602c807b00b632ac15b82ea80f72274a52946c80b700541bc85dd01320204079805b1166010c958807b18223054601873f074501ee00a85dd083631d463c873f00f5016e003801519ae109c60c8c7d07c6035c19c876c80b3001c0db800728620164021811100b619cc4d18c1a80b704544c34059800e016c77c80dd036e001c066811700b103360de80cc822f268c0038c1919460f8c7ac4109889a0bba02dc007036e001ca18805b0212010ca36811705f2052208bc05b022b268c0218111800e042e7ac8ca28213001c06e81b7002a010c08589a319b2339c7f78c1b18d21cfc084410b800e00546338cd7084e3064a5d8109866e01ea06ec0070cb9016e02d807e819b205c0cf407f800e476a033c32d07e60edc08b406582fe23248ff89228077001c01d405b800e012c02d95cb1346019202dc32d0ffa3a5a02cc9a319ad00ee94b9066802b0054003c0a305a2001a00dc4331cfa3caa008c7f720a5001e0038dd30021001e003803b0035011e336927680370044003801b008e0454429844511fe23f4480806700fe016c60e8c2700b251c4744905306562ffc0f684d5287203746d88c2880b7001c023807f022a1114033890111fa23fc429805b188e32ac06694711d12414c1958c1103da1354a1c80dd1b6232e2066c07f00b34b5c02c407f80361f4410a8e0080cf006c4aa80cd18a1016e0238007088a019c48088fd11fe214c08a801b00b5019e003844511fe214c9be807f1d1222649c0405ba4ee198402c94711d120cac0f684d909aa50e402d8b5d080a21dc04a405b800e1c8439b85d309010166429800712fe07d42ea91cd0e5e076c46b84cd282a0022023c01b008e01640ea805b040e419a02dc04700b2054482c83790036016c3458067196a339c090895523e6044441986a480b7011c13d80cd021601640a8836911fa23fc364800700b6334c08886a50212381c62f81e11b0e231c6688009064a13547db95da8223042c13d801b000e25cc83387d11c02447c96d410b84f624040d341098d92001c35288d31c0e0784463848109aa21fc19283de819b006c00383c312aa033202dd27700b309ec47e866102e20252023c01b000e016403389550212011c61b8c27025e2ebc02d8c288213006c02c806712aa001c6558cd9025e2ebc65c805b8cca016a023c01b00b2019c4aa80070212011c673812f175e1f7402d4047866e1fbc00d8955000e257c39f8047196a2d4c0978319175e3fbc65385ff195a10dc47d8247100e1c8c5298ad517221e9c446810a8213006c0338955022204244ca8c628223001c65a938f18b104264af87ef000e419c33986650212044418c924718d25154661410998064f4460d406781e6314202cc01b00ce01646168c1d184e3e2c612407b8ce6035c3b6405980ce0e4c021805900f632aa081c1910012076c269407b8036075491a8c9a80b3019c1c9804312b6001c0b381e300f6102c22792472176) (ReplayFast.packedGroup 6 0x38c8ed89a319c230dc0058a2915aa37c44d98cc3009a3294ab68c1b22fe31a43278547232d002e0038015134630dc10c8ce123b64ff47188e3714c600146a6907d227e31fc419896912d62124085836b1e4223e419b833b067a31a400580d3183601343e6410b8bde1b142eb88030203226c46e88df0ba60542071c64900c101a60038061006e38049fc864923b6268c4d689ab19ce30dc0cf844704322b1c5688d971a4e2734527926718fe26cc6618069166a02b660d8163194901a667080a300d231a481f8337048e353c79d81b306d609fc16b888b0519018600380370076313c66f8c35116a33b439e93fd23b626a44d38061015a038c0858ad51be2328c0808c6705aa150c979410b800e19dc2f68c7d186a337c5b78e311c6e353489f88330b1e0b6c19b8c67106e226c0558541100622aa056c007101230d40568a5304ea37c463380ed19820406003804d194645fc74f40ed800e54b2056c00716de38c471b8d4d227e43a47cc858f08762012030c00719da26a48ed88b5186a00dc6278e010076018463e80e301da2b540568b3281db001c03080e318fa339461a8cdf16de38c471b8d4d10760b6c19b8c67015b2cd405640e3800e030e66f80b39982018e00383a480c3001c6728ced19be30d45b78e011b0e319c031806115aa084428f8f47015b30640b18ca280c30ce439e80a31c6238dc55d8d4d227e2dec7cc836f09be20ec21d80ad00c1018e0038ce519da337c5b780a31982018c56a94670421018e00a83390e7a38c471b85e5157635345bd8f990bce20ec21d8061877e437c3314037800e00dc66b89a3135a042c66c4037800e00dc01d814b27fa01843fe82f909fe268c0918ca306ae3302030c007006e052c9fe91db0076075402680611346314461b8ca5016631fc1f88cc31cc624f427592770cea018c60d40b3800e052c4d18b7323b612cc9fe88c11012028c93b81630cc219a460d8cc31cc6078c79b893d09d631a443b82f5016623d43a180c30d8a1bec4e940c3800e00540a58cc309d64ff48ed89b904322e745258d530e8219845248b13148a290c6d98005145210f45b988950eae030c879896f09f2152c35782830c5208fc07680f70af63e0a061c01512d2212c42487b51cd61a3c348847d0b5a0f4a059c01504322e745258d530e8229146d98005145210f419c87730eea282c425854b05060a1c1208a3d1462190405982ae80c3001c01b814b0076313c45a8007186a4ff48ed8ced19460134030893d0bda13ac0618c7d02c63064031c9b900c5030e003867709d617b449e88950eae0ce493b86751832078c4dc8f3710ee319c04583250186294c71b8f9906de10d406484d502b2392471c862901ee29fc362857b08dd030e275893d0bda21dc0458677112a13cc85c823f01fa03dc08a8159093e15ec0718e7f252a20b2030c00719460fc4660403780c200ec06180370202014649b889d013216ac3fe88b301f201445d7904f132e29c4a5291190e163eec2dc8f80806f030c4d6806101e600ec01b8101975e4c4201bc099006e32346358101184500de04c837923960754833807b02321c142758036823330a46388cbd02032e746de844680f7028c2f18669184a327c636873f00f5030e0038061084e030c0808015000e0de4051803b013216ac45981bd256218cc2f181b714f25724529811919223f0ca2c823f29a6094433e877b0851046604c92b10ffa069411f81448187001c0309297018604065d793ee8187001c651917b0a7e3302030c00700764ff48ed80611346314406187ed1949030e06187fd1336329483386610cd219d46618c1b0bee078c5de81191372145c38385ca8187339c61b9085033e3df44cd8ad1149e329493381630cd231fc60d8cc3137224f42758063a6b60602030c007084e339403080630fda328a031c00727fa476c033803b00c6419c651867518322d040f18bbd053a0c2a031c007065a1ff494c88011142328c27f90670cc219a433a8cc1183224f40804061800e33b462791db27fa00ec61a88b5252e018c3b99277158e2b443308d27149e328c02686690cea33047318c19127a13ac8bf81e31372040463383251a5a264c63e80c900c242e2031c007002a30d45b780a30c0220ec41e8ca3009a419c0b186610cd230646608e6303c626e449e84eb22fe040463383251a5a0cdc63e94ef00c6030c52984f32172090407e811502b21eac06483bf06de10ec52485ae837b001c1aa8cc0836f001c3fe889d11be23741918ca30ba6138c3f6917b0012071c4fc8cc0836b2d6464041238cee048a0d2c00718ce343c440839c82471ff42fb893d112a43ac23c875b2792014c09186588303078c85d8876821307840844151864a002205dc17d039900ee003803b017632cc4d58cb08177001c01d93ef000e00ec05d8cd7022f26ac66a40bb800e06041bc85dd01e6028c01d81a5022e0f0c021895507c65634065849727f251040a886b30176078c5f2914709a60c9c88c84e308da069e34388b882a3045c021818101e656340d28150822f001c00a803b034a06041bc85dd01e6028c08b86b31356337439e81a718ca0cdc6f88a0b05f62c343828939018a56f4a208dc4834f001c00a80f306e6032ca20860310324d9208bc007022e001c1b98150834b2ebc0c0419d800e4ff20c0c0070076)) (q (ReplayFast.packedGroup 6 0x1c95d4283802a44ba140c01527fd09fe00a83b484f7001c9084279800e55fa128c0072751092e003957c8493001c1fb4247800e4fba120c00728f908f600394408433001ca774217800e385210ac0152299084e00a918a840f001c83a41f5802a47120f8c01523dd07b6003921883cb00544f841bd802a23ea0dbc015141506ce00a8a78833f00547cf418f800e2dba0c0c0150d1905c60038ce482b700544c64149800e319a09ec007192104660038c4e822f001c60c410b800e32ca076c00719d1038e0038cde81a7001c67640cf800e328a062c0071981030e003846c817f005420c40b5802a1042059c00719ad029e00a881480f700544094037802a25ba018c007186900a60038c7c8007001c0018cd7022e001c0018cd724fe000c01b8cd1005227248b24029850a001c001943080171b1433b80bf0df61ccc39789d303c2174c73285390c3618a2001c00700064fbc001803b006e002c07980290faa028c018807b014e24e438285ed0cee27e49168dc12b7a03f428f80b314a62b547238e4b047e21f44d58ad9133a3194238881c816700144d58c7a814f00c40058003006e03cc0148df113560aca03dc0070062002c001803701e600a43ea807b12721c1406295bd2afe26ac41c8c3280f700540188003006e002c07980290e7a1f541bc80a31be226ac6198cbf1d5208642f182e918ca0cdc88e8a0b12d64d32001c03b006e002c0798029000600c41aa807a8143129c2e9878a80f737c402cc9ad036900c6005803b006e03cc0148355000e02ca001c00b007600dc0798003050a00c40148df10cc253d40f183ff27c22f441e291190ba606c2018c0810b5200a414280a3006237c43308ad514a628a48eb84b3010223043ea8059185232f408c82191a9a49143a380cb15a223f462d877d149e0cdc3ec824711160dac16b83a104fe06cc1464059802a028c6f8873d0faa0de42f1866900b201ec88e8c2480f7032c67c40599be20de4040807a8063005439e83791c6200146a68c21050a032c6148c1f0bc64812001c007001600dc07980290006328c6f8956d0cc203b460c8cc103c64f8438281710e6d000e003800b0102339401d803701e600a43ea80a3186a22d40018ad51be219840768cc112721c144fc8b8b0ede03f463e851f0a5e3484633887d2741000e0038c35010233945b784b3118200a43ea8379130a18047188e371a9a367441d8ca30e8237c4ab686691362000c6608b1f16422c8c4fc8b8b0c820ebc23087ab01fa31f40b480cf016900a600393a9000e1ebc5b1802927c2327481c8df5182500a600380150102336c66f85a927f20de40518e01185e111c5688a4f24ce31dc14280cb197631842f1911c8017001c9fe800723b600dc01d80590142002c65280c306ea330a005c015014231445b980590e7a1f54018880900160cb401480a30076029c5298df10cc226cc6618ca52ada306c4b68b4103c626e49f0806118d24ac421a847118fe20741ce80fd04924e440ad80c900e20db41668a4b148a354c6d98a0b1dea17a430a40a1934600a2034c669014101660148037029100c601480370076268c67087d5133601a4018803b00d219dc01b8029134633846738c5116e616a49fc800b065a028c0538a53194a55b460d896d1682078c4dc93e100c231a421a847118fe048440e839d01fa09249c8815b019201c408f8059059a1eac35b86b9077d029e0028c7f00c22acc60d4069806e00a44d18ce1198626cc6f84061968226e49ad4029800e002c01b803b189e337c67693fd23b600a40308677194601a456a8add1c6e296cab68c1912da2d049f08c67086a11c419b881d06da03f4064939080d3001c01d803700c2030c66f873d0faa028c053889105fe159428f824b00d2319a061c5ed00631b1437d8031017d029e003803b00c2328c01b8cdf0faa1cf42d98c4f0186001c00a86770e7a2dbc0518a532ada30644b68b4113724f84633843526b611c419b881d18fa0e7407e8249272203241b68a451b66029c50540c3800e005401d8061194600dc66f87d50e7a16cc6278b6f014638dc52f956d183225b45a089b918ce10d49ad833706d631f453c8213014f1a5c7c440698cee25043b7805311ae451a030c007006e030a014c00723b64ff401b8cdf189e002c01d802915aa358c58e8df101da330403080070d8a1bec4e9813c80c3001c00a8a5f19da51f466f873d0146328cab68c1912da2d044dc93e118ce10d49ad8471066e31f44c684130d1229e2014c00719ca00dc676947d23b64ff466f873d0faa313c5b7800b014600ec10885650a3e018405f80d3014e01a458d8b19159600a46ce8df10de2328cab6854318321dc44b68b4113724f8441d8c67086a4d6c23883370dca31f2053c0070cee0bd43c2805321a6319a034c0a30faa159411f806901a6038c52980a681a7001c3ea80a301a5029e00380a30faa159439e8b6f0946328cab68523183225b45a089b927c2319c21a935b08e21e741978c7d0f56029c08f40bf8cee1b1437d847513a6250405f40e3800e159411f80690052034e40d8ca280d3005400386f1131a11c4241848518fa319c1a989411d1900a600380151c62367471b873d16de128c2e28ca30a46118453c87ab00522db41ae883b031e0eba030c007006e519c66f400b800e00dc01d806100d2) (q (ReplayFast.packedGroup 6 0xa7c20241218c92031c00189a319c231fc0908ca5000a1f8452989ad20ce55b47928c930cc219a460d8cb503c6330c731891926160094195817d0ffe013461b8f37207e31a407e8d4f1d7e056423886211c3a1e6a0bed30b12320a9c114888311ce410c6a1871f1cca195a0bdc9190db634e2063c0c706ea047e4d18396822b1fcc06740c780fe03740058003022a33840698b7318fe04846528005087a1f845298ad520ce55b47928661183632d42f98db50afa26e448c85ed230e15ec0048c69071a0dcc06480c705ea30dc0f38ce71a9e1d1408f881b08fa185a08ac00b0006268c0718029019e04540b9cf250215045607180cf123217b433b86270be636d4289857b018e05c408a812daada045a08ac6770be617b4071857d071a05246c38030818f00243a888512a1102d663f80a59836106c65a4023934600a2005c00300160294011807e80cb096cad54023804602d4063811503b61c04247817f00ca07341ad8353025904563fc911f022a07840b940c780461fe43a781e3022a031c3638b4f1245031e0bf87010bae3b5c14889071d8a031a08ac7f9223e04540b9c87311ba237c2ea8692822b1b2c22688c7114502ee1e3935b168102d601189191e2617bc36281f706de11949ad85d70322447c0048b2f064a101426840238ff21d3c49e86fb0bea2cec05a8023017605fc2eb82e70d96225442883ca81771fe43a781c1031902d63fc80b50e9e2cec2fa86fb127a41e4004817f0bae09ac3658923295621ccad240b58bea24f448c86c50cee582431340a580fe02ec0528cc301a6314463f8005154e294c21e81210006002c3fc83db016a306c3368ca502c630dc0338c69020e15147838cb5047e05cc3738701211e147ca5c40b58176000c00583db19ce029466180d318a231fc0028a53087a04845b987f90f3e074c65a8fef194a4a6c61b806727c231a4238909d1dda08fc0a2820b1b3229146d98ab7016a1d2c3a682ab049d029605d80d318a231fc0028a53087a04845b9800300161fe43a7879f127a1bec2fa8b3b022a32940258c1b0cea058c61b807f078e0cb403382f920f20f846348ce7001232d40ed80d71b4a29146d9817b0cbe14cc773817d08e20f3c0e180b5213a029414882ab055a093c35785df1b8505f626a81cd033205f40618257044105ee3fc874f167624f483c800901fa05ec11f8f068177016c00580bb00fd04562fa893d0cf6045205dc00307b602ec4d1818f018a00a40dd810b04f6033c112811702c600c40338149043209746ff8287042e10ec21c85030d8108964d1800301760f6c01481bb0216033c13d82bd021a069694d803081a3406c788850301a1043606780290672000c1ed8171018a063c3fc876304e2019c5a08149043210d4776822514a62a9c0d290b91d7a08fc086814504163e645228db3156e1d2c3a6872a844b0ce471b8a5f056e0c147cc80b50f0e0b3c68b41bb818a000c3fc874f12323c4c36280cf0cd207dc08b81630062019c323814903c23d444638a59147205cc3738701211e447c004851f2c0505ce3628f130e9e246432381e1118e0cb42f787f903761a9c35184d502e613b47c041f78d8a17bc48c87f903c6274c012849d06e6231c38090f70a6e07dca5c41d38d8a17bc3fc89d3004a1c0452340bb80060f6c3fc874f127a1bec2fa83e11346042c01480cf017605240e98a451a4e42e4279929b01fa08fc018865f259a0f1c0a285331dce447c117822502fa248c14841d3800602ec0a480cf0ff20f84085874f167617d437d893d253600c41969079001221dc0ed81171b4a10d426a81d3038614cc17340bb8ff21d3c59d86fb00ce17c4240802303b6049c58880ba822b3934107811487c31bec49e89190d8a274c33b91870bee045439987b103c2375a1edc7f90d762144ac18b391ff643da1ecc0310fc608e21e9c117077755b4067400b80160eec1e4c76519c10f060258117053e082c79e43bf928217d437d824d0d460d242bc865f024e551409243bb80160ee64d183b581c60ebe08583a59e4a033a005c00b00fd0e8e07180cf018a09045cf817087431f8c3f08c24871b246401283730ffe223a005c00b071a0e5e0718393819e1fcc062438d8016268c1bacce1194a1fcc6614373923248521b7c6c50bde174c37e8fb90d4621cc2b485c086cf231c24084d68203214408041838ff21d3c44a86bb10a20d9c25e8829170223f4aeb87971a1a060a1b3c6bb170243d2153c5ed123219e41538d8f2b510d96af0863486c74c2c0f189b926b601c424f9397138d0d5e24581e313720fd4ae941bd949e06f21a0c48b1e9d079688d81e4806724e48998f61219a10c200ac0150065007600a801c867b005422a433b802a161a15dc01505750cbe00a89328647005438e4165802a0592003c00713790c7e00386aa863b00541dc4319800e503a0a1c01502850c2e00a8afc860b00541a042ff800e26fa17dc01509c10bde00394668423001c1084239800e08e20a9c00702a50bc600394ec85df001c1b942eb800e4fda174c0151f5d0b6e00a8e9c85af00549944087800e021a16ac00711d90b4600391ce859b001c38d42c1800e48ba15ec00729750ade00a85e4855f001ca8e42a1800e492214ec007084d0a6e00386a0852f001c3d74293800e56b2146c007072d0a2e0038d18850f) (ReplayFast.packedGroup 6 0x14529909d047e0514105836b148a29346d98ab71b9206bc15480d080370c0c04a89a30216043408c401980fe0054008800300461fe43a7800b00ce006c02d808b03b6125433f80a506a6060c05f8205063e41cc2ea859f0e6e00640e48b10817f076c8e6910f038a52da052c0150022000c011801b28da019c00580bf06d2037c06980a518a1037e4d180cf0062058c08b40bf8036016c24a81db00ce24fc3fc874f0dfe098c42d90c921ee362403984e91f4e244446683a9076d02d606980b518a1016e49f87f90e9e447c26093570cfe002429885c320de1cbc39b88dd034221ca00dc06703c60fd489e801b011a125408d83b709a61c3c19581a30a4e030a00dc93f0ff21d3c88f800914124d5c2e982630a6223744fe887301be1c3a00ac07f0046000c78980110036076c00a80bf00b6225c247935b1189016e001800b0046004400d8015017e049c00180230022006c05f801504e24ac4001802307b60044a7a879f001604844d18b7318a2330c6528c6919ce306c63f805b0bc6041c23d8005087a294c55389e11e0e478c127874d037a0d7200ac1db1e2624643fc874f0cfa02fc00a84ff1682450c32340158cfa022c48c87f9009a005471084f10dfe009430488830452098200ac67d12321fe43a78d39002a072424f40bf8ff2019c07f401b8006008c78980110ff21d3c0058101003653d405f812d26b605d443986db03c242ec0b4800911b23ee437385c32bce22bc484893f03fe10ac238805718a2330c6348c1b0bc60cdc0ef405780ae268c08c8337029104b605f800300460044005801b0ff203fc093d2b129ea04844d182648243034c10c805681ff24643a7893f143a35b4488858d219102fe00180230022002c00d94f5223e3c4c48c87f90e9e019c27f832d0c8e239436d81e10ba60024340810904b61ccc95894b909ca18bc59e847100ae016e0698c511f1a209463f40579346031408b8f090291006e88f87f90036241c30480251e59006e88f87f90e9e1f1400d85c30d01006e33e81e30362422c00a85d303823872008c01100fd00563fc874f02f61cca008c0030016008c090812d002a00440698c51196a32943378c1b0836414c63f87f7112e30da00ac0570035004602d8003025a04843fc8321002a064444b817f1346033c08580310022045a00ac003025a1c1c0ed81ab024224f43fc874f07b6268c0c78029019e042c0b880bf10e6062402b8117024e08640a48015002200c200ac0d70cde177419c84b3002a09743a5874d0c1e184483386af0a9a497c09f87c701fe08fc33184f3142229640e88bf8824f1c1c0ed8067092a049c5968b1102de073202bc8650e0e022c3fc8321127a1d3c02b867b036221dc438817f0a2a232c48084811c5e1f1c3ad8e20817f000c09687f90242268c067810b0cde1774014833907b605c40c7879f0036045c06b814f14a62c6494d803100ce50941968219029221f440e839d002a09740ad80ff047e1d2c3a6860f0d060f041278a45055636cc05f414f81ae36fc71b86111e2e3cf200dc70703b6022c3fc8321127a19ec43b887102fe1ccc48089490902006a096c1210ff20c8449e874f223e00242f895d92bb63a3c1bf84c90f8e39dc19290790a16175415f804d10e60a848648b3d080a240c33d820f153504863fc8321127a1d3c78985ed0242447c00485f12bb61f1c19290790a16009420282a0824319dc2f6893d0ff21d3c0ed87070e661964985817b038e387208fc55b03010186030818d009a0662011c02300fd02c664287f31901008e08f8375023e31446708023001632943f080b1091e05f40bf84c3196902c608f8ce10006008c65280b11e4a32d2058cce1194a31442f686770242053c058930b0656056423b411f80b604b408f419983b60d5c4dc8b4f06c5063633e835700c2078c4dc804d26b60d8c85d8867065621e4004412d8046002c096848f02fa05fc4d181170776038a0bfc70703b619ec08e91710e6607342ea819b063d05f638381db0cee1da43998d0923b104b601180031346038c067817301c6033c3198e6305fe0484058814f26160cac0ac812c82d3136426a848b080905660f195392176135400480531c69053e3198e630cee02c448c8db50be6247c004819106b614e4192814f09a204248e1825f080904863198e630cee02c448c87ff00c205646da85f3123e06441ad914b0859008e011807e818f02343838837024e13ba011c0c7011a000c0118ce118a232943f08f252ada419c65a8c1b0cc219a448c89b91986398c383811d106e07f40128ebf0cae31a403585391cca191c2108793186d008e02d80c70016000c01183b903b6022c04686011232268c07180cf0fe6031417f8e630e0e1da441b873302921b6c9858873065605a401881211b0e10d40b88def0ea2195c1a4853925b210820b4c8730ffe191c3a888be8243033c3f980c5009a05a401840c78242038c06787f3018a05cc001800b018e048408c807f26160cac36d8873019e038c0ac87ff009a00c40be8435025a24640f1917f09aa052425883330f1e1e4a0bec7ff0062180401480d302d304b419c818f026645fc0a4827514a638dc52f82e91f320db47c4820d02d21afc8d941598cee4c2c19586db10e6040444188e711be410c45f817d0e5a1c7c8c485390626012c49584d71c3a))))) (q (q (q (ReplayFast.packedGroup 6 0x182079c00303c60fec33d815e81d3000c48d8f491c09037e3dd829080d7000c036806b03c21174498403d80062b241f68ed70b4a15bc2df84810d02022c01e94cc81bb000c48d834b07da2b24848887309ee144c36b884f10be18bc2d28aad010a159c3cd84810706134c26881db02a102d600185ef0d8a037c06e8873123602d43178aad01d102d6001891b0a2614443c780b481d3000c36285ef12361e6c3178711010a17542b691de81bf000c36285ef1236078422e80f1035218bc1a7817681bb000c48d88731c0a220c4868755155a0e04317878316e1035e00183ed00da0784365880b118e1202068c00315920fb41a5891b0bde4244362887309ee144c42f85a5138618ba063c3a1193a1fdc61740c384d228b2060d4ab0532145205fc0030bda19dc6be855100de13dc22d8233123621cc195842105e60d4456694a905621c4402986211b6a354439940b586a20214a54404180fe02d405980e30faa010411c8003016a02cc07187d5008203140ce851d1d06045a05ac9a319b233843ea8041198602d48f640bb875a1af444340b5800606744d18cd919c21f540208cc30a3a3a0c60d404180820ed402089a307910246001800710660fb403b81170166038c39e80d3031e033c160829305b20244120821102e21594291883b03d209fc50c8a9321f20872048c00307da0242052c00315920fb41db8833031616a2048c8a9077d022619783ac8083000c02080e301a602cc4d380ed00fe14746f881170cea033a020c003008201fc0ce80679346018628e826480af000c2f686771afa247441b80570902124c3818db5291e4f9c36b82272845015e0018ac907da25042f686771afa247415c880b00de1ef49f3831100a5010600186770bda35f4024804100fe06741fc851d065a010c5ae8a13061e38e4029826f28f10126001822d04464c2c4e5404380060cb428e83f90cee17b448e9557177239d42ea86d70f7a2bc40ed8db511c64624509404180fe00ee00186770bda20dc4a0834b0a7a00fc02980090dae1744397400786be000e0018007048d00e624b8810804b0c9c573953f2926107a003c007175e000c0ce40238e9e24644184007800e04640718025018a008c4aa81148047001c01280c501c6008c02181148047001c01280c5000603b407187db02320fcc01181e3022e0f8c74140258006001c071819d02320f4c382800303c619eca00932516aa0e9a003c00313560b5412880070006434460b4007800626ac12882d5000e00944aa8c3300061f8c4d58cbf052a419a012c0031356001c0f183ff0046010c15980e88047000c0ce82ef092e032c75b914709a60c9c27191190045001e001819d1c06010c06087050cf606c42cd8939135645d400380e88047069c061401b8922384200cc5d7049a0022003c0750007000c00380f307ba001c001938f0085001e06e800307c625541ee80191836000c1f1895507ba001c00cc32d0006010c9f08b4103c612048c285d30ffe00ec33e8b550e72496c47140079346045a001c0a3000500163fc801880070014003889d000600563a787f90029006644e8015926e15841694011926e22749ab87f90e9e2514361853b2bd6129a002c011000a0e5a009c9ad1916321462a8c81074212a2002c011000a26b405882968023001c49c87051bb600440718013075d004600387051272376c0038b8b000a03cc1bc801100263be44d68c8318d6106c603401386aa001a008c0071716001438289391c0619ec85a8e1100821862002c019000e00140628115175e038a002c007175e0064002801100262f646564013812a008a008c0050032005400380f301020de400187ff00ae0254008801b00923f5c84f4011865a4f841ff90e3078a2d8a002c019000a004c00840238742419a009c0050006006400a800701e60184958802329d632740098c2e804719f48eb8025151226e42ca8e1b03c60184040802312320de43a283a1078a135421a914300e2387417186dd133a138c38f83150c560dcc11f80c903ce0db45258a451ac6349c0db87a714ce178c2f585e90b622d5c62d8c71076244a2011ccdb197a327cacb917a800b000c00c80150966001c079808106f2008ca7a803900ae4ac40248c771976318464e8c13000a178c0838a0114a62a9c31e82fd012223bc044906680af0f1c3ff84910e8e225c9ad8909082e190c5974049a56201242f182e0809353d40ae8a53154e419c3f08c9718ae11ac604403999b6327cab68c1480470cb43ff91d7004a05e200dccaf182a19cc63c8caf164e449200cc285000d00569c78006802353d483383a1182632740b18c2e8017193433b80c6800f028c03f80190016004400a8303000e034c6288cc3196a31a433286b30036306ca4e8ca5020e18e48298aa30c7a28142a4839e8037001c00a8cb50036000c05d8038800f006400a80110016000c3b1802328da015c4d1898b02320314085811702920cdc08380d71e32404c33386b1154e36fc71b821705d6001c17d827d0a9a0122011c01b002a000c05d80228037006400a80110016019c00d807e80cf51b405a946d2562268c090401b802a006c011805b807232d2011c9a3019e0694085401b8006008c1ed80192562002c008801506061fe45a093e1086a11c400d80d318a2330c65a948718d231fc6738ca50d66) (ReplayFast.packedGroup 6 0x30dc1f58c1a82a300141e1815102ae05720afcc5907ae302a0abc0030cf6078c9f08da902ae072c25893850baa2f348e6415d93461f0a0abc0030f9636a20a8c003029a0cb402b80c3014a40e477c89a319c2336465a80831836329439e8771159e372402d85dd02271acc753405b800625041a5853d0016014c061805701ae17d402d86af0d8e07bc883405b81ae016c02fc5690d45016e00184a101ea1a9a028c00311520932015cc0507ae314a005c003128256bc1ca4005800a016c062800b019e19a431880ec802b000c1fc805e80170144002805b018a002c44e80cf002a00aa02dc00b00a2016c5d78246813b000c3fd841480b7014429f800a805719a40154055800614740f1810b02ae03241664051800a01fc0ce800b00a2033c09f80310fee00d48334051819e00d4015c02b016500d6001866f0cea042c28e8116803f000c3fc83ef123604fc04e92ff095e08ac100887310ca277a002c00b00a21d3c00f807f000a4c4200fc00300a2002c01a805b033a26ac1bc8bad01ca32c40a8815d086a0154064801f0225057600180e5175a246c6ac811282a3000c41980930225039677c812d0129016e001803500a2002c1cd840300b606b4833405b80060fec33e8a2a806b000c028800b0ff204fc02d8035095e0274033c9a3155230da01ac003001601443fc80410e9e246c789938500e203c41a780f926160784317851106a200d4488921f11d1016e001800b00a204fc3fc8067095e016c04ec003027e1fe43a7893707de0274072414b83920e5209fc0030ff21d3c049841504621a143bf887280cf000c00580510ff201041cd8f13009a01c4033906681cb099c0458bbb1ced019e001866103ba06b2028c13f2622019c09f805103aa002c44e89ad20ce52940da4051827e0544028813f00ce0de407285a90016028c0a588b30d2a05664d68c811912320c7808c5482a326b4088405180160144033414f9356092c6508cd519623c04632414b99de419a09fc067175e002a083c6b9020d04c6001802f203d019e033819c8247000c1f6834b127a0ef46fc865f092a41ea033c06700fd044664087ed1911019e03389a30aa503ee041906481ef24f40c3836080cf000c033800300161ff4196802f11ce54a406c40e5801603dc072808100fd039600580e501ef052c0ce40e58016039407b80950222076204bccb50106025c66140f78006002c040813100cd0396005808101ee03ec02d800310ae39fc49e88950eae1ff483c8b3b0eb60dfc1038009231a039490d40fb81ee002c040813f00b503de001891d01ee39fc42b80f107c903de0058057000603dc07d86d7270903ee001893d112a19dc07b930b06564704a1b871f01f614cc3b740f78006048c2f6891d112a1d5c33b84eb230e189c8b3882d03fe12dc07b91ab010a16643989294824717b4091413f912a5092098c003112a00bca12405b9346016a05ec0030bfa088c05e40b1927e2662020c0030e9e108a005c0b102620104062800b027d016600180e303f6548c02c413f822e19b4076954101c501060588131022e002c09f8040828b26bc09e413f81da038c3ed83552876042a098c041001602c40718247025a0e4a058c9ab016104b60f187050cf650048b890af264902c600580b119ba32c47928ca080eb26ac66a8cdd18f632c46328ca100ea1acc2ee833f061504a600181e307f6125c3898eb68163002c988800b008209444d590550162026e001867d01de0fec0f1813102c2026c02640b1982e37d46504059847e0bc4157400b8016016408b80b1014300c40b180ce80b3002c058803100820164071808102e21d1405080cf025a0a340948df30cde042a096c0031c0612b46f940b18016038c05881171176033a058c0030016038c05086e3075d028602c800b01c601040148379016602840a4833f019e050c062812902e5028609383ae80b3002c0718041014200c43f18059022e3a0c14280c48143000c0718059022e05344e48df5019d0166001810d0a3a0a141ec400b801602c4021c297135a1142005c059174e000c02c80b10086010449c8705014217b433b876f001635f485a8873125e1542050c0590995002e050800a80b302c4096805920cd04b605880410252419c6ee866f135a320208cceff000502c60018043029a031c0588ba7050a0102058c0030082147408c404380860a5c0588043135a087a094c003024e19f449c87051c121dbc85a8e64824f000c077891d128e08d43c682ed275d02c6020804301610486001811b85ca08ea058c355135a02c2021d0390086010408cd067022b0a1404a410d80060cb41fc81e327c229746d44043800601040218e0120ce198428e94f50006475c6be938f0a3a247449c870513f248b49f3845b06562d345dd864d1fda04a4a398b98820f110401b4043a0720104833800307f219848eb851d1afa53d4025804900861c149168b83295e506205ac00307f2116cab1941d25da54ba030c003123a01f48e894e4808301fc0ce8061076a000c0308041029a00c405a80e3017e147406e80c5019e045c0a481018bc605aa05ac19d0082018401483b50006038c0a6803101a6246c2f780d10292361c0b880b5017e250c82e406180c2067207fc0030d6607cc06491d5203619cc66180c3183501864d18ce10eca000c4d18041029a)) (q (ReplayFast.packedGroup 6 0x3ec02a82631e063e541de405580060d2c00283c30592227c564805501fa27f47e485310aea1b9c2e4405580060d2c164889f03c6015c0488ac9127e0ef438780eb01c214c405b8fa68043000400283c300ae024403b800300f6000400283c300ae0244564834b127e028c01082c903c6020c04a804d113e268c059810b018a033c375808d154e45647f2851f01fa1f1478187cf00aa1c3c54f80eb01c2354c04480b79cfe15d48e08140811b000c08582c1019e00141e18057018a02cc041830306960b2444f808f0122013404a8021159224fc7188dbf00aa184478880c90d5e3b5c7f3929d1e060ecc8ae89fd1016240483884b50113054c14e8eca80f7000c00080050786015c048851d02c201de4d1806880af000c1a5807700ae01ec044808d113e14d438185f11e06463409180f7016e049440588ff27450246001834b0ffa0eac1968391079a3efa044c00306960b7a03dc7fd065a065a034c03107d6045a000c00100fd017eaa783d102a9017609e83d10291016e61783e7191501469a3866504da00f61f38c26806b000c1a583090231002609e83e7006100060018007000a0f0c0518001031e038c01480d3006a045c1f583d7006205240a680b30faa1cf406786750012042c1608051018a0af417b803d00d21bac5538b290426059471886b1068a203a01ec003057a0314085832d076e2b2408b80cf0cea038c0a680b30e7a1f540c780a301ae016c0b88241074600f49c5828115aa20f43738347068a36fc76b86af110d016e44d959080a3000c0a680e301a6033c004810b05820cb41db8ac901661cf41a581170052063c46089410a7a014c00585a700a2177402d817104820aec41e883b00ba392c77d8523047e284c105829328162b1c35a808880bb177439e8ad515b636fc0d98a87059a0d1c1a280d500b9016e44d88e3106639fc8fe8ea680a3000c1a589410a7a002c07180d30012042c0a680b3022e00a446080bd00b6014454c8a9f02e2365c6a98a8501224182004c003065a0edc564834b00ae00fc06280090d5a05c444d885511c50026001834b007e1b5c1c4825500ae0cb41db83670e4a01ec7c2805f001101ee001891d02563d0c97087b10d9e0a4201ec73d00f61bcc37a803d15aa392c2b2823f1426082c0f28d91068e0d145638adf067500f67188d55007901ee39e8f6f0a5a14ac01e8aa715aa2c6431d85651fd2056a01ece3115c206cc3b8807b068e0d1425f403580060004069802901c600141e180a3019e1f8401e814907aa0cfc018814d01661cf428e803502ae031415e82f7033e2624140403d800600040718005078600a406787e101a6028c1a5851d03c62b240618083006a042c89e80c5057a0bdc03486ad0dd62a9c55581711c6236fc5428d630b160b5c06f803101fe246ca90806b09ee01bc087915310be00f4162870d11a20332087c00309f2143c30880c90e1e4bac4fe403d8006217c01e40ff819e038c14982730535037e0018007019e038c0c78271029a02cc160873d02ca203a06dc007014636fc53181b3203607d41a3834501b50006002800102d60004002816300062b241a580df0002054400283c3014604cc28e81e3060644f406380950226246c101806b10e613dc0378581134633845b98c7f186e330c6528cb50d66043c2cf8af310be1e6c162820b023e0c5c468870d19ce1d1409b80ff086a0e0c38780fd026a4a0442082a914720b7209bca991b7e02bc0db41358e8a14a405180fd13fa4a0490b82db09b62a9c1228243068e27942f0411f8006147465a81e315920edca9c88e3070621f444d870f19ce03f45cf8f6d2501043e29487350dce043ca8a8aa709f2298c08f85a4822702540638803134633846618cd9194a32d404b82831b7e02ba06fc001000a05ac00080050786058c041c0031592078c89e80830e6a1b1c4919385065605b2041c6fd07bd00060018083000205340a889a319c231fc6348cc319b2329419f814281070004002808302b902ee60983d718c1020e001800102a200141e1851d27c236a404a845d270a1b1c2ea8ed70dce1c0425894491cfe268c6708c7f18d2330c6528fef063a339a000c003029a0cb40a88005014a020c06f89a319c231fc6618cd91836178c33680bb0006306c3368ce1029a33643ea85e30e7a2dcc564834b11820f0c848803f0b02329429480010fbe3e8c93d828115b613f43748347068a2a1c51c869b12ee2a5409c85cf0aad00060018ce10a52306c336814d19b21f542f1832d11820f0c051887d11c639fc673888b111a00045418aa711de04dc4bb40018a5219b43ea873d014638c40d9877304120d1410580011656284a06fc0030106053419680a502a2147404a83031346338466c80bb994a044c65a40838006053419680a502a200141e18169134633846618cd918361cf43ea866d01be3fbc65a8ca501063b0c95b8135154e4a02053c0a31b7e2b8495b81b3014e14041a383450552190405d40df80061f5439e8005078605a419683b715920d2c051891d0d8a09541c4803f06ce1c94652852902de2b1c6cb87a310fa238c2d0859701be18ba0b7c003000a0f0c12a891d0faa4cec6c884f9041618bc50987bb04b223ac148416980060cb40f18da906ce1b1c9c24151800a05440b4816b934656c20b4c151000a030c0b1c9a302c3) (ReplayFast.packedGroup 6 0x4841514009800e091c002894b000600040408005000e007c01083c3003a33f40128051268e0de4004803d0d661774184893b0696246c09980a326e226b47da869516963204008805b0a521d1409b916123aa027c27c80c91cce4bac194944d252210d410580fd026a18f490b884105522a9c13b89ea804b17e4001402180060014003801f19fa0c1c00e401f800e091c001801d0dc600141e18231136a246c003800106f200d43ff8ec700ba34e45c488330efe13e421a801f0d6600dc5898a9d00be458200fc00728c2001200ec007048e0014003801d001233f400083790786028c0408153003e00f4701934700a207549b889ad1f6a1a545a58c8919021cfc01089c50fe1008635985dd020e00dc21a843f004a0d1c1a28021004e439c55a4025800607940db820b153218fc1c34021887e0d1c1a2840f0abe483a00fc005003a0004003812719f900760038247000a0074003802100ba00041bc80a30102557c2d4801f02b24dc200fc003003a0014003805d0b52557c010891d01de04ec33e93af0c5618b449486af09f210d401b8b13159653948309308803b001c123800302360002005c297135a32246428c8305a24acc64040078002001c002800b211a01a49c789ab0105002e0038001000a00a40038005012e00940f18005000e002c04b808d012219bc00083790d661774a5f801d02660f0c0518081050a007c0638fb507aa2d0c62d8c6318c21d14294813723aa183406484fb0e1e03f41919217068e02bc1a282450cc6233c06d401d800e0004002801d0053011402a401d800e00040028045003a00964d58088803b0014003800b0002011404680910cde0de435985dd03aa02040a98fb507aa317c63185071d4a4182005c09b0001001e0018005000e007402b800b00f60534015400b800a001c00e805700560004002801d000e36841bc80570016057c35985dd01022ebc08a85a901763a9c0358c08803b000c0058007000200141e180a3007200ec11889b50096007401480ed02920cfc09680530006078c1bc810b0bba08c448d80e305ee08540b895210f360094a5580c12a12446499f401d800200ec00e8053975a005200ec003001600041bc8039000e00ec00283c3046226d4025812d0606039409982710146094413c89ab196231946508cbf0d660cfc294801d15062a9c56a951725021494244839905ea1e143d4824b10fa1574271890910c2092484a93850ad6295a00ec0030462246c10d80530039012e001823112361f447b192bd17121e540398d89010e16842fd938500e25764193849b1ef100ee01c800b000e00041bc80a31ade00ec01480b30216052416080cf0bba0cfc09680c50286038c1a1823d053a07c201dc0391ade002c003800106f2028c01d8343047a053c13c403b8072002c003800100ea0de201cc10d0001002e0018007000a002c0c986e3029a00e2005c0070002001400581310075002e0038005001600ee03b803980ae00ae4d587b28017001c0008379000a0f0c051808127f201dc05d8057005636843ea800b23ae012c05a930b007201f40308c5b158e178c01d8335036d00ee001930b123a424401f804927ce2d6c1299118807300041bc800507ae0cfc60481431819002e1428000800f000c000800507860d2c72880970076001c48d8ece800f000c01d8001012e4e3c1a58039092e0de400283c3000e51b4005818f005202cc08580ed01c61cf4177824b05ca016411e82f11a8e0cf456a400b800600ec0008379000e0c0c04b946d069600e49c78cf103f608fc8b184970146094413c89ab05de138c1258b6b19aa32c460b823d27f221f43d286b315aa2e9428480a6800f001c0018001069600e49c7803b127600141e1849717aa458c7288379014615cc38c800b231a4ed415a866100ca063c01480b30216038c0b882f10576033a032c007000600041a591631ca224ec00283c3092e2f548c682b50cc2002c38c93b50ae600e49c7803b06f2028c165887d04a209e44d5824b16d6335465882bb194100ee0018001012e4e3c49d80050786125c5ea834b007207ec7289091007e00eca488a0700ca2ab4042861d051e187c1db92e08077000c1a58001012e4e3c0fd823f1ca203f401c837919e200ec04e80b3022e038c062873d0cda178c17b9216813b000c01d8001069600e49c78cf1000a07ec11f8e5101fa0de4128894d13560bbc65f93f90bc6501490b409782520006000819c807b00f46414091984a0f5462b408da01a309a044cc6507aa30ca041cc1707d630ca03dc74f013900ae015800480ef000c48e8b8c80cb000ca48891b04aa2ab428987bd01d1014e043885c80431484088400180fe00040108065000900060298021000200141e180770f86268c02b407780060cb43fe851d27c236a49c285d52032441488f81cb1dad01ae1eb8c5680a70084002805300cb56c44d1805580620f540a440538006000400283c30ffa04fc196805500962e0c03282a511ca239c0298895223e07b4198940c80af05241eb811680ab008400283c302ad008603f80030696000449f800507862b2402b807b0042246c3a787f9008201ac038887315e6237476b889f0296447a010c00300f6000400283c300ae02441a5893f014600840698cc302c242147f78cb50592020c0f5889f012e2a6454f8a0f1aa6))) (q (q (ReplayFast.packedGroup 6 0x240658018801301fc0048003000a045c003810b0ce6003c00cc05720cd003e0008035005a00aa004c0070032002400180e3000e042c002800e8033000c18c80d2801f015c1d24009800200d4015848b0145001e001800701da05140048baf001d00260008003000a038c00780cb0036015c00480c4801f0674003c001000e026403f80070006001408b802f0141001e0018005022e00040718007027a0fa403f800917160312004c00300c602ca003c00301c6001408b80a1000200d40028039003e021c05180530916012406780570fe60bfa001c00100060024003931109220b4a003c003001202640004003801200144d1807f033a33640038003000a306c01781bf1949000e77c8003001e30da001c001006a001401c87fd013a007c19681ed00064f74081806b113e4062003c00100fe06744d18009000a1d5c44a82f92bc2058400380330996578400c8025013e012c73f403392ba255a015c005000239541a0804d01ea2fc401e400d800200e40068757000a24fc05b82c304c602c44eb835900560412017c001006a00bc04e4025abc2006406680ab0322027c0258364801b1d5c00c893d0bda025405b4009800200240128033001a00fc98884910076024c9b08d470b8e0c3445c403f801a00140048001004a032c8468b8b2a3d00ee0008005007200d403d849101ea024c5f88044801b00140048001004a032c84689ad001a091c6118c89180e2e2c0238c84801b0064004802500020de401c803500f612440498bf1008a012c0068301169a176a006c001000a032c846906700022e2c006403393560014000808126220bbc1288c33003631947549612804b00cc0028009004900ce00289a3183619d46524025934630dc66c800f82c249da006c00529e90026004800d001e001400080cb26f2132a009c081048d003e0008005007200d400f807b092203d4049806900ca00ec01e80250aba3f546a5400d80fe00040048a55006a00144d1819d0146306c245867329d1002600280010026002400689ad190a301c065866d26ee419a006c07f0013000401c8035003e025c043805300c20304007800906f201ec24881850126022c0fc4009801e4fe4000809700c20324043820b006a004c004800513460674051804f19b2306c661848b039e1dcc3368c690f862b3c501800c801f000401c8035003e025c03080c100a6004c00c9057001e250c1bc807b030a06e4044400f8002007c0438035000a122c72a8f43001e0a2426840138002004c0198b8b048d00ce49c803901760de401a801f012e0a14029807b01861d844d081848027000401c807f003e021c029803e801300142d489ab0012004c04082ef0f663aa483340138012268c03f8013108500264d185a9006601fc0048842806700cc0004061803201b404f403f8cee0122009c5a90002018400c832d012e021c04f80b5014a250a004c5ed0002018400c8039006a007c04b803f013e030428685190322028a002c0050012091a008c0190d9a1b4402e802900e1002e00c80390bde2442004c005000200e400480cb0016004467e801301322e2c1cb4013800200e400580110012032c00280991716004a001c07900050366411800281af1b5400140d586ee000a066c5a30005030e3ae80028183229400140bd954a000a05dc925000502de4498002816b051c00140af9b02000a054c3850005029e2c1800281472ee4001409f846e000a04ec0d90005026e5dd8002812f26dc00140959466000a049ca6b000502460f98002811b0d3c00140898636000a043c0a900050216ac4800281072ab4001407d9016000a03dcdfd000501de042800280eb12e4001402f805e000a039c093000500fe01f800280db48c4001406b8942000a034d45f0005019675d800280c353f4001405f9a6a000a02ed43d0005016e200800280b34a1c00140559fa6000a029d091000501467fa8002809f39c4001404d87da000a025c0f1000501161c78002807b0e1c001403b8716000a01cc34d000500de2298002806b1124001402b86f6000a014c2330005009e1158002804b08b400140218462000a00fc3f90005007648d800280332474001400b80020024065800501322e2c00c800b04f602cc02e812e8017002404085a9000200645c5809906f20014005401980061d1c48388fd069a03bca9e93af1bca34d442290cd13223862008c00307fa08c44da8118800f248c0034009800a01fa003c003069a059c00385fd009e00642b889a4800f000c0b382c31afe1d7c9438855110900160018001069a11241fd80051236039c49385cd071601b4070800706f20dc46fe8491030a29ac0eb8301099d001e0ce8003000e000400283fb01ce0d34224891b0716249c070850f0b9a219479581e31302134c85d8055091e27dc1cb4007833a000c00283fb0002039c1a6844912360e2c49380e10a1e17341be88651e56031c0f189812176134c24789f71346330c65a95b11b6100160008005000e067400183fb08920de46fe849114d62fc41808387099e03ac0eb8826800f000c0008449000e12443034007833a00160018001000e0014004898100a900260018001000a0dc4003898102d5001e002804d03aa419c001800106fa112404a81e301e642ec08e89f6800b000c00083fb0f710006003824700020014003800926f2) (ReplayFast.packedGroup 4 0x547a004c00300020144003849101260024180807b006a0de400e8b4d09aa065400b818501f201dc02f930b16a201c2004c001000e1244049807b006a000c00e80050072020400480f5011a011402f8fd503f22674047832521761c9c084887327d50026003808100021244049807b06f2000c00e8009032a06e44398017030a026c47082c700ee017a004c035003a00e426a90bb06563ff40fc804500963faa003c0050052045c003810b0ce60064003800300fe0074004400780fe00340018007033a00040288035003a00e43fc8f1300220104038801f009605d404680450f2203e436d862e801b01fc0038003001a0004011804d09160054789807c800f01fc01480e3000a045c001800100a200c40ce80dd017e052406780c50202001a014c003134601fc0008051186e00140564025800a007400080510012423200ac039002a00d400e893f009a122c02a8091010a003c70f8fc7004e4e9c3d882c7099e10bc0dc8184803f00d43fc80411e2601c4025808d0072007438a4011807200543a7801d0d761fe4428889503fe454c06a88290f9240dc68685bc801f01bc01480748017007401087ff01ae26ec439804b00b900260008035000a2ecc0484007803a17bc0688943001602a404180110c5d000e0028003022e001c08586730002)) (q (ReplayFast.packedGroup 3 0xc000903b00cd00160048005048e2ebc0034009833a001600380030fa200140008039001a00743a78041004201cc00580af1a72219401b805d01ea00242d5923e80130004004800d800e000404c800313462762003c003000e038c3f080ce800f001c0638002800f001c00080510086000a004c05100fd001e81c800380120014000800701964de4265800d0012091c00080070006002c007805910ca1b5c3a38905014d003e0008003000e032c0028407001e0de400e8039017a016c0258027002203644ea80b880230de401c842b085a0b1c05c808b030900360048013000d002600080070006001400480250036) (q (ReplayFast.packedGroup 1 0x2404c8006801301fc0048003000a000402880310fee033a004c005000602cc3f680ce800b00141238007175e0674002c0070002026403f8005000e) (ReplayFast.packedGroup 0 0x40018005000e03b414587f50062014412340078002))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  intro h58 h60 h64 h100 h112 h125 h188
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438095 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2694 u100 100) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z832 65),Z3433,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R Z1423 u124 124),Z4016,(R Z1423 u124 124),(R Z1423 u124 124)⟩,Z2117⟩,⟨⟨(R u71 Z302 71),Z2808,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z974,Z3652,Z974,Z974⟩,⟨Z1549,(R Z4090 u100 100),Z1549,Z1549⟩,Z2276⟩,⟨⟨Z478,(R u121 Z2933 121),Z478,Z478⟩,⟨(R u71 Z1139 71),Z3840,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1701,(R u112 Z2412 112)⟩,⟨⟨Z625,(R Z3209 u125 125),Z625,Z625⟩,⟨Z1310,Z3944,Z1310,Z1310⟩,Z1905,Z2573⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2730,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z3500,Z872,Z872⟩,⟨Z1460,Z4034,Z1460,Z1460⟩,Z2161⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2839,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1001,Z3713,Z1001,Z1001⟩,⟨Z1573,(R Z4109 u100 100),Z1573,Z1573⟩,Z2317⟩,⟨⟨Z512,Z2999,Z512,Z512⟩,⟨Z1194,Z3888,Z1194,Z1194⟩,Z1748,(R u112 Z2465 112)⟩,⟨⟨(R u70 Z674 70),(R Z3263 u125 125),(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1346,Z3960,Z1346,Z1346⟩,(R u70 Z1950 70),Z2604⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2762,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z900,Z3551,Z900,Z900⟩,⟨Z1491,Z4052,Z1491,Z1491⟩,Z2196⟩,⟨⟨(R u65 Z408 65),Z2859,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1045,Z3756,Z1045,Z1045⟩,⟨Z1616,Z4130,Z1616,Z1616⟩,(R Z2353 u48 48)⟩,⟨⟨Z552,(R u121 Z3041 121),Z552,Z552⟩,⟨(R u57 Z1231 57),Z3908,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1800,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z723 71),Z3327,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1374,Z3980,Z1374,Z1374⟩,(R u71 Z2000 71),Z2636⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2788,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z937,Z3593,Z937,Z937⟩,⟨Z1522,Z4071,Z1522,Z1522⟩,Z2223⟩,⟨⟨Z450,Z2908,Z450,Z450⟩,⟨(R u70 Z1089 70),Z3803,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨(R u1 Z1650 1),Z4157,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2372⟩,⟨⟨Z579,(R u57 Z3123 57),Z579,Z579⟩,⟨Z1271,Z3926,Z1271,Z1271⟩,Z1866,Z2537⟩,⟨⟨(R u112 Z781 112),Z3380,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨(R u60 Z1390 60),Z3996,(R u60 Z1390 60),(R u60 Z1390 60)⟩,(R u57 Z2074 57),(R u60 Z2655 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2700,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z840,Z3446,Z840,Z840⟩,⟨(R Z1427 u124 124),(R Z4020 u100 100),(R Z1427 u124 124),(R Z1427 u124 124)⟩,Z2126⟩,⟨⟨(R u71 Z310 71),Z2817,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z978,Z3660,Z978,Z978⟩,⟨Z1559,Z4095,Z1559,Z1559⟩,Z2289⟩,⟨⟨Z487,(R u121 Z2938 121),Z487,Z487⟩,⟨(R u71 Z1148 71),Z3866,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1710,(R u112 Z2416 112)⟩,⟨⟨Z633,(R u64 Z3219 64),Z633,Z633⟩,⟨Z1317,Z3948,Z1317,Z1317⟩,(R u6 Z1918 6),Z2580⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2747 u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z3509,Z878,Z878⟩,⟨Z1468,Z4038,Z1468,Z1468⟩,Z2165⟩,⟨⟨(R u1 Z373 1),Z2844,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1013,Z3719,Z1013,Z1013⟩,⟨Z1579,Z4114,Z1579,Z1579⟩,(R Z2326 u125 125)⟩,⟨⟨Z521,(R u60 (R u57 Z3003 57) 60),Z521,Z521⟩,⟨Z1202,Z3896,Z1202,Z1202⟩,Z1754,(R u112 Z2472 112)⟩,⟨⟨Z682,(R u64 (R u60 Z3271 60) 64),Z682,Z682⟩,⟨Z1350,Z3966,Z1350,Z1350⟩,(R u7 Z1965 7),Z2619⟩⟩,⟨⟨⟨Z164,Z2770,Z164,Z164⟩,⟨Z913,Z3566,Z913,Z913⟩,⟨Z1508,Z4057,Z1508,Z1508⟩,Z2203⟩,⟨⟨Z421,Z2886,Z421,Z421⟩,⟨(R Z1054 u69 69),Z3776,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1624,Z4135,Z1624,Z1624⟩,(R u112 Z2358 112)⟩,⟨⟨Z559,(R u64 (R u60 Z3059 60) 64),Z559,Z559⟩,⟨Z1237,Z3912,Z1237,Z1237⟩,Z1809,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z730 71),Z3335,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1378,Z3984,Z1378,Z1378⟩,Z2005,Z2643⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2793,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z947,Z3602,Z947,Z947⟩,⟨Z1528,Z4076,Z1528,Z1528⟩,(R u60 Z2231 60)⟩,⟨⟨Z457,(R u57 Z2919 57),Z457,Z457⟩,⟨(R u70 Z1097 70),Z3813,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨(R u65 Z1675 65),Z4163,(R u65 Z1675 65),(R u65 Z1675 65)⟩,Z2393⟩,⟨⟨Z599,(R u64 Z3172 64),Z599,Z599⟩,⟨Z1283,Z3930,Z1283,Z1283⟩,Z1880,Z2548⟩,⟨⟨(R u1 Z795 1),Z3386,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u60 Z1394 60),Z4002,(R u60 Z1394 60),(R u60 Z1394 60)⟩,(R u57 Z2081 57),Z2659⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z850,Z3471,Z850,Z850⟩,⟨Z1450,Z4025,Z1450,Z1450⟩,(R Z2141 u58 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2824,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z986,Z3670,Z986,Z986⟩,⟨Z1564,Z4100,Z1564,Z1564⟩,Z2301⟩,⟨⟨Z496,(R (R u121 Z2945 121) u125 125),Z496,Z496⟩,⟨(R u71 Z1155 71),Z3875,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1727,Z2421⟩,⟨⟨(R u6 Z651 6),Z3255,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1321,Z3952,Z1321,Z1321⟩,(R u70 Z1935 70),Z2586⟩⟩,⟨⟨⟨Z88,(R Z2752 u125 125),Z88,Z88⟩,⟨Z886,Z3517,Z886,Z886⟩,⟨(R Z1479 u125 125),Z4043,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2169⟩,⟨⟨(R u1 Z383 1),Z2849,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1031,Z3733,Z1031,Z1031⟩,⟨Z1586,Z4119,Z1586,Z1586⟩,Z2334⟩,⟨⟨Z526,(R u57 Z3013 57),Z526,Z526⟩,⟨Z1212,Z3900,Z1212,Z1212⟩,Z1784,(R u112 Z2483 112)⟩,⟨⟨(R u7 Z701 7),(R u64 (R Z3288 u48 48) 64),(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1359,Z3970,Z1359,Z1359⟩,(R u7 Z1977 7),Z2624⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2780,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z924,Z3572,Z924,Z924⟩,⟨Z1512,Z4062,Z1512,Z1512⟩,Z2211⟩,⟨⟨Z431,Z2892,Z431,Z431⟩,⟨(R u6 Z1067 6),Z3783,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨(R Z1635 u128 128),Z4147,(R Z1635 u128 128),(R Z1635 u128 128)⟩,Z2362⟩,⟨⟨Z566,(R u57 Z3106 57),Z566,Z566⟩,⟨(R u121 Z1252 121),(R Z3916 u100 100),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1821,(R u121 Z2519 121)⟩,⟨⟨(R Z763 u48 48),Z3351,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨(R u60 Z1382 60),Z3988,(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R u112 Z2039 112),Z2647⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2800,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z951,Z3613,Z951,Z951⟩,⟨Z1534,Z4080,Z1534,Z1534⟩,Z2238⟩,⟨⟨Z466,(R u57 Z2923 57),Z466,Z466⟩,⟨(R u70 Z1103 70),Z3824,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1682 65),Z2398⟩,⟨⟨Z609,Z3201,Z609,Z609⟩,⟨(R Z1294 u58 58),Z3936,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1886,(R Z2562 u58 58)⟩,⟨⟨(R u1 Z809 1),Z3408,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1404,Z4006,Z1404,Z1404⟩,(R u121 Z2098 121),Z2663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2724,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3488,Z860,Z860⟩,⟨Z1454,Z4030,Z1454,Z1454⟩,Z2154⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2835,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z996,Z3707,Z996,Z996⟩,⟨Z1569,(R Z4104 u100 100),Z1569,Z1569⟩,Z2306⟩,⟨⟨Z504,(R u121 Z2980 121),Z504,Z504⟩,⟨Z1184,Z3882,Z1184,Z1184⟩,(R Z1743 u100 100),Z2427⟩,⟨⟨(R u70 Z667 70),(R (R Z3259 u125 125) u128 128),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1330,(R Z3956 u100 100),Z1330,Z1330⟩,(R u70 Z1944 70),Z2591⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2758,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,Z3528,Z895,Z895⟩,⟨Z1486,Z4048,Z1486,Z1486⟩,Z2191⟩,⟨⟨(R u65 Z399 65),Z2855,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1037,Z3746,Z1037,Z1037⟩,⟨(R u64 Z1603 64),Z4125,(R u64 Z1603 64),(R u64 Z1603 64)⟩,Z2339⟩,⟨⟨Z535,(R u121 Z3037 121),Z535,Z535⟩,⟨(R u57 Z1223 57),Z3904,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1795 u100 100),(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u71 Z714 71),Z3320,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1370,Z3976,Z1370,Z1370⟩,(R u71 Z1993 71),Z2628⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2784,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z929,Z3578,Z929,Z929⟩,⟨Z1517,Z4066,Z1517,Z1517⟩,Z2219⟩,⟨⟨Z440,Z2901,Z440,Z440⟩,⟨(R u6 Z1076 6),Z3789,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨(R Z1639 u128 128),Z4152,(R Z1639 u128 128),(R Z1639 u128 128)⟩,(R u112 Z2367 112)⟩,⟨⟨Z575,(R u57 Z3116 57),Z575,Z575⟩,⟨(R u121 Z1260 121),Z3920,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1825,(R u121 Z2528 121)⟩,⟨⟨(R u112 Z772 112),Z3373,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1386,(R Z3992 u100 100),Z1386,Z1386⟩,Z2064,Z2651⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2804,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z959,Z3620,Z959,Z959⟩,⟨Z1541,Z4085,Z1541,Z1541⟩,Z2253⟩,⟨⟨Z472,(R u57 Z2928 57),Z472,Z472⟩,⟨(R u7 Z1120 7),Z3833,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1693,(R Z2407 u48 48)⟩,⟨⟨Z616,(R (R Z3205 u125 125) u128 128),Z616,Z616⟩,⟨Z1303,Z3940,Z1303,Z1303⟩,Z1895,(R Z2567 u58 58)⟩,⟨⟨(R u65 Z824 65),Z3422,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1412,Z4012,Z1412,Z1412⟩,(R u121 Z2106 121),Z2674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z2697 u100 100) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z834 65),Z3437,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R Z1424 u124 124),Z4017,(R Z1424 u124 124),(R Z1424 u124 124)⟩,Z2119⟩,⟨⟨(R u71 Z303 71),Z2811,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z975,Z3653,Z975,Z975⟩,⟨Z1550,Z4091,Z1550,Z1550⟩,Z2280⟩,⟨⟨Z480,(R u121 Z2934 121),Z480,Z480⟩,⟨(R u71 Z1142 71),Z3841,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1704,(R u112 Z2413 112)⟩,⟨⟨(R Z627 u69 69),(R Z3210 u128 128),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1312,Z3945,Z1312,Z1312⟩,(R u6 Z1912 6),Z2577⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2736,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z3501,Z873,Z873⟩,⟨Z1462,Z4035,Z1462,Z1462⟩,Z2162⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2840,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1002,Z3715,Z1002,Z1002⟩,⟨Z1575,(R Z4111 u100 100),Z1575,Z1575⟩,(R Z2323 u125 125)⟩,⟨⟨Z513,(R u60 (R u57 Z3000 57) 60),Z513,Z513⟩,⟨Z1196,Z3889,Z1196,Z1196⟩,Z1749,(R u112 Z2466 112)⟩,⟨⟨(R u70 Z676 70),(R u64 (R u60 Z3265 60) 64),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1347,Z3961,Z1347,Z1347⟩,(R u70 Z1951 70),Z2615⟩⟩,⟨⟨⟨Z141,Z2764,Z141,Z141⟩,⟨Z902,Z3560,Z902,Z902⟩,⟨Z1494,Z4053,Z1494,Z1494⟩,Z2200⟩,⟨⟨(R u65 Z409 65),Z2862,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1048,Z3757,Z1048,Z1048⟩,⟨Z1618,Z4131,Z1618,Z1618⟩,(R Z2355 u48 48)⟩,⟨⟨Z553,(R Z3050 u124 124),Z553,Z553⟩,⟨(R u57 Z1232 57),Z3909,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1801,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z726 71),Z3328,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1375,Z3981,Z1375,Z1375⟩,(R u71 Z2002 71),Z2639⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2790,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z939,Z3596,Z939,Z939⟩,⟨Z1523,Z4072,Z1523,Z1523⟩,Z2225⟩,⟨⟨Z451,(R Z2909 u128 128),Z451,Z451⟩,⟨(R u70 Z1091 70),Z3805,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1661,Z4158,Z1661,Z1661⟩,Z2374⟩,⟨⟨Z580,(R u57 Z3124 57),Z580,Z580⟩,⟨Z1272,Z3927,Z1272,Z1272⟩,Z1869,Z2541⟩,⟨⟨(R u112 Z784 112),Z3382,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨(R u60 Z1391 60),Z3997,(R u60 Z1391 60),(R u60 Z1391 60)⟩,(R u57 Z2076 57),(R u60 Z2656 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2703,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3456,Z845,Z845⟩,⟨Z1428,Z4021,Z1428,Z1428⟩,Z2132⟩,⟨⟨(R u71 Z311 71),Z2818,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z979,Z3661,Z979,Z979⟩,⟨Z1561,Z4096,Z1561,Z1561⟩,Z2291⟩,⟨⟨Z490,(R u121 Z2942 121),Z490,Z490⟩,⟨(R u71 Z1150 71),Z3868,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1716,(R u112 Z2418 112)⟩,⟨⟨(R u6 Z638 6),(R u64 Z3221 64),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1318,Z3949,Z1318,Z1318⟩,(R u6 Z1920 6),Z2581⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2748 u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z880,Z3512,Z880,Z880⟩,⟨(R Z1476 u125 125),Z4039,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2166⟩,⟨⟨(R u1 Z376 1),Z2845,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1019,Z3721,Z1019,Z1019⟩,⟨Z1581,Z4116,Z1581,Z1581⟩,(R Z2327 u125 125)⟩,⟨⟨Z522,(R u57 Z3010 57),Z522,Z522⟩,⟨Z1204,Z3897,Z1204,Z1204⟩,Z1760,(R u112 Z2474 112)⟩,⟨⟨Z686,(R u64 (R u60 Z3275 60) 64),Z686,Z686⟩,⟨Z1354,Z3967,Z1354,Z1354⟩,(R u7 Z1971 7),Z2620⟩⟩,⟨⟨⟨(R Z189 u100 100),Z2771,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z916,Z3568,Z916,Z916⟩,⟨Z1509,Z4058,Z1509,Z1509⟩,Z2205⟩,⟨⟨Z424,Z2888,Z424,Z424⟩,⟨(R Z1056 u69 69),Z3778,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1625,Z4136,Z1625,Z1625⟩,(R u112 Z2359 112)⟩,⟨⟨Z560,(R u64 (R u60 Z3070 60) 64),Z560,Z560⟩,⟨(R u121 Z1246 121),Z3913,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1814,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z732 71),Z3337,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u60 Z1379 60),Z3985,(R u60 Z1379 60),(R u60 Z1379 60)⟩,Z2011,Z2644⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2794,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z948,Z3606,Z948,Z948⟩,⟨Z1531,Z4077,Z1531,Z1531⟩,Z2232⟩,⟨⟨Z459,(R u57 Z2920 57),Z459,Z459⟩,⟨(R u70 Z1099 70),Z3816,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨(R u65 Z1676 65),Z4164,(R u65 Z1676 65),(R u65 Z1676 65)⟩,Z2394⟩,⟨⟨(R Z601 u5 5),(R u64 Z3173 64),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1291 u58 58),Z3931,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1881,Z2554⟩,⟨⟨(R u1 Z798 1),Z3388,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u60 Z1395 60),Z4003,(R u60 Z1395 60),(R u60 Z1395 60)⟩,(R u57 Z2083 57),Z2660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2721,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3473,Z854,Z854⟩,⟨Z1451,Z4026,Z1451,Z1451⟩,(R Z2143 u58 58)⟩,⟨⟨Z315,Z2831,Z315,Z315⟩,⟨Z989,Z3689,Z989,Z989⟩,⟨Z1565,Z4101,Z1565,Z1565⟩,Z2302⟩,⟨⟨Z500,(R u121 Z2977 121),Z500,Z500⟩,⟨(R u71 Z1156 71),Z3876,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1736,Z2422⟩,⟨⟨Z656,Z3256,Z656,Z656⟩,⟨Z1322,Z3953,Z1322,Z1322⟩,(R u70 Z1938 70),Z2588⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2753,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z889,Z3519,Z889,Z889⟩,⟨(R Z1480 u125 125),Z4044,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2170⟩,⟨⟨(R u1 Z386 1),Z2850,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1032,Z3735,Z1032,Z1032⟩,⟨Z1587,Z4121,Z1587,Z1587⟩,Z2335⟩,⟨⟨Z527,(R u57 Z3014 57),Z527,Z527⟩,⟨Z1214,Z3901,Z1214,Z1214⟩,Z1786,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R u7 Z703 7),Z3317,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1365,Z3971,Z1365,Z1365⟩,(R u7 Z1978 7),Z2625⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2781,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z925,Z3574,Z925,Z925⟩,⟨Z1513,Z4063,Z1513,Z1513⟩,Z2214⟩,⟨⟨Z433,Z2895,Z433,Z433⟩,⟨(R u6 Z1069 6),Z3784,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨(R Z1636 u128 128),Z4148,(R Z1636 u128 128),(R Z1636 u128 128)⟩,Z2363⟩,⟨⟨Z569,(R u57 Z3110 57),Z569,Z569⟩,⟨(R u121 Z1255 121),Z3917,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1822,(R u121 Z2522 121)⟩,⟨⟨Z768,Z3352,Z768,Z768⟩,⟨Z1383,Z3989,Z1383,Z1383⟩,(R u112 Z2045 112),Z2648⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2801,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z953,Z3614,Z953,Z953⟩,⟨Z1535,Z4081,Z1535,Z1535⟩,(R u60 Z2239 60)⟩,⟨⟨Z468,(R u57 Z2925 57),Z468,Z468⟩,⟨Z1105,Z3827,Z1105,Z1105⟩,(R u65 Z1684 65),Z2399⟩,⟨⟨Z610,Z3202,Z610,Z610⟩,⟨(R Z1295 u58 58),Z3937,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1889,(R Z2563 u58 58)⟩,⟨⟨(R u1 Z811 1),Z3412,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1406,Z4007,Z1406,Z1406⟩,(R u121 Z2100 121),(R u60 Z2664 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2725,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3489,Z863,Z863⟩,⟨Z1455,Z4031,Z1455,Z1455⟩,Z2155⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2836,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z998,Z3708,Z998,Z998⟩,⟨Z1570,(R Z4106 u100 100),Z1570,Z1570⟩,Z2311⟩,⟨⟨Z506,(R u121 Z2981 121),Z506,Z506⟩,⟨Z1187,Z3883,Z1187,Z1187⟩,Z1744,Z2434⟩,⟨⟨(R u70 Z668 70),(R (R Z3260 u125 125) u128 128),(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1336,Z3957,Z1336,Z1336⟩,(R u70 Z1946 70),Z2592⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2759,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,Z3533,Z896,Z896⟩,⟨Z1487,Z4049,Z1487,Z1487⟩,Z2193⟩,⟨⟨(R u65 Z402 65),Z2856,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1039,Z3749,Z1039,Z1039⟩,⟨Z1608,Z4126,Z1608,Z1608⟩,Z2346⟩,⟨⟨Z548,(R u121 Z3038 121),Z548,Z548⟩,⟨(R u57 Z1225 57),Z3905,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1796 u100 100),Z2488⟩,⟨⟨(R u71 Z717 71),Z3321,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1371,Z3977,Z1371,Z1371⟩,(R u71 Z1994 71),Z2629⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2785,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z931,Z3579,Z931,Z931⟩,⟨Z1518,Z4067,Z1518,Z1518⟩,Z2220⟩,⟨⟨Z442,Z2904,Z442,Z442⟩,⟨(R u6 Z1077 6),Z3791,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1640,Z4153,Z1640,Z1640⟩,(R u112 Z2368 112)⟩,⟨⟨Z576,(R u57 Z3117 57),Z576,Z576⟩,⟨(R u121 Z1261 121),Z3921,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1852,(R u121 Z2529 121)⟩,⟨⟨(R u112 Z775 112),Z3375,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1387,Z3993,Z1387,Z1387⟩,(R u57 Z2067 57),(R u60 Z2652 60)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z2805,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z965,Z3627,Z965,Z965⟩,⟨Z1545,Z4086,Z1545,Z1545⟩,(R u112 Z2256 112)⟩,⟨⟨Z473,(R (R u57 Z2929 57) u58 58),Z473,Z473⟩,⟨(R u7 Z1124 7),Z3835,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1695,(R u112 Z2409 112)⟩,⟨⟨Z618,(R (R Z3206 u125 125) u128 128),Z618,Z618⟩,⟨Z1306,Z3941,Z1306,Z1306⟩,(R Z1900 u69 69),Z2568⟩,⟨⟨(R u65 Z826 65),Z3424,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1413,Z4013,Z1413,Z1413⟩,(R u121 Z2107 121),Z2677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z2698 u100 100) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z835 65),Z3439,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R Z1425 u124 124),Z4018,(R Z1425 u124 124),(R Z1425 u124 124)⟩,Z2121⟩,⟨⟨(R u71 Z308 71),Z2812,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z976,Z3656,Z976,Z976⟩,⟨Z1553,Z4092,Z1553,Z1553⟩,Z2283⟩,⟨⟨Z481,(R u121 Z2936 121),Z481,Z481⟩,⟨(R u71 Z1144 71),Z3854,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1705,(R u112 Z2414 112)⟩,⟨⟨(R Z628 u69 69),Z3211,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1313,Z3946,Z1313,Z1313⟩,(R u6 Z1914 6),Z2578⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2739,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z875,Z3505,Z875,Z875⟩,⟨Z1465,(R Z4036 u100 100),Z1465,Z1465⟩,Z2163⟩,⟨⟨Z368,Z2841,Z368,Z368⟩,⟨Z1003,Z3716,Z1003,Z1003⟩,⟨Z1576,(R Z4112 u100 100),Z1576,Z1576⟩,Z2324⟩,⟨⟨Z516,(R u60 (R u57 Z3001 57) 60),Z516,Z516⟩,⟨Z1198,Z3891,Z1198,Z1198⟩,Z1751,(R u112 Z2468 112)⟩,⟨⟨(R u70 Z677 70),(R u64 Z3268 64),(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1348,Z3962,Z1348,Z1348⟩,Z1952,Z2616⟩⟩,⟨⟨⟨Z161,Z2765,Z161,Z161⟩,⟨Z905,Z3563,Z905,Z905⟩,⟨Z1500,Z4054,Z1500,Z1500⟩,Z2201⟩,⟨⟨(R u65 Z411 65),(R u64 Z2867 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1051 u69 69),Z3763,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1619,Z4133,Z1619,Z1619⟩,(R u112 Z2356 112)⟩,⟨⟨Z554,(R u64 (R u60 Z3057 60) 64),Z554,Z554⟩,⟨(R u57 Z1234 57),Z3910,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1803,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z727 71),Z3331,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1376,Z3982,Z1376,Z1376⟩,(R u71 Z2003 71),Z2641⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2791,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z942,Z3598,Z942,Z942⟩,⟨Z1525,Z4073,Z1525,Z1525⟩,(R u60 Z2226 60)⟩,⟨⟨Z453,(R Z2910 u128 128),Z453,Z453⟩,⟨(R u70 Z1093 70),Z3806,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R u65 Z1670 65),Z4160,(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2380⟩,⟨⟨Z590,Z3158,Z590,Z590⟩,⟨Z1275,Z3928,Z1275,Z1275⟩,(R Z1874 u5 5),Z2545⟩,⟨⟨Z786,Z3384,Z786,Z786⟩,⟨Z1392,Z3998,Z1392,Z1392⟩,(R u57 Z2078 57),Z2657⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2704,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z3469,Z847,Z847⟩,⟨Z1433,Z4022,Z1433,Z1433⟩,(R Z2138 u58 58)⟩,⟨⟨(R u71 Z312 71),Z2819,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z981,Z3665,Z981,Z981⟩,⟨Z1562,Z4097,Z1562,Z1562⟩,Z2297⟩,⟨⟨Z493,(R u121 Z2943 121),Z493,Z493⟩,⟨(R u71 Z1152 71),Z3873,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1724,Z2419⟩,⟨⟨(R u6 Z644 6),Z3237,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1319,Z3950,Z1319,Z1319⟩,(R u6 Z1923 6),Z2582⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2750 u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z882,Z3514,Z882,Z882⟩,⟨(R Z1477 u125 125),Z4041,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2167⟩,⟨⟨(R u1 Z377 1),Z2846,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1022,Z3722,Z1022,Z1022⟩,⟨Z1584,Z4117,Z1584,Z1584⟩,(R Z2328 u125 125)⟩,⟨⟨Z524,(R u57 Z3011 57),Z524,Z524⟩,⟨Z1207,Z3898,Z1207,Z1207⟩,Z1763,(R u112 Z2476 112)⟩,⟨⟨(R u7 Z691 7),(R u64 (R u60 Z3277 60) 64),(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1356,Z3968,Z1356,Z1356⟩,(R u7 Z1973 7),Z2621⟩⟩,⟨⟨⟨(R Z190 u100 100),Z2776,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z919,Z3569,Z919,Z919⟩,⟨Z1510,Z4059,Z1510,Z1510⟩,Z2207⟩,⟨⟨Z425,Z2889,Z425,Z425⟩,⟨Z1057,Z3780,Z1057,Z1057⟩,⟨Z1627,Z4138,Z1627,Z1627⟩,Z2360⟩,⟨⟨Z564,(R u64 (R u60 Z3071 60) 64),Z564,Z564⟩,⟨(R u121 Z1249 121),Z3914,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1815,(R u57 Z2506 57)⟩,⟨⟨Z735,Z3339,Z735,Z735⟩,⟨Z1380,Z3986,Z1380,Z1380⟩,(R Z2033 u48 48),Z2645⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2796,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z949,Z3609,Z949,Z949⟩,⟨Z1532,(R Z4078 u100 100),Z1532,Z1532⟩,(R u60 Z2233 60)⟩,⟨⟨Z460,(R u57 Z2921 57),Z460,Z460⟩,⟨(R u70 Z1100 70),Z3817,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨(R u65 Z1679 65),Z4167,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2395⟩,⟨⟨(R Z602 u5 5),(R u64 Z3174 64),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1292 u58 58),Z3932,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1883,Z2557⟩,⟨⟨(R u1 Z802 1),Z3390,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1402,Z4004,Z1402,Z1402⟩,(R u121 Z2093 121),(R u60 Z2661 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2722,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3479,Z856,Z856⟩,⟨Z1452,Z4027,Z1452,Z1452⟩,Z2145⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2833,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z990,Z3690,Z990,Z990⟩,⟨Z1566,(R Z4102 u100 100),Z1566,Z1566⟩,Z2303⟩,⟨⟨Z501,(R u121 Z2978 121),Z501,Z501⟩,⟨Z1158,Z3880,Z1158,Z1158⟩,(R Z1741 u100 100),Z2424⟩,⟨⟨(R u70 Z661 70),Z3257,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1325,Z3954,Z1325,Z1325⟩,(R u70 Z1940 70),Z2589⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2754,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,Z3521,Z892,Z892⟩,⟨Z1481,Z4046,Z1481,Z1481⟩,Z2172⟩,⟨⟨Z391,Z2853,Z391,Z391⟩,⟨Z1034,Z3737,Z1034,Z1034⟩,⟨Z1589,Z4122,Z1589,Z1589⟩,Z2336⟩,⟨⟨Z530,(R u57 Z3015 57),Z530,Z530⟩,⟨Z1216,Z3902,Z1216,Z1216⟩,Z1789,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R u7 Z704 7),Z3318,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1366,Z3972,Z1366,Z1366⟩,(R u71 Z1988 71),Z2626⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2782,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z926,Z3575,Z926,Z926⟩,⟨Z1514,Z4064,Z1514,Z1514⟩,Z2217⟩,⟨⟨Z434,Z2897,Z434,Z434⟩,⟨(R u6 Z1071 6),Z3786,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨(R Z1637 u128 128),Z4149,(R Z1637 u128 128),(R Z1637 u128 128)⟩,Z2365⟩,⟨⟨Z573,(R u57 Z3111 57),Z573,Z573⟩,⟨(R u121 Z1257 121),Z3918,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1823,(R u121 Z2523 121)⟩,⟨⟨(R u112 Z769 112),Z3359,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨(R u60 Z1384 60),Z3990,(R u60 Z1384 60),(R u60 Z1384 60)⟩,(R u112 Z2051 112),(R u60 Z2649 60)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2802,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z955,Z3615,Z955,Z955⟩,⟨Z1537,Z4083,Z1537,Z1537⟩,(R u60 Z2243 60)⟩,⟨⟨Z469,(R u57 Z2926 57),Z469,Z469⟩,⟨Z1110,Z3829,Z1110,Z1110⟩,(R u65 Z1685 65),Z2401⟩,⟨⟨Z612,Z3203,Z612,Z612⟩,⟨Z1296,Z3938,Z1296,Z1296⟩,Z1890,(R Z2565 u58 58)⟩,⟨⟨Z814,Z3415,Z814,Z814⟩,⟨Z1407,Z4008,Z1407,Z1407⟩,(R u121 Z2102 121),(R u60 Z2665 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2726,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z3491,Z866,Z866⟩,⟨Z1456,Z4032,Z1456,Z1456⟩,Z2156⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2837,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z999,Z3710,Z999,Z999⟩,⟨Z1571,(R Z4107 u100 100),Z1571,Z1571⟩,Z2313⟩,⟨⟨Z507,(R u121 Z2982 121),Z507,Z507⟩,⟨Z1191,Z3884,Z1191,Z1191⟩,(R Z1745 u100 100),(R u112 Z2462 112)⟩,⟨⟨(R u70 Z670 70),(R (R Z3261 u125 125) u128 128),(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1344,Z3958,Z1344,Z1344⟩,(R u70 Z1947 70),Z2593⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2760,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z3545,Z897,Z897⟩,⟨Z1488,Z4050,Z1488,Z1488⟩,Z2194⟩,⟨⟨(R u65 Z403 65),Z2857,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1041,Z3753,Z1041,Z1041⟩,⟨Z1614,Z4127,Z1614,Z1614⟩,Z2348⟩,⟨⟨Z550,(R u121 Z3039 121),Z550,Z550⟩,⟨(R u57 Z1226 57),Z3906,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1797 u100 100),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z720 71),Z3323,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1372,Z3978,Z1372,Z1372⟩,(R u71 Z1997 71),Z2630⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2786,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z933,Z3589,Z933,Z933⟩,⟨Z1519,Z4068,Z1519,Z1519⟩,Z2221⟩,⟨⟨Z443,(R Z2906 u128 128),Z443,Z443⟩,⟨Z1079,Z3792,Z1079,Z1079⟩,⟨(R u1 Z1647 1),Z4154,(R u1 Z1647 1),(R u1 Z1647 1)⟩,(R u112 Z2369 112)⟩,⟨⟨Z577,(R u57 Z3118 57),Z577,Z577⟩,⟨Z1263,Z3922,Z1263,Z1263⟩,Z1854,(R u121 Z2531 121)⟩,⟨⟨Z777,Z3376,Z777,Z777⟩,⟨(R u60 Z1388 60),Z3994,(R u60 Z1388 60),(R u60 Z1388 60)⟩,(R u57 Z2070 57),Z2653⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2806,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z967,Z3629,Z967,Z967⟩,⟨Z1546,Z4088,Z1546,Z1546⟩,(R u112 Z2262 112)⟩,⟨⟨Z474,(R u121 Z2930 121),Z474,Z474⟩,⟨(R u7 Z1127 7),Z3837,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1696,(R u112 Z2410 112)⟩,⟨⟨Z619,(R (R Z3207 u125 125) u128 128),Z619,Z619⟩,⟨Z1307,Z3942,Z1307,Z1307⟩,(R Z1901 u69 69),Z2570⟩,⟨⟨(R u65 Z828 65),Z3427,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1415,Z4014,Z1415,Z1415⟩,(R u121 Z2109 121),Z2680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2699 u100 100) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z837 65),Z3445,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R Z1426 u124 124),Z4019,(R Z1426 u124 124),(R Z1426 u124 124)⟩,Z2124⟩,⟨⟨(R u71 Z309 71),Z2813,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z977,Z3658,Z977,Z977⟩,⟨Z1558,Z4093,Z1558,Z1558⟩,Z2285⟩,⟨⟨Z484,(R u121 Z2937 121),Z484,Z484⟩,⟨(R u71 Z1146 71),Z3861,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1707,(R u112 Z2415 112)⟩,⟨⟨(R Z630 u69 69),(R u64 Z3213 64),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1316,Z3947,Z1316,Z1316⟩,(R u6 Z1915 6),Z2579⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2742,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,Z3508,Z876,Z876⟩,⟨Z1466,Z4037,Z1466,Z1466⟩,Z2164⟩,⟨⟨(R u1 Z370 1),Z2843,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1004,Z3718,Z1004,Z1004⟩,⟨Z1578,Z4113,Z1578,Z1578⟩,(R Z2325 u125 125)⟩,⟨⟨Z519,(R u60 (R u57 Z3002 57) 60),Z519,Z519⟩,⟨Z1200,Z3895,Z1200,Z1200⟩,Z1752,(R u112 Z2470 112)⟩,⟨⟨(R u70 Z679 70),(R u64 (R u60 Z3269 60) 64),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1349,Z3965,Z1349,Z1349⟩,Z1958,Z2618⟩⟩,⟨⟨⟨Z162,Z2766,Z162,Z162⟩,⟨Z907,Z3564,Z907,Z907⟩,⟨Z1505,Z4056,Z1505,Z1505⟩,Z2202⟩,⟨⟨Z417,Z2882,Z417,Z417⟩,⟨(R Z1053 u69 69),Z3775,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1621,Z4134,Z1621,Z1621⟩,(R u112 Z2357 112)⟩,⟨⟨Z556,(R u64 (R u60 Z3058 60) 64),Z556,Z556⟩,⟨(R u57 Z1235 57),Z3911,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1808,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z729 71),Z3333,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1377,Z3983,Z1377,Z1377⟩,(R u71 Z2004 71),Z2642⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2792,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z945,Z3599,Z945,Z945⟩,⟨Z1526,Z4075,Z1526,Z1526⟩,Z2227⟩,⟨⟨Z454,(R Z2911 u128 128),Z454,Z454⟩,⟨(R u70 Z1095 70),Z3810,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨(R u65 Z1673 65),Z4161,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2382⟩,⟨⟨Z596,(R u64 Z3160 64),Z596,Z596⟩,⟨Z1277,Z3929,Z1277,Z1277⟩,Z1879,Z2547⟩,⟨⟨Z792,Z3385,Z792,Z792⟩,⟨(R u60 Z1393 60),Z4001,(R u60 Z1393 60),(R u60 Z1393 60)⟩,(R u57 Z2080 57),(R u60 Z2658 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z849,Z3470,Z849,Z849⟩,⟨Z1434,Z4023,Z1434,Z1434⟩,(R Z2140 u58 58)⟩,⟨⟨(R u71 Z313 71),Z2823,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z984,Z3668,Z984,Z984⟩,⟨Z1563,Z4098,Z1563,Z1563⟩,Z2299⟩,⟨⟨Z495,(R u121 Z2944 121),Z495,Z495⟩,⟨(R u71 Z1153 71),Z3874,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1725,Z2420⟩,⟨⟨(R u6 Z650 6),Z3254,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1320,Z3951,Z1320,Z1320⟩,(R u6 Z1924 6),Z2583⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2751 u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z884,Z3515,Z884,Z884⟩,⟨(R Z1478 u125 125),Z4042,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2168⟩,⟨⟨(R u1 Z382 1),Z2847,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1027 u5 5),Z3724,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1585,Z4118,Z1585,Z1585⟩,Z2329⟩,⟨⟨Z525,(R u57 Z3012 57),Z525,Z525⟩,⟨Z1210,Z3899,Z1210,Z1210⟩,Z1783,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R u7 Z697 7),(R u64 (R u60 Z3282 60) 64),(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1358,Z3969,Z1358,Z1358⟩,(R u7 Z1976 7),Z2623⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2777,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z921,Z3570,Z921,Z921⟩,⟨Z1511,Z4061,Z1511,Z1511⟩,Z2209⟩,⟨⟨Z427,Z2891,Z427,Z427⟩,⟨(R u6 Z1063 6),Z3782,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1634,Z4139,Z1634,Z1634⟩,Z2361⟩,⟨⟨Z565,(R (R u60 (R Z3076 u58 58) 60) u188 188),Z565,Z565⟩,⟨(R u121 Z1251 121),(R Z3915 u100 100),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1820,(R u121 Z2516 121)⟩,⟨⟨Z739,Z3341,Z739,Z739⟩,⟨Z1381,Z3987,Z1381,Z1381⟩,(R Z2035 u48 48),Z2646⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2797,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z950,Z3611,Z950,Z950⟩,⟨Z1533,Z4079,Z1533,Z1533⟩,(R u60 Z2237 60)⟩,⟨⟨Z463,(R u57 Z2922 57),Z463,Z463⟩,⟨(R u70 Z1102 70),Z3823,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1681 65),Z2396⟩,⟨⟨Z607,(R Z3183 u58 58),Z607,Z607⟩,⟨(R Z1293 u58 58),Z3935,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1884,Z2560⟩,⟨⟨(R u1 Z806 1),Z3403,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1403,Z4005,Z1403,Z1403⟩,(R u121 Z2096 121),(R u60 Z2662 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2723,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3486,Z858,Z858⟩,⟨Z1453,Z4028,Z1453,Z1453⟩,Z2150⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2834,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z992,Z3696,Z992,Z992⟩,⟨Z1567,(R Z4103 u100 100),Z1567,Z1567⟩,Z2304⟩,⟨⟨Z503,(R u121 Z2979 121),Z503,Z503⟩,⟨Z1163,Z3881,Z1163,Z1163⟩,(R Z1742 u100 100),Z2425⟩,⟨⟨(R u70 Z664 70),(R (R Z3258 u125 125) u128 128),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1328,(R Z3955 u100 100),Z1328,Z1328⟩,(R u70 Z1941 70),Z2590⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2755,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z894,Z3524,Z894,Z894⟩,⟨Z1482,Z4047,Z1482,Z1482⟩,Z2179⟩,⟨⟨(R u65 Z396 65),Z2854,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1035,Z3743,Z1035,Z1035⟩,⟨(R u64 Z1591 64),Z4123,(R u64 Z1591 64),(R u64 Z1591 64)⟩,Z2337⟩,⟨⟨Z533,(R u121 Z3036 121),Z533,Z533⟩,⟨(R u57 Z1220 57),Z3903,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1794 u100 100),(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u7 Z706 7),Z3319,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1369,Z3975,Z1369,Z1369⟩,(R u71 Z1991 71),Z2627⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2783,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z928,Z3577,Z928,Z928⟩,⟨Z1516,(R Z4065 u100 100),Z1516,Z1516⟩,Z2218⟩,⟨⟨Z437,Z2898,Z437,Z437⟩,⟨(R u6 Z1074 6),Z3787,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨(R Z1638 u128 128),Z4151,(R Z1638 u128 128),(R Z1638 u128 128)⟩,(R u112 Z2366 112)⟩,⟨⟨Z574,(R u57 Z3112 57),Z574,Z574⟩,⟨(R u121 Z1258 121),Z3919,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1824,(R u121 Z2525 121)⟩,⟨⟨Z771,Z3372,Z771,Z771⟩,⟨(R u60 Z1385 60),(R Z3991 u100 100),(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R Z2060 u100 100),Z2650⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2803,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z956,Z3616,Z956,Z956⟩,⟨Z1538,Z4084,Z1538,Z1538⟩,(R u112 Z2250 112)⟩,⟨⟨Z471,(R u57 Z2927 57),Z471,Z471⟩,⟨(R u7 Z1116 7),Z3830,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1687,(R Z2406 u48 48)⟩,⟨⟨Z613,Z3204,Z613,Z613⟩,⟨Z1301,Z3939,Z1301,Z1301⟩,Z1892,(R Z2566 u58 58)⟩,⟨⟨(R u65 Z821 65),Z3417,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1409,Z4011,Z1409,Z1409⟩,(R u121 Z2104 121),(R u60 Z2667 60)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2729,Z35,Z35⟩,⟨Z868,Z3495,Z868,Z868⟩,⟨Z1457,Z4033,Z1457,Z1457⟩,Z2158⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2838,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1000,Z3712,Z1000,Z1000⟩,⟨Z1572,(R Z4108 u100 100),Z1572,Z1572⟩,Z2315⟩,⟨⟨Z510,(R Z2998 u124 124),Z510,Z510⟩,⟨Z1193,Z3887,Z1193,Z1193⟩,Z1746,(R u112 Z2463 112)⟩,⟨⟨(R u70 Z673 70),(R Z3262 u128 128),(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1345,Z3959,Z1345,Z1345⟩,(R u70 Z1949 70),Z2594⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2761,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z898,Z3547,Z898,Z898⟩,⟨Z1490,(R Z4051 u100 100),Z1490,Z1490⟩,Z2195⟩,⟨⟨(R u65 Z405 65),Z2858,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1043,Z3754,Z1043,Z1043⟩,⟨Z1615,Z4128,Z1615,Z1615⟩,(R Z2351 u48 48)⟩,⟨⟨Z551,(R u121 Z3040 121),Z551,Z551⟩,⟨(R u57 Z1229 57),Z3907,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1798,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z721 71),Z3325,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1373,Z3979,Z1373,Z1373⟩,(R u71 Z1999 71),Z2632⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2787,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z935,Z3591,Z935,Z935⟩,⟨Z1520,Z4070,Z1520,Z1520⟩,Z2222⟩,⟨⟨Z448,(R Z2907 u128 128),Z448,Z448⟩,⟨(R u70 Z1086 70),Z3801,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨(R u1 Z1649 1),Z4156,(R u1 Z1649 1),(R u1 Z1649 1)⟩,(R u112 Z2371 112)⟩,⟨⟨Z578,(R u57 Z3122 57),Z578,Z578⟩,⟨Z1269,Z3925,Z1269,Z1269⟩,Z1860,(R u121 Z2532 121)⟩,⟨⟨(R u112 Z778 112),Z3378,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1389,Z3995,Z1389,Z1389⟩,(R u57 Z2072 57),Z2654⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2807,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z973,Z3641,Z973,Z973⟩,⟨Z1547,Z4089,Z1547,Z1547⟩,(R (R Z2273 u100 100) u124 124)⟩,⟨⟨Z477,(R u121 Z2932 121),Z477,Z477⟩,⟨(R u7 Z1129 7),Z3839,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1698,(R u112 Z2411 112)⟩,⟨⟨Z622,(R (R Z3208 u125 125) u128 128),Z622,Z622⟩,⟨Z1309,Z3943,Z1309,Z1309⟩,(R Z1902 u69 69),Z2571⟩,⟨⟨(R u65 Z830 65),Z3432,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1418,Z4015,Z1418,Z1418⟩,Z2112,Z2686⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438095 ok2438095)
