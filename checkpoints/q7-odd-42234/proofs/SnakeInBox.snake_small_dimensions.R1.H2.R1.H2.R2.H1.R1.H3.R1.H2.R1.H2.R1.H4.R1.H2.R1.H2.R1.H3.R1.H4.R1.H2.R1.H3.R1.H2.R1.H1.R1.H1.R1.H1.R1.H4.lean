import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2191168 : Store4 := (node (node (node (node (node (lf 1204357) (lf 101717107974313) (lf 139103053717661) (lf 3211535)) (node (lf 117108525670547) (lf 105015911309487) (lf 128108608643239) (lf 3473789)) (node (lf 12819095707) (lf 12101424440460528091144) (lf 16040960177) (lf 16912449553)) (node (lf 16040452263) (lf 1744981) (lf 9445854496202495295672) (lf 16912957564))) (node (node (lf 6198790635083801870468) (lf 9150449853405433594024) (lf 123710025195679) (lf 3424565)) (node (lf 819742003734659206) (lf 106115691421873) (lf 57731139051561) (lf 12885991488)) (node (lf 8264866511433774596240) (lf 120410416455883) (lf 1153051262549885104) (lf 139648178307096)) (node (lf 12550856883) (lf 123709622493385) (lf 9445872513900345131196) (lf 136352864600136))) (node (node (lf 647185) (lf 68723570810909) (lf 141302345490653) (lf 3391829)) (node (lf 7969822190145161560200) (lf 15235326147) (lf 136904835899561) (lf 12886007872)) (node (lf 1035923583082487942) (lf 15906513101) (lf 16980549861) (lf 105565196386356)) (node (lf 9002857885867424759956) (lf 138003676373211) (lf 1153061709118423230) (lf 16912449622))) (node (node (lf 1712273) (lf 9298023808194401697964) (lf 126459139875010) (lf 3506533)) (node (lf 14832345243) (lf 125907840344261) (lf 16980484269) (lf 12214255633)) (node (lf 8560118009301034123428) (lf 8781650092566125297862) (lf 712759) (lf 119858981978166)) (node (lf 31339772813353) (lf 53332555767837) (lf 17249018081) (lf 136354877866086)))) (node (node (node (lf 1597587) (lf 136902151184567) (lf 9298167940976811278492) (lf 3408153)) (node (lf 117110136348821) (lf 140200551866527) (lf 131407143297191) (lf 3383707)) (node (lf 14966841503) (lf 128106595147973) (lf 17248936145) (lf 98966247473176)) (node (lf 167129056083984) (lf 1531274456545656852) (lf 17114816731) (lf 12885606464))) (node (node (lf 630801) (lf 105016045559987) (lf 140202699612319) (lf 3309885)) (node (lf 10330428900450345582600) (lf 141300197744825) (lf 128108608659657) (lf 14630821978)) (node (lf 125905692598437) (lf 119860593524939) (lf 2007219) (lf 105564391079976)) (node (lf 1482805) (lf 136903762026649) (lf 9445872510601273245884) (lf 119860995244116))) (node (node (lf 1695879) (lf 139101174472891) (lf 141302345490641) (lf 3539285)) (node (lf 120407060603027) (lf 14161633475) (lf 15638012073) (lf 14630838362)) (node (lf 1333122668064800809) (lf 8707854109071898132676) (lf 16443547829) (lf 119858847760436)) (node (lf 101717107957927) (lf 8191345281055680184474) (lf 17249067261) (lf 136354072559706))) (node (node (lf 10403111059) (lf 1564735) (lf 1603340847951945796) (lf 3252619)) (node (lf 12684861589) (lf 8412634141899923931268) (lf 1957999) (lf 13422362641)) (node (lf 8560118009301034107016) (lf 12396576851988690042896) (lf 141303956283577) (lf 136351656640566)) (node (lf 66524816023607) (lf 123709890978005) (lf 3219847) (lf 139654620758136)))) (node (node (node (lf 1351813) (lf 136902151184565) (lf 53332690034775) (lf 3408169)) (node (lf 1237015) (lf 9371810785588751483038) (lf 1071984270166769830) (lf 1106053)) (node (lf 53330676293657) (lf 128107132035269) (lf 17248919761) (lf 109961363914776)) (node (lf 106114751766697) (lf 121510330671253) (lf 2072701) (lf 126456722931776))) (node (node (lf 1286277) (lf 1126004373065261234) (lf 1144037465621381278) (lf 3408193)) (node (lf 119309428007063) (lf 7121298999747529801888) (lf 15638257833) (lf 16644087928)) (node (lf 1026915284316102788) (lf 6241755205) (lf 1859795) (lf 123156577386536)) (node (lf 169328549208084) (lf 1117015867454554312) (lf 141304358887647) (lf 136353669906516))) (node (node (lf 927837191354318982) (lf 139100906021037) (lf 123709622460577) (lf 3318163)) (node (lf 120409073901723) (lf 55531042054213) (lf 199018987487306) (lf 16644104312)) (node (lf 97318121824421) (lf 14966989007) (lf 991335) (lf 136351522422836)) (node (lf 105015642742935) (lf 9224371956382669815962) (lf 141304358969537) (lf 126458870415456))) (node (node (lf 14161240211) (lf 106115691405487) (lf 134705812644037) (lf 3473785)) (node (lf 1302559) (lf 1630279) (lf 16040911023) (lf 14630469649)) (node (lf 12684992677) (lf 15101206733) (lf 141303956185273) (lf 13423296584)) (node (lf 31339638497305) (lf 139103053766869) (lf 3514795) (lf 31339638497305)))) (node (node (node (lf 1368199) (lf 136902151184553) (lf 53332690001951) (lf 3522857)) (node (lf 100615985504407) (lf 11806208975238779568176) (lf 57731273498665) (lf 11275378728)) (node (lf 123708011454623) (lf 8560262138234951729288) (lf 1153052362330144944) (lf 125354526933016)) (node (lf 7084346957107568115856) (lf 9002984002601856041108) (lf 1711436585126035516) (lf 13422477384))) (node (node (lf 1679517) (lf 1126004372998078618) (lf 1585320401457348640) (lf 3408201)) (node (lf 6789122479188201341064) (lf 9445602263833815416992) (lf 16712016101) (lf 11275395112)) (node (lf 127005338443943) (lf 14832738507) (lf 16980582645) (lf 138549740404776)) (node (lf 103916265447573) (lf 1558297154291458122) (lf 140204578693311) (lf 15033172054))) (node (node (lf 663569) (lf 139101174472861) (lf 9445746396616225063072) (lf 3514795)) (node (lf 6241361941) (lf 117111747289283) (lf 16980484325) (lf 10201735192)) (node (lf 97318121824393) (lf 16040714443) (lf 1040471) (lf 105565330604086)) (node (lf 855785096552431766) (lf 68725987057755) (lf 141304224751841) (lf 126459138850916))) (node (node (lf 46732801155093) (lf 106115691372703) (lf 8707908163813707907236) (lf 3375485)) (node (lf 10805829783) (lf 127007486173379) (lf 140203773452463) (lf 15435874321)) (node (lf 11879702695) (lf 14295916739) (lf 1153058410180968632) (lf 15033909344)) (node (lf 66524816023593) (lf 139103322218709) (lf 3244301) (lf 66524816023593))))) (node (node (node (node (lf 1597573) (lf 101717107974297) (lf 9298167940976811344076) (lf 3260687)) (node (lf 117110136283283) (lf 105015911309471) (lf 131407277777095) (lf 3506557)) (node (lf 14966579355) (lf 12101532530700077023240) (lf 17248936169) (lf 17046683665)) (node (lf 16040583343) (lf 186923151433796) (lf 17114833147) (lf 17047175294))) (node (node (lf 7379382255801213173892) (lf 9150449853405433594008) (lf 140202833862863) (lf 3473717)) (node (lf 1253401) (lf 141300197744829) (lf 66527500509225) (lf 13422862408)) (node (lf 8265006124671624773776) (lf 120410282221763) (lf 2056437) (lf 98967321215016)) (node (lf 12282388627) (lf 136904298930389) (lf 9445872513900345000124) (lf 138551887888456))) (node (node (lf 148439304486928) (lf 1423205656265465884) (lf 123710025179345) (lf 3424597)) (node (lf 1269787) (lf 13624729795) (lf 128108474212521) (lf 13422878792)) (node (lf 1384489) (lf 14832738501) (lf 16980549845) (lf 109963242962996)) (node (lf 9002839869819446395028) (lf 122610379350171) (lf 1153061708313116862) (lf 17046683734))) (node (node (lf 10134659219) (lf 9298023808194401697948) (lf 1876069) (lf 3457387)) (node (lf 10805813397) (lf 125908377215173) (lf 139104127590605) (lf 12215001142)) (node (lf 8560081976655523119240) (lf 1712209) (lf 2039929) (lf 123157516910646)) (node (lf 31339772813337) (lf 68725987057741) (lf 17249018049) (lf 138553901154406)))) (node (node (node (lf 106662426886276) (lf 101717107875993) (lf 9298154428528259072156) (lf 3424537)) (node (lf 6641530511650192507012) (lf 140200551833775) (lf 1071984270166999238) (lf 3408255)) (node (lf 1318945) (lf 119311039013063) (lf 17248936113) (lf 100065759117336)) (node (lf 11879702701) (lf 121510599237829) (lf 17114816699) (lf 119859653066816))) (node (node (lf 147339658625040) (lf 105016045559963) (lf 1144037465621479630) (lf 3277119)) (node (lf 101715094462613) (lf 106115691323553) (lf 128108608659625) (lf 15033475168)) (node (lf 125906229469349) (lf 5436448843) (lf 2056419) (lf 109962437656616)) (node (lf 1387141674337476628) (lf 136904298930377) (lf 2089087) (lf 123159530176596))) (node (node (lf 1433759) (lf 103916399665325) (lf 123710025113761) (lf 3408215)) (node (lf 120409073885339) (lf 15235375299) (lf 136904835670185) (lf 15033491552)) (node (lf 1333122667527872520) (lf 5436465227) (lf 16443416757) (lf 123157382692916)) (node (lf 105015777091751) (lf 9224371956933029675162) (lf 141304359002337) (lf 138553095848026))) (node (node (lf 12013723795) (lf 69823350956063) (lf 195720049893444) (lf 3408249)) (node (lf 14832345237) (lf 8412670170696942895236) (lf 7449927759) (lf 14227767313)) (node (lf 11879686309) (lf 14027448521) (lf 136905641238713) (lf 138550679928886)) (node (lf 35737953542185) (lf 123709890977997) (lf 3416479) (lf 139654889193596)))) (node (node (node (lf 1613957) (lf 136901614280873) (lf 69825498701915) (lf 3424553)) (node (lf 47830836387863) (lf 9371810785588483047582) (lf 1071983720075411622) (lf 1089553)) (node (lf 88521357631641) (lf 128107668906181) (lf 17248886961) (lf 116558433779736)) (node (lf 11879686313) (lf 9003002018649834406084) (lf 208915598770268) (lf 136352327729216))) (node (node (lf 1417349) (lf 9224227824150620029082) (lf 1144036915530023070) (lf 3440961)) (node (lf 119309428007061) (lf 9445602264933595545776) (lf 136904835915977) (lf 16912523388)) (node (lf 1026919682362613892) (lf 7315497029) (lf 1859763) (lf 125355600674856)) (node (lf 1387141674337476628) (lf 1008925627771322520) (lf 141304358887615) (lf 138552693194836))) (node (node (lf 139273) (lf 139100906021021) (lf 9445746397716005191888) (lf 3408225)) (node (lf 120409073868947) (lf 112713432342723) (lf 1941613) (lf 16912539772)) (node (lf 101716168335525) (lf 16040730831) (lf 991319) (lf 138550545711156)) (node (lf 855785096552530086) (lf 1810525) (lf 17249067233) (lf 136354475212896))) (node (node (lf 7748434236364146507923) (lf 106115691405471) (lf 128108474179749) (lf 3539321)) (node (lf 4228128799) (lf 47834058006599) (lf 17114718415) (lf 15033171985)) (node (lf 15906218149) (lf 15101206729) (lf 141303956054201) (lf 14228602964)) (node (lf 66524279119913) (lf 121510733455517) (lf 3547567) (lf 66524279119913)))) (node (node (node (lf 1630343) (lf 136902151184537) (lf 69825364451415) (lf 3178801)) (node (lf 100615985488019) (lf 11806208975238779568160) (lf 57731273269289) (lf 12080685108)) (node (lf 123705863938201) (lf 8560262142083443769480) (lf 1071986469257216176) (lf 126454038577176)) (node (lf 12282405043) (lf 9003002017000365523092) (lf 1711436585126035516) (lf 123158724870216))) (node (node (lf 1679533) (lf 1548349) (lf 1585320401457250336) (lf 3539273)) (node (lf 7969714099905612644488) (lf 13356277955) (lf 15638241481) (lf 12080701492)) (node (lf 127005875314855) (lf 15906480331) (lf 16712114405) (lf 139649252048936)) (node (lf 101716973625493) (lf 1558297154291458074) (lf 140203773386943) (lf 15301640278))) (node (node (lf 1187977) (lf 139100905971885) (lf 15504023779) (lf 3391845)) (node (lf 10805813403) (lf 125907840311491) (lf 15906676941) (lf 11274616849)) (node (lf 128105521160359) (lf 14966972615) (lf 1040439) (lf 109963377180726)) (node (lf 855784546461073558) (lf 53332555816989) (lf 141304224751809) (lf 136354743648356))) (node (node (lf 1243022086335823893) (lf 140200686117047) (lf 9003056068993060733092) (lf 3391869)) (node (lf 12819112095) (lf 927851487757353094) (lf 1144045712428351662) (lf 15436226662)) (node (lf 12819243183) (lf 14295916691) (lf 1153058410180837560) (lf 15302344804)) (node (lf 66524816023577) (lf 139103322218701) (lf 3293453) (lf 66524816023577))))) (node (node (node (node (lf 1204359) (lf 136901614297269) (lf 8265136760400524181660) (lf 3293455)) (node (lf 99516339658901) (lf 140200551866551) (lf 128108608413863) (lf 3539325)) (node (lf 12819095703) (lf 114912455614661) (lf 16040927441) (lf 17046839422)) (node (lf 1071961176731410598) (lf 186923151433748) (lf 16980599003) (lf 109964048269376))) (node (node (lf 7379454313395251101828) (lf 9150449853405433495704) (lf 140202833862815) (lf 3506485)) (node (lf 10330428896601853558792) (lf 106115691389105) (lf 15638257893) (lf 14228168788)) (node (lf 8265006124671624741008) (lf 120410416439491) (lf 2007267) (lf 100066832859176)) (node (lf 12550824083) (lf 136903762026697) (lf 9445872513899808129212) (lf 139651399532616))) (node (node (lf 1302663) (lf 106115557187757) (lf 141302345490649) (lf 3473749)) (node (lf 87421711769747) (lf 14161600707) (lf 16712016073) (lf 14228185172)) (node (lf 57727649128457) (lf 15906480325) (lf 16980549813) (lf 116560312827956)) (node (lf 9002857884217955877012) (lf 122610245001371) (lf 1148555359906676926) (lf 123159932829786))) (node (node (lf 10403094675) (lf 9298023808194401632412) (lf 1603340847951945796) (lf 3285391)) (node (lf 12684894365) (lf 125908377247941) (lf 139104127590573) (lf 1523729)) (node (lf 8560118005452542083208) (lf 53331750412361) (lf 206716307046456) (lf 125356540198966)) (node (lf 66524279136309) (lf 68725987057693) (lf 141303956119745) (lf 139653412798566)))) (node (node (node (lf 1122437) (lf 136901614297257) (lf 9298167940976408625308) (lf 3490073)) (node (lf 7822122132367603810436) (lf 140200551833759) (lf 1071984270166999206) (lf 3441023)) (node (lf 53330676293663) (lf 114912455614601) (lf 16040730801) (lf 12483493912)) (node (lf 11879702697) (lf 121510599237781) (lf 16846119099) (lf 123158187999296))) (node (node (lf 1417361) (lf 105015911276699) (lf 1008928926708908190) (lf 3309887)) (node (lf 119307280507029) (lf 106115557171377) (lf 16712016103) (lf 15301910628)) (node (lf 125906229502117) (lf 5436448837) (lf 2056403) (lf 116559507521576)) (node (lf 169328817668149) (lf 136904298930329) (lf 1720444884026638398) (lf 125358553464916))) (node (node (lf 1695903) (lf 103916399665309) (lf 123709890961617) (lf 3359067)) (node (lf 102815008776339) (lf 8338874188302428700867) (lf 9150634525732254580904) (lf 15301927012)) (node (lf 1333122668064743432) (lf 14027448523) (lf 9298276040562678857908) (lf 125356405981236)) (node (lf 105015777091735) (lf 9224371956933029609626) (lf 17249067257) (lf 139652607492186))) (node (node (lf 14161207443) (lf 1432213954964668446) (lf 195720318328900) (lf 3424633)) (node (lf 14832607389) (lf 8412670172895966150788) (lf 17114718439) (lf 704529)) (node (lf 12685025453) (lf 15101206735) (lf 136905641107641) (lf 139650191573046)) (node (lf 35737953542169) (lf 123709890977949) (lf 3449251) (lf 35737953542169)))) (node (node (node (lf 1122439) (lf 136901614280857) (lf 53332690001999) (lf 3457321)) (node (lf 47832447000599) (lf 9371806279240076607646) (lf 1908841) (lf 1187973)) (node (lf 106113677910169) (lf 8560262142083443769540) (lf 15638077617) (lf 10201251864)) (node (lf 12953460909) (lf 8117540287063797563540) (lf 208915598770236) (lf 138551351017536))) (node (node (lf 1679493) (lf 1126004373065261210) (lf 1843297) (lf 3522881)) (node (lf 101715631349897) (lf 9445602264933595480224) (lf 136904835915945) (lf 17046741118)) (node (lf 1026919682631049348) (lf 14027432139) (lf 1728691) (lf 126455112319016)) (node (lf 101716973740197) (lf 1117015867454455960) (lf 141304358756543) (lf 139652204838996))) (node (node (lf 270353) (lf 139101174472885) (lf 9445746397716005126304) (lf 3440993)) (node (lf 837756402579759250) (lf 117111478853827) (lf 8389501029) (lf 17046757502)) (node (lf 92919941079177) (lf 13893198023) (lf 991287) (lf 139650057355316)) (node (lf 855785096552530070) (lf 53332555817045) (lf 17249067201) (lf 138553498501216))) (node (node (lf 1220629) (lf 140200686117051) (lf 9003074085041039229124) (lf 3187075)) (node (lf 4228112407) (lf 127007083520195) (lf 17114718383) (lf 15033573472)) (node (lf 15906349229) (lf 8265082710607389065360) (lf 136904835801273) (lf 1523798)) (node (lf 66524279119897) (lf 139103053766861) (lf 3178765) (lf 66524279119897)))) (node (node (node (lf 40134926082057) (lf 136901614182553) (lf 123710025195727) (lf 3211569)) (node (lf 711652314142883974) (lf 11806208975238511067168) (lf 66527500738633) (lf 12214902838)) (node (lf 123708011454617) (lf 8560262142083443753096) (lf 1153052362329948336) (lf 136349643374616)) (node (lf 12550840499) (lf 9003002018649834291348) (lf 139105067180221) (lf 125357748158536))) (node (node (lf 918828892453732484) (lf 68723839311925) (lf 1585320401323032608) (lf 3342673)) (node (lf 7969822186296669536392) (lf 13624713411) (lf 15638241449) (lf 12214919222)) (node (lf 127005875364007) (lf 14027432133) (lf 16712114389) (lf 100067638165556)) (node (lf 134702591025317) (lf 122610379350227) (lf 1153061709118554334) (lf 15435874390))) (node (node (lf 1319057) (lf 139100905971869) (lf 15369789635) (lf 3424613)) (node (lf 10537361557) (lf 125908377182403) (lf 15906676909) (lf 12080021521)) (node (lf 101716705222821) (lf 16040714439) (lf 843863) (lf 116560447045686)) (node (lf 1515577) (lf 68725718605909) (lf 17249050849) (lf 138553766936676))) (node (node (lf 117108257235091) (lf 140200686117039) (lf 9003074083391570215076) (lf 3416479)) (node (lf 14966595743) (lf 1035941177349128326) (lf 17248936173) (lf 16643981329)) (node (lf 16040468655) (lf 14698569923) (lf 1121530463204868280) (lf 15436562534)) (node (lf 66524279021593) (lf 139103322218653) (lf 3326221) (lf 66524279021593))))) (node (node (node (node (lf 1597575) (lf 106115288719529) (lf 9298167940976811344028) (lf 3227925)) (node (lf 117110136316053) (lf 140200551866543) (lf 131407143526567) (lf 3359103)) (node (lf 14966579351) (lf 119310502125765) (lf 16040927409) (lf 92369177608216)) (node (lf 1450033) (lf 186922681532436) (lf 16980598971) (lf 116561118134336))) (node (node (lf 237585) (lf 9150449853405299277976) (lf 140202699612367) (lf 3522869)) (node (lf 10330428900450345598984) (lf 106115691389089) (lf 136904835916005) (lf 1089622)) (node (lf 99517413531813) (lf 113263389532354) (lf 2007251) (lf 12483625000)) (node (lf 837769598330101906) (lf 119311307448473) (lf 9335178535360133824700) (lf 14227783764))) (node (node (lf 1433735) (lf 106115557187741) (lf 123710025179297) (lf 3490133)) (node (lf 102814874558611) (lf 15235342531) (lf 16712016041) (lf 1106006)) (node (lf 1333096279248805896) (lf 15906611405) (lf 16443547861) (lf 12080300084)) (node (lf 1499191) (lf 9224371956933029675210) (lf 141304359002361) (lf 125358956118106))) (node (node (lf 14161191059) (lf 9298023808193998979228) (lf 195720318353509) (lf 3482023)) (node (lf 14832378013) (lf 7822338331541218279556) (lf 1135037413527748780) (lf 12885426193)) (node (lf 8560118009301034123400) (lf 53331750395977) (lf 141303956283625) (lf 126456051843126)) (node (lf 35737953558553) (lf 68725718556701) (lf 17248821441) (lf 138555109113976)))) (node (node (node (lf 1220741) (lf 136901614297241) (lf 1826911) (lf 3522841)) (node (lf 7822230220957885309060) (lf 7084410014100092207262) (lf 1044962122311188646) (lf 3506559)) (node (lf 53330676293661) (lf 119311039013061) (lf 17248919785) (lf 105563317338136)) (node (lf 12953460911) (lf 134705007206597) (lf 1144052860663316666) (lf 125357211287616))) (node (node (lf 1679505) (lf 855787295844221082) (lf 1144037465621479582) (lf 3350935)) (node (lf 119307817394327) (lf 106115288670369) (lf 15638257865) (lf 15436128358)) (node (lf 810742502202318980) (lf 7315529805) (lf 2056371) (lf 11274993704)) (node (lf 1387141674337476628) (lf 136903761928345) (lf 141304358985919) (lf 126458065109076))) (node (node (lf 1695919) (lf 139100906021045) (lf 141302345474209) (lf 3391835)) (node (lf 120407194820755) (lf 1613893) (lf 7449976907) (lf 15436144742)) (node (lf 10920940896786848227336) (lf 14027448519) (lf 1040505) (lf 126455917625396)) (node (lf 101717107859607) (lf 9224362949183415074970) (lf 141304358969569) (lf 125359358771296))) (node (node (lf 12013756563) (lf 106115691405495) (lf 128108474425541) (lf 3449251)) (node (lf 8117414157133615939732) (lf 8412670172896167501956) (lf 16040911055) (lf 1187926)) (node (lf 15906250925) (lf 14027432137) (lf 141303956185305) (lf 12886425664)) (node (lf 66524816023605) (lf 121510733455565) (lf 3482023) (lf 66524816023605)))) (node (node (node (lf 1237127) (lf 106115288604825) (lf 69825498701911) (lf 3506473)) (node (lf 100615582834835) (lf 1581121) (lf 57731273498697) (lf 10201636888)) (node (lf 123705863954585) (lf 8560226109437932765320) (lf 1153052362330144976) (lf 123155503644696)) (node (lf 12953460905) (lf 9003002018649834406036) (lf 208915598639164) (lf 139650862661696))) (node (node (lf 1417373) (lf 1126003273486450842) (lf 1585320401457348688) (lf 3547567)) (node (lf 119307817394313) (lf 9445602264933327044768) (lf 128108608430249) (lf 10201653272)) (node (lf 100617059377319) (lf 13758980293) (lf 1126034062429536434) (lf 136350717116456)) (node (lf 103916265447589) (lf 1794139) (lf 140204578824383) (lf 14630469718))) (node (node (lf 401425) (lf 139101174472877) (lf 9445746397715736690848) (lf 3490145)) (node (lf 981871590655615122) (lf 125907571876035) (lf 8389501005) (lf 10200743953)) (node (lf 101716705222823) (lf 14966972619) (lf 1040487) (lf 12483739702)) (node (lf 828762948696850582) (lf 53332555817037) (lf 17249050873) (lf 139653010145376))) (node (node (lf 29139004497941) (lf 106115691372719) (lf 9003074085041039229092) (lf 3219847)) (node (lf 10805829787) (lf 127007486189767) (lf 140203773452495) (lf 15301640209)) (node (lf 1062952877965025444) (lf 14698586323) (lf 1153058410180968664) (lf 14631256154)) (node (lf 35737953443865) (lf 139103053766813) (lf 3195149) (lf 35737953443865)))) (node (node (node (lf 110512261243017) (lf 7084382990303170461848) (lf 140202833862875) (lf 3391797)) (node (lf 819742003801809030) (lf 11806208974138999439392) (lf 66527500738601) (lf 1523845)) (node (lf 7084274890716363292816) (lf 6107553867) (lf 1153052362061512880) (lf 138548666662936)) (node (lf 12148170899) (lf 1540282755446259734) (lf 9445872513900345131228) (lf 126457259802696))) (node (node (lf 253969) (lf 68723839311901) (lf 123710025212121) (lf 3375445)) (node (lf 7969822190145161576584) (lf 14161584323) (lf 136904835899593) (lf 1523847)) (node (lf 819750800968704134) (lf 14832771277) (lf 16712114357) (lf 12483723316)) (node (lf 9002857885867424759972) (lf 122610379350219) (lf 1153061709118554302) (lf 16643981398))) (node (node (lf 1450129) (lf 7084401006900703232156) (lf 15504007363) (lf 3457381)) (node (lf 12684861595) (lf 117111747322053) (lf 16980484301) (lf 12080783412)) (node (lf 101716705222793) (lf 16040845519) (lf 843831) (lf 12214517814)) (node (lf 35737953558581) (lf 68725987057749) (lf 17249050817) (lf 139653278580836))) (node (node (lf 99516339626131) (lf 140200686117023) (lf 9003074085041038983332) (lf 3441021)) (node (lf 10671579287) (lf 1646665) (lf 16040960209) (lf 16644186232)) (node (lf 12819226791) (lf 14698569875) (lf 1153058409375531192) (lf 16644522104)) (node (lf 106115288719541) (lf 139103053717709) (lf 3162383) (lf 106115288719541))))))
set_option maxRecDepth 524288 in
private def p2191168 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c047412380ba048a0a0c01902810bb600982ec85d3004c17442ef80260bba09ac011026904c6008813082670044099412f802204ba49fc05d127d241619b89049233246c48c42638026098a4a9c1a11269254608881ed0535253e076840d129b00ec133494b86be0d4428f49458a320d4c29046778b0e14e44a2466789da22fa331c6670cc505560aa83168cdf19dc3d846218cde188233bc5530f4d180608182328bef15142d044d78086180433b85f709ae00aa120c3e50482165a2fdc02b0ca217ea4a4c3d90f5111462288520868314641a0851e928f03f415b464b8cf6192a301c6030085251612485a09287132c1d7857e92830f642c945f98bf200aa23fc75d0ac21e9a23cc4790a4a11fa49fc0f701b6048249ec58d047124ee29d84c10af124e607f8238926f0b8423a467389ba19ca466c071119924d609d81d2926724bc2ad89318ac21f0a497c75f0ab21db2496c7570ac21dd22aac5530aaa1d7a495c7e50ab21ef2494c37707e2168c44f83c702ea037c408803c924f0bec1a7835d0a3524961418816880310041ff803c92470fec1fe803c924300e401d825e923f0424148491d8b9a15da48dc5890b1a1e0a48cc7cd0b161dda40ec81d002611ea48bc34106e9245626388c490c30064430491389ea244614385be921f063427a851e921b0b44377490b897211fa484c6d100a10b261e583cd05920c9a483c0df079d1b3e36786af0015219e433814c920b0af419346ff801e03a43fe4675801e004c1cd402d805a1bfa2ffc6750bfe010a377c3830cbe11aa320c28503b500b6377802d0c81190e33786428e0b175c2bb402d8dde00b437789050b9a1c1232ec66f0cb92416377806100be147c2768704805b129c016490385860c9a305c66f0c1524062e8857a91ff126423548fd80de035247dc45b0336152429b42b1842e0ac247cc5c909da23ba47bc67f11eb19bc32e846691e713542c948f1803a0532477c5830b7923b622d812b095611ea475c4a508e919b626c88c08cb3044421c866d0ac9195e32c865691d3002406988c291cf0b74241c47509060b32472c1a1050a162c11848e383be237a2f6c5ed0c4206b2470c1a10471237e2cb88dd8d0a189c0d648db810e030246cc43911af165c46ac67b0ca5234e309865491a3020c0e248cf81ae08e2466c6fb0a6d02ce0d68833104102c605980b100e51bee00484608c83157437d45eb8c8217ac42fc653087119b642f866c9197044421c48c9882210da382c5590e09231e10681d6918b084c2bc48af915e1592461c32707a123062c185c90b4118d62c185c90b3d17ce2f98634917f162c2df47f18fe21972413c4d50b291ffe25685d70af100b62ac855d0e0a1bec256802c805f1ffc021402d80c2017c017802d09da209c273851a917b01e41c3482780c2017c2e488268beb17d401548bb80f206c245cc5ed0c4206ba45bc13b112922d603c8384916709a411848b190761192457c66b0cb717ac32d8466915b135423348ab8be20e1237fc6ff0aa61bba454c23d0b2d229e03c81ae8fe7135416884650fe61972452c2d108ca228e32f8382914301e40f881b084c70af419b82ec84c3098c01b8260913f0ddc1e5489d8a86168c2d084010ff9226e11d82b8913304ec0b3483f84b220fa44bc341067a11d244ac20703a5224e1a3803d07fa139a448c34305cd223e1a182ec911b13c428f488b8f4a12843ef4889892a004400986a30936128435786ad110f116c23d4885910a1e7c2508734910b125c24c872a87eb0fdc1fa488386b20d3428f488189e60dac28f425584aa070243fc2f7091521f6276848a90f712bc24648798a4205f428b487789a611d2332c171007918ae29f82150af1180e30186650c5521d63248627035521ce102857c90db034c11c467389b600f230cc673029a17cc30c46138cde184a0d9c1b310da165a438c2e308e91ff626f87fc90df09ec421486d8fe21882435c7f10c85212e137884a90d304ec246485183420a14428486790b21842432c35d0a3d218e27b85bc90c305fc028485f8bda195242ec4ad0aed216e102853f0af5187e33e861e90b319f432d460d8cb2183242bc4c50aed21562f6866c90a70674428c58b0465213e0cb82b6909b093c119484b83420752424c52d0b3d18560cd820503a917be2f7861489cb139401e4847896a08642bc484589da16fa33dc67d0cf5210e0cd81ff03a921060cb82b88c4f17cc313483f84ae00f241ec66b0c8f19f430f81b08be317c4323483b870e197e32f86670c8920e60d886470cb2189241bc67d0c8120d629f82130af920ce40186228d0f1a243434831841215e2417c2090af520b6253857690570e942bb48298422178c2bc482789da147a412c19b040a075a411c5e10aed2086168846a90230ce4408481f88f611dc1a284dd0079207623d8477068a0b9a40bc35d102d206e27c835d00a1206629f8536902f060c02848158b9a16f2409c5290461204619d859e901f17242e0480d8b92202e27985bc90131c5c03c874a900f03b4119480581a60f2a401c5ef0cbd2006168838287eb0fd401e47ff8c0217a601585e90bed1ff6270803c8b4f150c2d347fb8a661fba3fcc23d0b291fde168879a8feb0c9416647f38b261fc62f6867e8fdf04ec24747ed810e0e620f4c1ef0eb107960f281e90e81) (ReplayFast.packedGroup 6 0x125450d8888939f086c4e74a2f800600041d683ab0ca21a8c516c2d110e918f629c800300021aec1d1863c872b0e742938394939f003c00689ce8ceb000c00083df0cea0ddc35d4a2b917e1a7a50fca1f0b4528a62c5869e944f107c2e04a2589f2014233ac00300020f4c1ef86750d75288e34a85530015288626a86ac943f092434f4a1d84f62112508c00d0022284250dc37306392866211880c942f154c34a4a158d2a284e2a986a69423065c0b44a0189ea2802507c48b141b123c278813e91ff000c00084ad098e1b3c47f864c941723dc3fc4a09847a02ca4fdc4ad13f527e625c89f90d5917b62f68632940f0eac42b4a05818202f407c8122940727f42bc45eb822217ac45a4a0189e601424ffc2750ba217024fec4ad000600044fdc55d0d9d27ce4f9869c93f3000c00084c7098a193405986a293ef1ad44fac5590d4d27ce0d0869e93e30d5c1e749ef801e003408a809901711a7635385610d39139e01c803709cd27b6262831c93d70b141a782fa84bb096c12e803c8ccb16842cf847701da19924f4c3d51169279e11e81ac90eb01e443a838693cb0dcc18d49e385760bea4f0c37308b1277e070823693bb0c0c11c49db8a9204ac23b49d981fa017237ac205104a074c031828301391aa637a80050d51275e09d820d02c9275611e81ed0bd9274e2f189ae93a3001c00b49cf823a03021cec00f00260e724d6c3a3135923ae17288ea939b065428e49cb8bba168a4e4c5e5105d229e0f688a689cb0ddc1f4839689c7138c272463d801e004c35283f9073900ae015863c938f07cc0f58792938b12b42be49c391aa164a4e0c2e30a8e11d24dfc2bd066e0ba24dec303073521c6254887081b3043c06c8438937701d41cd49b98a860ddc1f883968d830ebc360447d8a7611dc23e84bf05cd1b0629d86c08d8f0ebc36349b7874a26924c2c985078d26d61bf81a30a6d26ce0818072930b040c1e74365827a124a181c0dd00ca022a179c36505e60c0a36fc6df000a001c334494987be2522438c45b10e103d629e898481e703d407980a686030d94179830093631a0c32b8438935f14ec25c883088770d9421d49ad841214f42bd49ab87521c524d4c5330919269e1718478934b151c171839293470d3c28b49a183461a220a7c05300ae053a4cfc2d1071126761d7897e933712e42bc4999800e001400c492988b6129423b48118a7216141f885a30b3e05d41bb867512522044271803d01be03a41e7839b120f0d5c48248118a7216141f885a30b3e05d41bb86751252241c074803d10220f3c032895c920f05d41bb853907e219d42c2839707360e941a282e9007a0af44834833906606c24cbc079107222d237cc4a110410f5e37c802e86cf0f5c1b38436932b11ec23a8173025d264e44b811e932303b42024581843616024c7c35d05d5263622d84a70915262e22d8474931314cc0ea4987895a15e24c2c3a91307083c2bd49818a7a0ea44bd497f896615da4bec05900aa10ea4bdc21b0af525e63da89778ab21e9a4bac7df0ab21eea4b9c20f0af125c63a484110e8d1ea63d587a908221e9a20dc97112e61f1420d87b892e7104c20b87b692e31f5c3e184110f9925be3e983d90f9125b61a8835b063525ae18783130a3525a626a876492cf1f5c1ec87cc92cb12bc2454963893e19624b0c107013d256e4ad895f89aa1f7a4aec10301a9256e23287de92b3156c3ab49578fca10be2af876c885710bc026842a92ab012402284309287041c04e4927820e028202dc45f0915009602d802491d30e64075839291cf067c1bd8536909b18bc1ec86a88d9b152c0cf86cc8dab00e406a46d38036006424946d18e12083c39e46cd81061b2e0e181c102e204c2364c53d074a1b1e259857c8d8b07ac0d646c38a7a0e94360c4bf0af91afe2a388e68d7b1634474400b8d4e002a35dc6a50d811ae635086be8d6f1a7435e46b38d661aea354c6ab0d711a5635886b68d131ad4344467d8d4619f2334c69b0cd1194634b86508c9f1ab4327464d8d32193231bc69f0c6d18be354862e8d23161c42640518d2a014200ac00d002900960068024804300340104023801a008a028c69100a1001e0038050800b0014028400b8d8e002a360c6c500151afe360800a8d7b1af400546bb8da6002a35cc6cb00151ade368800a8d131b54005467d8d86002a334c6bb0015194635b800a8c9f1b34005464d8d72002a31bc6bf001518be364800a808f011c0054045808a002a00dc01b0015006600c800a802b005400540498092002a00bc017001500ae317802a8087194402146078cd2181a307c67d0c9d1816344864c8bfb18dc30740438c0a010a015c5fd005502ce25080b291cf117c47348a5892e2292241c45f0905249600d8926919b01bc46648e986fe23a248bc21d1285245600d8924921714ec485484d833a2132476c49908cd224629f89149037006c40d418980ae0622406c58310190da602c83688cef176c33b406180c2245a447c54911d90dd6009889085fb004c44742fb80360bf2175c01b05f5066600982ea804b0054012411f80c20dd2045c00f01150236007808c80bf017c0cc405d80ba047a092c05d0249008600a802080470054011412180ba048240bc01b102d027600b809c813f005c04f413f803204fa050c01701410b9e00982e6811f)) (q (ReplayFast.packedGroup 6 0x1abc01889ef13e6004c007800d0022089c09d84b102c6061c14f82990216044413486ab03b60fe42ee839b0a6214b44a1848d0b3e090e27f8454806b00cc356823d006a19fc413403594c21abc02880030002288c2c880330d5a000c0008a530a7a193447a8889074a286c01a41b1896221a203bc001000600cc356869d006227bc35c8209040e1a54326849f0aca19ac30f81ad13de000c00080310d3a1ae4104869500661ab4103864d093e1594335861f036201dc4f78003000200c434e86b904121a5401986ad040e193424f85650cd6216434985fb048600cc23386ac8bf727bc001800100621a74104869500661ab4103864d093e1594335885900a2119a0a2c0330d5a00c44f7869d0006000403c81450d72082410386950c9a127c41e8564828b01e44f7883900f205141c3443b85a220ec37c414593de01e401986ad0bf6191c3188609052e00c40d480a30286089c001800105a219f40d88623100622d41e98671075615cc2b686ab087604441ea86b3015218bc2c285a30b3e08ec269829f028a119a338c0330d5a27bc2fd8a610d5e0a5c01881a90146050c113800300020b4433e84b30026003418e83730d5619d435986038a72291a2fdc6990006000434e8031041a288a2f7c013001e000c00083d307b20e6c2a186b287f3000c00083d307f2284a227c8a913aa19fa0a4c60304d901460198a20806300c434e89f313ea1ad413d81d503a601442ea8a290b7e17040838a5880a300c402884c9142101460018001142a0144351803113de1a740018001029217bc35d844f0bf619c45278001013a012c25681408ce31a744f9800103a6075c13c809c8bdf1aac01986ad0002000c16885fb0c9a17bc33085f107060f4c1ea83df0c5e1acc2c285390bb6287a2f7c0330df21ab20a4c0010006296c33486a30d3a273c2f28651135a1a9403c88330d3a17944d686a500661ab416888fe80a31a8c01880330d5a000c00080510d62296c33485fb0c9a12842f185790a7a1a9416885ef0d56273c328807902920e1a2f7c0330d5a00c42f185790a7a1a9416880010006299435985fb0c9a128421ac3df0ddd0526322880308690146018805114221a62028c6a313de00cc356849d0aca19c42f7866b10b200c423380330d5a1a8c24e869d13e6000c00084d309aa1acc2ef85510d5e1a7c0ea81d3027a05240c38945056e03e40284435806611ac3564031800600040058003000200c450b40af86da145a018c0330d5a235435280030002296c33480310d5602bc35985390bb215ec2bc83ad07561944351807905a20e1c322880311fd02be01886ab0bc227bc35088d50d4a00c435580010006296c334823d00661ab451780010006296c334823d13f215fa018c00100061a74007800d086a27d435a89fd0d2e00c405780b9013218dc2e68a0114c527f64fa86b50002000c52d86690d3a235435286a113de27cc0518a5103aa19d435985c70b06250c2e040318062003c0068a0493ef156400548d58d42000c00089f70cd2289429e844f0d4e194450186b513fa17843558111082e175c359843b0872235445449fd8a7a15e44fe86a6945710e40a6c6550c260532501c0030002289422786510d4e14f44fb86690d4228ac52e86b30b8e280a52ec6ab0d4e14f401986ad047a10ec52e882694c70a1445f4a5d82221a0c34286570be6254421c82690b9a2972515c53d0746173c2bd426b84d600ba512c00300022852407c583101d02be34e89f3006202bc09180fb03a9284e45486b293ef27cc00780110a96070a227c53d0d3a00c4007800d01ea0ea406080bd072a03e422780350bb6048a4f7c9f70002000c0ee8a130d62296c33489ef0d4207ac0f686990d2e298c34e8031001e00341468a2503a202e453380bc944b003400884c702c927be0ee8a130d621a7413d85d114d627bc353855d0d5e28945154a6b8d3a077413d80010006296c334865103e2298c34c4a59944a2962534c3df0705299e1d6812294cb14e42ed857894c7000c00089f303ba1a7449a86cf14c315743534a5f8a46170252ec0030002103c20885c10b1218ba52dc9f3001e004429f81c294a71a74006801113af12d44eb4a1d86b20c9a281c5c50a06170234fc69f0d3900ce0198003000214ec51149af8baa26ba34fc26f0d3d26be2918a1c866705fc0a0403380661ad4000800306661ac400980110972221c2ab86ce80671a7419986b10066004c00885cd135e12e42bc847b110e08342958a5305160a3402f80511402252c40a4a598302050252bc59514ab19ec31843338aa21abc00880130665294e295869d13e616fc2e08a0109ea041c0a081da94a31a74142869e949b17545264a4f90961a7a526c27b0b7d292e34f89f3001e00442a2824f038929261ee8596948f175c42e4a4587ba0e12521c5e110b929061438230947f034411c4a3d83120a7a51dc4b10919289627b8a24947318c433d88a8946f03e405049e7896a15f21cac013001e0e52455c267046521360ef89e68ceb08f403c83df035e22ac312443b8d56000c00086751099105620a843a873b131c10f40358062004c007803507320e741bb8408939f0eb44e74a3584360ebc314c5e3098a15fa2fdc4c714210cce25288868487090c31485fb066611aa519c5430026003c1f88a3186ee0e6a50dc013001a) (q (ReplayFast.packedGroup 6 0x14fc3aa8a038ab21d1a500c67f0cba11b24fec13d091921c629f89fd081e14a4291860510e20eea4fec53f0a721d4c29e874507be27f24fac53f13e927f63a589f593ea1d1a4fcc1090a4a1234245835b10c127d629f852313ea15643aa85cf084610942df86df050e1cfa4fac53f13ea27e42ac875493f30d7c21284f90dbd21c6438873e93eb14fc4f9c55d0e9d18a601684c506e60eac31484530436086401089ed06360aec17e49f1898a0eac18a49ef830614fc27986df05121cfa4f5c0370819252603480d48c3f00b4002861e8f8b25243d583dd0f89278e19c832693a304dc0e949cf820e239a4b1c02d000e00143594913820a205a475c2850ee9239e0c08613805a184a44ec9490b2521c6061823883f307e44b146f58a8e21c2203c02d01ba00f2201c4030072101a079c53f01e519660d086f483f707ec32c487189b623aa35fc3790d7d20ce29f889c905314fc414469389e21a4a416c54b11cd206e2c589128d9f151c438456b8a7620b2007c55d0ac2003c3b382850ef915a618c834f063910ee0168005000e1b3a007c5610ad6003c27b84f90ad21942007c53f0ac215ac39e853d0eba14ec3b2843b0a4a15b40078569851224b2007c56910c209f42468759096a12cc11e8725001e1d6a2b5c28d051620cc016828b051a14a429284f710360014430856b0c3e075a419c5250ad215b6291852510660d6c40a443b8aba15842a989cb087615b429c87e3139e14a40ea81d3027a13b401685230a4a16fc2e28567020e122c1ad8612939f0a143c0487f90fe15a240dc02d09ee206c430848e802701a4009456d8aa61f9c2ae87e10ac215b44e5443b8aa615844e5855d08761f843f3856d8efe0a142e48523108915a60168005000e183221dc02d0aa615844e585250aba14ec29e8539040a15a4106856d0ad6083c3ee87b30fc61d4c39c871f0042228403c8625087617c43d18387059e0c644e7828d0396206c24649cf805a14a429185c10b7e206c244810703b5272e3b585390ed121860168860935b1fac2ac87c0933317f432449558cfe165a491c20f0d8123fe1d7857c91e30f7c4cb48d5827e123a25ec4bd13b522ce0d0828503a522be2a0859e913b12e44144895843a15f2449c58b0a6d2226252848c90f7129c2be45818bc6160243bc8030d0223ca30ec21d109117a629c859e83130a7c2f4861d031121ae13a85be9093131c2bc483f833608143654035806a159241ec27b112920ee276887a907300240454833895a122a40fc53d075227123fec609015119d60f6867487cf08f446e87f8847f08fc1f385968fdf083c2be46e38282076232dc4d50cb51b6613d85c08da7129c2bc468d86fe034c2c683ca8d171a3434586430cf60e0c2c982cf10ed1ade4358a448b5312ac3f745a58b52148c2d242fb858e0bea0adc1db02b607521b4c0d3046d00ae01583688d6b0f742c9408f875e0e94047429b94aa0a6a358c2c105d91abe06983ce8d5b0b0417446ab87ba1bba353c0c1017e018c05046a58636278c18e46a3898e08342bc43338aae1e0a0dfc1d706660752074c1c3037e03a4351424b8496093401e46a382ea00f2350c1a50d6d1a7e25a88348d3b084c10a80208d370d1c076803c8d331a5c2c383fd0bea0fe412885a08d2f161c2d1859f04a60fe2235c65d08d51a4e2588139091919ce4c387668ce309fc2e0466589f209f42df46618ba2211a328c6e3000a001c35b46478bbe065c290463d810e152c0e0463186e6179c22c462f89160bd400d462386ee27c444f43e18db2001c0028650821f043c1f0843884bb0c744f583188003000412e461f80022742271c00109c5186600086648c2700044cc40478002011a022c0010089005e00080168093000402440198002006200dc0010035183600086d28803000420045fb800219ca2fac001124517be000889c88cf000444943f980021ff21fac001107d0f6e00083f4872b000440f403d800200f21b3c34505d10a760008954828b037c06a410b8a5e0702079c1c1038a084c0984077875615da028c3ab12fd00d600e8618806701e421d4031875618a2007c1eb01650036263857e800717944d640018d3a000c0008031001a1a5c1078a14801b003434d8a4b001d00462e485be801f003c006869b0002000c018869d13de081434a80330d5a0804326849f115d003e000800300a21aca006c0010006051435d8a610d5e27bc03b80350d6600343098a230002000c35d80030002294c3268543148e0e94351888911e100360008003028a1aec03b80350d6628cc31785430caa0044269800d0c7a175c35386ab0222104421c83d3109217ba006c0030002003c11d800d0c6d004e07f809c802319540008003028a1aec03b80350d6628cc31785430062004c11d86370b0e003431e86a70d561044088843907a60e542b985a2801b000400180a3028a1aec01a86b30b0e19fc3198297035200c411380f30d56044434e8a610d5e04ec4f789f3001a00442588163030e22cc14e40f38a860fe44e540138caa18cc0008003028a1aec03b80350d6628cc317854300661ab453086af13de1a4c0078a530c7a291c32686a70d560e94088895108221a8c44483670872007420a846707b619842fa860d01e617fa007c67f0c66000400181450d76028c01a86b30a860a5c0d4869d14c2) (ReplayFast.packedGroup 6 0x21543028657035e0ee42b2843709460cac1a5802a893f154c0fc87470a9e22dc54884ed149a1e2441e872f11d616fc2e48aa90f810a662a981f90e8e20f43978a9108b61eec24f85251536153c27688b703e60a6450587c10b9223ac2df429989a613543e085c9118216fc11d826905160a3414c81fb030e0d4428e4aa9893e2a9e26a8a0a9537154c2a78a9109da2a6a53bc45b14ed2a9604b8226934b151c22d84a913492a8e08188e0916f154c45b854e95430a141458a9f851a2882362c23d115219fc31086c4953b162c11c48dd847a237445440118b0613d4008483d8aa2154c41e87bc94770a2c146800681170e64474808a907b154c54e883c815b0e6c056839293eb12dc17a87fa907b27d42a78553027620f43c48a3b0a56117c005845b0f7623ac2a78a9f0aa6076c54a85bf154207be0f7823d11ba209a51dc54f027628ea4fac1f913e92a862e487c0953f0a3404d81da94cf13dc5334a9d83421dd254bc09903b128ee2768a3a8a9f153c2a987c28b53116c2d44a3390a61ed2467c6990f05214e1ea8996908705ec28e41f98a9e154c0fc87c28d23001400386888cd713bc278861e84ab147c28b816f00bd00d6251803483f307e414685510aa61ef412a87c111f2040c348877484ab07e414685530aa21ef412a87891086041c1b3c4ed0baa170a12ac55303f20a34467871506ce09542078103084a10a43dc87b702220f6421c86530cf6165c3ba823b10a50d9e2a9855109da1ef212ac553153507fe0cd8201126907e62a988eb03f107ee0038005001507e60cd81ff03b6154c0fc8a91027a184c27b8423153507e60cd81ff03aa08040ed886f119e15442a982550f7a103c09e861309ee109c1ad87150f121cbc3dc87b70cd616fc2e487b90f121f041ec81fb03f20d9c22d87ba8cd714ac2c1848b0f8212541ec81fa84ab066c0ff81db0aa6095409e861309ee2a6a1b3c495094621fc3cc42558aa228cc2e284f311cd07f622f8016806b07f401a41ff8aa2154c3de8a9503fe125454f879904aa1eec22d848d027a21fa12aca9f0f32066c24f872f040204ec5358a970c3d07fe54e840f119e0274036806900c600242a985510f7a2a5438a819b03fe1e2412a828b039a07442da85b90c3e23ec211835b084e1ee424884930f6e07ec335852507a60f543e086cb0f4e167c25b83670735095646785530e2a07fc3c48a9d013a01b403480630aa21ef454a82550f8219ac3dc8aa10ba616fa550c553116f162c3ba466b881e07ec1e983d907be1edc3d38589084e0f3c2a58905073509562c1801083ff2a74467809d00c6154c2a887bd0e2a066c13d88b703fe09543978a970f8207f430f8423084e1ee43db83d90aca19ac33d8597047626bc0e04a9f892a066c24e84a30f761cbc22d820101d12a762a985510f7a2a5454dca8f0ee92a661a782ea952f04f414581d2952b13dc27c861e84ab151412a4a93804a0ec405e4a918aa2154c3de48cf919e154c3ba48cf8aa2153c2a987c30406066c142858b1166075404c80970f7a04f430984f7151e109c472824d119d2a3e142858b0b892a360c6851a9517151c4d24a89903616fc279861e950f04ec0eb45ed8a26143c0bb42998bda0a62542c20f041a0082541c53d09960e94106857c93b311644ec845295030e94262891c94ff0a2c09e8a150a5e074a53ec5a30b3e29ee26f8000931f12344c7848e94f313e42df4247848e091401e4a77895221fa53ac25304a200f2539c251080129c62e486968d33177434c469b84de074a016c02d0d351a76016869c8d3300b434c4697805a1a5a000c02d0001138e01684e28c3300b430c4811805a2042002c02d0009001e0168006880300b420045fb805a17ea48ac02d122917d601685f48dff00b437f45ef805a17ba233c02d08cd0fe601683f887eb00b41fa43db805a0f6a1cac02d072900860168020804700b40114817805a205a01ec02d007929be53787dd0a721f6a537c5410a761f9a536c56d0ea215243ed4a6b895e13bc533c2f70921298e2ac87ea94c300b43098005000e006c2484a5d89da20ec24582f710c1296e01683f307de00f252cc0870a960394073863d0a6a0e5a529c17102691a5622f869494a305cc0e24a4f805a001c34a4909805a109c214890888f716fc47381da825714c42928345068e0e6a074c02d025615244ed847b068a03a2125c02d049503660768264805710dc06c802a94970f7c479464d88be1932121c4fd0485291e01680070c99244e01681d7091e244c2464a338b161df24a4c0e1129118060848600945f14cc247805b1453060409f4a2587de0f3a510c02d000a001c31b49a5805a0b8c4d2847508f623a41a381730079003610c85e3001926ce2998531020e26ca50fc4b50919286e025804f05d6285e004809c942b13e42e2494981fe2522481c3cb0672240a509c11d08ad2846069804893eb154c3a349f3805a146428b819506e217d41fa85a493df147c28c836309a6270c21b415f805a057c010487184121d262948107021207522b6c53f142227bc4fa874b0a721d4c29d874d09aa15b41af84f50dbe10a43a489410a7e27bc508835f09ea1b7c21487490b7621c433c456d8a7e1d1c50889ef0b9a148c2df8109142614fc508856d13e5284e36f881b0e7d27be50885cd0a4620544f785c09423)))) (q (q (ReplayFast.packedGroup 6 0xfa435782bb057a131c2ef8261052609140bb8361026608440e0417780de127c52d83110b1a08ac238837d05820e3c28386af057a0aec2ef83e904c20a4c0ca83f3001208a40f4817684c3131c0bd8261052a0d8411445df8b1a0a1c4688435102a0d4c003449f845601bc1a184c505dd11c60378343066608aa1b0c19d02650cce25c85de84570c44199806f093e0f6c1288471094a2304548417786fa16341e8822b02ee14541b0449f866612940378343062220bc15e82bb0b1a0df435782dd093e2a422f6c1a1046d127e1be858d050e2344003835106da0f44070840c886b0a1c2138006866701bc24f8311105e16341be8333071e0b0421a8507834214da24fc06f06860bbc2578311105e0af415d8abb11a22a421b0c5ed02ee127c2838361000d23461438289000e109c2798360905f2344252882f15210986027826091a301bc417834305d212bc54846af82121aba466c7c1108715843b5482f86660c42114c22902ed1efe2ac87748e6b1f5c3da87550f2e17ac39043ed87da00f2130c261093d16ee0c185bc86230c4425284b91559169e47e83d0893f060c4214311893e0c4455b449f85520c46037849f07d20d0c18881090b6a16ec21382610b4e210c00385df898a0ba22d3c5bb0b6a210c189c02b12110c462c4849f06ee01bc1888009057a0c4a188c49f06ee1624357806f14b60e3c1a182e90622169c39a85df0baa13cc4e645df8b120a3c2ef84af08c11cd63578905000a0c4e18983d08d5f0134080890507a1177e29b81a30c6d169e037849f0b120fcc1c78377009e012c48283d101aa12bc466449f80de0d0c1318abb05fa0bbc26282a900120c4c1be858907a204242da85bb084e210c003431381c2040406a40dd86ee0f1c1e589bf00ca0c4c1cb406f81ba12e42d3806e8547163424f82a3078d169e19982a888e700141ab84458b1a0dfc3574333850a18b2037c0dd097201ba150c19f11a101be03780dd094a2a42116c3330ef901be03780dd04fa09ec2378471045a0df41bf8636845b16242ef822d084e0a82037c0dd097201bc15440bb80fe01ca037c0dd08de11c42c480bb05ba0ddc195853700de18da05dc0dd097202ea184c7750aba1df205dc0bb01ba11bc2dd85df084e2184184849315590a9e25d82e68177162405d82a706fa0dfc5608045051d0a9e1e583c702022414113c04f051d02ee2c480dd08e611bc238828d045a14d41be837f0032005400b82a303ae0f2403280d50072037c06d82e708fa071418984c30176089a116c53707960f1c03782a283d310c414e835f06a20b64160803d052a273206ec0dd06ee07a42c6832b01a60a8c1e3822d0bbe1114499858d050e0a9a222c58d05020a14222841d0d2215640fd444586ee0aa429e853705820a72151c905057a01220f4c0dd0bbe0ddc0f485850a86169c195859f00ca0a8c4dc8313137e0f1c2da84450e6a0a423b4c65d08ca2a6a36ac5e3105d0c2618484c883d307a455b81e905511aa6563891a8bbf013455a44c985760baa21acab3142507a606e8589065604040f484270b7616d420f826110862882130c311067a047a0f4c0dd0b120cac080806506ee0f1c482833706b20af41748049062603241cb803d0a9616f428984c90baa04cc130817681bb03740f485df086a2ada2efc4350551159e002802b149d10d62c68263079a0a14153caab054319442b081fa83d303741438281126507960f2876903be1e4a0f2c1e503d10a562b3853681bb098c1e68abb054e2b1421a8abd052a0a4406e86d50d520f1c1af85df0f7e0a842d24abd84c60f3455586d5079e0f2429385b50b3d10d613183cd092a10d414a829101ba2b0c55e40dd9576098c1e783c90a6a0df41bf8199002e0a7400c831301ba075a21ac26315560b3c36a84349557109c1e386a986fa0dfc024443595560f24003800512c6107c35d86a9086a193a36ac007000a1b541764ac58b122abc55bc4ad10f91efe2ef851c855300ac3df87e8854f098c55b8ac1079e2b141e340dd85520a9a032c06501b92b1e2ab877c8f7f15643df4ac580962af40bd8183157614742da8ac3895e13145484ac186fa0dfc02342a7854e116255fc04b0e6b013c218471b8e6a1f643cf874f00661c6a4adc95b0fd52af60cc82ef00121b5255dc311067a0bba548c02b15212ade2958ab702fe060c2498ab98b1221f255bc309057606624abcab112ad2ad60848101120a0f22559c02b0ab61da2558c5570ab61d9a548ca910fd10f36084810107930f2429683cc81bb037406a4aaf80561dfa556c02b0f7e00ac2ae87e09557162421383cc9537155c3ec487d90fa23ac3e14a918aae1f82509c02b0fd1215642a87ba92571f4420b87bc91d7155c49548b78fae29a43da487d8aba24aa42ac4170f9d20f640285610abe1ef2402c75f0aba1d9a316c02b0ed215843df45658a5612b443e454f8bce284a251c1a50471127e1bf880487430cf41a18458869709dc15b433584b613842fb432b86ee188c48283ce85a70b4c18b833505990a661d089a484db18b413641f988b612ac246402b805615520d7c17f027d00ae2a981f90a9e20f454887470dda1cbc0f988b709da2a6c2078a4d0f120a6447585bf0b92174c3e087b9047a127c3dd84a5091a122c09e835b03f610a43db83d9115219fc33c86830c42) (q (ReplayFast.packedGroup 6 0x2be610e893a8c3b175c29c861c95ef13141d7891c95eb00240d34af382122a8a266c58d09992bc62c68332951315142ee83350bea29f245dc1e311750ae62f382b8907f14fc41f486d8b162a22314c5e30c5118662a0861888f7162c23d43c1878221b214ac58d052923261ea88c893e7179c4f94a5d895e29721f6c52307d91aa62c486a8857b162415e4aab8b122aaa239c4730d1910d60848434944b0ddc51249f186e627c20f3c29703cd0a862a582a086d316341b441e583520792577c35b05d52a0629e8a8090f714ec43d46f588b61bd2475c5ab11d500b60ba802c8833015402b829e821b1064086843895db0a3446140178032005c0eb4aeb8a42251408f4ae98ba215e2572c3ad15c92b9e1d682150afd22e603c88b88fdf0eb43f74ae5843a15fa571c4dd08e9079e56e81e70e111b0610a86c095c317941d6821b0afd2b7e29f82050af1114601987708573065c0b48a53026a0ae40b9845095bb077c0f1870e95b705c401e4ad98cea1c8256bc6750e7d2b565698ad508192b4e1a38ad295ab03b407382b895a70cfc2904ad189361cca50ec00906fe28741e84acf8586006a566c90d0f492b2e2ac872e94f729ec2d149018a7e08444804325833614fc2c4853701aa0b2c51d83250c292b2616887a4958f05ac0b681c4956b001455a46d98ba21b62188c087042a0ea41884983875a260a562c2d10fe2292a561c8210ee1252621d855d03f50c961e3894907a1089e026822681ab0134004832501aa0f4255ec75d0e7a22d43854abb81f6041405f496384fa09fc4b140f781ee036c1154ab986720f424f5c54b13d511ee0d08285151211ea55ac0070c9d293e2a586ca918708ac00388c28dff0a2c2df46bb80c6027226bc54b006e135a2c2c007000a1aea1f8c0e301ca07021e2c3c5047109c62c283f10a8617bc2cf83f90dfe037c1958a30848f091c13882b4948f1e6420b879a9447016402a843c871f152c1c7426b800a291a11fc23f04d51fb62a587ec93f703dc06d805c93d7020c51847ed874e1fb24dec097002d1fb61bb87ec92bb21dc52d89bc89af0ddc04484d69183296c311487794b6227a325c64b11510af615e8aaa90db0f0c11c46a9884e202a350c25107b50da60d2836889af296c1cd44cd86fa0f2c1e380cb064600f21f6c52904710fae0028a4e87d3068435043bd87d60fb21c7c3930736021c1da4333834a21b215ec32500910a9e192800683d300ec4f540dd89ae1fe2037c1e9095a0374037887705510a561be800701a20f42116c4f50b8508a63c9823d0ea107a606e806f10ee21f20ccc7bf0f050516123823481bb051406e834300de0ccc0cc85cd0999066606e814509720d0c26282ef07e21ab425683c1077a0b3c24a822d0a7a0f4c2838ab10529051606e8343028a230451382ee828b03740a28199071e0b0415d800907820ef4154831309ea14dc0f4819b0c5907a60d383651559051603780dd07820f0c0a282388333037403781e90686066415382ec83330f0c1e083e9047206940238313053905160d0862c81bb066411480dd0579019606a8065028a00dc07943cf879e1d4a15ec2bd06fa0f1c2568ab8892710742108006879f1e8c3d987390fba00cc38f40dd83320af42498229098a12b425c837d00120374177803912ba1aa41e740dd80de06641148493095a03742b7822d099b162421384290b7e13d400340dd845214f40cc837d092612b425c86a901b9124e114819906fa0af42c68985156e109c5488006845308a40cc82bd06fa124c1e342298452124e2c482a884530aa4213819906fa0af44c28007058227ec15d88c1144e13d424984b10451124e24984cc93f706641be858d057a0b041548985084e001c15d84f5155a124e0bb84928a3b04dc0c242a386a20d7c28e4199833207a415181e913f6288a548c5cd103527ee483844513f6002a122c4f50baa0912511c19903d20a8c4838a908333288c1bb81990972288a559c7e5154b15743e14a2386fe288a548c445144528de26a878e944f12bc556446f8ab61d7a0f4c1e9095a11ba47ec13d03a511be237822c833313140cc48118fc6164a23ec8fd013911be513858903d2171c29c88110b3e16841a182fd07b605c4237847c944f01bc0f48a37144e2a423f8c7f108c92a461bb8589098a0ccc2e68503137e00e451285bf0852109c27a822a946f01bc0f482cf092a289c51b877b0dde1dca51bc9cd0fc5289e25c81e8939b16242e78a26937322a43b748d191a21cfa4bec0990c3d02ae0e980ab03b5256e309861f03b11f8e3c087e30ef123f608380ff0791234611e876e83d307a4460c4a515591ebe3d7855d0f4d21de2c48502905f25f437947e387be1dca238c38f05f901a6034801681bb03741958471072d18c61ac89048233046431846af83b6074c55280168bbf0f1c23883ce8aa31f0424fc55d0fc511c6081806486c304f40ed431181821b3451b80bc852b1f7c3f5887712b509864df82e906860f1a0f4c2a900de16240f4850315820c4a0f4c06f03d109160c7851c8457001406a41e983d22ab206ec3c701ba013448242298efe15443be41e98b1212bc27689bf05d206642df85c5007228942898429084e0354002818502ef04f4316413391e61dea037c22b09720c442c6822b08e20df4160806f093e0e3c2838a5b0722) (ReplayFast.packedGroup 6 0x256c09b81d903a6068c4a14689884e10a4003467d85760982338c3770ce101f603e83988ce3177c1cb45ed8a7a0b7419085750115128e2c4842710c5124e29e84bf1055112e22585d10b121aa457e8007000a002c1a08b0a88ab09ec10486e2868312b41a0444b8ba21624214867088930bac4e844478a7e2312220c53b103a0c84097803b05cd107629f887287ef04ec106891312690fb629c85d90aed03561e883c701c20352164c58d002a0fb42148289162227fc4e685c701a20a24214804d0b1a08e40ce82c904690fb600a8b0f095a173454886a9068313b45304315850e2bc214ec2150d8d098e27c804705ea016a123c3f1024507a61438a14828b13dc17c848a802b16345878145048e117c00a80d10212110a00ac2470a4a2c3c2568933002a06562f18830802b005449983f7161e12b4123845f028a16342188abf053a0d6c1a8835f01a611cc24881e90276017c2f6801b805a146a00ac933161e12b4123845b08be14940a2841d0bc2111c3f7861f15be005433e82eb09e204f42484015961e0514123852504d6065420e845b08be14cc2c683ab0aee15f42ec80150036034c2228237120e0c9c18e869d1299005618d8315002a098c2224247961e12b44308b0f0b1a0fb4123804b028a10840688109095a251c22083410887128c02243418bc612b409f848f05ea08e4294885d06672c7c2bc4247961e051425683bd07da178c21883bd066613c40c7888d0682112c123444184121d2428342ef86860bba1f6c58d161e05141f6843f95e624ca1f6c58d095a218459683bd07ee205c1f68af116690fb625683bd102e274400382bb08621a4c27882af0bc20c8428c851f09ce09ac1598812877b0d6c1af848a86671084249800516690abe0be8179091909ae22184490aed065621f84410aed05165878145055e1494298845f08b612b42f0857707560eb41de83391052065435e8047008a09aa0cac58d009213bc0ca8332877b178429284ad0af2117c29883bd0d7a1a221dec5e1095a1634026804f009213bc1b6833304aa0a4c0e581cd118d0abe0a2858d161e0fb425685e109de0db41ac851f0a2e05bc1de83c708aa114c1e48527075a0abc4fd440d95c217941d5831b161200821f6c145161e12b443086bd166a2cc4567858d07da253c14a82c30819253e2f084ad0096062c4468817089a08c42948576881b0fb458784ad0b1a2744068840d034224ca206cab904650fb658784ad10c2051435e8acf166a2cc42f0816d005a146429084f1089a001c2bb80d115720fb2190c53b132905162c68b0f07ee051429889f701a61a3435e83d10642103235ec58d01a61af434642c9929e0b244a6c0391299051658784ad0b1a21840a284ef06b2122c1e882f9142105160a28b0f095a205c55cc2831265103620680ed06d11af655c86bc90c30df41bf8b34902f27444308817091905165788b0f095a27dc0a284ef160a122a4fbc45f0d1327dc3444145965e178c5788b0f095a2cd41be8acf028a274400382f5031e13c45804b2f87ee2bc458784ad0b1a2cd41be8acf165e0b0c14a83d109e2032c246840d02f20d1c19f851a966b006400d848e959f16341e383cb01a22b3c4e84b2f87ee2c3c256858d091e122c00c88e706fa0344596894f04690fde29c83f68feb0be43fa4b2d833a2062582c2f900352b963da87a50eaa1cec39080330fbd28be17a8a2e92a708344a949d1891e239c245435986b20d54245435d891a0d74247461f93a2187c5964ad18bc2131c57249d1841a274255ac5e507562c245708b04910b0eac2f088568693139c597432386460d2236fc14103a50aae3c485610eb106561b6841d0a3e065415583bd08a9161644285850f390abe2f08195077a115415785788cfb1074210826a8573178426382b915ca008a2c2cad10fb10f8627d825484d70f841358ab50cfa161401986de966705cc09a4b31877a1332597c2b304612c6657f87c29617157421d49c98436047458544478bca27241378209088e0adc58c817912b51c6e2ae871a965b068410688c710c20752424c1df03651bde13a85c08243063c13b8120805f1bdc01743398432178c42441458b1a013402580d1008a0a5419c81449657063409b816696530cfc350c5210a2e05f402f43f78bae1a8434b83f707f12c9e26a874c964b14e42eb86a2904b209443086149277083449d49e387a2278c1e549d183420a044e842b382ea099a090c2b7056603940904b23932e1c82590c577163f086c1d94b118b1a2c4258ec5cd11212c6e0098238926f0a0c04d86148c831fac2ad876a89b7136c49b4613806e04b41ca40e98982084c07443e98c26001c30f865107d2190256ccad90fd52c660d081d2962f15643904b158f4a248c3b64b13847a229a588c42905121702463c1a1118d1bee37d89b48d4316342cf86a10b4122562658894961f252443e48ff898a23fa4a4c3090b1a2a442e686a9161e10a44a44b0f8b9a1704142883c8f7b155c3de4b0d803e27b2585c3ad0d4d0cd62c485c9066a0f6c53dca7b0c692c2610c84cb0afd2c1e0ae812e93c30eac4f04b0580421a9215cc21905720032581c797114e1c8243cc5e1098a0dcc43c49478bc608640cb894b086204244a34b018a3e0186030851895ff15843b64afd84fa2bee2e684f50b7d19f600280070cf9))) (q (ReplayFast.packedGroup 6 0xc2c446401f955a13d400f84a508b605dc246401f803e289c1318315155d007e00f80e30036109c0f480d501b61dcc01587a10e6e128403540e38a8a0cd206ac0d501b700ac3ed40d580360a1c008862d027a22cc00f8325040619bc27a8a1b09221254015806b8fa61e843f3838b1589007e0358a2704c6002400f862d027a0a2c0d186ae803f13d40c6813901aa007c1f782a10445035627a8135030a05cc2da851880d7006c21484270b122b040f48aaf050e00442a6806b034204f4283845f0d5d01ae0f7822100d60f3c06a83df057901ae01283b10d4e048c06d80e301ca2a4c035823283d312c40f441ef8f621e1c3d6874503de1eca192c19b06c101ae0358926851f12dc14742b389922652153c3e90fa109c6040839a848b002419288c2831704ec53341758202018e24083d08037018c557806300360f14316401b80c6006c1c7842708520014122858909ea241c15383310a960b7c19584450ce2032401e818b02ea25aa00fc139003e058a122c38f003609c42a384bb048a067c4f5808314b6128c28e424580c60e3c138842708520014004824505662aba122c01b0976151c27a800906ee16241228a310102177c2fd832708f200ec1b78a8d025d09c62138429071e001427a801b06ee1624153854b033e27ac04187ed14b60f0c1cc80730946062c4b086fb095e04f413885128a8704f441d42a7884e10a41c780050a86002415982a68a87109c1c78429000a091415342718616146a122c00904e2006c2c480d3088a06941438233064e0dbc19d82451299147609684788a2713b4257849086632abc1438330871f018c1c7831285430a2c150438f80360e3c25782628543063428e417582ea05cc15044a3805a2942242c4a908b62b8a240c35512050f0622d8892866306741e0432d86620cb421b444b85ea0b3221ac45f008d0fbe25b816087d315743dc422d850e08b21e2c2850789049e0c9812702d10f162c481c703422a3c11c84f509e603441f443bf804a02e21c7c0631559006e031801b15590da60c9816902e6146a192c0cf13c50ba622f8044854f018c55742958baa199200dc06300362aba138c5c904e107a627c8139091a05be0b784908037018c2c4801b09da1294258829503d2140c47c85bd051209d42e982a707a60af601582e88563117c3fa8006854f143c03784a509620ddc1e3868d071e0a9c15886950c9a193c359866915521ae2158c2a70c190a5600d806306ee109c214829514b60efc15882b312120fa40e3855485670a1c1928046856313b422f84350d12199c0c5850f030a01bc24282cc852b109c20f801b00c60a54189826100c60ddc2c4881b008e175428781a501a611140378237064e0e3c4a64295803613b403183770b1210d434486670a26143c1588529078a01bc14a42b186ee117c283862c852b117c1668485030909862a18a7080370ddc2c4801b022a26fc13084270852132427689d114c2016c356804701a6289208ac54708b60b7408a853684c316240f48261137e051414a401b8b12006c0f482b109da17141448a61028a0acc34682bc856729841bb82b314b50ba63d087db0fce1cdc1c588f3094223da159c04901a60f441a68355092204fc0c9851b02ea0da20a2c45f02890ac62c481e9038e2a3c14281a109ee28fc1f44115834a2cd2055c1150561006e03183770b12109c214841f09da0ba453085d50b9216d400d838f056628c41c9862d076a068409e80aa8567149429482af047208c406582b3129a047c28d438b8fb613543f3401b94b60fbc1e1818b023e006c11a4365827207e206ac02b0fa5018e54080631292112c1b285cd095a13b406a428f8272124206ac4a30b1216f42df8429051e05fc06a881686cb25242c485cd0d5212b42768b1105d10c960d283c085d32444530422b8586016a0ecc2eb091505be22f82ea826f17344c340d58922117c577408b89da2052031c58906ee14f44a48137041e0834102806308b6129c4da85ed1669018e09b89490a7a0ddc2c48063137e022c06a8427085213240b7803907de2894338822b0ae6204a0b7c2e90d5a1a2427c836481ab26fc2c4867d04c2117c06a8a3b0a6e17040e48571091d022e4df858906ee14f44a481c70a0e117c356826107de109c2148445008e0fa2031c205041e16244a4816f00c615cc2518813011610a41a0408b8b12252440984a30a7a0ddc0ec85c1007600dc576406386ee14f44a483930732022c1f783030346018c1928427085200141b0c28b06c10c962c48a1d102905be102820f038e252429e8589050a05bc2b984a31622204c1f4416f86ee2bc404541378b120ddc29e89490dc6008c192845b094e23ec4da8b350af20b74190813702dd0c962c483770a7a25243718325137e12041c5832b078e26145558013095a13242bc89d10b6a2622240c53d13890c962c4853d12921b8c3a483250902109c21484ad0af216d42d8895b027a26a447e4813851629e2240c53d129229fc40985cd0af10c964a4853d06ee16242be8399064a12042138429128620940454813929216242b784a3153e1702192c9490a7a0ddc2c4857d11d20e64240808b03360c9400b4481834626d4031848103ad1d2614281a116360752371c81f12911af60f5870682df0764094816902de11e20ecc37712b904de21384290b6a) (q (ReplayFast.packedGroup 6 0x14cc29f857707460eac03382d70476071403a877b0ee21dcc393878109aa02e216bc0670a7e12b42f0857707460eac223877b0ee21dcc393878105ae135425082d10fe10b5e3bd88270f0109a64b4876a84cb257c3f542478f8e13543e54177948a0e1c3d182d10fb9023604681c504b600041b886a0811b06e404680eb0b4903a63bd87710e4e02e616884a1116102163d287eb045a1ed439d89190fbe128423283dd114501fe277825480cf116c29f84ad00ce002403f85e101d2091c20e820503360fdc042898d003e18bc15d82f9027a0ecc012847502ee02e42fd408580fe178403384fd0109092e27c8762848f01fc089c5cd126501b616b82f5111e01b2074c07f0b9a019c29f845b095a184c37a82dd06f200f423a88e9011215cc1cd802d038203660cd893280ff019c22d84ad105214fc56f84470aee01b417a82f900fe0e8c4c98071019e095206ac7150f72232c3c4407f88b612b456f807f091a033e276893280ff019c256844715be01b417a862b0a7e15dc1d9845b027e12240bf807104d6170c499406788b614fc2568b35033e03a40338adf0aee01b406783a5075601fa067ca9905d601c405dc13f06b901fe256845b166a067c074806715be01b429f85770c560ecc1858071027e20ec4994071855e2232036c45b141a07a2033c45b095a2cd40cf80e90a7e184c41485d70bc201fc29b882d00ce01b403885fb007a11d4170833d0176128c27784f105d6235205dc19f0a7e107410283b30382036449b826480e317842eb84ad08b62cd403f882d033e14fc29b837f0852173420d806d01d220a401c807103d2123c08980c909d213c427e813f08ea24dc30a82e704d21b043c185ad0d1e195c21c87810d161e1c088871280e317842eb84ad08b62cd403f882d033e14fc29b837f0b9a01c4036806701d220a405d80d50912036406781c3024b081449940d98a7e085414e8247077d033e201845b024a03bc0db887b076621fc09e8932817712b422d8b35033e1734074804d00960bac05d813f126e066205dc53f08b612b424684fd01b101fe22d84ad166a067c074853f0a5a01fc026804b019e02ec04d813f091a123c27e82eb01b311d418384dc819f01fc025804d0a5a17342eb845b095a2cd40cf80e90a7e184c2fd803d08ea0b8419b82eb091e04fc49b80cf0b1d01fe22d84ad166a067c074853f0c2620a406480d500fe17ec01e847505c21324492804f00bd0356246835d09e20012064c1e909de035203fc4ad08b62cd403f852d0b9a175c0cf80d9040a085404f8073018e03242c740d9891201fc01c852d0b9a175c22d819f0a7e12b430988290382092c06f80d900e60fc4360887f013e05fc47e43f188b60bac57783590792163a126c24d045d02ee0cf80c501750b6e4cc80a8810b116c29f84ad08ea18c427884ef13b6184c15d82d705b6001c2478025007a04fc20e820503360fc42a280990109044e0f484ef08b612b424788e70a1213b429f86130fae137428e8763040a2b7c27e84750c62152c16b82db0a8a009401e80b98132044c042c0850171152e0cd8205002e24dc3df45458d7e0b5c1d940cf8336026c067861500e60f3403f8343007914760f484ad08b6142424784f1038e04fa284c89109fa276a27cc5610f71137629f841d123a24ca251c48d0a360abc09f4481898e20d203ec3a90a7a0dec03e446b8fbe0bfc11684810fd2127423544818c861f7c3da82ff045a12043eb865d1042222c251873a896f0c9c3e644a3870e0e0c03c83df0e4218743f5448185fe1ed43ef81a90cba12043cb82b9096d1206251823d090214e43f544a385fe1ed43ef82970cba128c56884b78e76222c41044a38c422c0a240c23d119e1faa096c12d00791126291852b0bae05f457585a50af205ac0ae82ad00bd11161cc831d0a620dec284862f04b910c631088a70f6910b62f1885688531f143e587d507aa1eca213c5870b42167c12885f4883f12d42bc43ed8a5214941f5c4b507ed0f3e08383b08323059c0b2819102690f1617a82d7062d0f0e4d889408217148c08543b1885a006c218438f870a1f141ea87ca85a70bd416943618a5e14ac49a813b12250d4e1a9835f08ad0cc61988089007206a42b689310eda08140e0824b0f050cc60cd8b188183022410a83a914b203020bec33508ea013c0be83310a2d0cd623a89450a420cc61878992864b0c94193c0150f050c9610987550f6a08343b6821d0e4201e410c879703ba1f3419287d707da1fac11e83dd10910c963aa8a330e410c5629c87fe86270a5c4dc422d8f6a2b243ef40db81b61ec200dc589045a006c20f808b161d098e25589da845b098c354802b045a0fac1318b110efd0af6094839485430a142e0422d845a2aba14ac4f90b7908b6131801b083e08b2131c5d30035088e27a86fe82ef001c224401b82ee006c2c48223161e13b42de42238b9a05da0d9c0790365088606889e283df137428d41e988b61294245418589da17542de4177955a00ac3bf801b09da2a3c3164123827607e2071c53110c1036e3d082d10fb501ae3d587f70f9d007e22d88888037006c2138429003e01ac1648a2081ab129c22d89d080d70c4c00fc589003e01ac58785d10cc901ae556801f0b120a5200fc4270b1213d400f8b0f15f61734256817f02f627e442e84911602) (ReplayFast.packedGroup 6 0x20402241618d6e1ad2041c083008901261bd83790089011e258819702c101160228049008e0c1a213c22d116d0ff60f080b287e312b410d85790a76257a1e6c3ad14850f2627884ef060d0f0e17b8964877f1c5439787990f4e00cc3dd43b98ba220c21c7c4d909790dfe3cb801b0f15062e145828d03160c1a10bc217109d0d6629d84c115d1094e2c3842709c60ff412985a2867b17942bf4337851a0c1a197c5390bb214142268576863f089c2df835f0b8103ce10281c081d700dc07580f284b7096c2fb43158956116c24742338a6a14b411943078ace00160028651060e0d042af843a860f0014328855b0d2107ee29e83a5085900160fd80050ab21a42003c3ab060d001600380050b9a11ec31b4307898a2792119c27504650a7626c8634847f084c00b4235875214f444a422f81da102a115c2350a5e08ba0ecc7b507be1faa00ccb0100320952030c071055e13c40304125824a005a0ebc45b141a26320e2c6a5009a25b402ec45308ae039c02e41b9954e1e5a0bfc31f09d613420a6c5e507562c22099c6f100361c0a098c41708221db400d8760823f162c37b40e987461392005c017040a002c2078933002e084c1028085095a20a429f85cd123a13b404585c30a5615942c58227102e012c12a830b1602006608f803b00bd002e256882900ce02140058017042a00640748591037103a6341865701a9006600c80170426081404284ad105215843b687570b9a13b42c58a91066e22fa06cc0370811006600b820502e5005e29f8137010a006400b877901b2105c3c140d98eea005e00c80170a7e04dc04280658592106a00cc01700321e9c00c80850f7214fc09b80190f86019c005831500321f0403288370c86194c33f84370b260cbc09984ad1052019c042800b062a005c00c87c10c8619fc41b8653105e18fc30286870592091c1dc831f11e6133c3c7823f0b590196256882900ce0214005853f062a005c00c87c10f761dd40ce82c907060e3c16880750f32070414e823b11ae035200cc3150a7e04dc531853f00320a740338315002e04dc00585590f6a08b41c186430cfe04c200cc53f026e021400c85590fad0066256853f105204dc032853f001604dc18a89ad003210e40888b16803314fc03381370016194c33d855911e61f7a00bc0170a7e04dc0748aff0a7e04dc00b855901d1005e00b881f0d92008c29f84ad0af20c5409b800b010a019c414819b07ee04ec1b08a870a62117c0b380130a1612445778063083626b418380190ab20354329867b037100663cb87210f9a099408883c2802f14fc09b8085060e12b44148067010a002c29f89c5026e207c3648017083600643dd87890e5e26ac3cc80d503ee0074250814c803312b4414853f026e0064032c5590f2d00660338085001614fc09b881f0d92005c20d85590e76222c39087a503ee044400e8a2a802f14fc4e2881f095a04dc04280670032019427784f1002e001c06c817e83731eec47987c082ff1b3429f86cb071a071449940178d9a05fc2998017126505fe3668b3480cb1b34032809d166901961bb845f00b6123415d82f909ae05fc1d880650a5e06742d3406586ee1b345278819071a163403283c882ff1b34025813f033607141c68a4e8033019c36686c9095a0064115809d06b2076204ec2e9086a0124530401980ce14fc40f84ad062a04dc042882912661b241bb819b149e01d40eb858d0cb2121c596400b810a019c25688290a7e0f4c0bf8205033604dc18a81b9103e1b2400586cd00320134174809d06ee20642c681c503ae24144dd41d78f7e1f5c3cb873b0fbe222c3f587210f4a07dc088801d0cb61ff20e2c47d079a185204ec17f040a0c5429f8137010a02742ac812792ce1faa04ec7b90f820f643db401982fe081403381b900161b34256881f0336027441281d709de006417c805a801705fc10281b9103e1b2401184ad062a14fc09b819b07a6021441481ff07ee2a1c5958127020a07f41488473085626b4005855912cd002e00587b8837305fc1028315010a10a416487e280170f4c3e083d90f6e1334346800a82ff05fc58e893282ff0f4c04284ad105205fc0dc89330b9a13b446681c50ef2162c5488667066f205412a828906a20ec20e2c01b03890b5e22f82d6860f1f5c170c5590f710b5e15d8a0e838b0f640da41b980ce12b4414853f062a175c53e852d038a096c0dc859d00021a8419e839a838b14fc2eb8a7d0a5e169427083f9011203ca0dac7610ac21eda0bfc08512660f4c29f801b0b9a10a42c18a7a826309942c940e988de1f0a05cc19d0a7e175c2c38697049e16844ef83f8811b15643c1408580ce12b4414853f0bc22b9c22385770af20eac1d180b9001204c40428a890d3214bc046877309a613842ce80f300ea03a2042c4ad0a7e178456f84470172117c0bf8a0f058a15dc1d183ab00ce06d43c18085165905fe2f084ad09da123409f817f00e209ac2e141b58bc212b456f81738b5624ca098c4ad0bc22b7c223853f0af2019c0da81bb02622b1c0b980cf0a3102161328084817312b403385e115be111c414853f0aee0eac03f80b9019e124409f813102f205cc28c407f85d62a64027807e817312b42f0844715be02e449984ad09da2a4409f8490817312b42f08adf088e283c2958a89095a178456f8447141e))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc50140eb8e0e1cb45168722816702cc3b940e58bae14e403286970f7e027429c85d700ca29f42bc800107f2168c12c85770752087c1d183a509c21a5c3c187750446017c0d280190aba13b43be407380e6011204ec5390bae1a8c49985d70a72019434b86a300020fe42d180e504b2023c04e8243102902760fa826b121d004600881f5101d023e2eb831f02d9019600084e100a2175c29c84670802023c280809d0b7e23bc0678579054a05ec1d8805f00ca1a8c18f409d8bae14e404e80b18d4624ca04ec87d00021384200808f0a020fe407083d30bae14e44c38603024a07740d3805f055e14c4299845f013a02c407541a7841224ca047c5d70a7215e4047820d12660004270805108ce023c29c85d70af208340d2816d84ae033c276883c819f16fc08488ee811f023c2eb85390af2014400084e108ce033c0b681a5034e2bdc0e48257860e0ec427a88148393138420083f901ce03841ed8467005a134c0e4821f10a209163be877b0ee61cfc39387790eee1c34476865f13d1072613f82b4834f175c06785390aee15e400084e10802014423383b3041e20f20d2c94b101905b643e80cf8002138429c85d70af2033c4b9808f0aee1004028846707a60ecc0b6817d844613b447c8881060e04242df416d83ba03ae4bc80eb0ab21d1c4cb871481d72c8c3aa40cf811e14e42eb85790aee00041fc80e701c21384200805108ce00b4075821f056a0ecc067851f061606bc24840eb8aee15e44ce816d0a6603ac0d28a0f008a0be40678b0082db05b422f8537058a283a0b6c191141e14c4058804481d714cc57a8191131e28a4245408f8bae14e42bb85790002138420083db00a2119c01683f909be20a410280b9112218ac047831f076603ac19485330a6a067c022883d05ae112a047c12512ad000604785d70a72167c2d080ed0af215dc0be803d000229d40b68521089a2bac1d2830b04ae2c3c2478245034e218429b41a78392069a122c01b0a7226d4499408f8bae14e42cf85a101da14c42bb817d007a000453a816d0a4214644a2844d15d60e940478257161e0f2427882e9136609120bec5390bae15e4076803b15a60fec1ff833f055a1a84032889104bd01462eb853909721364028817d0a5615e445785a101da05b4156803d06860cfc485815d0d4105f602885390972136423b816b0bae05f4583857880a3136425c85d70a32014427884f510f9014626c85d70972251428c85210a720144295845b0aee22bc27d844d15a6006c57583a504ad014626c85d70972251428c85210a7211d444b86190b0605f42bb84fb061e0cd41d1844d00a10e3e2c585d110d50486025812086eb12ec26d434b8cf6183c2cb83bb0476030c11542e7831e0d2a14bc74712e2105c00d875484af17a44c885a080a3095c02885d7097215e42bb84d90a5611d423b85870b4a248422482e7052e0aec0a9831480a3175c028833284af12e42eb84d90bd216841ba83f504ae0d0c19f890b0c8e04ba1bac4d90bae16842f484b906ea1a641288a7500ca2ca21bac4d90bae17a407684b91242097c30c817108ba0dd4485417d871e136441985d7097215dc30983e3066a05f402f43ef80be146a1f2c19f00890f8e2ee85f50d4216941b8800080a3116c25684d90bae20c4414833913e60144278832f827e0aca14bc45b095a136423b84750bae01440428441025e0aec0b8816b03d21694197852083eb108c0fa420788b60c842bc821f133a075c22082f9099107f61af83b083eb109418341b9834a01120c8c2eb153221920c4c35b020e0c1a04dc09b0089011e0c480471342025c1068a12812f04ec2588935150e0414489866b03fa124404b81911532008c1b4813502c9064609d84b1092229ac183818d16560fbc1868b330a35062610080171425011e09d84b108be011c100819b122607fa023c4b10276117c24683c90fbe123c17a804703120a0c3c141898f2e1d54258813b08be123c17a87a5091a0f240c489530f0506263f4849d031102ae1058a96808f04ec2588197040e064413c80470046294c0554189852e06e43f587830b0e068448a893903b5043629e81f502861c0c59286a315061fac2f185e10f4a1e5c3eb87c3047a04440c489d50c66195420a810d0bfe186c51e429f94aa0a7a0c4c53d0d4617843eb8b250fd60f941f185e30f2e07d43818111047a050c4ea8633031107d60fa81e303da1fa43b687970a7a178c351435d822a2652159c35d0566123a216c55d0fc90cce25383330ad510ae2de85bf103604241834293840e212a124c53d14ea175c1ff8696817b0ea410a8087017908de1ea87cc80ef14e426580770f6a0e94382407780ee0834499407787020c9c265823700ee106c1248a650f2d092614b8249161e132c03b82930bae245a149c7cd0fae0f541c0873480ef14e42ec8076849314e41c0841f0d8e17643eb82370e6a0f5425b423781721e0a118c7fb150d019616484030bae01920c1c2370462040414940658592100c592824b08560b241e98403017209240328b25085a0aac0c183d30592100c05c82ab0ac21d1c2f58714885b0b2430e840288570b242018b2508fd060e39e85eb0e15019620782c90806161c03288ef0b82060c144880d060d0dee0b185010919092616484030432092433b85db068e101407388408103) (ReplayFast.packedGroup 6 0x1dbc174867f035a1dcc18484ad10521cfc03c877900021e0440884d3061e192431382e514961dea172c309095a20a439f81ad05ca1dca187c1ad0ee606641848389133e0b3c3bd845b0a7611d2174c1ad0ee60c2425688290e7e01e40cc86430c42267c3bd82e593a60b7e45d8756853f1de40008781035a1dcc184800b15ad078629e885d05c61b3c28889ec835b06b43428001053e00c63b780310e7e06641898780835b00c439f81e10e1a0a7c3b781ed0c4e00043c088d103590b6e4e9892c853f14f418484ad032a24b20f0c30903c2083c40f41e183c2178c4c041e18612026439380310e7e1d5c0f0819900020a7c3c042d9840a005a15fc19b0a7a14dc22f8082849b14f415f4199861209343b9853d03320afe1d18a4283331de4000878107b21ddc00d8198856b0ea441c42b18a7a0e944bf42ad870e2664052424d8eea09341ee87770036023214fc8d111bd0a5629d8884852312fc4e042718746097e29d84b9104509662e686a2849b00043c042458a7a0ea42be403180021e0400583088023160c008400f80621d5c29e87730a721e041ee8777161e0fb41e9800f0bc212b4122820f075a15fa122c4ad0bc215b429e853b0a4a0084032800707560dcc4f082f708a601c407e8a20806314f43b985390f0215b429d853f001e1d5c122870d116a190c33f88a90ede082401882b500c9091629c87810a7a1dcc29d877b0ada003c3ab820f075a09143b788a90cfe19742f0857f092a1314561424595c212543bd8a35121a1dc2007c757048a00ac3bf87790eea15b429485230ab215743c1877d0036003c1f687770e4e05743b785d10db208242df8871152a0752122c7810a722aba062c09b018a01ca118c5c70b0616fa110c0490a6d081e16d8384832701240c941c3819a110a0cec19d0499068e1be82b0818f27d406b4045818e0112062c0c500890336066804481a7034c02240d783460112004c00901ad00d639c80350f45067e3e587d508221f020c9c441057e0c8207cc1d90fad02f61ef88b4814314cc0df407d810e08541d4853d004a030446d80bd01f201f40508311033e0b9431e8adb038501f605e82150752236c07c807d0141063611e88e2830f129c4b9856b15f214ec25383a90c56081a0c1c3af096615fa0bac53b0da505be1ec88dc82c7042440b415d87b21b12095c37714b60e4c1cb832b05be101a075c0150746131c29e882281c708fc00a80e30a7a0ce2071c0150132038c1d28023074612d429e8001003605d410b80eb0c8205bc2b9815d02c6061c09587970e421d543eb8139047a044414f412b8046058c0c98a5b06ee04ac01e8183091a263c24783c9058626142c689588307091435682708257008c0b1819314b606340c1837b067604ac29583031449060e4a6801b044214ac299818312b10886246898f0a1a0b64191415d82ba04d6599813500762baa0b7c4b502dd085e25a82ac82eb04ec07b40eb81d61c2c39e81ed0eb105be0b38165032604d2098c76302621d7a09cc7970eaa09943fc41018b1a0882071c0150a7a279c10680f681570dac18d40998a7a0ea410e89e6802b2c3c12c821d002a1b1c00d8294802b038c12c821d161e12d400d80150156040407b809910d20a442998934820312d4027813902de287a07bc01b126502ae0718259161e006c00a84f1079224cc04cc21d096a006c09d81a506c202640558231123e05d2071c25900022c3c25a8ae1043a006c00a83390bc6065c56a894701c6149429183c707961a4c44180f7060e040410b4259961e12d4000801b04b2097c19c82190bc6065c29285230a4e1a4c15a814d128e2b541e583c7127e220c15b8101060d0ad600682b90765097e12c8b0f096a006c12f802312660ab610689d7113205ac09a425f8002096412b8b0f0036005412f83ab0bc2217414ac3ed1265097e3c0870d0ee615643dc87890cea1d1a12cc23f161d095e00d832684931d2c3e7879b07fa1d8a072c55b01ca1d92122c45f0089090e10e841e846f1704431829504470a2418341e78f8a072635b88a8834f2b643cb40338e6200cc3e740658ee6019438641a58a6a14c41f5417d82fa1c3c35e870882fb05f40f881ed0e5105f63a081f70e4505ce2bb839d0af505b611b87b481d7079c56e874081730b3c19040b38f2e01462ac87888003014400084ad02e602cc3d7408f8e0e0b4445e4051800212b441e816d0b0600042eb822300a2140c406833680a305b42c185d7044602e407583810002131425684c700a207d41d9885b0efa157404740b981d60e0400084c5095a131c02880b90e36023a075c16d0b06175c0b980eb0542083c0d0828503aa041c4364173800212b4184416d956e0002075c001095a20f2072c73d0e4a1d7438580330eb502ce2eb8587049217ba000c0010b0e1efc2c385830f050276250890c811f0efc3a340658ef6114439340018bae14e403286970f7e027429c85d700ca29f42bc800107f2168c12c8577011e0ebc10f8a0701ca1a5c27084d300a21e0c00d822300be05f4122408f81ca175c29c85770af2027400083f900ca168c12c8a7d0d2e02cc07583ad041e023c3c140eb80a2175c10f83b315ca004650c801104460cda059c5390bae15e4059820f02e502ce29c85d70af201942d1823b14fa027402880e50d2e1dec0ee877101d6)) (q (ReplayFast.packedGroup 6 0xcec19b853b03be0004587833d881600dc27386a0867700ec1a386a0866f27c42f08373075613142bf803913da02d422b835b046a290c587843300960f820efc5e10a7a281a0e2c457038a013c0258432838b09541a984fa80730dcc2f084c507560084003831d057600e414a82ed049a07120ecc3af04be28d41d7853b097e24743cb81d90d821d520ecc53b097e247411e81df0fae000419a81d911bd0cd60c683d3024e0ddc4db418b831608340638934865317441888660864f00043f54323874a01244d2431f841e091218dc5d106222c8457443118a4616fc4fc85bc861b174413d83b90a4616fa184c53f04222ba215fc2bf107d0bf6253898a81e701d411d80f285e3104420b837e85d3163416483770a7a14da16fc1b9078103ce0cd80f280c3018400c411383ea044a143c58b001d08d600782350b9e162c143828903ea202c183429b80b60f744524235801e173c2c58a9103ea1702090c0a301ea000c29e8195067208d425685e30412048413d8455053614bc36f429b8db229341af83ce846b03d429e8ab7032903d6051876501ea178c385853d100a211c4c382b10e4a07743ad801d0942219c45640f5814608d407a821f00162012111c4f30227088c2e040f5846a044c3ac876500b6084c07a423580b61d9408987591416201400b873c822708d424a853d02260e942be4113846a1d9429e875b092e044c33942358eb21d94051870b00b608d414d875b092e1d9c12680e30ec61d8408883d912821a0c32b813108710a6e540892e846b087c392849900161d9a051c05b0146021c3b2829b146a1d6416f823503ba08541f386d0846b207c3b3823509321c9216fca350eb214f447f80a3042a282c368429b810e1d94051805b0eb60a6c10d821d042a1d6439286d105b71284505429b810e207c40240f594161cf2043c3a90a7a083c07a86d5103e15f447f85cd098e0094043829f05361e442ae8788853f1d3c2ae87468537016c14d8a9b0fbd0a6e1d4853d041e15f424a8a0a851f1e743c28a0b0e85072603c81c884d70a6c2cb403980720dc41a189d880b70c7c02d411f8bc6047c007405b8652164402d826904d613b4147426b8b22016c134826b051f156c13242778a7a0ea442e426b8b2200ac1c584ad09a6173428b8247801e06c62e6858b046e0d4421541058ba6162c40d81f50b79016e2c882e900b60c22060c35b06aa0f1a02dc05b0b22134c186828b051a0c1c06084ad064617344d1856480b70c3402d82ff09a6041412384ad064617342b285170a3214ac291835b04d60abc0d88326820b164418685c30b9a0302057c4b10276124202dc24700b613bc16d83c30a4a0dac17b84d304ea041425782d904ee178c0468b27062228dc14f80210cea0c6c1d282de80b70b6c17484af0b2202bc17a805b09da0c2213bc00704ee008205ec00f018102be06b82db015e02f2066c0cd045509de2f0820f030502be05784af048e0234107852503aa205c141800e848f164406040bd85b6164414f824701820ba4188859105b22c9c05e8a81061102f6007859105be0f7c05e86430cfe1564454826501fe28da123c1050042134c2c88373048e00ac1c5887907561784126830713da03f41d082ec848f0414010859101820dcc1d585e1049a09da057c591020a134c14782f105ee0bd40578a37137a0084009802b07160b64593824710f20eac1b985e1049a062413bc9ed05fa114a123c09105d2164418883cf001e09dc123841107b2192c1cf4277859216341bb89e2815f0a3c17b82e90b2212bc2698277066e02bc0838334866f0ba42c883cf066b0d9c184428f895e0a3c04d805b061b13b4174859106110a3e257810509a616441e489650922016c292813d039e26f4183802106d60c5c28d828f00be00ec35886c901810a3e0ca80c0820b16442698105041a0302082c13b14d6031c2578935150e041418383c902f62cac147830d0a350ca626a87d8864f065400c4323895a173440984ed0116211428b828d06a20d0218fc55d05d1063e164800e815f179c1e480af031d0c4e104884a831f0f24183818f0a310c4626a87ce861f135401743098ab20992174c4d50f750b7e26a87ac85b713543ce42798bc626bc4c3427784ee09e418340c180560e2a043c087075203d406085e114090a7e26a871884eb12bc1b5851681ff17542768275117d002603480ff0011074e48981d2835b14941b985e700e20f2443f41998eea003c2a9877e811b083c363406580f2079a018c2090679003e00087810612003c005873e801f0194046870d001e1dbc000878103320632007c031061212b43ab820f001e15f2046c0650ede00043c0830903320a7c042844f0e7d01960188309095a06b43b981991052178c39f857f043608243868757117618942f888b480631dd416d81ad006206641d7870d07561dcc18484ad053e1dbc414873f116a1924313819505bd00c618481ad0ee201941d6877500621dec29d82e5030e173404642e58a76178c19940318ef200043c08309095a06b43b982d114d2190c33f80310436178c2bc82db8ac2003a018c001006101960008781035a1dcc0cc83090e1a0b94042873f116a192431382db00ca0ae417442db86120b94042873f03321c340d68773116a192431380010f020b6c174cb130edd0b963868771053e) (q (ReplayFast.packedGroup 6 0x12b4029805515c2093436b86eb00f202a43048837148a1b9416486f0812b08f40f58a570831011e379870302da20ba018c05700a6051c0a581eb03e607c425086e70dfa1b5c51a86e8801b003401883ab012a029a018c00d0bc2011c018893b1265011e04a87b5006208b402381dd0426087410c87550e421e5c43a823d064d011e0188099096a025411687b5001a02d43f585e115a2224402387210eaa0ae43b681e30f2e08f443a40b58a7217642bc40a7801a00c42f081928133025458787cd0fbe1f943d28497045a1ed400086ab0fd5025605a800c80ef00341d1807704be1f7a03bc00d0062118c075400d80ee1f5c0188001001a131c04c87b5014e069c04a8754814f01dc01880a70eaa1a7c43e40a7813201dc018800101f200343cb87eb11521a0c32b867f0c8601dc01884c70132095c3e683250f6a00043f587d70f8622dc46482cf06c62c34213887b10f9026601880a7013221f2053c03100ee120403b853d0eaa029c08c837707260e5c181891b0655029e018872100021fac03b800d0f2e08f40f68116812b107458c4077806201dc1d487c30e4202543aa810d15fd01de3eb80310f6a029c1d780770e4203e405b8797034e1d542b68125161e03cc58c40b790fa00c42f1884707da2c62053c0a702420ecc3e18031014e086400085e3032e1fac07c84270aba190c3f2867f07e2048c2cd80b71135048e10c85e3032e131c448813502d1029e0538797024619fc00087eb01f222a2091c7a5006211ac09183268293049443e41238b2214ec07c81230eda05240c687968247083449d84c10a7621f422d85a906c2048c0d28093035b0b0c27e82bb090506ae3d683dd0f8d064e26383250afd058e1de816282db105c3764127807600dc2054119803600c408c80e3024d04e616a88390731049e00d8957003600c408c8047161d046600d8119024e006c018853b08b6130409c825682930ce4018413994b60fcc15e41278036284a08ccb0f1425037647e897d03a9024e06b85368063024c06e84bf02321d5401883a505c61b0c198869d0bf60c74485836f025900c6018809301ba04643aa81270f2e019c000853b0fae03e45878b1912461c84079c111083603cc42f4127897e20a208cc0dd02321e5c090c9d31631046e0c7841a823300043f580dd01260bfc018823d023203e4454867f08621c840ec8b14823300043f58119066a1db208cc6c305c6124c1d284bf150a078418c831d06d6144417d829081bb1cec3ef80950eaa03743f2849902321e5c00087eb0fbe09945054119812607ec06e80310e7602543aa8093064e1ed43eb8b0f02da1b143cb8a350e4207c447840dd8e7602543aa803101ba1e5c0f580010fd608f408c80f911bd046604a875501ba1e5c00087eb047a1cec0f5809309661f7c29e83a50d920ac413281390cfe1974310846d109a06ac167876d00ea2a1422240dd812628d439d80950eaa024c01887d70e4207c400081fb0fd623c43da40b9833628bc1f240938126029e3aa80958f86049421640938e761e9405c8721003a00c43eb81a903e2024c3da8ae500f202543cb8111040e000407c40958f860b94216409381721c843d280310f8600043f5809500b6024c2b08120812b000405c87210f4a00c43e1809509a6024c4e9893281271fac39d801d0fae1c0c3cb81110ff219fc34186850c16195c2f984150125025625c80010fd614f439d80b90e4206a43d2801d00621f5c3e18703012a1a1431d8aa50fca1bd417e8929059e0b74180812f02d62bac49285e3019209043cb80f101b9025600087eb0a7a1cec05c87210f4a007401887d70f861c0c2fe85f31266274c3cb8095014e1f9424d82f30125029e00e82fd059e0c0404940958c7212e400087eb0a7a06a40188ab308b60bf449482dd032604bc0b5800f124a06e408a80c903ae0ba448c82830836049c1a54093847a029c4a88093012a052205cc0b91265045e09388de817300c439d81170172178c3e1800113a61fac3ef888b045a109c3228803085a0fc423440b9822e1e5c01880010fd603e443e84ad05b21d5411e89550eaa1e94018864308d622dc22d80b8822f0c7c00084b9010e1faa079c0010fd61ed441b867b0cea1d5400782c90f9a29240798a44814f04440fb80a6806300c405ac24d156500c639d85e1016a045c42e856d0ad61f7c256857f03ba00c409287b500021fac3d28ae515c228243cb4117816a1ed400087eb0bc200c43f28b0f0f9a0f7408b87df0a7612e42bb41178f4a1cec24d8acd0f6902d643e873b00621e941d68721003a1f0c3da80010fd612b4092875515ca01e40f8853b08b602d41908649059e189c15680950eda06545898796816b1d5405c88bc8063131401c87e50756001c018842e807312cc1d585e1000e0dcc51a885d04be103401081ad05ea0c742388118800f13142f08373066e001c01d83450d41001e19b81df00720eac26285e10afe0dcc0e289e108a602d408b811b12da001c18382bb10f217ec17641c583be0eac26285e100720dcc000823505ae290c587840b0236071216bc337075613142f0857f0072083c11a853b08e20b5c4ab433783be00e41d584c50bc215fc1b9800113e227b405a845908ae0d6c19b85250a760cec19f8071060e108419e433f898a17841b983ab0afe00e44f680b508b2) (ReplayFast.packedGroup 6 0x1f3c1c080f7002e086c3cd801b01921f1414d87f30fa21254053401781ee00cc3a582110ada0e04419801706721f3c0358585161e1f143774033870203e407b871700f22914019864913a6189c45d876280af0e3c2e8820902ca015c425835f139d00ce01187170f36048c01940f787021e3407b874b022e20240c7838103ce032208bc11f0b9a046c29d84b9022e25cc3e8855f0ec5046e07b874b023e17343c6823d07d21f4425684ed062225cc12182490e61045e08b811b023f0b84006411b8a7617340c3411781ee1c5c3a5878d0702003c1648065019103e60c780c881ef0a9c29f8381024a173409b885d042a0eca047c08f0e55035e00080768073053401c407d898a01f2058c53b08b60fdc43485a9034a06b406b40778f82298c2a885cd016201dc11a87d500360ac421487b3033e1f0407c871f0ac21dac56f87530bd61e541dc8209061a09ec29484f701ee297a07cc0b100ee02644ce40eb846a162c08b80ea81ef0f3c0ea40b1898a01de143807680ff0be403f40778aa202c403b87c10b9a13b41888259108502c603b85cd016215440a184ed108a00bc4b182a5129502c603b8551015708d4276808b009e03e203bc7c1095a127a038c58b051208e2031c063023600fc207811e80c700fc2078063023e106a037c53d08b6129c1ae406380360ddc007858d007e14f443e8933041209bc283884b0342117c4de8b1a807f01dc01f85cd083500fe007801b001a0b24021803f079223aa01fc2c906ee14f42c680f70a0e01dc02180b1007e15bc2b8850f00de12b425c83990142021c35d403f80ee006c038800d059214f407b80b102960ddc2c68507081e0c7c01080630ae6081401f8121025600dc09c81470156034c4f141479256040442a805b0932282a090c03f0296006c0068a4702e205aa031c2c901ee0c7c00d800d0a7a02c41bb858d0a0e15f40d083770b1a103c0908063113e0f441c682cb047201cc0e8849111d504860d0801301a6117c0df40b1859216340d080430036003420784c7041a0484541861f004602c40098a8711d502c61bb83d110ee0d341b44077881e053c00d800d00ee00fc005816c80ef01dc00d800d0162051c0d4818f0aae14f4495857904ee087a03bc0b10296051c0388adf02d214f42bb83a5007e059c00d8077148e05ac00d807706ee14f4007858d034214dc0b8c45b02db155c495416b90aa016c16d4167881e059a0b4c40f031e059e20d800f02cb162c15040b1801e059400d82c90a7a02c20b2c40f029f106c075800e82971cc439784170822003400d80c8828f052c0068147082e12b43de414b801e103c0754147895a0a9a075c58b0b8216f414484f301d505162c5823682870d9c04585230a5609f413f8307095a159452e8031028a0a940c840ab85ee02aa09ac16502d6059a020c4af09da010412a4119846a0462090c21d048904662ab800c819b156400640c9823204842e6800c812714ec22d83230092024c2c780670a7624a4097817102d6032414180cc819312e449280c88267156c006411982320034090c5590f6d046608c85ab001e246454882230b7904662d58919036a003c08bc285117e0d7c551847a809f013c02583b082270b9c183410d84320d62082c3a30bc2216a080c2e306320c741a782fb04ba2a2a07cc5cd102a00641a8825481b3013c27983ee807700ec06c40bb809e02ea079c2171506008a075c3b1060e16ec2e040d181ae073c03940b7806e07bc0b58394812b181c04a40a9805a0e6a021c58d0086006c21f40438b1a034400d80a900860ddc1e882cb0a0e24ca05ac05b0b2502a629e801b0551010e0dc80d1009a0ddc08081091279009e0138042812b009c2fc40718f1a0bc43c4405580021daa029cad1146a001a023c21b0062148c0c24041895e01c4446852b02f6211201fc2970e9500be2e68311026d00a629e8220804f1bb401f8041004e00a4017855d07ad00be023802f0db600ac37e84b50e06015438085390b8e15e410680530dc1015604a86e70e0600ac37e82350de604cc01786db096a0f6402a80a78b9a261c04cc4ed0621015601586fd005e1b6c0ee82130dba28e402a40958e0600ac37e802f0db612d4276832880b3162c2e98105103613cc089405783421a6a02ac23d0831014e2b086ec805f00fc0208027005200bc1eb855d0dd9011e2ac86ec8063178c4c3402f816e00a401f8041004e011c0178143006214e42b6853d0e021bac18780a900a612843748039014e1bca018c029007e01040138047005e050c018805309421ba401c80010de61c04187805500021c042f1800b0dce025436e40558562029c3754053829e184442c8054806312b40ee8029007e01040138047005e15e4018861110b2014c02ac8ad0169014e0ee814309421ba400b85e311fe05f2018c1dd005200fc0208027008e00bc01880170db9011e01586fd01d6000403387010dba015c0238099079a093437386d70dd608f445c86330831011e01586fd00ae03ac02a804700a5015e03386dd03ba07ac0ba85e30dcd014e02b8053028d011e30b8657008d0156000870100ae014c02a80590b5608d409b81330de607741ec843d11a6051a075c53b016f00ac37e40b580021c02054c0950dce07740f886d701521bcc2568ae08153029c40f86ea814f0f7c4e18a228133)))) (q (q (ReplayFast.packedGroup 6 0x19e00083c90ed600543ae80f500021dac00a875d095a0154033845b0646263419080bb0991015603580550e1620f425a806f0ec604c4000823f06721dac39e8759002a08f4088875d11b20f4c1ec80c906ee1d5c2c680430792038c191898d022a0d9406081a305d501be41e80d7002a09343ae406b8ac614f44e580150eb9015602a806b0e7a01e42f1875880d701ac037807d098e01aa03cc06b097201ac24a876500021dac1348a0a80d701bc1d4853d00d615f202ac05500de0ea429e85770972028c037c75d002a0152035c06b00de0196032876480df085400d876d06ee0874007858d00de2ac2035c0010ed600543ae83a90ec214f42c082450aee1d640ee82150bc21cf40b7876280cb00043b580150eba118c07a405d80561f9a029c4ed003e06bc09f804f06cd01462528162809b00e43bf40478546203201cca7304c100ce47c84ed108a02bc1ad8aa0800f001c06b401d93ba0e5c00e8398804b04a44d3401d868610240708806802f08d400680070aae1e42003c119003a016c3fc867f0fb2005c47a80070b09005e00b83a30a7a06a42f08ad10d46014a00ec271002d0066006801512ed005e3d78015802e08d400a808510f9005600b8235002a17841d68019095a15fc107893280330e0400b8019003a1494293853b002a00cc0128039046a003458780c907ba161402d80b5051e19fc3b482d1153500e62f083ad15c2047410d80bf0072011c55d8107056e14542a74047843604742f08113139100e61d6811d043602fc2f0804d06da27242a7845906ae0d6c17782cd137900ce00b8ad1002b00742b6853b070200cc00a80c90072017438c40398702007429d8033002a0324023803902c1011e1c0801d0a7600cc00a80c90032045c168803914021ad201cc01d0a76016a019c01d0ada14ec00c8039006603241ee80cd0cba190c310808f11421be43884039803a15b429d83810e3201e401c8643148a03e201cc01d0a760e0433f8033035602d200ec019002e1644023803900a21784351803301920f74032806b0f3a1c64399801d00f207c40bb800f0c92190c2fe867f014a22a404883130f1d01ae032803301920f7401c80170bc21a8c0288047003201ac33f865d0c86023c37c88b50e2101ae06483dd0169019601980c907ba011c00c874d0e860b4407b838280c30b44250846480bb01e402d816080a300e400b85e1130500e600b80390bca014400c80470702005c11a800d00720ae40724039802e00e411a83cd12ad00e61c08017046a003401c80f880a717840b94047808e005c11a893280a30eb44bd40478972005c02387ef00a2178449d40518066005c11a800d02fa280c06483dd002e08d4006855901661c5411e81b2808f17944184019802e0a5400c4039940600e42ac871480730f740e482aa8033003c00b83810b220b241d5805306e6178450385230a5214fc00c803908a6115c02e812713f6039c07d88aa80730eac02985e1098a15fc01c8a070a7e14a429182c9046a10cc30080fd129a08bc4f0403986e6013402e894b02be25b200cc4c506e600e4314840d06b62ad200bc01701d620f200bc06101d6014402d804700320e0400d80c9002e0f7c44e867f0c862af42b0871513d21d1a023c01900a20e040238309120212cc1d94047895a011c00c838100a21734276806b0766091c020406180ce01941c0853b00a2174419984a70032011c010806301d6006c064801707be018431f88370c861814329867f077610dc52480c306c608ec00783c504660b7a030c0a707020f7c03040658a76011c00c80eb00a2087c09b404780320e0407580510036032403d810d00ce0aac0538065008e1c2a03dc051096a018c075801707be02ac0d48309016a19fc34186430cae0e0c155810f065a025403d40ab80320e0403180eb002e0f7c05582ab016a19fc34186430c42195c55e88cb109a1c22055c05100b60064075801b0192005c1ef83810cc215b444e867f0c86018655e89e9008f158438a401980a2046c0238051070202ac2e684ed095a0184121831b0b8614ac1de804f003102ae02380510a4601862e68844808f01442e680ab0a4a014402384b502c60182023c121015603ac02884ad0a4a058c023412180a2046e25983af00d502ae02885cd00a202ac030c145001d011e0a284ed095a022c023852b044e0182055c243133a01442dc84ad130e086c05540eb80a2003c046c5cd01d501460468149002e0f7c006893300a2046c058c55901661d1c362872e811b005c1ef800d1266014408d85590702131c35188eb0162005405a80c90cfe1a0c20986430cae25d406a8801011a1e6208dc557032a274c24a84c5095a1f64486879e80f719fc34186430cae0e14465810f00f5014608f800d0ab215b429d8933002e0f7c1f6812112ea1cbc36280510bc6027408d412192660fb400685590702003c16480c90ada005c38a872f03e2214a08fc8eb0019046e0068559041e21f40c18798822f1d0c03c871081ef190c066c67f0169029e3a385610e79005e3dc80170aba1f42035c5cd09da0c4448e4017802e131403582e10fae1734276831110ba029c18580410316092a053c5cd098a13b401785650a2616fc0e5824a80d71ee427c8763041209e406640338702063a00bc0f7002e086c019853b0bc6266a019c7b9019a) (q (ReplayFast.packedGroup 6 0x9ec269800703d20d3c023c03d094a012c06c401988b6001e02d80070f010016003800508b602f2002c063000e134c0018069027a13b42e985c5000a02f42a48928800b07fc0cd806b0032122c1de8189060e075408180fd037606dc0de853700920b14023800505d603bc02d83750259006625284af00b60062035c19b040603741de84a500b6001200cc0190e3d01a6002804300b5018e015800e80671724019405d876e1012023c3b7080500d62e48046803300d400c40338b0600ca02bc4ef04e901562c180ce809b0f54400404b8a92184a022c5410cd900562c58014808713b400f403f8a820a72008c5c9002100f622d8262807715041294039896204ec05781f910d20b1c29980968003000402640378002036a018c001071500be0008228805b00040f2402980020aa2013c0010c5900960008aac804700044e3402180021cda00ec0010fa5006e0008792803300043f3401780021e82009c0010f61003e0008750801b000438e400b80021f6a004c0010efe001e003802b00020684142800900160e2c3f3858b0472030c000801b005a016427687d312de2a3c4a0840f0cf218141dd40098012068414281db001a0502004c1a1050a076c0c08009151d00362c581a1050a002c0ea82010526076c1a4815702b601640078af3009600341d8400f80020a4c02c81a1050a0754105820103b604ec0ee800b038e2a3c279830701e2001401582290002006c01685ab0fce0e2c3f087930fa625bc38e859502221a04135866302fe009a005c00b11c900361a8851a80170684142858b0472001c002800b00b2068414281db001a06040278a8e801b162c0a084ed03d21294547835b15e62982005c00101be17ec02c80c30476068414281d503b6162c00d820102b6082c149815308f2099c167800b0092151c01283b50039002e00d802d0f8a165c33f86790c8618141c187a90775002602c804e800f0a140d0858b0472006c004400580ba0006000800e8007006c0164001800220f4000800b026603fc2c584ad09da022c2e68a91085606c412a802f0a3e0d6c0ab84908003000c2c681a1001a08e4001800100ee06842c680190a7a0ddc29b800500460084104820f040a00344ee80e900c6016c00b80cb0026076c069845f058201ac2c2814107320f4c0038179030215cc2ba89ee801b00841028003000201dc0118005041e082400b81a10b1a006429e801b001a010c14083070052032c18180e900c600c403580d280630f4c03780b48053000403b805b0036003431183d3016a19fc565855912ea1e6425088f48047000c00d80190342163429e83770a6e116c08f400580422a1400181a10b1a006429e83770a6e0e94002845b097e0402002c021040a083c00c83a500060ddc29e858d025600dc09c8a85034214dc021846101a612cc11c8281039a00140398623072215a2010c019000606842c6853d06ee14dc010845b161d0086001800100ee005c0d0858d003214f41bb853700360034021802108be0afc06988e1050209bc002862307a602c2010c0170006000403b81a10b1a006429e83770a6e010c0508461010e285a00bc01700322a0c1068003098e006c0d0858d0086187c18f802300422a1c43e402183a2004c09a88c0802f000c4a98b0e8013002406f88e48007000c142858b0032068400b8021046201b4200835f00aa094452080048043005c001828500ae08d40d0803b11ca03b4010861500122a72010c0ed04cd005e001858b050a006429e81a10052005c0248a9d00d2004c16080ac802f000c2c58019034200a40248017050a08d429e861503aa083c4ee801d073615cc16082a10b7e070c0fe4017850a08d42c58231007a01b2001c0d710fa000c2c8802d001a006429e81a1002e0084253845b063e01241fb803105b200fc159832105ba024c26985fb0102011417080d100e60f6401c822b04761664037c6830cae156406a4031803214f40184017803214f400b8031841200c200bc02d001a000c16c8019095a0c7c07985590f721e243a3815d0e5d001e3a587cf14161e32001c019049a005c00c8003000e0a7c0828018802f178400c80030746216c3a0824d002d00660468001003201da036c5c702c901ae1bc802905820e4c15a839a80cf003c3bf4065801a1fa2029c24f11c9014622d88f900a2014a00ac5c900290156081807080a71724333402589860092025c58b007b2bcc0fe402d819200ac3e44021805a12a422d802100922a2c1d285470a6e031c316402d8952116c4e080210bf6012454583a50a5e1a4c016803d05ea0204062862c807b0084254854705c6221c22d89c103d20c5427f8154805b0f2453b4021804212a422d804905322a2c1d283a705c6151c4ca80b9138217ec044839b005a0704112805301c2135c26c806d0a6e01cc2c7809f04e60672010c4a908b627042fd804905c6151c01e802109da150c4ca81e907860c1c04482f5018900f60cd8994804312a422d89c10bf61364024854705c6008429b89950112135c1cd858f01c206740e582830792007a010c4a908b6074c2a382e3090a12a4443845b138204ec097804911f62a2c1d380210096022404182d30079012e054810a807307444894027804e09b200ac0390bdd002e4028067009601540358001095a1dac00580150eba019422d8323065d) (ReplayFast.packedGroup 4 0xac008400f8056009c007806680230164033400f80a600a2002c199002a00a2000c001002e002c009803711460182000c00f000a00040128029002207d42768031027a007a00cc03b00cd003e00280010052174c0b28066800b24cc03380590003009400c806500060004005801d000a15245378a6d07b2129427680990baa00bc00788de800b0004005845b003201942698005094a24a402184ed08ea07a4016834f004500b605b851b02a204ba002c0010016006403284d30352001401e845b094a010c2768475035e04fc0f48035055e146c011c305132500662d5802880030004014400f801e0774016802300720082000c4630062160c2e48019002600042f7401988c600c42698025003a000c1ea85c90b0623e400384ed009e0424183805706a2005c28b809d09620082002c0050b16160c29584d300c6006402380bd006b13dc01a81e8808f00142c1858b017a018c26980050a56148c00c81ff09da07a425289fd08ea012c18382bb0992026c182886f07dd00d61ad834f06ce011a00ccaa1000a0a342db85af051609ec2c5858309a6018c05e803d14ee07a4252807e800b134c0318005003209ec550828b0066172401a825b00bd006600280078b922112002c005108a2a8427b886306b607a4003400580c600142d980191542))) (q (ReplayFast.packedGroup 2 0x940148003002200ac00e800500260f54005801b001e018c2c185c9000e13b447c8055081e17ac00680150ca610dc1b18027006600840208000802b000c207801d07aa20dc307804d07060e141dd8017059e01d406184af14ba14c4299845f00e6013c1d88189137a0d44535894b062e05640d740118052) (q (ReplayFast.packedGroup 1 0x9c01580090051000601280290002009c2c1827b000d00060008029001e000c0028045007e03b4005805d12420144012400b805200ac2e580190003) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2191168 : (runProg 6 (evenMask 217) (s2191168,get4 s2191168 0) p2191168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h44 h53 h58 h59 h64 h107 h120
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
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
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2191168 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1403,Z2374,Z3384⟩,⟨Z454,Z1571,Z2624,Z3877⟩,⟨(R u71 Z726 71),(R Z1821 u44 44),(R u120 Z2889 120),Z4011⟩,⟨(R u71 Z1155 71),Z2117,Z3104,(R Z4088 u29 29)⟩⟩,⟨⟨Z188,Z1423,Z2412,Z3566⟩,⟨(R Z526 u107 107),Z1615,Z2663,Z3914⟩,⟨Z787,Z1880,(R u120 Z2911 120),Z4031⟩,⟨(R u121 Z1255 121),Z2260,Z3206,Z4110⟩⟩,⟨⟨(R u7 Z287 7),Z1500,Z2464,Z3708⟩,⟨Z579,(R u65 Z1676 65),Z2688,Z3954⟩,⟨(R Z947 u81 81),(R u70 Z1947 70),(R u121 Z2977 121),Z4050⟩,⟨Z1318,Z2305,(R Z3260 u123 123),(R Z4130 u107 107)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1529,(R (R Z2537 u81 81) u117 117),Z3782⟩,⟨(R u70 Z668 70),Z1731,(R u120 Z2794 120),Z3985⟩,⟨Z999,Z2005,(R u59 (R u57 Z3015 57) 59),Z4068⟩,⟨Z1377,Z2342,(R u120 Z3307 120),Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1408,Z2379,Z3433⟩,⟨Z466,Z1576,Z2639,Z3881⟩,⟨(R u71 Z732 71),Z1828,(R u120 Z2893 120),Z4016⟩,⟨(R (R (R Z1186 u22 22) u23 23) u56 56),(R (R Z2143 u44 44) u58 58),(R u121 Z3143 121),(R Z4092 u107 107)⟩⟩,⟨⟨(R u6 Z257 6),Z1455,Z2424,Z3603⟩,⟨(R Z553 u44 44),Z1620,Z2676,Z3922⟩,⟨Z884,(R (R Z1902 u69 69) u117 117),(R u121 Z2934 121),Z4035⟩,⟨Z1269,Z2265,Z3210,Z4114⟩⟩,⟨⟨(R u71 Z310 71),Z1511,Z2469,Z3715⟩,⟨Z613,(R u65 Z1684 65),(R u120 Z2692 120),Z3962⟩,⟨(R (R Z973 u18 18) u19 19),Z1952,(R u121 Z2981 121),Z4054⟩,⟨Z1350,Z2324,(R u120 Z3292 120),Z4137⟩⟩,⟨⟨(R u65 Z405 65),Z1534,(R (R Z2564 u18 18) u49 49),Z3854⟩,⟨(R u70 Z676 70),Z1742,Z2806,Z3991⟩,⟨Z1003,(R Z2034 u56 56),Z3091,Z4074⟩,⟨Z1382,Z2356,Z3320,Z4166⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1414,Z2383,Z3509⟩,⟨Z474,Z1584,(R Z2645 u123 123),Z3898⟩,⟨Z758,Z1837,(R u120 Z2899 120),Z4020⟩,⟨Z1200,Z2161,Z3158,Z4096⟩⟩,⟨⟨(R u70 Z274 70),(R Z1476 u85 85),(R Z2433 u107 107),Z3615⟩,⟨Z563,Z1634,(R u120 Z2680 120),Z3934⟩,⟨(R Z894 u81 81),(R u6 Z1923 6),(R u121 Z2942 121),Z4040⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),(R Z2270 u107 107),Z3245,Z4120⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1516,Z2479,Z3756⟩,⟨Z622,Z1707,(R (R u53 (R Z2721 u49 49) 53) u61 61),Z3974⟩,⟨Z978,(R u71 Z1993 71),(R u59 (R u57 Z3001 57) 59),Z4060⟩,⟨Z1365,Z2328,Z3297,Z4141⟩⟩,⟨⟨(R u65 Z412 65),Z1562,Z2581,Z3862⟩,⟨Z686,Z1746,(R u120 Z2839 120),Z3997⟩,⟨(R u70 Z1100 70),(R u120 Z2051 120),Z3096,(R Z4078 u29 29)⟩,⟨Z1389,Z2361,Z3337,Z1389⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1419,Z2389,Z3515⟩,⟨Z506,(R Z1609 u64 64),Z2651,Z3906⟩,⟨Z775,Z1849,(R u120 Z2907 120),Z4025⟩,⟨Z1210,Z2167,(R (R Z3182 u61 61) u64 64),(R Z4103 u107 107)⟩⟩,⟨⟨(R u70 Z278 70),(R Z1480 u85 85),(R (R Z2458 u44 44) u64 64),Z3653⟩,⟨Z574,Z1639,(R u120 Z2684 120),Z3946⟩,⟨Z931,(R u70 Z1940 70),(R u121 Z2973 121),Z4046⟩,⟨Z1307,(R (R Z2297 u41 41) u61 61),Z3253,(R Z4124 u107 107)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1523,Z2487,Z3763⟩,⟨(R u6 Z651 6),Z1724,(R u120 Z2790 120),Z3980⟩,⟨Z983,(R u71 Z2000 71),(R u59 (R u57 Z3011 57) 59),Z4064⟩,⟨(R Z1373 u123 123),Z2332,Z3302,Z4147⟩⟩,⟨⟨Z437,Z1566,Z2590,Z3873⟩,⟨(R u71 Z717 71),Z1784,Z2850,Z4003⟩,⟨(R u71 Z1142 71),(R u121 Z2098 121),(R Z3100 u123 123),(R Z4082 u29 29)⟩,⟨Z1393,Z2367,Z3375,Z1393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1404,Z2376,Z3386⟩,⟨Z457,Z1572,Z2626,Z3878⟩,⟨(R u71 Z727 71),(R Z1824 u44 44),(R u120 Z2890 120),Z4013⟩,⟨(R u71 Z1156 71),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u121 Z3132 121),(R Z4089 u29 29)⟩⟩,⟨⟨Z189,Z1424,Z2416,Z3568⟩,⟨Z527,Z1617,Z2667,Z3916⟩,⟨Z789,Z1883,(R u121 Z2931 121),Z4032⟩,⟨(R u121 Z1258 121),Z2261,Z3207,Z4111⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R Z1505 u22 22) u29 29),Z2466,Z3710⟩,⟨Z580,(R u65 Z1679 65),Z2689,Z3956⟩,⟨Z951,(R u70 Z1949 70),(R u121 Z2978 121),Z4051⟩,⟨Z1319,Z2306,(R Z3262 u123 123),(R Z4131 u107 107)⟩⟩,⟨⟨(R u65 Z396 65),Z1530,Z2541,Z3806⟩,⟨(R u70 Z670 70),Z1733,Z2796,Z3986⟩,⟨Z1000,Z2011,Z3052,Z4069⟩,⟨Z1378,Z2343,(R u120 Z3308 120),Z4156⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1409,Z2380,Z3434⟩,⟨Z468,Z1578,(R Z2641 u123 123),Z3882⟩,⟨Z739,Z1830,(R u120 Z2894 120),Z4017⟩,⟨(R u120 Z1193 120),Z2154,(R u121 Z3144 121),Z4093⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z1457,(R Z2429 u107 107),Z3610⟩,⟨Z556,Z1621,Z2677,Z3924⟩,⟨Z886,(R u6 Z1909 6),(R u121 Z2939 121),Z4036⟩,⟨(R (R Z1290 u18 18) u25 25),Z2266,Z3211,Z4115⟩⟩,⟨⟨(R u71 Z311 71),Z1512,Z2470,Z3718⟩,⟨Z616,(R u65 Z1685 65),Z2693,Z3964⟩,⟨(R (R Z974 u18 18) u19 19),(R u7 Z1962 7),(R u121 Z2982 121),Z4055⟩,⟨Z1353,Z2325,Z3293,Z4138⟩⟩,⟨⟨(R u65 Z408 65),Z1544,(R (R (R Z2565 u18 18) u49 49) u58 58),Z3859⟩,⟨(R u70 Z677 70),Z1743,(R u53 Z2818 53),Z3993⟩,⟨(R u70 Z1095 70),(R u120 Z2043 120),Z3093,Z4075⟩,⟨Z1386,Z2357,Z3331,Z4167⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1416,Z2385,Z3510⟩,⟨Z481,Z1585,(R Z2646 u123 123),Z3901⟩,⟨Z766,Z1839,(R u120 Z2903 120),Z4021⟩,⟨(R u120 Z1202 120),Z2164,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4099⟩⟩,⟨⟨(R u70 Z275 70),Z1477,(R Z2434 u107 107),Z3616⟩,⟨Z569,Z1635,Z2681,Z3936⟩,⟨(R Z895 u81 81),(R u6 Z1924 6),(R u121 Z2943 121),Z4041⟩,⟨(R (R Z1295 u18 18) u58 58),(R Z2271 u107 107),Z3246,Z4121⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1517,Z2482,Z3759⟩,⟨Z625,Z1720,Z2753,Z3976⟩,⟨Z979,(R u71 Z1994 71),(R u59 (R u57 Z3002 57) 59),Z4061⟩,⟨(R Z1370 u123 123),Z2329,(R u120 Z3298 120),Z4144⟩⟩,⟨⟨Z417,Z1563,Z2583,Z3864⟩,⟨(R u7 Z694 7),Z1751,(R u120 Z2840 120),Z3999⟩,⟨(R u70 Z1102 70),(R u120 Z2054 120),Z3097,(R Z4079 u29 29)⟩,⟨Z1390,Z2362,Z3339,Z1390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1420,Z2394,Z3545⟩,⟨Z512,(R Z1610 u64 64),Z2657,Z3908⟩,⟨Z778,Z1850,(R u120 Z2908 120),Z4026⟩,⟨(R u121 Z1246 121),Z2168,(R (R Z3183 u58 58) u61 61),Z4105⟩⟩,⟨⟨(R u70 Z279 70),Z1481,(R (R Z2460 u44 44) u64 64),Z3660⟩,⟨Z575,(R u65 Z1670 65),(R u120 Z2685 120),Z3948⟩,⟨Z933,(R u70 Z1941 70),(R u121 Z2974 121),Z4047⟩,⟨Z1309,(R (R Z2299 u41 41) u61 61),Z3257,(R Z4125 u107 107)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1525,(R u121 Z2516 121),Z3776⟩,⟨(R u70 Z661 70),Z1725,(R u120 Z2791 120),Z3981⟩,⟨Z986,(R u71 Z2002 71),(R u59 (R u57 Z3012 57) 59),Z4065⟩,⟨(R Z1374 u123 123),Z2333,Z3303,Z4150⟩⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z1567,Z2591,Z3874⟩,⟨(R u71 Z720 71),(R Z1794 u107 107),(R Z2858 u117 117),Z4004⟩,⟨(R u71 Z1144 71),(R u121 Z2100 121),(R Z3101 u123 123),(R Z4083 u29 29)⟩,⟨Z1394,Z2369,Z3378,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1405,Z2377,Z3388⟩,⟨Z459,Z1573,Z2630,Z3879⟩,⟨(R u71 Z729 71),Z1826,(R u120 Z2891 120),Z4014⟩,⟨(R Z1158 u85 85),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u121 Z3137 121),Z4090⟩⟩,⟨⟨Z190,Z1426,Z2418,Z3569⟩,⟨(R Z551 u44 44),Z1618,(R u120 Z2674 120),Z3918⟩,⟨Z790,Z1889,(R u121 Z2932 121),Z4033⟩,⟨(R u121 Z1261 121),Z2263,Z3208,Z4112⟩⟩,⟨⟨(R u71 Z308 71),Z1509,Z2467,Z3712⟩,⟨Z607,(R u65 Z1681 65),(R u120 Z2690 120),Z3958⟩,⟨Z970,(R u70 Z1950 70),(R u121 Z2979 121),Z4052⟩,⟨Z1320,Z2317,(R Z3263 u123 123),Z4132⟩⟩,⟨⟨(R u65 Z399 65),Z1531,(R (R Z2562 u49 49) u58 58),Z3823⟩,⟨(R u70 Z673 70),Z1736,Z2797,(R Z3987 u29 29)⟩,⟨Z1001,Z2016,(R (R (R Z3078 u44 44) u58 58) u64 64),Z4070⟩,⟨Z1379,Z2345,Z3309,Z4157⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1410,Z2381,Z3437⟩,⟨Z469,Z1579,(R Z2642 u123 123),Z3883⟩,⟨Z749,Z1832,(R u120 Z2895 120),(R Z4018 u29 29)⟩,⟨(R u120 Z1196 120),Z2156,(R u121 Z3150 121),Z4094⟩⟩,⟨⟨(R u70 Z272 70),Z1466,(R Z2430 u107 107),Z3611⟩,⟨Z557,Z1624,(R u120 Z2678 120),Z3926⟩,⟨Z889,(R u6 Z1918 6),(R u121 Z2940 121),Z4037⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),Z2268,(R (R Z3235 u61 61) u64 64),Z4116⟩⟩,⟨⟨(R u71 Z312 71),Z1513,Z2472,Z3733⟩,⟨Z618,Z1687,Z2697,Z3966⟩,⟨(R (R Z975 u18 18) u19 19),(R u71 Z1988 71),Z2998,Z4056⟩,⟨Z1354,Z2326,(R u120 Z3295 120),Z4139⟩⟩,⟨⟨(R u65 Z409 65),(R (R Z1560 u23 23) u29 29),(R (R (R Z2566 u18 18) u49 49) u58 58),Z3860⟩,⟨(R u70 Z679 70),Z1744,(R u120 Z2837 120),(R Z3995 u107 107)⟩,⟨(R u70 Z1097 70),(R u120 Z2045 120),Z3094,Z4076⟩,⟨Z1387,Z2359,Z3333,Z1387⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1417,Z2387,Z3512⟩,⟨Z484,Z1586,Z2647,Z3902⟩,⟨Z771,Z1846,(R u120 Z2904 120),(R Z4022 u107 107)⟩,⟨(R u120 Z1204 120),Z2165,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4100⟩⟩,⟨⟨(R u70 Z276 70),(R Z1478 u85 85),Z2435,Z3619⟩,⟨Z570,Z1637,Z2682,Z3938⟩,⟨(R Z896 u81 81),(R u70 Z1935 70),(R u121 Z2944 121),Z4042⟩,⟨Z1297,(R Z2274 u107 107),Z3247,Z4122⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1520,Z2485,Z3760⟩,⟨(R Z627 u69 69),Z1721,(R u53 Z2758 53),Z3978⟩,⟨Z980,(R u71 Z1997 71),(R u59 (R u57 Z3003 57) 59),Z4062⟩,⟨(R Z1371 u123 123),Z2330,(R u120 Z3299 120),Z4145⟩⟩,⟨⟨Z421,Z1564,Z2588,Z3866⟩,⟨(R u7 Z703 7),Z1775,(R u120 Z2841 120),Z4000⟩,⟨(R u70 Z1103 70),Z2059,Z3098,(R (R Z4080 u29 29) u107 107)⟩,⟨Z1391,Z2363,Z3372,Z1391⟩⟩⟩,⟨⟨⟨Z161,Z1421,Z2410,Z3546⟩,⟨(R Z522 u107 107),(R Z1612 u64 64),Z2661,Z3910⟩,⟨Z784,Z1851,(R u120 Z2909 120),Z4029⟩,⟨(R u121 Z1249 121),Z2169,Z3193,Z4106⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1494,(R (R Z2461 u44 44) u64 64),Z3696⟩,⟨Z577,(R u65 Z1673 65),(R u120 Z2686 120),Z3950⟩,⟨Z942,(R u70 Z1944 70),(R u121 Z2975 121),Z4048⟩,⟨Z1310,Z2303,(R Z3258 u123 123),(R Z4126 u107 107)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1526,(R u121 Z2522 121),Z3778⟩,⟨(R u70 Z664 70),Z1727,(R u120 Z2792 120),Z3983⟩,⟨Z988,(R u71 Z2003 71),(R u59 (R u57 Z3013 57) 59),Z4066⟩,⟨Z1375,Z2335,(R u120 Z3304 120),Z4151⟩⟩,⟨⟨Z451,Z1569,Z2592,Z3875⟩,⟨(R u71 Z721 71),(R Z1798 u107 107),(R u120 Z2887 120),Z4009⟩,⟨(R u71 Z1146 71),(R u121 Z2107 121),(R Z3102 u123 123),(R Z4084 u29 29)⟩,⟨Z1395,Z2371,Z3380,Z1395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1406,Z2378,Z3415⟩,⟨Z463,Z1575,Z2633,Z3880⟩,⟨(R u71 Z730 71),Z1827,(R u120 Z2892 120),Z4015⟩,⟨Z1163,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u121 Z3138 121),Z4091⟩⟩,⟨⟨(R u6 Z255 6),Z1427,Z2422,Z3570⟩,⟨(R Z552 u44 44),Z1619,Z2675,(R Z3920 u107 107)⟩,⟨Z882,(R (R Z1901 u69 69) u117 117),(R u121 Z2933 121),(R Z4034 u29 29)⟩,⟨(R Z1263 u81 81),Z2264,Z3209,(R Z4113 u107 107)⟩⟩,⟨⟨(R u71 Z309 71),Z1510,Z2468,Z3713⟩,⟨Z612,(R u65 Z1682 65),(R u120 Z2691 120),(R Z3960 u107 107)⟩,⟨(R (R Z972 u18 18) u19 19),(R u70 Z1951 70),(R u121 Z2980 121),(R Z4053 u107 107)⟩,⟨Z1322,Z2323,Z3291,Z4133⟩⟩,⟨⟨(R u65 Z403 65),Z1533,(R (R (R Z2563 u18 18) u49 49) u58 58),Z3830⟩,⟨(R u70 Z674 70),Z1741,(R Z2804 u117 117),Z3989⟩,⟨Z1002,Z2022,Z3089,Z4071⟩,⟨Z1381,Z2348,(R u120 Z3310 120),Z4165⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1411,Z2382,Z3439⟩,⟨Z473,Z1581,(R Z2644 u123 123),Z3885⟩,⟨Z755,Z1836,(R u120 Z2896 120),Z4019⟩,⟨(R u120 Z1198 120),Z2160,(R Z3155 u117 117),Z4095⟩⟩,⟨⟨(R u70 Z273 70),(R Z1475 u85 85),(R Z2431 u107 107),Z3613⟩,⟨Z560,Z1630,(R u120 Z2679 120),Z3928⟩,⟨(R Z892 u81 81),(R u6 Z1921 6),(R u121 Z2941 121),(R Z4038 u107 107)⟩,⟨(R (R Z1292 u25 25) u58 58),Z2269,Z3241,Z4117⟩⟩,⟨⟨(R u71 Z313 71),Z1514,Z2477,Z3735⟩,⟨Z619,Z1693,(R u53 Z2703 53),Z3968⟩,⟨(R Z977 u18 18),(R u71 Z1991 71),(R u59 (R u57 Z3000 57) 59),Z4057⟩,⟨Z1356,Z2327,Z3296,Z4140⟩⟩,⟨⟨(R u65 Z411 65),Z1561,Z2570,Z3861⟩,⟨Z682,Z1745,(R u120 Z2838 120),(R Z3996 u107 107)⟩,⟨(R u70 Z1099 70),(R u120 Z2049 120),Z3095,(R Z4077 u29 29)⟩,⟨Z1388,Z2360,Z3335,Z1388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1418,Z2388,Z3514⟩,⟨Z503,Z1587,Z2650,Z3904⟩,⟨Z772,Z1848,(R u120 Z2906 120),Z4024⟩,⟨(R u120 Z1207 120),Z2166,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4101⟩⟩,⟨⟨(R u70 Z277 70),(R Z1479 u85 85),(R (R Z2456 u44 44) u64 64),Z3620⟩,⟨Z571,Z1638,Z2683,Z3944⟩,⟨Z929,(R u70 Z1938 70),(R (R u121 Z2945 121) u123 123),Z4045⟩,⟨Z1306,Z2276,Z3252,(R Z4123 u107 107)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1522,Z2486,Z3762⟩,⟨(R Z628 u69 69),Z1722,(R u53 Z2761 53),Z3979⟩,⟨Z982,(R u71 Z1999 71),(R u59 (R u57 Z3010 57) 59),(R Z4063 u29 29)⟩,⟨(R Z1372 u123 123),Z2331,(R u120 Z3301 120),Z4146⟩⟩,⟨⟨Z433,Z1565,Z2589,Z3868⟩,⟨(R u71 Z714 71),Z1778,Z2849,Z4001⟩,⟨(R Z1105 u85 85),(R u121 Z2096 121),(R Z3099 u123 123),(R Z4081 u29 29)⟩,⟨Z1392,Z2365,Z3373,Z1392⟩⟩⟩,⟨⟨⟨Z187,Z1422,Z2411,Z3564⟩,⟨(R Z525 u107 107),(R Z1613 u64 64),Z2662,(R Z3912 u29 29)⟩,⟨Z786,(R u53 Z1866 53),(R u120 Z2910 120),Z4030⟩,⟨(R u121 Z1252 121),(R (R Z2192 u41 41) u44 44),Z3205,Z4107⟩⟩,⟨⟨(R u7 Z285 7),Z1497,Z2462,Z3707⟩,⟨Z578,(R u65 Z1675 65),Z2687,(R Z3952 u29 29)⟩,⟨(R Z945 u81 81),(R u70 Z1946 70),(R u121 Z2976 121),(R Z4049 u29 29)⟩,⟨Z1317,Z2304,(R Z3259 u123 123),(R Z4129 u107 107)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1528,(R u121 Z2528 121),Z3780⟩,⟨(R u70 Z667 70),Z1730,(R u120 Z2793 120),Z3984⟩,⟨Z994,(R u71 Z2004 71),(R u59 (R u57 Z3014 57) 59),(R Z4067 u107 107)⟩,⟨Z1376,Z2341,(R u120 Z3305 120),Z4152⟩⟩,⟨⟨Z453,Z1570,Z2593,Z3876⟩,⟨(R u71 Z723 71),Z1799,(R u120 Z2888 120),Z4010⟩,⟨(R u71 Z1153 71),(R u121 Z2109 121),(R Z3103 u123 123),(R Z4087 u29 29)⟩,⟨Z1402,Z2372,Z3382,Z1402⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2191168 ok2191168)
