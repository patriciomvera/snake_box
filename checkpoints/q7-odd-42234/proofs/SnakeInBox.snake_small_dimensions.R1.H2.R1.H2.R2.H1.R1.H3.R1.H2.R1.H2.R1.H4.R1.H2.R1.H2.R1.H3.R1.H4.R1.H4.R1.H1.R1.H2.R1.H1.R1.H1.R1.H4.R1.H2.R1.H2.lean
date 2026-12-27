import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2451166 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1153061708313116862) (lf 286725) (lf 286725)) (node (lf 100617059377319) (lf 14630469637) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117051) (lf 9298167940976811344028)) (node (node (lf 1433735) (lf 3293461) (lf 1433735) (lf 1433735)) (node (lf 15906250925) (lf 16912621692) (lf 15906250925) (lf 15906250925)) (lf 13758931139) (lf 59930430971941)) (node (node (lf 50031738740763) (lf 3506491) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366241058964) (lf 119859653066816) (lf 103366241058964) (lf 103366241058964)) (lf 14832738507) (lf 59930564976683)) (node (node (lf 87045020344130017658339344) (lf 3408231) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11584834534455803985946) (lf 120960574849172) (lf 17248886961))) (node (node (node (lf 1597603) (lf 141304358969537) (lf 1597603) (lf 1597603)) (node (lf 89462576903014139050622984) (lf 196615) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9371806279240076607646) (lf 15101321423)) (node (node (lf 5570207763) (lf 3277089) (lf 5570207763) (lf 5570207763)) (node (lf 11879702699) (lf 17046683672) (lf 11879702699) (lf 11879702699)) (lf 1695943) (lf 61029942616163)) (node (node (lf 2214830101) (lf 3227973) (lf 2214830101) (lf 2214830101)) (node (lf 1515577) (lf 123159932829786) (lf 1515577) (lf 1515577)) (lf 6375989319) (lf 13429720636300764741676)) (node (node (lf 3422904355) (lf 3482023) (lf 3422904355) (lf 3422904355)) (lf 68723839311925) (lf 51133398278219) (lf 1693423836756508728))) (node (node (node (lf 1368199) (lf 3195139) (lf 1368199) (lf 1368199)) (node (lf 58827831861283) (lf 15704580202) (lf 58827831861283) (lf 58827831861283)) (lf 106115557171377) (lf 6510321697)) (node (node (lf 46731190542357) (lf 3457321) (lf 46731190542357) (lf 46731190542357)) (node (lf 11215908654132681342992) (lf 105565196386356) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 127557309071496) (lf 130857387475110)) (node (node (lf 8117414157133615939732) (lf 3162451) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279119897) (lf 138553766936676) (lf 66524279119897) (lf 66524279119897)) (lf 123709085573325) (lf 69826438324327)) (node (node (lf 88253503491431971867082756) (lf 3375485) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557138589) (lf 53332555817045) (lf 1794235))) (node (node (node (lf 1679533) (lf 3244301) (lf 1679533) (lf 1679533)) (node (lf 3288703019) (lf 12886089792) (lf 3288703019) (lf 3288703019)) (lf 5570617411) (lf 6913040483)) (node (node (lf 100615985488019) (lf 3277107) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959840803) (lf 126456051843126) (lf 3959840803) (lf 3959840803)) (lf 981897982156300482) (lf 16712016101)) (node (node (lf 10671579287) (lf 3342685) (lf 10671579287) (lf 10671579287)) (lf 864792845495992488) (lf 5704933445) (lf 17114718415)) (node (node (lf 8412526040113556504708) (lf 3309953) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356211759) (lf 123709890978005) (lf 16980353213)))) (node (node (node (node (lf 286739) (lf 70927023841345) (lf 286739) (lf 286739)) (node (lf 127005338427555) (lf 15301640197) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117039) (lf 1826911)) (node (node (lf 927837191354318982) (lf 3490073) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8707709976289488486564) (lf 12080021528) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377182403) (lf 13134550210374361710628)) (node (node (lf 10404369013426501156891) (lf 3162431) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11437260579666835947558) (lf 128655746220096) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 15906513101) (lf 13355938164705535475754)) (node (node (lf 123708011454623) (lf 3359083) (lf 123708011454623) (lf 123708011454623)) (lf 1548349) (lf 1622166) (lf 1071986469257216176))) (node (node (node (lf 303109) (lf 17249050873) (lf 303109) (lf 303109)) (node (lf 89464347826477860678565896) (lf 12214255623) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 96718788228421268288176160) (lf 140202833862815)) (node (node (lf 5570256915) (lf 3457315) (lf 5570256915) (lf 5570256915)) (node (lf 11745452199) (lf 105564391079976) (lf 11745452199) (lf 11745452199)) (lf 15503777987) (lf 61029808136231)) (node (node (lf 6241361941) (lf 3211591) (lf 6241361941) (lf 6241361941)) (node (lf 66524279136309) (lf 136354072559706) (lf 66524279136309) (lf 66524279136309)) (lf 14966989007) (lf 16980484331)) (node (node (lf 11476967587) (lf 3473779) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 52232909905947) (lf 17181909176))) (node (node (node (lf 237585) (lf 3293443) (lf 237585) (lf 237585)) (node (lf 96218878664867) (lf 17046683655) (lf 96218878664867) (lf 96218878664867)) (lf 106115288670369) (lf 123710025212065)) (node (node (lf 99516339626131) (lf 3195179) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460911) (lf 125356405981236) (lf 12953460911) (lf 12953460911)) (lf 58829174300739) (lf 66527500754985)) (node (node (lf 6375612447) (lf 3375445) (lf 6375612447) (lf 6375612447)) (node (lf 66524279021593) (lf 138553901154406) (lf 66524279021593) (lf 66524279021593)) (lf 15101206733) (lf 69826438324271)) (node (node (lf 99517145063587) (lf 3473789) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 51133398294605) (lf 70926889361469))) (node (node (node (lf 647185) (lf 3162383) (lf 647185) (lf 647185)) (node (lf 3288703013) (lf 14630920282) (lf 3288703013) (lf 3288703013)) (lf 13356277955) (lf 7181492323)) (node (node (lf 819742003734659206) (lf 3473717) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 33538661834789) (lf 139650191573046) (lf 33538661834789) (lf 33538661834789)) (lf 1053962173398212802) (lf 136904835899561)) (node (node (lf 14966579351) (lf 3408225) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 46734814781461) (lf 140203773452495)) (node (node (lf 56627600613411) (lf 196613) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956063) (lf 121510733455565) (lf 70927023726655)))) (node (node (node (node (lf 1204357) (lf 70926889590881) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 16643981317) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551866551) (lf 69825498701903)) (node (node (lf 663569) (lf 3277083) (lf 663569) (lf 663569)) (node (lf 4228259887) (lf 14227767320) (lf 4228259887) (lf 4228259887)) (lf 125908377247941) (lf 128108474179749)) (node (node (lf 837756402579759250) (lf 3375425) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579116744491030) (lf 119860995244116) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 8707854109071898132676) (lf 1941613)) (node (node (lf 1008911880453079184) (lf 3506539) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 68723839311931) (lf 6510256153) (lf 811091))) (node (node (node (lf 1351813) (lf 141304224555201) (lf 1351813) (lf 1351813)) (node (lf 128105521225897) (lf 14227767303) (lf 128105521225897) (lf 128105521225897)) (lf 106115691421873) (lf 17114587343)) (node (node (lf 10403111059) (lf 3309861) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 125355600674856) (lf 16040452263) (lf 16040452263)) (lf 13356277897) (lf 13208364209366475784230)) (node (node (lf 10537361557) (lf 3195211) (lf 10537361557) (lf 10537361557)) (node (lf 31339772715033) (lf 126458870415456) (lf 31339772715033) (lf 31339772715033)) (lf 16040714443) (lf 15906676941)) (node (node (lf 29139809902627) (lf 3408249) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187757) (lf 12765570287955625000986) (lf 2072811))) (node (node (node (lf 630813) (lf 3449251) (lf 630813) (lf 630813)) (node (lf 102816082649251) (lf 11275477032) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595480224) (lf 141302345474257)) (node (node (lf 810733704834072708) (lf 3326251) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7084346957107568115856) (lf 138550545711156) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12175328513094859710530) (lf 15638257893)) (node (node (lf 4228112407) (lf 3178841) (lf 4228112407) (lf 4228112407)) (node (lf 136901614297269) (lf 139653681234026) (lf 136901614297269) (lf 136901614297269)) (lf 6107603027) (lf 13503584176538449985582)) (node (node (lf 125906229436579) (lf 3383707) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401697948) (lf 68725718605853) (lf 1711438235534327868))) (node (node (node (lf 385055) (lf 3293455) (lf 385055) (lf 385055)) (node (lf 7315234853) (lf 15302008932) (lf 7315234853) (lf 7315234853)) (lf 1613893) (lf 7181459491)) (node (node (lf 1677910025) (lf 3408183) (lf 1677910025) (lf 1677910025)) (node (lf 11363446580124630417428) (lf 123157785346106) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241755211) (lf 1908905)) (node (node (lf 35736342749213) (lf 3309923) (lf 35736342749213) (lf 35736342749213)) (lf 33539064487979) (lf 51132995510293) (lf 16040960209)) (node (node (lf 56628540137507) (lf 12080685108) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705583) (lf 139103322218709) (lf 1720445434923302974)))) (node (node (node (node (lf 1335431) (lf 14167680481138641207360) (lf 1335431) (lf 1335431)) (node (lf 31338833174565) (lf 17046741118) (lf 31338833174565) (lf 31338833174565)) (lf 9371810785588751548590) (lf 12913153249393756454942)) (node (node (lf 1712273) (lf 3440927) (lf 1712273) (lf 1712273)) (node (lf 7449468971) (lf 15435874328) (lf 7449468971) (lf 7449468971)) (lf 1468216364241534982) (lf 127558718357668)) (node (node (lf 2214830107) (lf 3547567) (lf 2214830107) (lf 2214830107)) (node (lf 104465954168982) (lf 128657088397396) (lf 104465954168982) (lf 104465954168982)) (lf 7449747535) (lf 68726792478797)) (node (node (lf 6644080675) (lf 3211631) (lf 6644080675) (lf 6644080675)) (lf 68723570860077) (lf 1794139) (lf 2039929))) (node (node (node (lf 319495) (lf 17248821441) (lf 319495) (lf 319495)) (node (lf 8560118009301034107016) (lf 15033171975) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691389089) (lf 6510338141)) (node (node (lf 29138736029715) (lf 3309863) (lf 29138736029715) (lf 29138736029715)) (node (lf 26941189365801) (lf 138549740404776) (lf 26941189365801) (lf 26941189365801)) (lf 114362498449544) (lf 130857454854310)) (node (node (lf 14832378013) (lf 3490125) (lf 14832378013) (lf 14832378013)) (node (lf 35737953542169) (lf 139653010145376) (lf 35737953542169) (lf 35737953542169)) (lf 8781650092566125297862) (lf 139104127590605)) (node (node (lf 29140078370853) (lf 3506553) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665309) (lf 14967087323) (lf 2089179))) (node (node (node (lf 1417361) (lf 3383707) (lf 1417361) (lf 1417361)) (node (lf 1053937981860438178) (lf 12215001142) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4765294659) (lf 1153045214564941984)) (node (node (lf 30238247673875) (lf 3244337) (lf 30238247673875) (lf 30238247673875)) (node (lf 3557187603) (lf 116560447045686) (lf 3557187603) (lf 3557187603)) (lf 129206375243971) (lf 15638257833)) (node (node (lf 10805829787) (lf 3391835) (lf 10805829787) (lf 10805829787)) (lf 106115288703145) (lf 6107586579) (lf 16040943791)) (node (node (lf 125906229502117) (lf 3506559) (lf 125906229502117) (lf 125906229502117)) (lf 35738356244535) (lf 68725718556749) (lf 17249050845))) (node (node (node (lf 1302673) (lf 3178773) (lf 1302673) (lf 1302673)) (node (lf 11611234469) (lf 15704662122) (lf 11611234469) (lf 11611234469)) (lf 11953868503918561476612) (lf 57731139264549)) (node (node (lf 3825410069) (lf 3211577) (lf 3825410069) (lf 3825410069)) (node (lf 103915996881045) (lf 136351925076026) (lf 103915996881045) (lf 103915996881045)) (lf 7315628109) (lf 61030211084363)) (node (node (lf 35736342732825) (lf 3457381) (lf 35736342732825) (lf 35736342732825)) (lf 34638576115739) (lf 120960574849172) (lf 16040730801)) (node (node (lf 88859811120685952352403462) (lf 12885426181) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 96111964126363120197550110) (lf 139103053717709) (lf 141304358887647))))) (node (node (node (node (node (lf 155655) (lf 2105473) (lf 155655) (lf 155655)) (node (lf 127005338443943) (lf 14630821978) (lf 127005338443943) (lf 127005338443943)) (lf 106115691372719) (lf 9298167940976811278492)) (node (node (lf 1433759) (lf 3211543) (lf 1433759) (lf 1433759)) (node (lf 12684992677) (lf 17046683665) (lf 12684992677) (lf 12684992677)) (lf 14295802051) (lf 57731139018789)) (node (node (lf 50031738707987) (lf 3522875) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 123158187999296) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480331) (lf 61030076801067)) (node (node (lf 87046200935750735069642768) (lf 3424615) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 11584825526706189451290) (lf 14966907031) (lf 15638077617))) (node (node (node (lf 873787397950718084) (lf 17249067233) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582308) (lf 11274616839) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1581121) (lf 17114603743)) (node (node (lf 1812127763) (lf 3359011) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 98967321215016) (lf 11879702695) (lf 11879702695)) (lf 15503843527) (lf 57731273482279)) (node (node (lf 4093911069) (lf 3293509) (lf 4093911069) (lf 4093911069)) (node (lf 35737953558581) (lf 125358956118106) (lf 35737953558581) (lf 35737953558581)) (lf 7449731143) (lf 13429788191944845393964)) (node (node (lf 6644129827) (lf 3359091) (lf 6644129827) (lf 6644129827)) (lf 68723839311917) (lf 51133398278171) (lf 141303956185273))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 10994520702001000833058) (lf 16643981319) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115557171361) (lf 106390194929471084095471648)) (node (node (lf 46732801155093) (lf 3506473) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783085) (lf 116560312827956) (lf 106114751783085) (lf 106114751783085)) (lf 50033081294923) (lf 1908841)) (node (node (lf 1302559) (lf 3227987) (lf 1302559) (lf 1302559)) (node (lf 35737953443865) (lf 139653278580836) (lf 35737953443865) (lf 35737953443865)) (lf 15101206735) (lf 61030076833871)) (node (node (lf 88255274378863047984037892) (lf 3391869) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472885) (lf 53332555817037) (lf 1144052859522465978))) (node (node (node (lf 918828892453732484) (lf 3260685) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3020251173) (lf 14227767313) (lf 3020251173) (lf 3020251173)) (lf 5570650179) (lf 7181475939)) (node (node (lf 10671546515) (lf 3375413) (lf 10671546515) (lf 10671546515)) (node (lf 3959840787) (lf 128655075131446) (lf 3959840787) (lf 3959840787)) (lf 1053955576194228418) (lf 1908965)) (node (node (lf 12819095707) (lf 3318163) (lf 12819095707) (lf 12819095707)) (lf 1116994424628740264) (lf 5704933397) (lf 17114718383)) (node (node (lf 8412526040113757855876) (lf 1089543) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356211743) (lf 123709890977997) (lf 141304224653533)))) (node (node (node (node (lf 548883) (lf 70927023808609) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 15435874309) (lf 127005875298467) (lf 127005875298467)) (lf 140200686117023) (lf 53332690034767)) (node (node (lf 139273) (lf 3162395) (lf 139273) (lf 139273)) (node (lf 1433647) (lf 12214255640) (lf 1433647) (lf 1433647)) (lf 14295867589) (lf 13134568224772871192612)) (node (node (lf 87421711769747) (lf 3277119) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437260579666835947542) (lf 136352327729216) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14832738501) (lf 13355929156955920744490)) (node (node (lf 123708011454621) (lf 3391851) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026805) (lf 14899789974) (lf 1153052362329948336))) (node (node (node (lf 565253) (lf 141304224751841) (lf 565253) (lf 565253)) (node (lf 128104984289447) (lf 12214919222) (lf 128104984289447) (lf 128104984289447)) (lf 96718788228421268019740704) (lf 14967070927)) (node (node (lf 82814444134824463330082835) (lf 3522851) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819226795) (lf 116559507521576) (lf 12819226795) (lf 12819226795)) (lf 15503843527) (lf 13208364209916567371846)) (node (node (lf 6241624093) (lf 3227975) (lf 6241624093) (lf 6241624093)) (node (lf 35737953558569) (lf 138553095848026) (lf 35737953558569) (lf 35737953558569)) (lf 16040730831) (lf 15906726093)) (node (node (lf 11476983971) (lf 3539315) (lf 11476983971) (lf 11476983971)) (lf 95507501207548606221221916) (lf 52232909840411) (lf 16712007864))) (node (node (node (lf 368657) (lf 3326211) (lf 368657) (lf 368657)) (node (lf 102816082665643) (lf 196625) (lf 102816082665643) (lf 102816082665643)) (lf 7121298999747529801888) (lf 141302345490641)) (node (node (lf 117108525670547) (lf 3244331) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686313) (lf 126455917625396) (lf 11879686313) (lf 11879686313)) (lf 58829979639883) (lf 66527500738601)) (node (node (lf 2080595991) (lf 3391829) (lf 2080595991) (lf 2080595991)) (node (lf 94300641436780481642561560) (lf 139653412798566) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 1712333) (lf 69826438291535)) (node (node (lf 125905424130211) (lf 3506557) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 68725718605909) (lf 68726792364093))) (node (node (node (lf 253959) (lf 3211535) (lf 253959) (lf 253959)) (node (lf 4094042157) (lf 15033171985) (lf 4094042157) (lf 4094042157)) (lf 13624713411) (lf 6913024067)) (node (node (lf 18143619768341) (lf 3506485) (lf 18143619768341) (lf 18143619768341)) (node (lf 33538930286629) (lf 105565599039546) (lf 33538930286629) (lf 33538930286629)) (lf 1679437) (lf 15638241449)) (node (node (lf 14966841503) (lf 3440993) (lf 14966841503) (lf 14966841503)) (lf 34638710399027) (lf 6241820741) (lf 140203773452463)) (node (node (lf 30239724216359) (lf 1089560) (lf 30239724216359) (lf 30239724216359)) (lf 34638576148527) (lf 139103053766869) (lf 69826438225983)))) (node (node (node (node (lf 1335429) (lf 70926889590849) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 16644087928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551833775) (lf 69825498701855)) (node (node (lf 1187977) (lf 3440925) (lf 1187977) (lf 1187977)) (node (lf 7449485359) (lf 14630469656) (lf 7449485359) (lf 7449485359)) (lf 8412670172895966150788) (lf 130307497435301)) (node (node (lf 981871590655615122) (lf 3408193) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101717107859607) (lf 123159530176596) (lf 101717107859607) (lf 101717107859607)) (lf 1695823) (lf 68726792478821)) (node (node (lf 1335331) (lf 3178861) (lf 1335331) (lf 1335331)) (lf 33539064504365) (lf 8120868889) (lf 811059))) (node (node (node (lf 1613957) (lf 17249018081) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034123428) (lf 14228185172) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421857) (lf 17114587295)) (node (node (lf 84672462880915) (lf 3162407) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040583343) (lf 126455112319016) (lf 16040583343) (lf 16040583343)) (lf 15638077637) (lf 131407277777063)) (node (node (lf 14832345243) (lf 3293515) (lf 14832345243) (lf 14832345243)) (node (lf 66524279136297) (lf 128657893703776) (lf 66524279136297) (lf 66524279136297)) (lf 14966972615) (lf 15906676909)) (node (node (lf 55528088969251) (lf 3424633) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187741) (lf 12765570287955624935450) (lf 2072795))) (node (node (node (lf 630829) (lf 3482023) (lf 630829) (lf 630829)) (node (lf 129204361715875) (lf 12080021521) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933327044768) (lf 123709890896033)) (node (node (lf 954848892909928580) (lf 3522861) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3691421747) (lf 139650057355316) (lf 3691421747) (lf 3691421747)) (lf 120410416455883) (lf 128108608659625)) (node (node (lf 6375596055) (lf 3227993) (lf 6375596055) (lf 6375596055)) (node (lf 106115288719529) (lf 138555109113976) (lf 106115288719529) (lf 106115288719529)) (lf 5704933443) (lf 16040943847)) (node (node (lf 99517413531813) (lf 3408255) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401632412) (lf 68725987057749) (lf 14020102025498287898684))) (node (node (node (lf 647199) (lf 3326223) (lf 647199) (lf 647199)) (node (lf 7315365933) (lf 15435874321) (lf 7315365933) (lf 7315365933)) (lf 55530505150531) (lf 106993846205060452603936802)) (node (node (lf 3825410071) (lf 3424567) (lf 3825410071) (lf 3825410071)) (node (lf 11363464594523139899412) (lf 125356808634426) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315497035) (lf 16712016041)) (node (node (lf 35736342749209) (lf 3375461) (lf 35736342749209) (lf 35736342749209)) (lf 33539064487963) (lf 12544200348022960848916) (lf 16040960177)) (node (node (lf 56628540203047) (lf 12214255621) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705567) (lf 123709890928797) (lf 14093889002892771967038)))) (node (node (node (node (lf 1597575) (lf 17249067261) (lf 1597575) (lf 1597575)) (node (lf 57727649128487) (lf 139271) (lf 57727649128487) (lf 57727649128487)) (lf 9371810785588751548574) (lf 15101321435)) (node (node (lf 1543675923) (lf 3178785) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 15704342552) (lf 4228243495) (lf 4228243495)) (lf 1468229558381068294) (lf 129757741613220)) (node (node (lf 1946378261) (lf 3490115) (lf 1946378261) (lf 1946378261)) (node (lf 101167352037526) (lf 136353669906516) (lf 101167352037526) (lf 101167352037526)) (lf 5302214727) (lf 68726792478765)) (node (node (lf 2886000675) (lf 3285391) (lf 2886000675) (lf 2886000675)) (lf 68723570860061) (lf 52233044189267) (lf 70926621024313))) (node (node (node (lf 581639) (lf 9482770506747171569856) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 15301640199) (lf 1400875) (lf 1400875)) (lf 141300197744825) (lf 6510338129)) (node (node (lf 46730922074131) (lf 3375401) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737416622121) (lf 139649252048936) (lf 35737416622121) (lf 35737416622121)) (lf 1044949476048404616) (lf 1071984270166769830)) (node (node (lf 12684861589) (lf 3490127) (lf 12684861589) (lf 12684861589)) (node (lf 66524816023605) (lf 126459138850916) (lf 66524816023605) (lf 66524816023605)) (lf 1712209) (lf 139104127590573)) (node (node (lf 55528357437477) (lf 3539321) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021037) (lf 14967070875) (lf 2089147))) (node (node (node (lf 1679505) (lf 3227913) (lf 1679505) (lf 1679505)) (node (lf 1053944579064430763) (lf 12482723857) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5033730115) (lf 9445746397716005126304)) (node (node (lf 30238650343447) (lf 3260721) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959873587) (lf 119858981978166) (lf 3959873587) (lf 3959873587)) (lf 129207314784459) (lf 16712016103)) (node (node (lf 10805829783) (lf 3440987) (lf 10805829783) (lf 10805829783)) (lf 136902151184565) (lf 12470404363979179180050) (lf 17114718439)) (node (node (lf 6641602578041397330052) (lf 3539327) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356244527) (lf 68725718556701) (lf 17249050813))) (node (node (node (lf 1433745) (lf 3195157) (lf 1433745) (lf 1433745)) (node (lf 15906218155) (lf 16643981329) (lf 15906218155) (lf 15906218155)) (lf 11953940561512599404548) (lf 59930162520133)) (node (node (lf 84626873552489231146975240) (lf 3359035) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103366442524836) (lf 138550948364346) (lf 103366442524836) (lf 103366442524836)) (lf 100344827939109294114947140) (lf 61030211084331)) (node (node (lf 53328528777241) (lf 3506533) (lf 53328528777241) (lf 53328528777241)) (lf 34638576050203) (lf 14765695124) (lf 17248919761)) (node (node (lf 96218610196643) (lf 12885991488) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405495) (lf 139103053717661) (lf 141304358756543))))) (node (node (node (node (node (lf 286727) (lf 70927023841401) (lf 286727) (lf 286727)) (node (lf 127005875314855) (lf 15033171973) (lf 127005875314855) (lf 127005875314855)) (lf 106115691372703) (lf 9298154428528259072156)) (node (node (lf 1695903) (lf 3227927) (lf 1695903) (lf 1695903)) (node (lf 15906218149) (lf 17046839422) (lf 15906218149) (lf 15906218149)) (lf 15369543875) (lf 13134568226422340206660)) (node (node (lf 10404224882845128286226) (lf 3178813) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1499191) (lf 125357211287616) (lf 1499191) (lf 1499191)) (lf 14027432133) (lf 58830516477995)) (node (node (lf 106113677910173) (lf 3457383) (lf 106113677910173) (lf 106113677910173)) (lf 11584834533905444192282) (lf 1818822) (lf 1153052362330144976))) (node (node (node (lf 73733) (lf 17249067201) (lf 73733) (lf 73733)) (node (lf 89464347826474012186542088) (lf 12080021511) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 96718788228421268288241712) (lf 15101321375)) (node (node (lf 5570224147) (lf 3391779) (lf 5570224147) (lf 5570224147)) (node (lf 12819243183) (lf 100066832859176) (lf 12819243183) (lf 12819243183)) (lf 1892551) (lf 61029942616103)) (node (node (lf 6241394717) (lf 3342661) (lf 6241394717) (lf 6241394717)) (node (lf 31339772813353) (lf 126458467762266) (lf 31339772813353) (lf 31339772813353)) (lf 7449862223) (lf 13429788191944442740780)) (node (node (lf 87650737709102135901454371) (lf 3391859) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311901) (lf 51133398212635) (lf 17181909224))) (node (node (node (lf 9739988966106397196292) (lf 3227907) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994736874783114616866) (lf 16644104312) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557105825) (lf 123710025212113)) (node (node (lf 46732801187861) (lf 3522857) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702701) (lf 119858847760436) (lf 11879702701) (lf 11879702701)) (lf 58829979623499) (lf 66527500755045)) (node (node (lf 2214846491) (lf 3277139) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023593) (lf 128658296356966) (lf 66524816023593) (lf 66524816023593)) (lf 1712335) (lf 61030076833839)) (node (node (lf 88255274414894044026257412) (lf 3416479) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139101174472877) (lf 68725987057755) (lf 2072701))) (node (node (node (lf 253969) (lf 3293453) (lf 253969) (lf 253969)) (node (lf 4094009387) (lf 14228267092) (lf 4094009387) (lf 4094009387)) (lf 6644392003) (lf 6778806339)) (node (node (lf 12282159251) (lf 3391797) (lf 12282159251) (lf 12282159251)) (node (lf 92484965266054652776169490) (lf 136351656640566) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1053962173398221003) (lf 15638241449)) (node (node (lf 14966579355) (lf 3342687) (lf 14966579355) (lf 14966579355)) (lf 1116998273120780456) (lf 51132995625029) (lf 131407411994831)) (node (node (lf 1368103) (lf 139269) (lf 1368103) (lf 1368103)) (lf 69823350956087) (lf 139103322218715) (lf 1153060608667254972)))) (node (node (node (node (lf 548899) (lf 70927023808577) (lf 548899) (lf 548899)) (node (lf 127005875364007) (lf 15704342533) (lf 127005875364007) (lf 127005875364007)) (lf 105015911309487) (lf 69825498701915)) (node (node (lf 270353) (lf 3195163) (lf 270353) (lf 270353)) (node (lf 3288719403) (lf 12482723864) (lf 3288719403) (lf 3288719403)) (lf 15369609413) (lf 13134568226422339960868)) (node (node (lf 102815008792731) (lf 3309887) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437233557518980268054) (lf 138551351017536) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15906480325) (lf 13355938164155175485482)) (node (node (lf 864779649745649808) (lf 3441003) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738222026797) (lf 14899789974) (lf 1153052362061512880))) (node (node (node (lf 1122437) (lf 17249050849) (lf 1122437) (lf 1122437)) (node (lf 101716168335497) (lf 12482723847) (lf 101716168335497) (lf 101716168335497)) (lf 96718788228420168508112928) (lf 17114587355)) (node (node (lf 10134659219) (lf 3178789) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 119858042454056) (lf 16040452267) (lf 16040452267)) (lf 14027382981) (lf 13208364209916567371814)) (node (node (lf 85837127663781805736280084) (lf 3342663) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35737953558553) (lf 139652607492186) (lf 35737953558553) (lf 35737953558553)) (lf 13893198023) (lf 15906726061)) (node (node (lf 93469629776035) (lf 3252619) (lf 93469629776035) (lf 93469629776035)) (lf 95509714830349899919622172) (lf 50033349713947) (lf 140754200363192))) (node (node (node (lf 630801) (lf 3350935) (lf 630801) (lf 630801)) (node (lf 102815948431523) (lf 1187864) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595545776) (lf 123710025113761)) (node (node (lf 117110136283283) (lf 3260715) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460909) (lf 128654940913716) (lf 12953460909) (lf 12953460909)) (lf 58829979607107) (lf 15638257893)) (node (node (lf 4228112411) (lf 3424597) (lf 4228112411) (lf 4228112411)) (node (lf 106115288719541) (lf 136355146301546) (lf 106115288719541) (lf 106115288719541)) (lf 15101206733) (lf 69826438291503)) (node (node (lf 99517413499043) (lf 3539325) (lf 99517413499043) (lf 99517413499043)) (lf 7084401006900703232156) (lf 51133398294557) (lf 1711438235534458972))) (node (node (node (lf 385031) (lf 3244303) (lf 385031) (lf 385031)) (node (lf 7315267629) (lf 15033573472) (lf 7315267629) (lf 7315267629)) (lf 13624729795) (lf 6913024035)) (node (node (lf 1677910037) (lf 3522869) (lf 1677910037) (lf 1677910037)) (node (lf 11363464596172608782372) (lf 116560715481146) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436448843) (lf 2040041)) (node (node (lf 8191210140627843104918) (lf 3490145) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399019) (lf 6241820693) (lf 9372022478413690945710)) (node (node (lf 56628003282983) (lf 11274616837) (lf 56628003282983) (lf 56628003282983)) (lf 34638576148511) (lf 121510733455517) (lf 1720445434923434078)))) (node (node (node (node (lf 1597573) (lf 70926889394241) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 16912449541) (lf 1384489) (lf 1384489)) (lf 140200551833759) (lf 69825364451407)) (node (node (lf 1319057) (lf 3490077) (lf 1319057) (lf 1319057)) (node (lf 3154468903) (lf 15033171992) (lf 3154468903) (lf 3154468903)) (lf 1630279) (lf 129757943210180)) (node (node (lf 981886983952629915) (lf 3440961) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015642742935) (lf 125358553464916) (lf 105015642742935) (lf 105015642742935)) (lf 5436465227) (lf 59930565189709)) (node (node (lf 2617548835) (lf 3309933) (lf 2617548835) (lf 2617548835)) (lf 33539064504349) (lf 8120967193) (lf 679987))) (node (node (node (lf 73735) (lf 17249018049) (lf 73735) (lf 73735)) (node (lf 8560081976655523119240) (lf 14630469639) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744829) (lf 9371954918371161129118)) (node (node (lf 1220629) (lf 3211559) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 128654135607336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027366537) (lf 131407143297191)) (node (node (lf 10805813397) (lf 3342667) (lf 10805813397) (lf 10805813397)) (node (lf 66524279136281) (lf 136354475212896) (lf 66524279136281) (lf 66524279136281)) (lf 16040714439) (lf 16980484301)) (node (node (lf 29140078338083) (lf 3449251) (lf 29140078338083) (lf 29140078338083)) (lf 139101174472891) (lf 12765561280206010400794) (lf 2072763))) (node (node (node (lf 9887797121271134814212) (lf 3514795) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167055019) (lf 12080783412) (lf 129205167055019) (lf 129205167055019)) (lf 9445602263833815416992) (lf 1153045214564942032)) (node (node (lf 1237015) (lf 3178801) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 102266795671606) (lf 3959857203) (lf 3959857203)) (lf 129206509478091) (lf 16712016103)) (node (node (lf 6375858207) (lf 3277145) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184567) (lf 139654620758136) (lf 136902151184567) (lf 136902151184567)) (lf 5704933395) (lf 17114718443)) (node (node (lf 125905692598437) (lf 3441023) (lf 125905692598437) (lf 125905692598437)) (lf 9298010295745849426076) (lf 68725987057741) (lf 1711436585126035516))) (node (node (node (lf 647215) (lf 3391763) (lf 647215) (lf 647215)) (node (lf 90673421238059478307651620) (lf 15436226662) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55531042021443) (lf 1876069)) (node (node (lf 2214797333) (lf 3473719) (lf 2214797333) (lf 2214797333)) (node (lf 11363464596172608667668) (lf 126456320278586) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6241755205) (lf 1925227)) (node (node (lf 53328528793625) (lf 3391845) (lf 53328528793625) (lf 53328528793625)) (lf 33539064422427) (lf 121510330671253) (lf 16040927441)) (node (node (lf 88858040197222780681601030) (lf 12214902838) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216672815) (lf 139103322218701) (lf 1720444884026638398)))) (node (node (node (node (lf 1335443) (lf 17249067257) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 1187847) (lf 26940786647049) (lf 26940786647049)) (lf 9371810785588751483038) (lf 123710025195727)) (node (node (lf 1812111379) (lf 3211553) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 16643981336) (lf 7449468967) (lf 7449468967)) (lf 1630403) (lf 1062977070777794724)) (node (node (lf 4093878299) (lf 3539267) (lf 4093878299) (lf 4093878299)) (node (lf 855785096552431766) (lf 138552693194836) (lf 855785096552431766) (lf 855785096552431766)) (lf 6375989323) (lf 68726792429645)) (node (node (lf 3422871587) (lf 3309935) (lf 3422871587) (lf 3422871587)) (lf 35738221977645) (lf 52233044189259) (lf 8658034745))) (node (node (node (lf 1122439) (lf 3162371) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 15435874311) (lf 58827831877675) (lf 58827831877675)) (lf 106115691323553) (lf 6510338081)) (node (node (lf 46732801122323) (lf 3408169) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416605737) (lf 100067638165556) (lf 35737416605737) (lf 35737416605737)) (lf 127556637982856) (lf 127558852591782)) (node (node (lf 14832345237) (lf 3178833) (lf 14832345237) (lf 14832345237)) (node (lf 31339638497305) (lf 128658162139236) (lf 31339638497305) (lf 31339638497305)) (lf 53331750412365) (lf 9298226494919463764140)) (node (node (lf 55528894308389) (lf 3187075) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021021) (lf 999920078253801626) (lf 1925339))) (node (node (node (lf 1417373) (lf 3178765) (lf 1417373) (lf 1417373)) (node (lf 1053944579064422562) (lf 12483436602) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570601027) (lf 1153045214564843680)) (node (node (lf 10256524826167014998022) (lf 3309873) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3691405347) (lf 123157516910646) (lf 3691405347) (lf 3691405347)) (lf 120410416439491) (lf 136904835915945)) (node (node (lf 12819112095) (lf 3490139) (lf 12819112095) (lf 12819112095)) (lf 136901614280873) (lf 1744981) (lf 16040911055)) (node (node (lf 8412490009117514285188) (lf 3178881) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356244511) (lf 105180088500219139439820828) (lf 16980484317))) (node (node (node (lf 1695889) (lf 3227925) (lf 1695889) (lf 1695889)) (node (lf 11879686309) (lf 16644186232) (lf 11879686309) (lf 11879686309)) (lf 11953940565910645915652) (lf 59930162520101)) (node (node (lf 1269787) (lf 3391803) (lf 1269787) (lf 1269787)) (node (lf 103366442524820) (lf 139650460008506) (lf 103366442524820) (lf 103366442524820)) (lf 14027432139) (lf 59930565173323)) (node (node (lf 53330676293661) (lf 3539301) (lf 53330676293661) (lf 53330676293661)) (lf 11584834534455804051498) (lf 14295793812) (lf 15906513073)) (node (node (lf 100616656707747) (lf 14227767301) (lf 100616656707747) (lf 100616656707747)) (lf 106115691405487) (lf 9298167940976811344076) (lf 17114718431))))) (node (node (node (node (node (lf 548871) (lf 70927023841377) (lf 548871) (lf 548871)) (node (lf 100617059360931) (lf 15033475168) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117047) (lf 9298167940976408625308)) (node (node (lf 1695919) (lf 3424537) (lf 1695919) (lf 1695919)) (node (lf 15906349229) (lf 11274616856) (lf 15906349229) (lf 15906349229)) (lf 117111747289283) (lf 13134568226422340206628)) (node (node (lf 10404368998033204142098) (lf 3277117) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 30239992635415) (lf 126456722931776) (lf 30239992635415) (lf 30239992635415)) (lf 14832771277) (lf 13355938164705535475786)) (node (node (lf 123705863954589) (lf 3539303) (lf 123705863954589) (lf 123705863954589)) (lf 855787295844155546) (lf 1818774) (lf 1153052362330144944))) (node (node (node (lf 172037) (lf 141304358772929) (lf 172037) (lf 172037)) (node (lf 89464347826477860678582280) (lf 12080701492) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 96718788228421268288241696) (lf 140202833862863)) (node (node (lf 3422773267) (lf 3424547) (lf 3422773267) (lf 3422773267)) (node (lf 16040468655) (lf 102265856147496) (lf 16040468655) (lf 16040468655)) (lf 13893165251) (lf 61029808365607)) (node (node (lf 4093878293) (lf 3162439) (lf 4093878293) (lf 4093878293)) (node (lf 31339772813337) (lf 128657491050586) (lf 31339772813337) (lf 31339772813337)) (lf 100949364644900102929465414) (lf 15906726117)) (node (node (lf 11208532131) (lf 3424627) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 52232909905995) (lf 140754200363192))) (node (node (node (lf 756683911430455428) (lf 3260675) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10994736881380318609451) (lf 16912449543) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197728417) (lf 141302345490653)) (node (node (lf 83418980732527781374738436) (lf 3162411) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702697) (lf 123157382692916) (lf 11879702697) (lf 11879702697)) (lf 50033081278531) (lf 57731273498665)) (node (node (lf 4228128799) (lf 3342675) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023577) (lf 136354877866086) (lf 66524816023577) (lf 66524816023577)) (lf 15101206735) (lf 69826438324303)) (node (node (lf 95119098552483) (lf 3441021) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472861) (lf 53332555816989) (lf 70926889492541))) (node (node (node (lf 385041) (lf 3326221) (lf 385041) (lf 385041)) (node (lf 7315234859) (lf 14630469649) (lf 7315234859) (lf 7315234859)) (lf 97322144410151951708749891) (lf 6778806307)) (node (node (lf 12282224791) (lf 3424565) (lf 12282224791) (lf 12282224791)) (node (lf 1482805) (lf 138550679928886) (lf 1482805) (lf 1482805)) (lf 1053962173263995074) (lf 16712016101)) (node (node (lf 12819095703) (lf 3375457) (lf 12819095703) (lf 12819095703)) (lf 1116998273120764072) (lf 51132995624981) (lf 131407411994799)) (node (node (lf 30239321546787) (lf 1187973) (lf 30239321546787) (lf 30239321546787)) (lf 69823350956079) (lf 123709890977949) (lf 2089087)))) (node (node (node (node (lf 9518817198302440767492) (lf 70927023611969) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6715398561535624495238) (lf 15704563818) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 105015911309471) (lf 53332690034719)) (node (node (lf 401425) (lf 3244315) (lf 401425) (lf 401425)) (node (lf 3288719399) (lf 12885426200) (lf 3288719399) (lf 3288719399)) (lf 15369674949) (lf 130307766132933)) (node (node (lf 102814874558611) (lf 3350935) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579666835849238) (lf 139650862661696) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15906611405) (lf 1071986469458493610)) (node (node (lf 1008894837821505680) (lf 3457387) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 35738222026781) (lf 8120967253) (lf 1153051262549885104))) (node (node (node (lf 1220741) (lf 17249050817) (lf 1220741) (lf 1220741)) (node (lf 128105521160359) (lf 12885426183) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421881) (lf 14967070879)) (node (node (lf 10403094675) (lf 3227941) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 123156577386536) (lf 12819226791) (lf 12819226791)) (lf 15637995717) (lf 13208337187768711561254)) (node (node (lf 10805813403) (lf 3162443) (lf 10805813403) (lf 10805813403)) (node (lf 66524816023607) (lf 125359358771296) (lf 66524816023607) (lf 66524816023607)) (lf 14966972619) (lf 16980484325)) (node (node (lf 1351717) (lf 3375481) (lf 1351717) (lf 1351717)) (lf 106115557187765) (lf 12765570287955625001034) (lf 2089213))) (node (node (node (lf 368669) (lf 3416479) (lf 368669) (lf 368669)) (node (lf 129204227498147) (lf 11274616849) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595545760) (lf 141302345490593)) (node (node (lf 117110136348821) (lf 3309867) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460905) (lf 136351522422836) (lf 12953460905) (lf 12953460905)) (lf 12175256455500821782594) (lf 136904835916005)) (node (node (lf 6375596059) (lf 3490133) (lf 6375596059) (lf 6375596059)) (node (lf 101717107974313) (lf 138554169589866) (lf 101717107974313) (lf 101717107974313)) (lf 1843409) (lf 13503516619794991923246)) (node (node (lf 125905692565667) (lf 3359103) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401697964) (lf 68725718605901) (lf 1711438235534458940))) (node (node (node (lf 647175) (lf 3260687) (lf 647175) (lf 647175)) (node (lf 4094009381) (lf 15301640209) (lf 4094009381) (lf 4094009381)) (lf 111063963566275) (lf 7181459523)) (node (node (lf 2214797335) (lf 3359031) (lf 2214797335) (lf 2214797335)) (node (lf 11363464596172608782356) (lf 119859250413626) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5167996997) (lf 16712016041)) (node (node (lf 1318945) (lf 3514795) (lf 1318945) (lf 1318945)) (lf 34638710399003) (lf 5704818709) (lf 17248936173)) (node (node (lf 56628540153895) (lf 12080021509) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705591) (lf 123709890928845) (lf 1720445434923434046)))) (node (node (node (node (lf 1204359) (lf 70926620958785) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 17046683653) (lf 26940786663461) (lf 26940786663461)) (lf 7084410014100092207262) (lf 69825364451359)) (node (node (lf 1450129) (lf 3522845) (lf 1450129) (lf 1450129)) (node (lf 4228243499) (lf 15301640216) (lf 4228243499) (lf 4228243499)) (lf 56630151012419) (lf 129757943210148)) (node (node (lf 1286173) (lf 3522881) (lf 1286173) (lf 1286173)) (node (lf 104465954168998) (lf 126458065109076) (lf 104465954168998) (lf 104465954168998)) (lf 6376005711) (lf 59930565189677)) (node (node (lf 2885984291) (lf 3342701) (lf 2885984291) (lf 2885984291)) (lf 68723570860085) (lf 189122443116568) (lf 203416228479026))) (node (node (node (lf 188423) (lf 141303956119745) (lf 188423) (lf 188423)) (node (lf 8560118009301034123400) (lf 14630838362) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691389105) (lf 1843297)) (node (node (lf 15944596496403) (lf 3227943) (lf 15944596496403) (lf 15944596496403)) (node (lf 1450033) (lf 136350717116456) (lf 1450033) (lf 1450033)) (lf 127557309087940) (lf 130857454854342)) (node (node (lf 12684894365) (lf 3457357) (lf 12684894365) (lf 12684894365)) (node (lf 35737953542185) (lf 138553498501216) (lf 35737953542185) (lf 35737953542185)) (lf 16040845519) (lf 16980484269)) (node (node (lf 55528894275619) (lf 3473785) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665325) (lf 12765570287405265141786) (lf 2089195))) (node (node (node (lf 1286289) (lf 3547567) (lf 1286289) (lf 1286289)) (node (lf 837765199746654370) (lf 12214255633) (lf 837765199746654370) (lf 837765199746654370)) (lf 1597507) (lf 1013431976714698912)) (node (node (lf 17044108140563) (lf 3211569) (lf 17044108140563) (lf 17044108140563)) (node (lf 3557187619) (lf 105565330604086) (lf 3557187619) (lf 3557187619)) (lf 120410282221763) (lf 1908967)) (node (node (lf 86441664369572614550798358) (lf 3359067) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136901614297257) (lf 139654889193596) (lf 136901614297257) (lf 136901614297257)) (lf 6107586627) (lf 16040943823)) (node (node (lf 125906229469349) (lf 3473791) (lf 125906229469349) (lf 125906229469349)) (lf 1564735) (lf 68725987057693) (lf 17249050861))) (node (node (node (lf 9961593105864873607174) (lf 3490067) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686315) (lf 15704342545) (lf 11879686315) (lf 11879686315)) (lf 55531042086981) (lf 59930430972003)) (node (node (lf 1677893641) (lf 3522871) (lf 1677893641) (lf 1677893641)) (node (lf 101716973625493) (lf 128655343566906) (lf 101716973625493) (lf 101716973625493)) (lf 7315497029) (lf 61030211084387)) (node (node (lf 53330676293663) (lf 3424613) (lf 53330676293663) (lf 53330676293663)) (lf 34638576115755) (lf 14765695172) (lf 17248936145)) (node (node (lf 88859811084653856798556166) (lf 12482723845) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216672799) (lf 139103322218653) (lf 17249067247)))) (node (node (node (node (lf 1597587) (lf 141304358969569) (lf 1597587) (lf 1597587)) (node (lf 57727649128485) (lf 1187975) (lf 57727649128485) (lf 57727649128485)) (lf 9371810785588483047582) (lf 123710025195679)) (node (node (lf 3422724115) (lf 3244321) (lf 3422724115) (lf 3422724115)) (node (lf 7449600047) (lf 16912449560) (lf 7449600047) (lf 7449600047)) (lf 15503777987) (lf 1892455)) (node (node (lf 6241361947) (lf 3178821) (lf 6241361947) (lf 6241361947)) (node (lf 104465886920854) (lf 139652204838996) (lf 104465886920854) (lf 104465886920854)) (lf 7449731147) (lf 68726792429613)) (node (node (lf 6644097059) (lf 3342703) (lf 6644097059) (lf 6644097059)) (lf 35738221977629) (lf 52233044189211) (lf 8121032761))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (node (lf 58827831894059) (lf 15704342535) (lf 58827831894059) (lf 58827831894059)) (lf 141300197744817) (lf 6510321745)) (node (node (lf 29139004497941) (lf 3424553) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215841098488869093392) (lf 102266661453876) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 127557309087880) (lf 1071984270166769830)) (node (node (lf 14832607389) (lf 3211601) (lf 14832607389) (lf 14832607389)) (node (lf 66524279119913) (lf 136354743648356) (lf 66524279119913) (lf 66524279119913)) (lf 1513254010252525584) (lf 1957999)) (node (node (lf 55528894341157) (lf 3219847) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138605) (lf 1810525) (lf 1925307))) (node (node (node (lf 1679517) (lf 3195149) (lf 1679517) (lf 1679517)) (node (lf 1417261) (lf 12885426193) (lf 1417261) (lf 1417261)) (lf 5033746499) (lf 1153045214430625952)) (node (node (lf 10256632915856606773254) (lf 3195187) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3691405331) (lf 125356540198966) (lf 3691405331) (lf 3691405331)) (lf 129206509461699) (lf 15638257833)) (node (node (lf 14966595743) (lf 3277149) (lf 14966595743) (lf 14966595743)) (lf 136902151184553) (lf 6241820755) (lf 16040911023)) (node (node (lf 8412526037914533249156) (lf 3211649) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823350956091) (lf 105181121531399715324264476) (lf 16980484285))) (node (node (node (lf 1302663) (lf 3277077) (lf 1302663) (lf 1302663)) (node (lf 12685025453) (lf 16912449553) (lf 12685025453) (lf 12685025453)) (lf 11953940565911115702276) (lf 59930430971973)) (node (node (lf 50031738724379) (lf 3440955) (lf 50031738724379) (lf 50031738724379)) (node (lf 101167217803412) (lf 116561118134336) (lf 101167217803412) (lf 101167217803412)) (lf 13758980293) (lf 59930565173291)) (node (node (lf 53330676293657) (lf 3359079) (lf 53330676293657) (lf 53330676293657)) (lf 11584834534455804051482) (lf 120960574849172) (lf 17248886993)) (node (node (lf 127004935774371) (lf 14228168788) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405471) (lf 8265136760400524181660) (lf 17114587327))))))
set_option maxRecDepth 524288 in
private def p2451166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x350e04c80971052350636a878c9a7f163c53e8d3d905230da69dc7110d0934e604c80931a6f129436d84be9a6b030c1784d3383de1ab2692c6471a4a34c661b8a7c980307bc3cb86ad18022692697c3091a5b2754479c9b511e534ae4ea8d29936a260a693c79713462164471897305e215bc3444d2594ca348e2c98a4c9a43016c02b86070c36181268fc72f0d2d34761a88a549a3707bc5284d19837a0bd25eec1bd17b9345e39f86aa9a2b025c04983571999344e1ae87a69a232e4c3434d0f84161b02686c20b0d79342e3da87b314ba29a45fec3df17f934264ed8917884e215e42b89169a0f1d043554d0585b60c2a5b1cb6312ed340e1a882fa9a03025c0498357047133fe3a086ac99fb0d3422a4cfb8e7e1ab267cc4cd0b6d33de1ec830a99eb204c6784cf388e215fa678c7130f9d2e0e0f786ae908326fc4204b8182fe10b2421c84308ea2e0a468cb8100ed213646884cf109a24d2677c26f04d210b2676c2d3061532663a08c9899d702fc1774ce98716109a673c33b05aa0e2c1764ce58eda1e2a671c6df0d6d217642e805499c318243fa483f9072298241ec83f1079337e1eb838908a13376388878e9977025c65d4cdb880e114a66cc3a110261f4266bc0c305dd335603b874f10e2258c4ce4cd3847a09042d885af01fe040c26684c516f924be4de892e87a311ac27f8492879f0f4402e83ce99a319843318b470ea62d32667c7d1138221644e78b6c98af153462b4ccd840a08da5f7c3c717dd332e3af82090d7133261a98316998f062c2fb8658993f12ac64f4cc58a1e018c2fb873c998712a466186b70b1a1d7c3ae80e70111330e01084a90d6e1af43af820e9983142c2494cbf8ebe1e3265ec095013219745364cbb80b2016c04c873d0f1d32e63d787b316aa18345944cb782b6059c22849898faa270442c898913461c1c2d38796996b1d84659c5450f1932c61e182fc995f128c35b4cad8c421952655c75f174932a64db87a098ef23b463b87a0994f0b3c2264ca58a9e12fa651c54f0ca9328631084a10b15327e3ae86b6993b1b6435c4c9b941a1c4c5044c9987ca1fba64bc1e50d71325619087ac99271f34648cbe31381323e34a87e30aed323660487ec99171bb43d54c8993a225ca643c3e50fe1321641a87a8990725fc4b94c8194163184504490b80ee0fe4437899b121531fe0eb8c7d8dca1a5a63dc1d70dca146639386968a2f145c28c4c1386b2304a63cc4a5097d2fd61ac8bf498ef215c4dd4c75875e0bea439c077109a21ca639c39706fd31c63a587ec98df0d443d54c6d8e62018a462c857118922fe4da88be98d72f8c4b94c6986ae319e37787aa98cb314c3e84c638ef61a72630c02b00522f7262fc72f18bb123c34a4c5b8e6a1cdc09a806298b31cd43c74c578e621e3a5b9c73516e531562038bfa98a72d8c4734c518cc21aaa627c6610d5d31361fd83189897081435c4c49894a1ada623c835187131165f1896698870abc0444c4186a21ea261fc8e51225146628c87ec987b0d6c3d448e5938a239261dc61b0b0d30e637787a692eb27144ba488992de222261bc6ed0f4930d63a086b0986717bc618c48b0aed30be47789d1122130b642889b2911726f44454c2b936626d448a4c298b2a2842613c7f10a4a1fba612c077020e21ac446c9bf1119308e5f287f098431b843d24c1f86a20c62460c3910fa1214e42988c0983b1e5c47189d11345306e243857698331cec0314c1786be1e9a60ac1a904b1304e167845298231f44607c9b1181b27144e14c0b906e1e92604cbe311c5301e36a87a4980b2dd44714c038dde2faa600c84f13012ffe4058bfd8c1a1fc25fdc34d06312fe62a7865c97ef188c2c34bdb97b623025fac2cf08a92fce1c5837c97e3215c4764bef878a018a5f6c9b1138a2394178494f869e0c6a42ac855129d252e4e2894a97d70d743d54be992f223a25f3c35903ae08ca5f2c9af17c727444e74be192fe26ba5efc5c50fa12f76330868897b726844db48b7935a22da5ecc3550f4d2f5e1be88fb90b223ea5eac2d517a700a401382f097a30d543d44bcf894a16225e6c4950b112f2e3718bc9891e13025e3c35b106a1e9a5e2c6250cb92f0e25286bc925726b44954bc18cd21e5a5dfc72f0fc92ef641386230cb92eee2a889fc97730d4418d4bb790661e925dac4a50db61af25d9c891119b266c4664bb185aa0e5c1764baf900a1e824bfc9d112fd2eb633086869757207c3d440eb85a6273c4ea885910a2238c48888f305de109c075830a975324bc4de891e974f1a6434b850d0e66018a5ccc53517312e963ae8088974720143f74ba18cc61c4c3834b9f8cc61c4c5cb8707173b27045cdc9d113112e661598088972f0e8440487ce972b198c3864b9392ea27144d84b91952a030c5634b8f86121ab45c6c8f5130b26844c24b8b83e207cc5b3cb67001d2e260d7869a970f02d4178497990a625e25c2c1ef06112e0e420800e96f7003c0df8b7a970321ac5bfc0551086217a41ec83d001d2df60078b7b80aa20f44de885c96f30c245bbc9af16eb27444774b6f96de21a25b9c73700c52dc64978b6f937a24f25b6c3ef0fdd2dae1d087ce96d312942c24b6780ee21044df886a96cb21ac03b4b6390a2271a5b0c4950d5d2d7e2528b5d840a1af25adc33b15ad2d66194832f1581) (q (ReplayFast.packedGroup 6 0x37f62a486569bc7311c56c8a6513fe2a446fd8c3916360cd43dd8b1f1bc61e844d882cf0de2271422689c319bb0e241da83b307622c74031854b19ba1f3a6fdc8351be137e63a087ec9bef14fc5b7cb6f00ed37d624286949be7075c63a4df196362a4441c8def8b2a2c4a6f6c6090b0937ae2a7818b1bc1379e0ac812f031d311e1a98de7188e2c6a6f4c6e90f4d379e1a9831703fa08046268a3314ca27fc07380e5152202240118595094e2c4c310858489bf137c2374de59072153c3c64de39006201458e82cf076a11326f0cc6d0f1d377e246869498db1ccc6364927937a249a6eec205062d260e4da89830d59376e16d83ef06fd37665b687ef1baf0f7c56b4dd584160c7a20dc16702d6161a20cc41b010610626e9c3870f7e0ab412c4dd18bf617e40314dcf8bea17dc0314dcd80be01841e64dcb8d8a1e845f086ae9b930bfc17d813b01a5371e3dc87c115f9371659687bb15dd370e57b83911611370601986989b7f20546b94dbd865636ee16d83d9061136e640e87a49b6f1bbc6894db5934a1e5a6d9c1ef171f19a45c74db183961a5a6d7c1670b0d36b640e8c06988701046214dab858e1d8c3c64da9805e00cc2be4da78dc21a726d2c2d505a62b526d0c1bd1b4232226d1c6610cc62d12434c9bd10d136865f482ec9b3f11ac2714c838d56320c3424d9b85aa0bb26ccc7130f99355e04c80950cb932f63a986b6929b26d44a64977936a25da02bc0570f6617fa4f3c5911499221e4da888680af17fc4278a8100ae200c65e88071aad015e4f38a591502366c53e85ff109e16fc2c380d500ae366452a4d9d87ca33926ccc7bd0f8229e452e8d57072e333c1f7874119ca29d45308d7d906a301a303c3610f55015e2ff80570bc229b46cd8a7d109e279c5268d5714b236642c380d51502181c6bdc8351879181e52c8a6102fe0cb43e08a5d07220b6c2138c2f0615015e4278d9b14fa026404a805700b635ec3034ce585a635cc1918ce493cf366c53e884f1afa366c53e85ff109e015c02d85bf0c0e161c2c280e5190a279c6abc7b91509287e37087aa93cf2a045268a6d14c205fc50f8c8b14ea015c4f3835106ae29540688a511ae615f44e38471136a35dc4bb8a711a8b19843638d44943f1f9c530807b00f2279c50f84a90046082c3e08a5d083a23041c883df062e270c19089c51aad32161aa8c849b3717fc52685950b2629b42f08a649aa70f5c6a94d9987de36026cbc6690e8234ca6c0c7c114b933964e388f3061523de48c88f697931b145e48a708bff213c04c809500ae016c67285ff1ad21812672c84f16d236046724d9597ca1fb26c0c7d91b0135b66b787f099cb339453e8a751ada29c433086c51b0217c45368a69109e362c405860d1b1a1fb44ea8d93936a260c6c8c6ab1b1f12542c24d8d8132025c39f87410f161ca453c4ce59b0233946c5c7af150933966c58d810fce1ec43ee8099012e01ec03e8c0719c9346e36186ef1a35362e4148d809b1334ac3f64d81909e026404a805700b6180c32e8d81107220cc5308d4914f936064278099012a015c02d86030cba20cc53e8d810d8602646b68a710126361e3628c7914e9361604c80970e221c4c3c4875314f136064278099012a015c02d86030cba36046b84d8383fe1ae26c0c84f00ae016c3018d6d14e22a042df8099012a197440187a11362271441c89c314c21f34460871314ba35fe3df8a789aeb303c3d04d6d9ada015c02d8d750c092f263618bc89afb026404a8d7b906619726bcc3d7062d35de3738bc89aeb1b8c5e44d7387421f426b8c83314f935be5f287a09a37346c3564d6d909e026404a805700b61cbc6b485ff1ad71b8c62e4d69905a19726b3c3df0fdd3596371878e9ac7198c343486d90da01da6b0c6cd0d29357639f878a92db25bc4b64d579226109a5cecb9d0e11354e06a830a9a9f1c4434b4d3f9042025c04a840706aa114a698c3970fa12f2604c80931791348637787a490b329e43aa878a90a31b5c3718a750cc229c2427cd3f150a3484540884f10062014698484f9a9e216442787a914f9213e6a7885114b234fc6908a81150a18242df8d53109d21666a78d3f1a422a0454286090b7e0c8461b8a7d109f026404b8d570d861e844d789b110b2213c4e789c30fda1f3439f87110f15355e04c80971ab92e0e3308b829a9f34fc03e80791a9d354e19a8a4c90a334fc5428d21150218242df885114fa20146a983211a9229846ab8097012a114c22a83d707121fc46afcc910fa1354e6a98d3f1a422a044288a7d150a201430485bf0132025c5d786c31aae35763c7878d0e221cfc6adc7cd1ab332443f64d5790a229f43238d5594da16545264d539a7e3484540885114fa2a1440286090b7e026404b807d00f226bc4d88859109e273c4e187ed0f9a1cfc388878b1a9f191c6a84851991634fc5428d21150218242df807d00f20d541a8835714c22954528880907421f444e089c710b221444e789770fda1cfc6a788331aa316e431a4d4f8132025c3d286c30daa1e2c3708a750e2232245384d219a4201f403c85eb0be218d25e6c0d51799353616982ec9a2f125468b4d4b816a34926a4c347149934fe02b805b0c4618b43d786029a4b11c42be4c89837a2eb2477cc8911dd34866908a651a4a34fc5364d4786421ea26a2c1bd0d11) (ReplayFast.packedGroup 6 0x2ae4e280aa923727144ac48fd938a23f2469c9d111a521d64e88874923327444ab4275923209d243bc91910ed04b648c812c92072464481452792de149a451c96f114522664b7889890e325bc438486792de219a470c96f12b913ee4d084fa834b26840d2479793561e5a46fc9a70f2d234e4d18796915726a43cb467392e219ca2adc9450ab522a64a0855a914f251c2ad48a59286156a293c93b0a4d13ee49b84fa914724e427d4467923a119a44cc91b08cd0b9647082e4912f237c172427591a609d20d2c8a90349225645281a49127229c0d248779156069243ac8a30349055e44c8156825b225c0964871912a04b2437c893025902ae43a80aa90cf21dc055407790e201da431c86f00ed0156433805490c3218402a484b90c60152007c84b001d2126424800e908f211c0074845908a003a075c32701d5320e3308c829987006c6614b8b80722e2a663c6611b9532264068c98986b19a461a453f8d8e322224dc831198d037601b80dc8583023c16042bf811e0afa0c0c08d0301060e0468182818f009c06341c5805207120e0c0290381070e01481c281bf00dc06f41f7807207da0fac03903e907e601c81f8893300ec24c447d8076126a23dc02b08f511e60158478808b00ac23e4025804a0112048c0910a7d11fe015847e9bc30d6c63a4dd386b237ca68ac6dd1a2933060198cc081a300bc06840d3805e034a168c09705a1063604a818c832302540c84047807a011a0c7c095031d2e660218b9881d300fc074420f8082083a0f1c03103c5084e02082128423010410844938066124a0f0c03103c1077601881dc83bf00c40ef41db8062076a6e2c0951bcd367e27f8d9e9ad3371c6e243d180660f42659c6e90f5532ae0bf8339084d2f062a38e008a1314245198a6507fa0ffc0448dfb17820b3c65586d91965337625586c0978314242008b1f146629941fe83ff011233746e9835f08722c6c402880b163a2c4c2a386211ad126964e289a51781374e66e82cf1bf614242008b1f146629941fe83ff011227fc6f08b130a8e2e946e98b1b100a2c745b98e098de21e3a6f0c80b18722c6a66ecb171bf614245198a6507fa0ffc0448cdd1626151c5d28b1b1bc210e4700c6210cb937867008a3314ca14241fe83ff0112151c1678401163e0f5c6e98de11c121e844d9c9b3136a27543f74e0994ca27fc36186c5139e31b458a4e018a120fec6f7cad9066a2a426f0ca6513fe1cfc3a0878b1c4e2c626e9c3b30316115266eccdd06be166a66ec59b1bf630e260bc5370a521e324e7c7870a561e3a2cdce2d1635142628488030b361b0c60b8b1b0f762c7c40287b51639263e1af88351bd11426167850891db26844c745099ba60ec453289ff0766018c6fd85090b361b0c5d28b1b1bc22c7c66e854b13821e3c4e8850d0a1e273c47687ed0886182432c8e0a91db37bc6e983b114ca27fc1d9806311da166c361854910d537be6fd845311da374c1d98a65094a063c7008deb82b616326f0c8ed0eb638226e9c2cf11da37ec7048451146629946558cb702be329e252858c988f16fc304865693872f8c3f648ed8b361b0c53289ff162e23b44e183b30762018c5d28b1b0d8a0b3c2a58de11629270e4768b170b361b0c53289ff13862c6c36282cf162a11445488deb1bdd270e1af8ca691db311c56c8b171c1214242cd86c314ca27fc41a8b1b0d8a209441788390ede2c5458f8b1d1626270c6e98389075e0ecc1d88ac300c60b4c246869d035e0bb44768919139a276c3e886390fd9374e58b859b106a2c6c3628b151c121dbc3618a3314ca27fc34a8697090a12340ea81cb0046018c0878dd29c1337ec2cd86c314ca27fc60b8b1b1c120ecc1d8806318920b3c70f4e09859e37ec2cd844d06be2c6c54886c31c11270e1908329138538c617688e7936a239a70fc6c314ca27fc58b86c50a962c546368788931727144c54509859e38c439f859b0d8629944ff8e1f07660ec428480629c3f38c4226835f16361cfc2cd86c30f762c7c624873f0d862c5c3a086c50f0e2c643938b1490d7129425b485f9c461d1c03b886b137e217c70f871b0e320152718c825163e1cfc2cd86c30f7e2c643a08e2f98922c5a716c595152138ae242846e9c53123434e4e278e561cb4031486990d201da712c27b04b1388e2eb8e2187521f4270fc7cf0f9a0ea41d385d500a9387614f829d0611386e1fb8e198c261fc270bc0bf07520bba70ac12905dd219602a896310c9384e388869a9be317145884de3906a2e963778c168a131e1c284878c938737cc561459b9bc60c841af8b1b1be21eec58f8a3314ca166c58b86df059e270c402880b163a2c4c1da8ba508a1270e5198a650f4226c44e289c319ba11447058ba58a9e37940c48cbf1749382e6f78a908b37382c6238ad91bc60c841af8b1b06b22b0c6f882cf0de22a4416987bb0b362c7a66eca6513fe33722cdca6513fe1654589854f0f1e1c447098b1d100a2ebc4d889b30f821efc4e289b516222c644e189a513aa2f043e6859b0fd9384e1da8b731c23062c2284e0f8cc22c52706c61b0b09382e6f1835f16362a4439f82cf0de238266f28dee90832104007492392c6248a6f8cde306be37c2490c9ad1241381e148828f0611381605a82ee9c0717143e64e01889a114c1d9815f031d37fe0f8866d0d59))) (q (ReplayFast.packedGroup 6 0x274c3f88e4506aa3a12755c8a915721ec455a4e01848a233443f48a99d321a3c4548ab1155a380436187a5156e1b1473f8ab29c0318347388ab70f5238046038ab29c030c843318a2313da0b543a08e610fda15642ab89d513a6276c4798d291b22215c5c186ab036e12544208589116a03547318321154a07d41aa828f15520e2c7004e9f84822252738c595150d22a674c868f1151395e72b86c30d961e945a94e5798122c3450a8a7f148e395c5a98c070f522d241aa8e709caf06f4331833f0f4226c44d7897511ca2f8c3438e571b3522a616a88a91d3e18243068b231652198c0de87a50b0a1ea43618495064236444c08d071d53301c5924e9f91523a7c36187a5167e1b1c74e4e9f91523a7c4e987ed0e8230dc74ece9d168d3a965398a3d11a13a7e4548e9f1d4a0c84753c33d0f522a72752c1bd0cc60b546c84ea3831e114274fcc37167d22a616a855d067e3a7c3068b231402299c33181bd0d961e844d8897511ca2474343868905da0bc405087150e2e11741ca88a910b93a7e74f86c30d961b2473f8b3a9d3f0cfc16a87a1136226bc5f187ed0e823a7c3318ea1837a364274fcb3b1d3b1b5c73f4e9b8b7e16ca74cc68f16ae2b4c7238e99186e2d5274ccb430cc60b5455d81bd1b960cfc74ac7a1136236464ba88e50d12352c1784d259a4a1a22347cc210d1e18246c88b3914722cdc5028a6b155e2c8459a8ac70f620cfc30a861716662da474a8b309d2f1a5c7488b029b231a3c3048c211d2e18345568ac516562ca419f87b1164e2da459286c90e8219a43d089b7130a364274bc68f0c1230845aa8a1714922a0c55d8b57165a2b4c3d8833f0c16183c5a88b6916963a5636487a11d1f26c40d289b69d1719bc743c557123906964c282d50cd224742ac855714321ab43a2886d108a09040d881a4943307b40f48b668d1f30847478a19150a2d5c5698e8b0d1e3a1a749c38b05dd1a3e5aa8abb067e2d2c36487a11362239416a8a851432123c2be868f016a3744178873b17113a460d78ce69b2b36543d04e8f9842317c5688ab916a60cfc7458b490d921e844d78be30fda1d045a78e8d8e4e35aa745c6cd1cfd3a262ca8a8898bf1b8c62f4e87891e15dc6e8873b0d293a163d88b089d07123c34c4e81835e1a5a73fcb69179e312429b81690c691a3e347857a9cfb0e4c0dc82ec9cf715642ab810116cd39e6497885c8d1f15dc05a868f05de0e243f24e778dc22f6273acad915fe1cbc3c386b90d2e0b3410581da9ce71fc44e283df157a2f645604e719cda2b9a737c85713b539b64e283ef064a07bc6968e329cd71b8434b4e698d9e1e92733c2ef06fe32ac2138119013a0514732c107018e21f44474e6387de0c2a730c6690e82247472fc9d30fd939763d88b4488df12242374e5b8d9a1ada72cc6cd18b9395e3f887ed0e8e1c5438b83951cab0fcc1f888d09ca71ec45a64e518f520d545474e4f980e2cc2726c10316f9392e43e88609c931b543d34e478f622d42722c3ef0f622b8a721c99d0e9d29a636a8b30811329a400d801700320222720c2d5123938fe442886c9c7b271471dc91d13a538e644e818098130f7c4ae8c090fe138de71b834506762a8a71bcaa9067e2b0271ace3506660cfc55e4e3595460ca4552495d8716257265cccb9166938ce16d83089c3f2cd42e28b289c170f641c884249c032abc5548b81150d37ee06783c105f914be2978aa09be737cc5528349151537ce19a8333150d379e571871315bd375e59c85c51659372e5a186cb157537060af818e9b6b0ab415881ac841308243604da1967e33c45a64d0b808600fc2c4452f951a271454544e98a5e13a267fc17f0c852e0e3348cfe948b2ccc2e28b26946f03a42c449f1946e27c2520c3df07de2b5a51bc7f1138a375a515ca2b14672d443898b4294572d444e88b42944f368c507c7130d0927d65a88b43161e0e4467849f195d6321c56a49d18cc61a12018c0311b8127161f787f0937f2bd457082db07de0df24decb4315762d2c5c18ae8936b122c25c49ad890612e24d5c9ab154a0cb454349ab86860cac54549a9965e165454b499b965e1714591495392a6266c3e649a79346180c2bb49a38afa04f42bb49a181ca0c624cdc7cf072e2b1c2e28ac492e3010c02086c092df06f45d8496385fe0bf414181dc92a7254c3e6495d85aa0cdc0de82ec92b305fc1a1842c92af0b6c1ec832b03de0c24617842492a72bc42e28aee928f06ec5d649458d8e36824a1c80f1a15008e4ff8022928327d44a1493b9426250249cca0f1275243e4f889388113280c487403d805a00f2023c02d008d009604580350049006e00d8088803300640444017802e0222011ca330045250e515802292832914011493b9482008a49cca270045243e51b802281030204011407f80fe008a021c043004501060208022807b00f4011403f807e008a02ac90f00a9003e487800e80ef258c03b484992c62122499c963126522064b1888090c7266c431484b9336212a423c99b108d236e4cd88da914b26b44524845935a211249bc9ad12a522be4d688ae910b26b4442487d935a21f242dc9ad10b5225e4df8896926326fc49848c9937e232243dc9bf10f522a64de88a8921326f448448c7937a231a459c9bd1165237e4da88de912726d4449491d938a36d244ac9c51129) (q (ReplayFast.packedGroup 6 0x218c4488d471e4929a64e38599072e3cac192833714d13cae14c88e705aa366c73e82ef1e4a06c42b1889111be2334794c70304893c9e06282f29ca7163c7294f2585aa3bc417780bd020d14be15c83ef07be14bc7928add17a22c0a792cd471ca3174c69889c711ce0f7c1f782d5072e0bbc0618a699ca22a2a297c52f14d22aba297c52f1d9f3b3c59a452f8a5e3c8e19f8f21867a2a72297c5d31a62271c47382d5072e0bbc061858f15390ae615c852f0f662b4278fc66315993c762c88a889e371b5c6244f1992622d92421cf1711a61a2417088429e2f199c33288408a5f0ae429787b3166d3c3e3a08b3292cb0e2c1ef82d511c623ec5f1837f06fa1fbc3f8814f0532149430cc87312ca1862297c52f1e1e3c562c88a9e8aa7154c2aa884081bf028c06f4f138356095a788c8f113a60c2c74c87f09e1f1ecc15c4ef587163bd2786cb0f07b22ba2785c2f10cc63072784c20b09563bb2783c08b011e08a2782c293053a088a781ce3f01460dfa71fc30b1c3a38fc06e4f019e02163c5854f0193aa239c73e8ef105aa2f4c4ed885713a623f41ef838b1de610941bf837d1b360bbc15d8197017a163c0838a43111e224442288cd1dee091231ec63d084d3bfe0838bb304893bf62c88a8e9df71b845824ef99ca22b5a77bc5530cde237a77ac0c3195630fe61f82ee9de70e2c0bb842691b70274083889111b60afa778c2d5072a0314177452f857214bc773c7b31dcd3bbe0af84509ddb006c00b80409dd70bbc08d837e99f333e41854ee98e1213cc3864ee79dba2d4a772c88d119209141c1809d020d3b8e3938ee18d9a1a5a76fc7bd169d3b762ca8a9e9db71e843648b6916913b6633187150e11393e16a83df0716393a63bc1bd0d9631dc6cd4ed7837a1a3276ac9d51da7239c72bc2ef1c8b02d42bd452f85721ecc58e8ab916ae14bc30487a50b0e035472286e11681391636187a91cae0b540de8e45161a0d5457383ef061623c46c886611da539161ef895d071623944898cab153d14be722852e9caf0c9419b8e569ccf276c42b89d311fa275447382d507be0e2c7334e57867a39445734e4595722c743cc87a51cae1b0c7228ed38daa2d22732c2991849393e177837f084a32ac213809d02320aec063887d10d91a3e04e8e6485731a3c15c8ac3158e30dc2c78ace927b24f404842b98d1e0ae47278ed1966a2c4c767c59315293b36338884116ca0fc43a487ee9d97129436b8cbc9c9f1a3c15c8b13164215447278ec998422cba763c90313b5393e55782d51d8e238c46986611c9d3b1e0de8d4705aa0bc4762c0c315290ae634782b91d8722a458f4ec198422d0a454c59115410ae634788a91c5a0ae275fc33f1cfb0b5473e4e2d8b1e38b2742c2f10ad31e442b4868885730ae458e8b2b16a6183475f87f1138a0f7c7424ebf8c1a17042a88a15148e0b544ea89d313b2237c48d896d0b2216bc2d880ff02060404760852f98422d0215cc2b91d7e14bc736cb1b1ca7164454e452f8fe20f7c1b48e530b2239442974e538fe20f7c4e28aff17a22b6215cc9d31236275416a8e6d163628445218a7b165215442e0860d11be16c42d780ff04eb040c0808e5308ca274c48d89db19a619c426284cb0dfa210441e885d16ca0e4c0dc82b904e93b062328c090cc6199c420800f113a24d40c0864309da14542684e6d9cda3afe3068ebe9cdb39b475fceb516213ae62a9855510793ad62c88a929cdb3ad475c8ebf1d6e16443d28e51152e2a2c3678e6d15313afe4ed885713a6246c47e89d511ce0b541ef838b066e32ac1bf8d9b05de109c1be842517a603fc08181b10372023415d8245119e232c4408865018e170c2a885af11be11944228ebb8f6228fa75cceb905aa1e943d48ebb0aa239842c88a970d9e2a6275dcb1515fe1b3c1aa8b171cda2b6275cc9db10ae0f7c1c58cab0f4a1b8454b4eb59d6a351c0de82d51d763ae275ec6c30f493aee33089d511ce0b541788ebb0186301c54c4ebb980e2c5a75cc9d3123a154475bc7b116313ad64e982d50cc624742a88c0915fe1e943d4835515b239b436a8b1694d3163c55b48a995561644543468f8d1e22a459b8aaf165e2b1c0de82d514d22cd419f86cb0f4226c43d88b330cc63642534c7a90f4a29a4758c7b1166529a6361832105aa2abc0de8b390cc6364447889d314d22c0c1aa8add138a0fbc757c30b1d33182467cc0d50b0d29a659c83df0fde1d0453448a98d1e3a644548ac915a22b1467c87b1159933e63068aa3186e2b3c3658cf90f423ab61a48a8899f31b2c3318a53144a27bc2ae89b1135e25d45f187f10fda0fcc1f8874710da248467c800d03661a1c344871508f133e648d8ead0f2a0b8c1bc8cf910893ab6745891d1d5715644224d6d87be0d146b64e5d86aa2af41f78e3303de301c56548a99d321a3c4548eab1cba3ac475781bd067e0b5436587a11362239417689af17c61fc41b78ead16563ace47282f1016a246c2bd8d910b7e1e442d84ead837a0cfc36588e505e202d448d857b1b2216fc3c885b11d591c8e3918055132d397672e8eb196823a763d88b3c9cbb3abc72e86c30d8e1e9474e4eaf8c1a2cac756c7b1164d39767228e5d16a6301c5a44e5d9ca6301c72e4e45981239b47228b531d0b2c345e88ae69c8b394c3308c09037a0b543d483211b22) (ReplayFast.packedGroup 6 0x2c4456c8aff0b8a34c44e388e712de3b92297c52f16222c6c2e2860d1a62271c4e08c2d17c62ebc3f686c30d921cfc717452f87e20fcc16a83970ba634c42c789c713822ca45088a4314f6239c48c8be30c1a15446cd82ef0fda16bc46f81b1017a119628f846516cd001e0038abb1ca614ba7a7c14b0146041a7a6c39705aa3d2e17780b51a8a34c27a0c2d51e6935162df857a8a5f14bc0038abb05aa0ae41cb8d45138e239c177896f168602d40c08b1e9a8b2c7c55d88cd16aa0e5c6988f4111d225e458f85bf0aee11c47988c07168635145a54f498cc21b1c3444f418b7e3d12466cb1f05aa0e5c63b8b431e820e5c63b8b43119a2c7a7a2c2d51cad309604e80a10706247414b863e800f14bc2cc82b9000e2abc7a28f2d17af29ac5028a3905aa0e5c7538b3517ae271c4e088e711f62f8c177837f0fde1fc4613811b013a3cbc0a78c2497af0b541cb8d310f9e13e45eb8f43023e04a41bf8f4785de239c47f4f459e5a0f7c58183ef15ba3a9c5e88b349e871774425895e9d4f2c4c16a839718ee2cbc7538f41938e239c79ac2ef1e6702d40c04ea796260e5c63b8b2f119b34c4339c5bf1e61001e2978599057219cc00388cd064239967328e6986822a1a732c7a9156d23364f68a4f05aa0e5c77588cd0fe227544e988e7181a23f46cd82ef1a620dfc1be8263032e02742ea886110ca212c45788cf1122070c0838cf100e20912466ceeb1446293c16a83970c2618447a089c71382239c47d8be305de0dfc1be87ef013a3992003c00706420cfc75348a5803224ea003cf350b320b541cb8eeb09f63b544e389c111ce23ec5f18bd31b3639f4177896f06fe0df43f787f10362027414c8613020e223c448887d119a031c12287410e06237c45280071e7229bc7348a729dab0b541cb8d310b7e3d0476a87f09dd70b541cb8eea89f7166416a839709f6271c4e088e711f62f8c5e98d9b1cfa0bbc1bf837d0fde1fc40d8809d0532184c083888f112221f446680c7048a1c0c46f88a5000e3ce42ca8a7a89f70b541cb8d310f9e16fc2ea8bd71e663d043f889d513a6239c47e8bd305de25bc1bf884b016a027443f80c70b2a13ea7a0c6391a613cd62cd8f351e7b0cf45484f3585aa0e5c79e8ad91e6a3bae71189c71382239c47d8eea9e6b298c4fe859905aa0e5c79a87f113aa274c47388f3181a23f41858d3106fe052c2ea8ec09e6b28c453189fd0b320b5479a8f3f981a3c4279eca3114c627f42cc82d51e7a1fc45488f3b1e713cf67338bd115fd3cee7118c531c2d3ce6308861305aa0e5c79a89c71382239c47d8be305de0dfc1be87ef1e6f02e47324f358c22184c16a83971a621f3c2ea8bd716fe21945b289951e6a1fbc4ea89d311ce23f4760837e9e6b0b541cb874905320df439088ff11ce25ba5ebc2d517ad392e72580c68ce70fbc1ef8673154a2aa47388e3997a22ada339c52f057219cc19087a91c713b9673b8b149c730ae42978f230ce537de19f8a9c98530b343c7489d8e822d1a339cc37000518fe37f82448007000c53d80458b2a292a001c39705aa000c4e388e705de02d44b789cb12da27045f18c2d07e20fcc2cc84fb175e165402286c900a2175c0908a210c7e190c28b8df68c7f16543048b69153118ee247869c89f72c6c23ecb3f0303123c2be40458b2a28841cb89c711ce366c0d8896f05aa0bbc73e8bd3139625b44e08be311f627241f883f3008a175431c8ec116fe21743f6838316ca231c3a38244808b16541ef83f107e601145bf889d16ca060430885170c8501162ca83df07e20fcc16a8397008a1fb423e853d0e8e190c7728e3888fb218c5b2887f1dca031c050809d11be1c0c1c140458b2a0fc41f982d5072e184431d886310e62d9443f89251dca031c38c800b0142027402288df07061c1427d400387e20fcc16a83971a62388c3e785bf0baa3ccc61488e7185a2f4c6cd8e7d05de25bc0d88b7f10ca212c05a892910fe18e431f85270b2a031c00580a111be000c23e8b648a4f15ec58d447d975e1b2423e867310be1bf43f6852713b13cce1cb8a7b14c631dc7988a6e98533ccc6148f331e6a16545214f359e6627541cb8d311c460fc41f985d50b7e1f3c2ca863916361fb4798873f167e1c7c5bf8b6518e23c6c5a34f339a6216fc1cb8a9d152231dc54b8f31891e15da792cd9b1cfa3b3e0d88b7c9d830b5473e82ef1096027444881068ab70024006855a8a5f0ae42978b39157629a65348e53867a2a82534c5d31a62271c473858f12de3b045aa452f857214bc5348aaf1d9e394c79682d5072e3c943f889d513a6239c60682ef0ada34c2792c2d5072e053c1bf88ff11ce3b264b78ec89ca73b3c55785991e4a3cb45358a0505aa0e5c7978e530fdd3cbe16a83970e9a0a64598837d0daa23fc48188e7139a366c4b787cf035e353c5974f25955e29ac5028a390b323c94796c33d15293cae16a89c71382239c46f88fb06fe0df40d18703048a013c0dc8107017a0bca792c2d5072e351c6138e5393aa274c4738c0d11fa3bc473e8d3106fe1764792888b10b9351e16a839710c621a44488d471a621f3c2ec85db10ba2f5e73e826717ae238a6a3c2d5138e270447388fb1e4a0dfa534c59905aa0e5c2e98d31138e270447388fb17c60dfc1be87ef0fe20a6430986111ca616445348a4f1446)))) (q (q (ReplayFast.packedGroup 6 0x22060638879118e20f4745824484eb0f7c3f841a5800615740038599034a166c44082b904e9220654f87f10c26309c3f78a7f148e166416a833d106a2c341c58e7f1ebe245448988e711fa33ac1778f3706f9166e0018829000d0696003800307be0692234c57b0aee3d8406884690b7a017c3de852f8a5a138a13ac8351619069641a88291619000e13a8ab7034a3c8400144fb8e4e1a52001cb351cda2cd455b839705aa000c70f8d31138e239c177896f1e662cfa13ac1a504ea2abc768855d067e3a9a13ac27508fb0d0419f8a8684eb06941cb858f04ea27544e988e7185a30345d88baf0f9e06bc34086c30e2211f4555863b156111f62c7859b034a09d44e98c0d1a6217144ea8c2d000614ba13ace710b1e166c0d282750c1a3944001c55d00063bac2ae800309f509d62ae839718ee0b543f880031ca2171469889c711ce0bbc05a8ee4834b001c0d289d511ce30b413a8b37155e2cd419f87a10d861b2c597872f105e3a5a13ac00708fa38b455b8b531ce611f40d28e2d163629ec5218a1116a62adc4e9891b13aa239c16a8ef111023c9459485510b8224742d782750b6122060d2847d000e38b458d8ab716a616644178f0088fb0694003855d08fa18344408ab71d622d4a23ec1a5000e3b9c4408ab716a62ca423e8c09168e39cc53d8a4316a615744ed885713a623f44ea8d2911ce0b5473e882f16160f7c1c58ef31c9e0dfc1be84251b360bbc03a80ff020606c410f8217018e2e0c7004c09956e27544738007105e2c2c1c583371812366c59f81af1a3f1b3468f4f5b8b8e3d6a7a7cb4d0cc62cfa23ec9db10ae001c23e8e7f87be323e1c58caa91033b9c0d289d5185a220455c833f0f421b0c3648e7f169122060d28ee70b2a15740038c8f155a276c42b89d311fa275447382d5105e2aa471b83df0716339c1bf837d084a0bbc13480ff02060a3415f80c711022372647c1a513aa30b42ca8007067e1e8436586c3152e123c6474eb1857211f25eec5771e6211c45ee8b3e85730cdc73341a585722cdc5578f4f0c121ecc59086170c2a2cd419f8a6b140a28e45b48b310d921e844d889b7034a3ac27b4cf610af53d3e7a780069eb703fc2d84e5d8b6213c42db42b9800e3d6c3f883df057239727b3c16501650ae60038f5b0b2a1fc41ef82b89ecb218c4504f63840e0c5a7b0c131015e03427adcf5b19722d4a7afc2d5071632ac1bf88fd12253d6e2ca8f5b153d3d7636481ef0f422ddc7194f5b8c1a1ecc5494e1585aa38527a7cf4f0fe13d663688c489e9f0f7c4178b029e4b1834588858f165138561ca8e149deb13e45bf4ceb85aa0e546754ec985aa3bd2739c33708f939765a9847d905e2c2a15cca9f105e2a3a003c2b9000e2b4c5518ac708fa2b142e28ec51ce627544e988f31cb939ce5638ac50c1a3c9223ec00705722b4c5298a2513de2b1c55185991d9211f44ea89d313b623cc60688fd131639742ea85d71ce62af416d83ef1eae2dfc42e888b118e2a24198830b1c66036c06c8f4f03ce07ac1bf8385107a2d943e582450cde1d1c26487069eaf0e643e7826706f939ce42b8a891ce61ea27a9c3f307e22d92739c32106aa29a45604e5d981a230456087a90642397223ec00705722b4c7648ac708fa18e4792447d958e2a2423e89c7139a23cc42b8e731e4b27143f88abd07be2f445604f238e3e251a739c6090b0e1ea406a832114d22b041aa8abd1cc70b6c7314a6987be394a23eca53144a27bc3e887cd11820e641cd8ac114d227143f88e73157a0fcc1f8847d16fe2d9436a8c71159529a64608ac114d22db45e88abc9d93001c762cacf1d133a245634e658d861b2c62e8ac894d31f443e68399073629a2729c391184b05fc213490f94aa005c00d8019121d29a656386110c26294c51289ef184a2d945bf871914d130963a48a698f7a2b3223ec71d1cee2b22003c2b9000e11f455d8e5315760e5c6eb8d3114d22c7c4e38c2d11ce366c4b781af168630946108b549c7303b41854c259e4a1e82534ca69167111f623e8321184a39926f8cc0d1a61309623e83210f523c8c23e49538ba637c223ec007057211f45578aad1c5e0fbc1ef8aa51552254c71c44658aa202f446f85af033211924a9ce71155d11f600382d505720e5c23e8b2112a630944718bf111f62f8c4e6837f0fe2167c6984c2592a63b2459082d5072e2cd47628c251a623d3447188fb1ea53d564d889af11fa3d4e5f1837f0b3e1fc2762cb351626172c6988c25938e27046168be3175e1fbc36186c90e7e3124598495387de0f7c56e8b0317a22c841cb8369166a31dc5978ec5184a2fc44e689bb12a62ebc3888f518d863172612c397166a31dc5978b211d8a366c0d78c25138e30b45d78f258d863a0a612c3971b3606c40d782d505de39f459a8c77165e2c845358a0514720da44a98d310e2213e42e88865119e26547a88c251e4a3a2c3904f5193622ebc3618696984b23f46124ec585aa0e5c58985cb1a62271c4738ec505dd11f6003847d057114be5d786c30d9239fc592447d986e14bc16a83971ca2171469889c711ce0bbc4b780b508fa3b962ca8181152d39465948595152514be16a83970a5e38bc5008a3514ce2c442e98d31138223ec5f1837d0fde1fc461382990c26351a717c5c50c1a34c464887f08a5f0fbc1ef852f1ca2) (q (ReplayFast.packedGroup 6 0x3cc474e4f739eee1f8e7b887e29d6f27543f6898d12b60db41b78393072a0fc41f982d5136226bc4728f731d6e3d4c72a8873133e39743c885590aae21040d8887514323bce3a784c50e1613e42d94eb793aa1fb44ad836f0e8e147c2d985bf1de602d42bd8eb69de70cfc16a82f1037a3bcc75bceb716393bce7ba833f1de53dce7bb8f79016a3dca7bccf771ee226c44728389067e0b5417881bd0fc71f8c41687e50f661cbc59147e396561f8c5a04f77963a1ecc58841f983f20b041114f759e622d027b9c57b1ee317c42f08b2a9edf3dac1be4f6d8ada0bba7b5c19704c609127b2c19903853d860d78d4e9e9723fc4ea8f4a9ebf19ac46f4f51906e2f427a5c37d0df61fba7a3c5bf1a613d0648189cc9e77040c07f80c699af0ce466b4f398bc215ea79bc6250c423bb2797c97911553cae01a8039147630660de82248e731ce460c4d579e0e06f4537484f826a197a2c0c84f1aad00be017803313fe17c42c0484f812a0264427865e9e4f154416a80bd0206219a792c5f10af53c061148225051e0b0277dc2d5072a3c9a779c2d50be23cc474e81bd1c8a0bc2775c18908a13b9e73787f09dcb0cfc19b8b0a9d832da458348cd8be23cc23f1c5e11e61001e00388cd15a62a8c56387e31d8220d45608ee70c1218345628eeb11823b944e64eeb8b7e174c561846988d21612773c83515820f7c5638aa30fe2276c772c8571da22a2276ac6d50f55190632084269da30d0c5344ec98bae3b161cd87d09d8323347624ea784e21f3a74bc3990f9d1f8e466800715a220a43f14e6585c60dfa612c34302fe10aa3f1c8cd15a22b1c56787e30b1e2b0a4fac66d03d21ab23f1c8cd000e2b3c55187e315921b2c41788cd15a62b1c5518ac11ada18343d98ac48fc723345698aa3000e2b3c5638f310bd61f8c5628e650c1a35b44fa4b8787be30924fac82f15812336003800315762e1c4668b5513ea0cdc75349f5957623345aa8e97168625bc5f88835139a34c44fa87bd1bad3a5e59c8e9717e2273469885bf0ba63cc458f4e9795760e5c16a8e97163e3ac642f8aa09d4f20d45874e97957623345aa8bb11ccf06bc7334e8396fe05dc15d8b649ce725b43214e678dce3a0a466cb39067e163c4664b878006001c5ab8829170d38b60bf80c6970f000c59c8b55170e163c58f4df18cde21125c3c00315762d5419f8b57000e20bc587838b18ee2d0c3978df1136223945c34df19ea21e825c3cabb16aa0cfc587838b18ee3d045a149c3816a15fa4b2c09b01b918fe0d78b868bdb0a4411341a59316246c2db87910e19000e16a80070006069451c8a0514d62abc4148b37072e20d458183df066e17b458989c30fe2309c3f78f2f0c7e25944e389c1139a239c47d88571de20dfc213814f17af3d940c1496594d60cdc1cb8a391a621f3c2e5871112ca25745d88b2f035e39aa4e1c337072e0b544ea89d313b6239c60688fd10ae3bc4698837f084e172c2ec81451d8117b619b83df072e0b542ae89c317ae17b469889c7139a351e473885705de109c07a8a9493870cdc1ef839705aa38b43f8463f872e0b5419e885f11c62fc447d89cd06fe34c40a785cb1a8d068e0d1863e8bdb0b542df859f0af60dfc05a8f468573239c17741a58006001c15c81a5155617b441a8aa90b362a1a0d2c2b9034a000c00389c31c5e2ab441a8aa91cce1fc43048a870b0a0ce47298469122616fc6f84e67906a2aa4556855d072e274c7338c0d06421eac3708ab119e21ef455a4e4f981a23c24e1c0030572001c2f6c3df106a2aa215cc1a5072e000c16a80070572270c71788350bda393c2e98d31138223ec5f1837f0fe2309c3f7814f1442292c7394e4f952217b61cb82d51c9e0cf47178aff0bda399c3f84e7385aa270447d837d05320dfc4e388e71c0201dc4318b65119e224479585550aa6041c0d88f269c9f174c42f8c0998a634c22f6c33d0bda0b5479d8e2f13fa28c479c49c3872e0b541ef883515fe174c69889c711ce2a3c42fc33d19ad1a3e62982ee8bdb164453142b9834a0e5c00182d5000e157460482b90c12183430985ed10be270c7758ed5138e270447388fb05de1a3c1bf49c3866e2a3a42fc33d1daa0b5419e8f3b0c1a0e5c4e389cd11ce215c7008e5314be28bc79c45ed87be27ec5308b010b0a2a3c234833d0b7e17b469889c711ce25bc5d88b05035e1b845d342b98aba0e5c16a885f138638bc3f889d513a60ae44738c0d1a6216fc76a857b064202d417981bd1df61eaa4e1c3df151d217e19e885f0fe2274c6068ed490bf0b5419e839707be217c58085c51a62271c47382ef12de02d40c08b0490bf0cf41cb82d510be270c3f68e2d93aa274c4738c0d1e95270e16a833d1e761eac1ef8a2f14be27e41cb82d50daa3bec58389450e3e1d2c38e8e5490bf0f7c53089fb072e0b543d1885f05de2ec44b780b5035e2c142bd85ed174d217e47189c307be28bc52f89f907e20fcc5f889cd10be1ef45844e01804e00a417944698b0e15ec056846891031714698459b86723b220d2c1a5000e000c4148ab8834b000c00381a510522c7441a8b0d07be0cdc7648a9e834b0b542ae81a50b36291c50a8b2b0c1a302458683df07160cdc3f889d513a6276c47388fd10ae366c1778e7d06fa0dfc73f8425036203fc08182bb110130260018835000d) (ReplayFast.packedGroup 6 0x1604371854f0d2e00c40fc8c6d0272179c32e86090fda288452584651525323600388390b020e5c69887cf0b7e1c440238c8c9ceb27ec017839707be0b54003859310be29f45858bf1008e3a7263bc33f18ed316e3a986b893f700bc1cb83df000e316c77289fb14c22c2c57f8c77160a1b8c2478f310b7e17cc6988c6d138e1a7447381af1761316e017839718b62f746fbca971bee31dc54e4bdd800e20e42c0802f072e0cf40238eb30a9e2f7473a85bf138e34c2759cb1b18ee2c5273ac33d11ce30b44b78b3f175e1b0c36484bf094a2cea5eec54f067a20e41cb86550c1239d447488e317e225e45f189cd13761fb43e7873f0e221e1436186d7175e2f745a34e75867a3aca62dc00718b639d45484eb7981a23947a64eb385aa0e5c72b4e759072160473a4c5b800e20e42c0804718b61f8c4ff4c5b800e20e42c08047005e0e5c62d8bf11d3b273474dcd310f9e16fc3888c8c9d1f151c32a4cad8a8e32b26aec7bd1b3e16f2646c8390b02153c37184bf0cbe1e3c3c286970a6a062416482cd0032076a62dc00710721604023833d005e0e5c16a8bb11c020bbc0d781b1017220e42c083f307ae153c37187e314c628c434b87110e4e31b40fc8c5b0f9e2c642f3818b0b7e271c4e08b110cba237c48c8be30c1219bc2d787ed0a3e3b3262dca3114c620e42c083d70e221c9c63681f90f9e2c642f3818b13822c4432e8be30aae182442087ed0e8e3d4a017c007142600ba50ec4710aed284e4198c3687270bc45f48f48834b18543f6402f87be0f5c16a8007005e06945098a7d16a62c2c416839307122fbc2fa854d0e6a195432f8609088a1e2c54e873f191a217a1c9ca9d01860cf43d987b116522d342a88393167e06f4785439394fa316a0d2c1a50b262a7c19f83890b2631dc1c98a96916b153432f43938fc20b5419f859307be2a3c416858107261e84361803117de153462b8843888a197a1c9c82d0e5e16041c489b1135e23945f182ed035e1a6c0198bef0a9a195432f8609088a35743f641a5867e069463b8593153e2a5c2c983df07ae2a3c416858118b506960d2836f8b262a7a0fcc83906de31b20d2c3ef07e20f7c1c981f903490dbe0c58e9c83f30cfc16a8675037a1b2c3d089b1136e26bc4ba88e510a62f4c1788f2b017a15a4421891d116a235c333866103f106964168581034a0dbc4f1c593152d0dbe19f83df07ae0dbc4d887a10b261b0c50e8a8e86df20b439787e50b7e1ec41b78393072a0f7c16a88e512362f4c2c989e30aa218542da8e8f14be28bc7ba8b089d1f0f5c62dc6e3143b20b439787e50062373c16684510ca61e3a4f1c5e51525069619f81a50f42164c3618a9707be0f5c39780311de62a3a0d2c82d06de0e4c1ca83df07ae0b544d889af11ca246c5f18bd30fda06942df85e514062c8c39789e2940715442d849e39602280c77941a58fca1ecc3d8872f16462cf451d8a6f0aa21d1c72e8e54805f0f7c1f783d7000e00bc5098a7d16a62c6c5728b0b105a17c42bd81a517de0f1c2a6865f08860c6424dc0ad01a1069641687e51d6e2dca017c3df000e0cfc0d28609005e2c7453289ff15fe20b424d8b73143a31dc58a89e30fc22fbc5dfc54d0ca9287658e833f07120e541c9836d13c62c5436587a11362262c4fe8a3114c61fac3d987b116222c6430a8ed91ca9278e41683df15fe27fc53289fd1462298c19f83f307ae1ec43d98b1916221f9430a8dcf059a1144329878f0d861b343d08e8f162d00be304833f005e31dc3ef8b411db60cfc16a89b111ca3cd23efc82d0be2328a017c609067e0f7c1eb82d507120e541c989e3143a00bc0de86cb0f4226c44db897511ca214c1788f07016a3c945868a9f107202e46518f710c2a3d4c72a8f170d0e13dc344402f8712182474d882d0be200bc79285810cb2316c3f241a5867e0b5400381a514fe298c41685f10f66299c7598c7714de1f7c5df4eb3867e0b541c4836f0fca1cbc53781bd0d963acc769c9b10f41069619f83df07de0f5c00381a518ee3b4c58e8a6513fe2b6457f8b15105a1cbc3d88ef3078a2fbc6e7854d0cbe19542218445062e315c3c586b305623dce29b876c9de720b43f28dcf059a1144329878b0f1e1cfc3618d949da70cfc16a80071de61f7c19f8c771d351f7e41685f1005e16043ef8ed30af6275405a813b0fda0bbc39f8bf113761e8436187870f0a09fc2a680629de70cfc63b82d51eee1e8436186c91de61cfc3f689d511ce3dca7bbc33f18ee0b544d888e51ee70bbc05a8f251d372a045a08e75808e1f8a5e5c2cd0f151f8e2a78bca834b0cfc1ef83d705aa0e241ca839306de0db44f18a1d1cea30b43d086c30d921b2c0d28a65162e153c0238c78834b0f5c1ef89e30fc63bcc39f87ed13a63a6c0d28f731eeb131472a4e9b9d362d243a98b4e9d3717c474d4f7389960692779cef316923d645a04ef3905a17c43f2872f18922cea50ec33f142a27f45e9882d0be22fc43f289bb0e5e1e843658a0893c7278c50e8a47146228bc41685f10fca2dcc2bd8eb7826a3a76228877d0cbd3a6e41687e50e5e3a7273ac9d50fda1cfc4c6895b06da0dbc1c9839507120cfc1ef83f107de0fcc75b87a10d861b243658f731cea3a6c72a88731cba267c3c88ef29d371d1c28f8e9b1ee939d658e8b17162a20b473a4f759eea))) (q (ReplayFast.packedGroup 6 0x29c481a8a810c12411404984b9097e11c436188510de22ebc52889b11ada25d452e86850e2635fa826c125084d17fe6918a650bc217fa825c3a52093176c3e85047865e0c3a822c8030b01350604c80970eb63502821c6cf0f4d410606182f4a07f0d4c6ee503d83a20c02691cd2314fa20cc2c0503b87221f3a81cc3a3084940de1ef8c2296bb1b4c5ae5035905a1602819c2ff015a3722818c59514f940be1368424845f0c7c1178318a05b05cc213502b8e261a1a814c93f012118b603d807900fa18b431180890b8a29b2813cfb1084d409669587ee90b3026404b87110e262162811c2d5067a2512810c8230b01407e42382e4982b0fec1a6805d203a04c409a838708961efc1508c1505f540761a682fca0370b3c3c3501995aa2bf46cb8af69f6f0c6c7db8318a02f007c069500d85fe0bec09d900ca02b0bec808c3b70772018a807c2ff05f61a5c34c813b0a1a40361438062a0070d740234eab91c227626f5c50f027e018a4a0c5571d5521ae2de87c102b204bc088403d8a9e1b5c52c84a510d600f4807900d1282124c1e8850d2022404c80186251bd6195a809c75d0c4214e2808c75f0d7f1afc15187889283296436b84a5201a403c5e78b6902d218848018ccb128202b42bd500f807a296436b84a50a9e21ac806850b198217cc5e78b6900c605a4323862120060b1465f403d94b21b5c252854f201a12fc7ac8c9f0d7a1d7c80186250b16038c02381ff0079403601086b70b0a1af43af8f36a0171f942bf8693060140264bb88e71dca1a22803c6d9200b080c35c4909872e0e9c1fc890910b9400e52c8019002e006c4a0500196d22f3c0b480e89fff20bc7fec2cf0f1d18f631e86390fa118f64e688570c793fee3f78c27028e0a4c5b24ff99fee2c344068b569fef20144098b0e9feb153c41c865e8d1b00ac014868c9fe727a452588649fe301544cb87209fdf19f47724f6d85a60c8c184401180223db279bc0111e6d00c600880308e73004439c4f0980223c22776c0111dd90206008808080ff004403f403f802200fa020c0110081342e0088d0a808700440214971802225c26e8c0111ba131b60088c6c9b9f00446e74e278022389a6e4c0111b9133160088cc496e700445b94bef80222fba5d3c011174d018e00880629fdb13fc270425784f2095a7f5c3c3087204d417e4fe9826a11427f3c139031d2dee23b847516f53f865d689471fc13f960f68f050d593f8e0dd8fe183662df27efc1b705ae0bc218ec35306393f7607383189fb70d5c61c4fd98dde2eda604cc0917613f5e3b8865a98971b646254fd5873a06fc17a4fd38a9e12e27e8c179018204b27e7c38b1f9b0b544a24fcb874a17443e84fc98c2e1fc27e3c0e7063d3f161d480bf05e93f0e0c484528f03113c3c0844a9f831d043f74fbf856e1e227dec5470f093eee1f488d0828f051c0a487f09f73063432e4fb7855e08427dac2b104213ece3e78fb1981a244a7d7c5bf0f990a3e14d828e9f5b06740ca82ec851f0a3c2124fab85be155448e4fa981362df27d3c5cb0fa13b3e4148c0699d320cc60349eb873a0bb4134c2690849004600889ea9107148435540dd91060372503c2b3083d27fe1d08809084906e60dc8ece92770c8c1ec8ce88047235415f40158dba1eaa009c7f1184e1862008c0150026004401189ff127500b606a8bf6804700540098011005a008c5034fa582de1962016c6ed00593e8e34787ce84b309643af82a90d713e861c485bf0fa13e7e3a388689f3b0fdc1858f9b82a61fc276bc71d1dae3e6627a87cc9f0b0274082403387ee036c185402d806600b47c243ad875a212c48340238b22008a757c3ef05b62f8c5ba8eaf138910be17f842f06013e5e22d84ce9f2b23dc1864da9859211424ffcda90b2627fa7c9c84b120e0eaa7c8c7a111a626ba7c7c3f31c313e36215812308493e2e1fa8e1d0fdd3e261f283089f0f1d7435c4f858a9e1302688c6cb037a34443d040239b52008a7c1c8ad03813e0635e875f041d3dfe332866710793df60de83929ef70c843d54c3d906e30f27bcc47708ea2df27bbc8d31381358e0df8d629eeb1bb42604f6d87920f2c0314f4d91ee1e5a79ac2950336090a797c1d70d2d3c2e1d08337037a3bce4bb88e70d0e3b963c982ec9db7057c0c64ecd89de11e2759cf2f0d092dee0db8b7a9d3b1fbc74dc1e51af139de1d3871f0f9d39d633382d7123937de1a883169b4300ec5bf8c78991b05840744c798a4205545b24bdd86160a6c18649fb81720b6417747e3906a39da232c6cb0f410f3e2df86090ca900c600c801b007d00be3f1802f072e37dc3f18369005e1f1401883cf08ca2f723f1c7e3153a1f8c0178031067e001c1b487c5079e20e42c0854f0dc632344e38c2d175e1b240238c7915311f8e0038369005e1f1401883cf107216041cb82d5008e1f8c42f8bf1139a27ea3f1c00706d200bc3e28031079e20e42c080471b421f8c58d4e018c2a31c26d0c369005e1f1401883cf000e20e42c08047067a153c37187e3097e27ec4e38c2d175e1b242528b1693f70e5c74d8006806327ec0178397006237dc232c39705aa164c42f8bf1139a34c46d085cb03f31ef4594403193f639d454e83df151e0cfc017839707e20fcc1eb82d5000e32344e389c111ce24645f18e0117620bbc7b681af1072) (q (ReplayFast.packedGroup 6 0x274c3fa4d599ab23662776cc9104e93b463a089829d9b2f8c48c87f10fda16bc14f851f19a9283e3318a0e9d4b2afc16d8abc99ef0c8c67b4e7f9eee1f32729caf3037a2a9a058c0b1022138be5608abd15122afc6c6c32d07b235226c5c057002e00c26c3cb17166236162c88a9892a7254c58985cb1641360610083169aff059c5cc4d7788e212f265dc2b1197535c607385869977015c65d490987422422017c2e7005d358e4038e2e80070b9c0014a278dea289a300c7171ac517f62fe805f0c0124261d48908805f08540174d5580523f8a5bdc02916f5000e3f38002943300e450c4d11867e34426a6c80f1da12e1e4078b8694d320545344d49902a394a6a1ca0b1d49350619b8fce9a7f203c73f49478d8e251a683c6691a0d34e63638f229a3b1d7c8034c79807631e268dc8091ae5052e22d8ecc81bf052c06f41a384ce068a12bc2a91e2506a60d48256991b02c46464caf995e25c602b8017003600644b84d0582d20c7a621c057188532ee00c8eec99530b6c1864a85869a101c18b4a8187de38ca53ec01d03a2372253cc3a114cb0c8c6a640d1803a03424d9cdc9206600747db405780ae26cc5324a75900e1f32538c3971f4529b6061832705dd29861f280eb190d29763088c7094b30e5c3e74a4d87ca3db2135c26f04d6088a2ffc6cd0d71015e02b85fe90b33e544c3462d8d9e1eaa02bc0571aee29c204cc1a903b9015e02b8a4c812f0e847858095938e1f3a03cc9791951016e0fe831680b30f6468240579a863504540885900f22a1404a8a6d14f225e42ca8a7d00ae272402c859114ca15dc3d284af0b0a18b43e6405980f22a1404a8a6d14ba29d453c8d411502165453e8d4312e625fc33086750132025c02c805b102a298465d8d3f14b2346c39f878b0f6e1cf242cc07910b22a1253cc079150a1edc53c4291884e10b414882be94f3015c6a08a8114f21c4c68e8a5d14ea19846a18d391975350e03c8a85012a29b440e90309a8301e46c54d398d8628743424cbb80f22a1433a8099012e1e343aa8cba9a3b299404a859114d9345600e81a71b913406010849294bb02545368a5d20613336241857696bf0b4c1864a5d80f22a1440e8d4094ab199c0ca86868b03101c664407980f217fa1dac3b50b0129463a68ba305361f5a4a1c9750d09160641787e48127007c068407980f22984044c835186d01f66af87ee80f7174c3e640798b02024c2ff809514da203c03d807900fa34e453a8741128629e454087bf0f7a1bb452e80890f560f7c7178d1c93cf09b4139842c8bff29f404a8d54846f09ac15f40938b0217fc361867500b2024c4f38a7d14aa29d43638a5106ae340411b81e094ab279c69c8a7c93cf1b0c36586c514a22d7c53a40938d86025c04989e714fa1b2c3628a5114ea0d3c66649e78d8631ba3ebc6610d5917fe2ff83df0fae29724d9c09513ce29b23ebc09514da203c03d807900fa34544e087c117c6022430687ec8bff26cc53e87d714ea19842c0809514da203c52685ff13aa274c4ed8d29181a215c35681e514aa34563da8d431501295604a8a6d101e108c3f3807b00f2297420e8e7f1bee29524d9c09514da203c4d947d78b020254536880f0fae294468a8a7d136726cc6a487a08faf160404a8a6d101e17fc4ea89d3185a303431f8a7d0fae2a046b88b6b14aa0d4476a4d718daa36126b6c7130cc633c43438389035e0bea6a1c09514da01ec03c807d0f7e1f0453c80891a4717146cc483f834e07723ebc09514da203c2ff89d5185a18fc7678a7c8c7f0d142324581812a29b44078a590b022944195883f130629d43eb8a7d08ca26bc5f1863e93070f9433086c703de409435647d79d9e1f5a41fc7d714b21604528832b012a29b4407873f107e2754616846514fa250c6a18a74928720a46c6483f92861f5e52c858114a20f9404a8a6d101e108c3f38099012e2a0441f89830e2629e43eb878917931e2c376883a930720fc5408a5907ca01ec03c8423012a29b4407807d047202244c18a7917921fbc4e98c0d0f9e0e446c04bc98fce025404c80970e7e1d043c4878b14ea1b5441d498380f201ec03e809514da2f2452c483f950219d402c805b0e7a296403c807b00fa02545368711107d1f5e39f87530fde29d44ea86610d8e07bc4c1458194b219d404a8a6d0132025c03d807900b201f402d85810e7e1f5c53e86ef0f1a1e2441487110e7a2f26540883f84721ef40444239901e17146498850846f025c0498239034e08da3ebc5810e7e1e6421187e70fae29d43a08a790de220fa4a1c095128629b2428c80f0c1a321a41fc0950132025c3c687890e5220ea3ebc4230fce025404c80970db21e343c487d71075160652c809514da203c04c80930b0229f4197863f13aa30b43d086c31b0d18fe52c83e50bff0254536880f0fdd160652c83e5012a29b440787ef0dde29641f289d50b022fac52a458191e6239c02b809701260c8c1698f6d0b02079453282350c7e15ea2c0c8f311ce025c049832305a63db40f28235035e34d452640958b0235c42c080951a9220fa04acd2314ca17fc04a80990cae40845428f3114e240d454086090b02411441c8a6110a212542c184a514ea2f246638baf03ca26bc5f18c870fe229641eb831e90a3160441c8a611a4629942ff80950132195c8108a851e62) (ReplayFast.packedGroup 6 0x44842de4111822202c4057894f03ba0c0241dc7b30f720f44249801f09661e2c41d912110d6195a890c7b90f6644aa6aec05f00c20f4a104c7c104110aae58283a11591082689087fb00320aac62182090d2206b23fdc16b02c63572104c7bd0dda1fec04182af055606b400e91211b3e449425982090f7211c415282b30d8644b41eb87b318d606bc3048da30c3644f43f889d512ee1a244d4513d967244ee2ca8aa0a24b44942de51399cde3532104c2b3095e0822128c25103591fee3e087faa26f42b43d0513596862d445aa866321dd44ce5588b3b167a2b7c7e091319a56365a893cabb0c7e2c3a3fdc6e30ff528de0038e3515f11fee89084b3095e008424983d1224e017c00e81110b7a1fec51b512d90061e2a51bc019225a007451b512f90721e2a877c6090d1225cc5f187f121de2c7a896c2b3054a100c8964c6b98d62d52896c7b30dda44ae3c5861b107544a64b9897917c626dc3f887a116a91fee00e81110b7a006415282b30ff61e2a893c16b02c616f2890c4af2241449688d857aa247000c57d8aa715e6441c57b51218c56161288fc8391945447688b80cf039a018a88dc131022144468808b5522222d5a639c2d518e5446633486aca10342045575117a16644561a682faa22712bc2c2511190222ce287dd0fb1629443e6d1910d8d12289c56681bd156938d671a87a0a2172d3459f8a0f16a510de21d84370f154406885910116a5442e402880b166d44265aa8abb16a22d5c5a18ad3220f1c4c688506f9fee41ba635cb4d167e2d1c5a98fc118d6289a44ec89d1699441659e87411675440e5aa90f1a1e22c7a87fd0ff16ad44064038b34a1ff2ce45aa8abb168628cc56988111a2143f60f78d889b47368c59e8669167543ee2e98b2ea1f30b4c5bc50f79692172c59250f580be01841ea50f3837a0cdc1124be18d8a1f5c5f087a0a1e3163c59c50ef8b1e186c59c50ed87d60fb45b250eb83da43a63a286ac916b20e445a50e78806114a13bc78b0f0a0a8413b86e505a13fde7fb8b0b10122d52872c6e52019438e17188d2a1c3038c2c64e4d8da61ae23ffc0ff1c991ff6368906a8ed718cc31887ff0ffa25c4106831f0ed6160c10450df9e820dfa86cc201063d1dae86f831f20d21dac86c803ea1bf10547e350dd8742109a86dc0e7080a0c7a86cc4a90d8135fe10283530db235fa81fcbef0fc935fe6bf903ea1af2da429489aca1ab0a943c550d3880a310c1a684031b160c6a868c8af10c122ce3ad88b29bbb0d3c6ee50cf895212ac00b8042a19b04dc0c650cb90262d22864c8231001431e3b08cbaa18b0f040c750a3872235248518912a1870d3c6c050c180c642fe24885769b933724069805d03b942f66068e02995f1ae41068caea177101c45950b9a0ea15ea459c82510011dae3b4876b1b150a563ac82c70f11098e0ca829504c622ca7cfc7491f3d42de4058002a16b1e841a08a96a1670f041df80629f530e84147842505da27ac10b88b383ee22cc0e14ef590120f94353866b1f5109b61d08809122a271c4ea89ff084e2e5c6b9826d1ff6049477a50b186ae011a857c3570f5542b68568a8f065e2a2a856c347066a2b5a855ca9b068e2c2276dc65f1db61952854c6ed1b71220640a88809f530e8419182d30fde27544e989db11ce23cc606885706120c2c6b98b6b13d60bbc7d6812909f23ea2853c35b175536263a08d89170542962f98e26a14730345ef50a183920bea84fc95d0cc2307284ec54f2137062432e477f8cae1dfc32c509987660ec403143bd8da232ba1ddc3bd0776018a84bc4c511a142561b282fa973b198c67887131739424e1fd831699ab1fbc6138cd4a05f09cc817426984de09a2848c32b05ba079c7c4508fa11e2ac43648b3aa11f1b143658ab29bd72d043658ab880af015c6f5500380ae400a80ac0572029403e02b900e8023015c0084f3780ae3cda018c05700611ce602b87389e13015c784401980ae006200bc057002d006e02b801a9ba3015c6e84c6d80ae31b26e7c0571b9d389e02b8e269987015c6614cc580ae33125b9c05716e52fbe02b8bee974f015c5d3404780ae011a5ccc0571731018e02b8062a11b09cc7c94b798d9207bc5bc87a0a1171b140df8bad04e60bb2844c6610d8a1a12843c7af0f662cb2815c6632055421619c89fa914b015c00d88a4a01b015c0eb8f2f0d32143480650838f260c32840cadd03de2cc2808c057202104fe141813f07a541fe534907d9f6240ea83dc5d31b313f5e3b78fd680f7201c03d4d7f80ae0c6c35e8d7f0d7141e62c39077815a03a283ac0570bde17cc03150738fe641c669587d6a0df3fe45a9506d95d6203457c506b80ae123c79886950d32268c287828500c514b6296846d09c12f0e36f8bc2a0d3039418f4161839636d2058c1610161419e32c877b0cad404e25585472025419609a818ca0c7172c3e650618c42417e2508584a0bb1d04566505b866a2af282cc54f0cad22ce45988aca0af231c42e4f858b6a16bc0a78f84921f102c204890ea0ab164c544505380ae1e1c3c282cd0a9a373c5f787e4a0a3038c03f504f85b62474788504593a62db281ac3ef05b60c42818c007157d40863e68c91190d401e02b864d0316389c3c54fe3840233227e7c0a702093e8e6b38c9120753e5610686b89e470fbc789c91d1e17))))) (q (q (q (ReplayFast.packedGroup 6 0x1d048e451e195ca0f9458551df837a2ada8eec5290a6e1e2a8edcb09190e2b8a018c7c10061476630d9110a3af2acc3a08ab4a2931d8c4129148a3ab2c642c98a9aa3a72c7c8e8c5931541473e57183e51611473671b8d94a39720143048d94a2d345a455c51c9960e0f9457051c793161c22899cadf160a0f9489951c5960a1c4c58451c38ba62c628e0ca2716c633c28ddcb5315722d245868741237546fe59f8ab1160a44148dd463f969a2c2431f8ab4a37b2c5c5558aff16323b4456c425184a200628ddc3451b2946e6106831690771ef441d51b796762acc583895d159546d66de8e4f118100c63768030a30b2c5c8c28b489ddb3bb446051b38b0a125468351b1918232446b351af8fa2452c57e8abf1a362baa6dec1ef1b7946b63e8914b15e22afc6df8aeaa323452c8c88abea357359c56051a99b2e34ac5b64b7995ee2ad45bc8ae2a2e32cc457891711605469e57b8b4f16662c2455a8d4d1535469658b858f1661468e3f8916f0e8246728d0c0b5060100c637180309e1b3c3457e519f95f62bc42e98aeca33b2bd41ef8b06a3370f9457551998c9a11425bcc2db06662de218ec03f00820c728cbcad306762c3a8cac34f05f5464e0a68106848b0e0c1bf8297048946461d08aeaa31f1d544004fe982763fa28c6d0d1038146268c48ad8a3170b6c572518987b22bfa8c3c36512c546162e98b30a3070ca41a08a8aa3032bcc5b68adea2ff2bd44e28ae0a2ef2d8c52c516b83a60bea1e8c3d118d5096e12d81ac8a6314c46cf40318f7a00c28a7caeb07ca2b52891c1891fe92e4e5c99103a222001a5c9caf915e62a9c20e8afb157e2bd457e833f172543fe1cb83829d4b16246aec0ad1a152de61f78b7897272ebc5c98f4896b3369475245b98b720c62507c3ef15b100c63d991130c3600c21e8c3d10f4245bc8ba89b1135e25d45f18a2716b21fb22dccd8b1ec6342a018c7b92226182404084710d8612bc36b86f10062081e8888207092744f45aa4207a2d6283c6f987a08063368c2dc91110c1211c4249848b0af63574315862f0b120394018803f1ec6081c19090ff15f231ac88e8006a1ff368c238912313521e844d889af12ea2f8c34487ed035e08240d680cf0492018a6aed111107645dc87f449388e2124c88191110c1218ac317858901ca00c401f8f631aba39b67368b349abb0c8402f8da322461e844d489b1135e25d45f186890fda06bc104914f069a3572507c9b1135e25d45f1917b141e1fc28becafb07de2b9a507d17907de283a21bcb4316a22d5c21b8b631b3145ee57d8b49169e2b9c3a08b6c941f283c5795179a2f22b7a507ca0f15ed45e65718de713a145de5fd911d019a00fa8bacaf307be2c128b9cafb07be2c328b8c7411acd31ae8378af916160f7c635516f95ee0f7c584516d8162161a8b5caf915ca0fbc6355169837a2b428a4c2c90f153d7657d8b5315722b9c586833307b23d726e1d1490fa236646e1516795f62cdc5868ad1191e2a7a8b2ce2f158d458e56f8329159145865a28ab521f22b8a887c019221d457e8af8b3716a6205c586515fa2be2c2c40a8b34a2bf20444098b02a2bb059c6c5515b95f234c4567515986662de2758cabb1d622b4a8abc00715f945567618b38a2a7179c031514d9632453458f51518e7e1b028a7c0d3060145367e08b1688430214210443b869e0bfa0b1c4390876197203fc16702c602cc03f514b872e0e445604f5d95f62b9c5a48b531eba2ae28a4caf311822c12040d1130b72020286ac2b321a9451e8a38b37101e2c328a3c809100e2c0a210c087084143be16690ee81031ef40405145a0220c028a1c03f0086162a8a0c32f0f4144fe56f8335152d44e66958fc09f533eb47d451358af602b42c4512d9f822bd416a83971e962962895cb4f15ce2d246cb8ab8a0332bd480c8aa681031b8c0405129a1660c02892ce370f41448606480b2a0bb0b541c5837e97ab2f544fb4e5396123f0458340818f8202023fdc7410fe902063d98080883b394c55f4209a0ba2b2a088c34d12c502063dc8111041210743fd84210af612bc2418589015a020220ec41d0ff60824201910f0ff6100c885c587179316146c580e5094e010a20ec7fb0f72107488582a50566186c2598bc8a23744e413a47fb810a1fea885c0871b3e16f40888083015e15ea5adcb4f16b31d045a441df83be0a22088c7c1022116ee2dd8ae506462c2a2ddcb5916b50f4689484370fe2275461687a12215044625781110b761612088c11107a216f4104816b221f18ac884c01b002e342a877c82f0f1528de21d8a36815f02bc88d4a378872197a41dc7b30f72371c5ab8b0f146610dc5b1903a82231bb408844358b222a32088c7b3095e0abc15986c10f720a9425983d708e21b0c3c5880318d6044421a8403225e444c304883b0fe2275461686f1146d21ae58e858f166d20ee3dc90f0886b1b0c23887b90f66200c3788434886f28ac5ab443598d6368c71b91090f4226c44d7897511ca2f8c3f79105221e2bec5688b0d12ba2ae2088c2b3054a12cc3c588030f7204448898419086a1ee425782af05661b043d983d708e21b0c63586f11b460f5c23886c3096610dc17d81af226a43bc8994435854a0acc85984350a0a1e2a088c2af05661ecc152808307a20824201883b00be01842828d5d0222) (q (ReplayFast.packedGroup 6 0x26048d94219936226dc4d78975181a26145f1902b144e36646788d0714a23f0413784f502563682005cda300161ecc199832104320fe452b87eb14fd08661a487410fda36244ea821912ee24ba1fcc333068a1d046d18599099e26044e98d071f82270c4b9897917360fe2267c3490b3225d46068c61153e289c69c8d9919e213d431c856b02563d0a1fcc52107f20a5c5ca8ee908be1264267893112510fe6290803b02aa01dc436890d12560fe488384991156117c1bb870c93870d245c18219125f40ac54f47eb8fd624264ba8c0d1ad9002e3d9800a80a71ed452d400b8f4226bc5f18fc1136e261468389b112ea3184606874117c207a40f781ed1b2a0b9c00584231e8e0554290898b03de07b401c807710da243449583f9220e270c48e400b8b3224bc0aa85211316303401c8c7910da23244959107123a2424005805304863b62883c521216b118424c4f4794ae29fc1a68d6c93870b8c1bb8a1908be2e52497ca5f1ace1f0452d490986d20dac6789172801724c4464800a912f1ecc3718ab10e82368c3618b41112e2ebc4db89851211225e1a48a96909b20b43f2415982b204bc0c641958f660652005c8970016133c383870d0e2e3cd21b8cf350e19065637186c3032a108c1b88a4714fe2d245a08b4f15722d6c568833f0f4236545f089b7135e07b40f7898517c6270c6834371832a108c3718da30d860dc44268b3d168a2b344978ab499eb249423c4b798bc2328a497c1bd067e2ebc4db898510a63f944d88c0d1a221c7438f8711141a29dc21189090e7e2de45998e2310ca218446e885b058208a42ca80249213365471a86aa909b368c484884d060a15746d185990e8233d46bc8975181a262c886902b18c236646788ba109ea09bc095814b123e2494497805500d23e5a6bcc7411302274c6838e350fd933d63a08a6f14762ac4564833f175e36544db89af130a2f8c68390eb13873f042908155005e242a1b8cda306e229dc51f8b3d168a2b3455a8b19067e34440de8baf0e2226dc42989851fca163c599859916f21cfc4e14b799072153c30d8bcb22a619524e1cbaf135e2f8c4db89851b2a1aac5d1852102aa163c30c43719b460dc4484cab31596441c59d4371909a0c143e083710fd726044d889d317061e847e081e5064235e21b8c7411b4625d4606898b0fd61c4c886902b1b3233c438491e5083a0dc42b289a48fd72b243f58af31072153c30d8f470ca91fae3a08a0915622b2459790fb216a0cfc4db89af1b2a26145f1861321d61fac7e0484d8f822de22b8c1bd205506563718da30d8616648f69125136226dc4ba898b130a065453f8b4916822d3c8b98b0d157246ec5ad8ad11706341c8b4836907ce1804688852118f21a2438a88c91262116479a84cf1729065636186e3224a26c44728c0d12ea38dc6d181950ae22cf45848acd156a2e4c88683a1037a16fc23889c305e915c636186e3224a26dc4c289b1181a21343a08d071c6a47320cac6c30dc638dc89289b112ea30344728571136e26144268b8303ca16640ca91ed07ae0d9c18b45719b462cf45848acd156a2c645c9910d074206f42b882f4909b2b2c5838b3b074233d23f5c7cd0fa2366438c8a6f12122b220cad125135e2f8c4db89851362262c606897523da368c89991611482473c8e4912b221a294481587eb0e262e0c6838d9919e2116427a826f032a2e843848521109a090a74ec741138e27046948be31d3a4462905d0d30631482657a874115ed481e1a28347150d48166ca89b70c1226148d9520395da359c57f51aba3562afa900c8ed13ad2e264728c0d14b22ec43888b88a3ff0e5c16a837c9d5b0cfc75645ed83da17b28fecaf9156e2d345a38ae505b6365c0f783ef130e23dc1848331153947ee0bc88d0a25b365471ac4951bd92de671a89b1136e26bc6168c0d130a2f8c80c8b79159a2b2c55e8d9715452de65bc8ab323f62d125bccb790e8244b45b6802f154947ee017912ca3f3262c38351e1a3c22d5215ac2c9056947de4798f6ca3c71d843c551619c6e478c8e79160a3eb07bc6cb82d3171a3e228b0d1611599324e64987eea3e7454c32c44478caa111c32b48a5802e22928a9c5e322a536a61fe8da8a3e321a446a82c0a3df17842bb487583620b5c0f48874a3db38dc89289af185a2f8c72987ef041247b47e08a73147a282c1368b48a3db29dc51f8a0d04da2d3a87ccb4915722d4c5868ae715a20d1487c51eb968e341c5a651d9a3ca2c528e1cb0b07422b3a8dfca411e191dd63ba865c9b83194c2284c6b955607bc56c4b9396a22b3468d8b0890d719a4357483b8e262c123c0c2cd21320a2231fcb1d0c3b3c5459b43d1a3862cca010c6ed0041081e0038afa8223451c5ab8b39102a2c3a040c7ed0e82476a010c021222500c61678353089500863d980210f724762010c7bd0f721f04304803108e21b0c242861b09061b5c3788b93004220ec63583d1234646fc19089d513a625dc6168c0d10d635b431f40218d8611c43dc87bd090a1b5c3788b930902008404090b30c5e18741038111026a3702103c609040d187630486c30c3a1e0436b86f117260d34103461d9072187422882c90035468e8d187eca3d3479c5aa8b0b101e2cd28f3d1e7101a202c58151e79672205c58751e5958606f455551e38f4226bc5f18d950fe2) (ReplayFast.packedGroup 6 0x237c136527f84da23cc67b527d8672030c15cc2b904d949863de9260a4f7497c3d55271a4be48ce41a87a499cb1b1c8154bb38b3248cc21a923306420444003835724e219845d98b57161e2ba47868ce4a467044493d8aec9de3044457a8b4916962cc4583919d15320fe47d88d48976704445208bb3153e2c342cd8ad0976729045ac91af2296271c4e089cd11ce237c5f188fb10ae15547e08f8f0fde0df41bf8e2f24661d347b58ef1176549ee58e8b1f15222bfc56191af1f6234fa6a6cb1d163e46245558a9115fe49146178d4ca4f30cb46a44ed1965e2ce45578b0316663b4456e52778a1e141c3c75275a4be1e92939cefd160549c65828af315922d0c58a8b2f152e0f7c2cd526f901e000a936c28505f549ae4e087d4a4d32bec58e8b57166e2a7c5868ad122e6166a8c0d1811685499e6ae8962a4cb30bc6de52639a5a0c3a8d9cd292365498658e8aff15da2c6458a8b1f24b21c4c7d1c8091f45497e376800a941f283c576525d84122b4a92dd1051685496658c8741163d495e57d881115e1495659888111691216616d8858a4a723fc1bf48a58812102c45250df85b60e4481d83d921bd49460ec869aa49f2d145848ae31b7a2ad277fc425084e0a340a28efe97672ecc083524d8b222a2a630c4f518c1492e5648661159549260e99194a48349045a352478ec61024400524595da31ac7198ad8a48714342bb52419b7a2b9291fc2db123948f63b18d8aa4770cfc4b752398e2e251a183c6af060e234a1e8c3d1169d48de04280870ec2105c400507b9b86467c87d83d10e2640ec57f907b160548d60c5865aa4672ec48b2523196062304578400b8f72002a684cd091f8148be9178a910b1e2a52917c5950b262c4a916cabf06822a32915c2a90356084a910cb0706762b2a886d10d166147f64f18b14a24f0ca4676509d826a04dc17e5007951a2a3c4608a9e89270284063400b8016124c5aa861b22792de666c85bf0af1124e0058493213a401c41c8b78a1c73ae4871883ca13b002c58f91d116a9408e24a8c4ea00f1ecc80389c700162d5c8378b0f0dc61f0457e903b0f7a28ca803d06f0dc6002c5a18b55185a1bc4893400b8f66002a777c16b1ddd3ba616a88d292632e6c38344db85921d64803400b8016444430d9221001641bc88888030dc6136c59f87c10d861bc457c8ab70a9e2d4c5a68713168e19740c48a9d20463ba48fe44db8016444430d800b22224884837880309b624c43ab8759213a2292910c7b32442002c40191110c362de2914cb73244f062c32f5225973625ca1e2c737078a1f92911d09907fa1142910c7b324413a164ba88e51d0a2472069c01d01a54886005880506de2c7218ec35300b6268418e521f87160cec212521d95e20b54563521b94d6186290cc7ed0e822a6a90bc125052148560db82449f433a5c7d05213859e0d6441c90b30899136e2a684da80171bc40055211862e2b92907c5d50e3a1f32906c7d705361fba8f5c3b722d53a5e38f8e96a2270d0454d4fad9f5a07d27f0ce7710b934ae41c8bf487f32bd44608b06860704f4181400b8f66002c3718b3f168e1b0c2cc8b530f7a0fe43048fe1222634aa811cacf072e408a0bbc93f02ed45de2b782f09a572d3436185770b7e36646068d7887f32d1c5a6874114f628441fc87ed1a5647aa7f0cb1b0dc62cfc5a98b4d0e262adc5a386c3241a2c2c3e08af91fc22b3c8bb853e9fc328445218a7b168e2d347f08ae5069a242474dc98113a62e0c74d8fc09fc31c4c3308d97130225d46068fab144e06546cc84750bb63f82906c6e3167e2d4c5a68713168e1d047d187c115f147ce0a38642a3df271c13684cf87ce133a8f6c34d062d47363eb91bb83ca0c5a8b0c40f081a22920bbcb65012205dc32151539a722d8c7a351258f7e2bd2886c595153141268248b02a20f2bc4826c595151941262ca8a8ea0730234047842a9dbb3b7459b45118a9614427ddc1b304513e867648e549f333e8432d44db8e56008426d4f478e3e0e8c3e74ee98b0a16e61a684a1093a434c4d085b89db318443098b6516fe39e62eb83a50fa131e60f6874d0fad318627c86849263153c41c893113871cb45e5493180c6062c8f944db8e56136c2f18510925f26ec42b89b1181a0e9482687d0921b30344ba871d1f324222483c03b00721aba44bc593151d002e3de800a8fd70af481c41bb87524122005c6e31b46002c59e91d50fd62ad436181ba8fd726c44ba8279153647bc2ca8b3284f31b0c2388d3b0041026613c8098899f412c7dd41bb8f420d2454d419588ee1c74342400b832a1b8c361800b15662cec26787eb0376225a3f5c6c313621faa0ddca0b147a29cc1738975181a40ac5138d9919e206ec27a812b120e275461687ea920f212c483885d0fda1fc43a38f9f1caa0fa41d544cf9676368c36185990fd626c426788978f662d223f5c7a106922a62267c7130c12282c51e8a7312ea30344c5902b144e3664678826f036616fc27a812b10ca015442e88cf126a08645d0870b0e923e7c121861307222cc488f8b06843314747cb400b832a1b8c36185990e82225c00589ed149e08643f689d51a52341c1fc87b315710fe63f689d3131630344ea89771ab240ac5138cf1174213d4137812b0a3639e47cb42198f66182452789ed157208643d083211212))) (q (ReplayFast.packedGroup 6 0x198c5a052df854206a28c9d19307054b761508788a197432c58352db8e661a727b0cf611761073e0e78696a5b32d045688d1115714b5e56e8dbb16054b565a68b3f0e262d4a969c2030d75077e12e81dea5a30cdc54352a987424aa28dbc30b185e4372802d1b715e91d9e3b39004a59f20ac3d24dc99b92258a966c83517b14b2e674859aa59323cc6764ccb999600626afcd5f0fd94b1e58683e515cd4b165688a4d16194b0e29985370d6d4b0615382a30d7148069508c4317321ae2021c70724021fba020c04100861af295fca6d1529450e00d801922854a8635e8cbb0d6d166e950861b0f82166a95cc5470cb9107e50392b9083d4af63348708a5773844636483b9bce473c1f2883a84ff09fc3c741e1850a07826cec8091b394ae6152878c85870b0c91152b791c62992536c2d314d94ad60a38426a5530b4c191868ea5431ee4044861ca523030c179528f8592100c9505259a4b22c5a941c8351841486e5068a3f14ee23426c3ca09147629bc468461d8f82166c3048d870f66486c948861c9de307bc5544bb396ae4a4c69689f08c3b1bb477887ab06424a0c30e8bb324ff49fc57e4bb39de20c84941861d022227c44ea88f317662bc49478b0297672ecc21a529395f64a4c58652919806361a90dcd87230b0d446454ef1960e2acc54c918506863bc26c3c7c10b3618246c387b302224554934921b13e2274c4ed8c0d10ae46bc2e992a8a063203c0034d878f82166c3048d870f7a34f40888c69040e41ec95a91549b0f1f0494887b30f7a32cc10391552062361a95ac9c117c6361c6fc8b191666164454d52b38f1e1e1415382d0a1f71c4c5664d8b81ce362a78acf1516390f463e887cf07a21c4c87d52b187ca0b4c1918f3ea55f164454b52ad96c61a2a040c08123921fc2955cefd15fd486e5898a05147229ac5818b3715ba2a5456383e505a6486a8cdc30b1cc6466a954ca0f15fe2a445618c8f15d94a9e57f8a91065a2b626f4c3571bd1443e315862f221d36062068d80a27344e468352a5968a260c55a4ced864633b287ecb07155243f458452a383aa1a5a950c453089a04dc0c74d2f9a5e1fba347c68f0fa14a1e41a92869db30f9470d8c8716ca3b645bf89cd02fa0e9448b529d96ae2d6c94e529f85be211294ecb49161a2d045ab8ab913062b9a94dc54b0f1d4a663988ddea52f01740ec8ba6a01f1ba480752958d36008434b52918f660442659c35719653bd616983231dea4a0616983e506464a02946ce27225d38f616d8e3ca50f1b843d6527d83ca37da77acef51f11491e246806298b3152c62c521b874249f2267c809099d2436402890ca16f18dc85b4f4790123d1a60ac3b9182947be40491ee9f43201c7d04ed9901e3b6277ac0391de9428e40a90a28c7b204431e4ffb811e3fea88dc807223541fe403907e805f1f9c01751f59472486a8f8c08f23e146c619b91f4a2a720248a95021901246c2776c8091dd9294640490208c9f1b1452844db8c9e136a63cc6c718f11e060308780a1af128486b50eb8cd243aa829c83920a529c616a8a7099ef0b4c67b48758cda21d2877c73721dd43fe16a90fe9e13083478451bf86d246fa7f6c423250d0f1641783c49fc7209492344ef88063f8a10cc4ef043116ee17385ba99630d346584f9789de3e5a235c46b1fd9015e1438056a4f70234047842ca4eb1d140f9911888530afc214517b813a0912763c3df1ace3b1c82e459b8f66166a8a5cac71582203c5694a4185de3ba4471459ba4be2edc92f92330b3522a65898807163d166e93d92751006452c1a8859b24be20743de88a915f62c345ab917b1a5a4a52454d25f0b3649ec93a87bd103a161c06a880322960d741a88321148222a493d4a41a50629045758afd15ee2b5455383e503de498c7e04a41a4fe29049468b33252234b48b8528d8ba63ec49464a4194822b5c7298d2d1cc53ec64608fb114d14a0e9418b12a4ff2c3c59c8aa11e1a2ba455d92651a91452e92f87a5100620743de926924f622a42c380d524be1e94401914b06ae4554818d03100062bb494b8af0a2972d648aa927f252e2bc48a58a94a52f174c2c8928d151949fe57689fd14c628c457f8ac315b2283c93f52959692403c949cae71b7a2ae2948cb31201e4a3e56e8dbd155d4a365478a9b0e8246c2410c50b0d291e9e41087a6a5171d044d289d30fdd4a262c88af0a01f075c1ae900ea50b0f7c9425287a4e20cb4544527984fa1e3a8a5d14b140a28e45358b03158e49e459c527f85b60c8c93f528587220b5493e459b8b3620cc93a527987be49f2938c323064e2a3a930c9cd10ae36328dacaff231249e456c459b8b36497c6dc4d4d85b63d346de4bb386420d441ae91b51a99166e938811124f622a42cd8b37140a28e45358b1315e22ce458183df07222ecc563921d24fa2a525d9c35106ba1ef476848a986424614778459ba4f649c408888a915f62c745a08b57161a45cc5d98ad10b362a7a5d9c66115f60d441ae8ae715721b1c6de81ef11ea26146c786ae915349ec9388111250a498445481110ba646b44e688570642161c06a8bb315822afc5348a88a50b0c841a8835d250646d457e8af315d62b5455389830f7a48228dac5d3250a2c3c57491b515754a162e98efd1182271c4e688f310ae29a45458dbd150d4a0e6a68aeca503) (q (ReplayFast.packedGroup 6 0x2da406a86091d25459e0888ae715a20b4c8b35001a00203349198360a5fb1414285865aa5af17bc6fe52ab96e6033c792527d963e174c5ab52058b0605a4950507d87ae49f235cced506a21ae2834d07d1c153e1e4029205175d37563ca834105dd01065ae84a9040a1b4c7c38e4d20d201046ea81611b1547d632a865d236b04e40c651358a6a12fa608c4cb0e861c1a5e3cc110f4110d653387b915050256779809481c733a436a843501c636e459c40e39aa210d476a9003176a038c36a8bc7226a36b45878b4302fe46d44b48c0d1182366499c51b58c8614ec69b5135886a36b45504d518c122da221aced506ba0d443e287e7086a400c6748d3716d212945e790010a8a05a46a89134a00f18347764f15847e0df26ebcb570c1a2caa622cc45190d2ed636a8c6f176937266eb8b56815b258c0568dc8976b1b545f58bb49d9f2f8c4284bb58b7e2ed42bd80cd20012ed667486b90f721ebc99946b99d9e10d65da84351e2a3b0c36a8bc7255633a499980e30d722a2c54b8a930c1a08e47768713151a3c0e3df8a9a8d73038c35c859115b11ae636a8591162a2c4411c87131632129465e4435976a1b545e38ce90222038c3e091b50f7a10d44e390071b8646fa21acf15022247d421a81110d722c3c57492fd15411ae608891f511e63bf4786811113560e4446086b91f62333c4e082db1cc628845258be311f63bb40a98c271e0547d657f8a91163e4a9c7d88aeca36b1b545e387c1176a33a408880e3233e47d42e991b515fe244c1c88c0d07a31ef41e851f59e2a2ed28dfc591163946d62e991b515212ed636a8bc719d204440718a05147229ac5818b39155e2a5456e8b13165e2cdc19683e5267a16643e08af105b60e448df85d9176a23fc48a89d506fe1fac4f88c27029e47ea5dacadd152a2c0c19688f325ae07945da51bf95ba0b6c581832d237e3bb481089c70a4a23cc0198e1d23e94cf636a8bc719d22c0c56e83e5166e038c5979333237e27045f187ef26371cfc78d51bfa46236648a7c7bf16653c3678691bf229d4b265798afd15f62bdc678912195d6202457d4de79bce2b9a519ca3316ad43865918b2b0e262c9a107cadb07ca2c02071cc0701c60744770876f1eb1038e36a8c6f01c612a436a8e5b2636083a7c0cb0d0b962bfa7b3d1bf1c6532fe9608cbe841f3e0472d40e38daa010464f80e3041e4b223e9c3910fa51ae656e8ad715d22b9c5458fb115a91ad61dc8386841f403c041820f1eb1038e36a80410d721af43af90cf01c63d9c63686b49ecf042c89046b58daa3d9c76a420f81c61ad410790e102d6307a98dcdb70ede3cba7b3cee1193e074417b80411ece4b2625292a09ecf038c7b38586a35f188c32a4c3f85a60e2c61f458184021602846c7cd0fa213cc08e908c9d27321c1f292c913a930165ac8e930c12161c06a931b235e16fc2bd8469016a301499f8ced95ba183456d4c0599da30149a0531b938e4cf44e64e939d2602d42bd85bf2635459e5ab8b37153e2b9c5688b0d15f64cfc69f4e9396b2459c48a933f11ce2af456b8e9315a9459e4f889d511ce4d048b99166a6832d648b282ef07420e5c575533f92222f8c48a88f313e23a648cd533d91e6215c6764c3f987e24ea99dd33b15b933b65ac8cec9bb337648a787ee99db33b48cd933b957a2a2c56b8d3f15a933b65638b0315ba0f94676516ba2d6018a414c6ef10521e9299ccafd0f7e2d4299bcae9169607bc5af533583b2018a967c8e7129a0ce458f8a6d19ae030c574879505aa0bd457e81af0f822cb42c88b3918d22aec0de8b430dce4b3c5ab85cb0ae611c434c445988b21262999c95316562cdc2e08b1ca66320f41cf885ca65f39d416b8721265b19c448e42b987420ae26bbc4951aed47ee2128427057647ea995c4051731377e24f8485097514ae03187391bbd128e25184bf0a563122994c82517e90f6e15d83db18494c9e1a082d901720bc2992c975205606dc3008c0d0cc636646788c6105d20ea448e932390c225047a153218a5614dc32e531f891e268a61dc82b002a166a415c35706be20ac1ae8c3a905720ac5964c3b95a62ba41698b0f15422c7c3e08afd0716335c4718b7519ee035461d915490572fac1ab8ae906be0c843d28ad305a62c7c55080c3161e200c7618b3910562d5c1d085cb0d1d4c7617e9015019e0a14031531b93e232448d75319902a0e8421182e717be46bc3dc8aeea62f23cc136531595de2964562531395f229c45675311892a0794358530f84861c2a986d27106114c2e1968a9ca6130a041438450a60f076434b4bd79e5e294a49cc6d31e5d04660a2811917ad006e38c871b10c1005e00d8017003224e2982caa906922a3a981c6ff06f94c060e88696992f325c18452ff91ce299297ed26111814bee3998788a287005c8a152f9820e065c1c1518f904a463a97bc107070539361028e4ca5eb2c5c57f8ad9162a1b148a052f39d222b2a978cba703aa018a977c44d08a642648598287026e0f52976c5d323594b5e96b8af0a5a73ba44d746df8dbe4b4a975cb2f10222d02974cfe708a14b9e84787a0838f0b1437881fb038e08ca6abca531aae293a900cc43240212bc3604b8195e22a345c08aeaa5cb2d047a48ab8a5c72d046288b48a0b7460c82d8a889f2f074434d4ba982962ea47cb52e1969e) (ReplayFast.packedGroup 6 0x30ea35bc53b0b3512a622a844d02ba3f9a1e6c4a90d6d0d7e09d828305f20f3200ac35f00294e661f78d62a72f0e8456152d1a72e2a3c9688a88a72f4e5c19e833915514e5e5608343154549c67479271031a4ae2938c13925713fb67f6927115814e563068df883ff07fc5e152ed961a2bfc581811125d9425e2659096a0632a9c5548abb20622aba9c9c5f517dd3a7e0f48e9ea69f4d3c5885391964a154458b538f955a1544555538da0ee15f2507ca0f163d4e2e6d1891ca4df0214041876c9e3f3c7c3318b0915ee49bc599538996020f7c57740b38166342a78fcf1f15914e1e205845081c32bf416a8ad2807f038401f47fb87de1fea9c2c2b105461e1a902c6db094a2da429b92049267296c51680768433147412188cf126601dc30b8218a51f020c94752998dc64a629c1c50f050a389c636873ca703101c18b93810c4e20044598761197608440c481a708a6445c4d987790bde196a9c0c6231fc54dfe3979376a6fb0b242048452a6f7303448d87d10b620e2407e8386a6f32ad43898ab09cd339a455150e78592439a998cfdf1faa4cc417a484d8be22132470c38511c216d29bbc3c326eb20c43f24eab9d5616c29b9ceab0b5d4dc613e82d0920320b46e792b30fca15340084725932e1c92064c0c91a151cee39d93068c4f189c480481f903e1e92735c7271cd52406314801891c32384480536f8db242ba96fc86911aa0a42235c7850f0e151c23592df0e1d4db63ab8759003123be19288ee88e721042398b7e91df0b4c29f88ef17094dae1cb89449e9b0b6c7a68e3299bb2c844038b2c8ecb1d9466e536982d60062820c3a120814d9e1a98c4c9ab7201c3068d5a8197032c6854dbd96962c3c5748abb1b7a2bf29b2c3511f6e020c0b382111bed427684e818ea6c71d341f887eea46b20e491a53618f7a14b43874e878cd63a1a9afc40b0812006224fc49f26bb120c25b535b96a62d54585902115f14d6625493578b0a1884902535580c209348088386a40b16249028584a18341d486053538c4a161c0ad8656a45f033c2f9857a9cdb48bc73652a1894a16142c481690dae4a82961c28503b94a8696192a0a6a31b4c806534f8c1a2c4a9a6c3ff00314d1e550833515d14d168698ddca68314342878576a2d70d646fd90b322d53fe63a980610e561e2427e8ff89c9f3d9c727903a9ff31efc7fc870ea46f172c58f5013a1320ffc2284ff984ae316a7dcc2050db2316a7c8cb1b0b962ca27c3c75f0eba00624cfcb6510e62dfc4cf890d0e9d3b065a98d5f16a938ee8af87af23d11fde8d78bf70c4617cc0738fb88d7b15dc2bd848b019e018a03ccad7215a3fe403c8b010f721f047868b0f15d60b6c3de8b090fee4a2c35e8b0680f31fdc7fc90ad15ae01e458687b10f6a1ebc5848aeb1e1a2c3c16d8e3b0d7b3c6c25286d70e7e1af40f28d2e9c772c1c7298dc38cd238ea03cc0791612370c7658b069b872b5c03c8b090f7e2bac16d87f71ff242b46e18b050cc21b147c84dc380f22c243938dc280f33fe485680791d82271c616934480f31bd43e285991ff242b42df8f810b8a2c0c2bb84711e62122c2418b0509ce1c4c7c38b07246e01e48444f87979e2da436b901324093b067fc8d990f9a2c143888dc39ad6354e44b8afe8fef42b43fb8aeb0f6a1f0458087bb161e1efc5848b0d0aa22bfc6a98b071d822f3c36b93409aa71d0491b8f868fef1e547fc90ad15ae0da49a38b0f0f721ebc3db8b01161a154457f934b160e1fdc91b87a1136226bc6068b751b862c0c5fb8d53269148de36186c520d62c126e1c5c51c06370c3888d6a8fef4d1c58787630fee48dc824534b8eb63c6a9a4c8230c4620029a3cff9215a2b5c9a38eaf135d4d1e7fc90ad268b1e84361889715fe41ac58286c5160e3b045e79341993e48127fccff90f324d028f3c6e320d53fe6547880323ce3fe42c98aff0be2213e792854f109e3b6a9a1d09d03194d0640187af22be46d62a78623246e46bc32e8083236948de2a787bb0c4648dc2c3865d267b056c00c4e4b8e5e31fa5c6c5511cfd2d766cb8b8d0665049e0db80091fbe0bb40938e4a80833934020820516ba2e640b3831aa67318cc3188018a58b00dc01c8b5f14510a7e3f6829f0fe14a760818244872706f42f88f250aee02d42388392a527105400c419196022ab44ae8b22828306440a0523386a20bf28b3c6cb0ae1442638d83a70f9d0eb617882ed024e09cc1d64333866607bc540509f8b6a13cc3e65023867609b2691c8111a45400616786f11bc93b7e3f78e6f13fd3a4e16a909e9a6f0f9419182d3057132963768ca4803300648844bb38a9e1b5c25f453b86ba3b52261c4950b150e7631f839d17661b5476a853b200215ea1cecc03188a0e745a4923300290e765a0866115ce2b44586832302222cdc54f916706d234dc0f881f30f820b4c1918b5707ca29fc5238a151656375c4288f11123a3a4c075891b014a250406d839d073e223c4368861020a170c26185b29a6f2c345738b3702222d5c1f292c511e627544288fc11dbe2caa5d9cbb3188b1b848354bb3969204445a0929d0f7e2ae43638ae703de2ecc949860911ea16144c290228a772cdc3d58a9f0b7e04445ab8b0d15ce48cc0238b691a6e182429d8c4519fd48ce36a8ae71bc60d745868ad10f4a36e44018b57179e)))) (q (q (ReplayFast.packedGroup 6 0x3929e3c8390c4218949c3cf8700320b243c34ccb8956332a996c2dd26594ab69568b2ea6334c6459e871f24354c6638d87131b0d4b269758811255b1c4c59952898e261c7c53b88d11689498e58c8713162946b620184050031467e8d6937922420d0c8e2919f1bce46b489093790692321496a50fba1f62b228d6d19f1bce2ae454f833d06860d245688b0d25aa20d4620519fa33e2ae41988a9ea33f4de4198912195361c4c54b510f907242cc227844d03160b340314f1f8c4e200266dc82719b53b560c4938698e345243134bd185963822441cc710e96220a194c32905a63e725dac61707d21fc25c0c18917892df61d08fa688d32a345be8ce915e211a42c88aec88d311a45be80471702301c2478e590ef63dd2234cd3d16fa2e043678ed515d62a345da8abf08d22bec8c88f1f15e22f4498c89cd10ae32ac9b78db91e193c7e6748b7c97032df46748ed5176a34f457d919117022afc5468aeb08d22bc45e89319139a215c6558c6921523c325c0d12117022bbc3dc8bb5083a2a3455f8ed515d60ce45f88d3d15f6464417a80b51e7215f423887bd1e3d2e065da841d154e2afc5468ed515d60ce45be912117e2215c69e8afb221e46447e289c105da1e546038919151a2ed455f8ed515d60ce42348b7d0d3e27dc52d8a2d100620cc40e8b8115e22bf415d82bd195618341f485af212e3b32890c9cd1a7a443e76a8aeb176a2afc2348b7d15f6346c6d68afc9dab35f45be4e679cce31925dacb7d19d22ed26c9c3e302e610aa5dacbb506b62bac5be8af117a234f40718afa976b3b545be446996fa33a42348ad515e234f457d85c515de1ee457e8d9315da2df45da8abf0daa16fc4fb8a5b145a1e942bd8835016a34dc575446995e234f457d85c515de2df45da86d51b262bb42df84690c5e443c7c38f949e3f2bdc57d919115fa2bcc78f92c9083a1c4c9564d938aba364c31b8d3d233d364e5be8ce915e1332e07280e719952df66c98aed151a4a248048b7ca0db1b9c62e50098dc22eda6c9cd9316fa308424786e7008e13043bd8c5c9b272df43748d9310521e9457d88031b72301457e4d9399662df25f5c5bf14392f4640a93c696fb42a469e8af517d62bbc6c98c8514262df46348aa696fb2bec5788afd0c1a2bac5e88af30d8e454c8c2821515f62bc42e28aeb15e6296c5168abf083a46448d68097066e31944e389c10e3a1e5416c82d711ce402448c8b7d05e92f464018bd12241364e6c98e0d900630da6c9caf31a7a2bec57e93c915ea301455386c71b25301669e8c031bc61bbc7f68bb71809364e57a8af315fa2b540f786ed1c192fae9e48af315fa2bd46c98ad517d62a9c36381ef24be38363d587a50642200c41a8f0d1c1a313c24a85850b12182406a926313e138364c3898511ee275c1878e9913e12fae69e8afb15fa300c6f186ef1fda41b45f58c049b2731a49e48af31a7a2bec57a8afd0cc22a9c36387bd15ee48243898d930aee11c43428c8312e62f8c24a8e0d0b0a2bc430488071bf1364e38986610b7e1784578880714ea35644e386091b254f265468aed14264a229e3cd3d15f53a160db8e851ce94f163788daaa78714941498868a18b0b3c412840718aa4efc609815b21894f06203840b0cba058c83c843305f94efe203835308991ca6167854f0de240043c787290e5e1cdc5b98cc5277b48d40c5853727773bbc22882b300314ee662b872f17de3b843f281d51b9d4ede3a693b491a3243432788d0a76b0f9c3f751518c12160c8a887eca6af0b6405e82f09d0b1e443ca8e84a0db2bac8368afd1a7a2bec40a881f15e141b621191211a7a41b20fbc8b903ed3c5e78b86870d0a06dc2394f419e8247fa78ac2db108a210443690ed1e294cfe2529356a62f00fc085c10b01650b0e2f790750c8e19241614ed9900e3b625bec02716f947ee1a191faa36f0c1499f504186464c5a7d8c2d3236d3d9e4038fb0987f0c8c61f4d0b8f3200ba608c3051ecd2d763648b5c97fb0ce482046b98cd2304230ec80f17f914ee29d86b882271ee430e40cd819a342a087c10f1a15042e0858d0a81cb0394685401f803e044a00ec01d022503a600e80e8a7672a445498fa7153d4ec67c08b00a75f2a342c98aeca75b072c3758232a75705bc32b45438a86128425b53a9891e15e2963d2c716ad4e9e580855115fd4e961ec90a2a74726ac5478aa906622b5a9d0c1d1035949f658e8b1115da2a4457f90a3162543de87b8b16934349f459c45659342016c68542818f221f342b286848273143c227844d02720a040314b5f81aa2d7a6adc5c51ab54e7e1698661064a1b1c7504c1983de0c943638c18a73b4dec4e9539b82022342741c66103de0cac3e889c7139a25dc69488571a7234cc6278427084a148c0be8e82a62f4c5c7b6530d86560b4c9864b7d8b6216bc08d845b16f91d3e03880730e9d4c360de8e30a56f0b4c0de88d3256d1b6e36d8c4898cb31941764e3184da0e8471852698b7e3912902cb311e1f3c3c59c4e359bf238d46834beb8bc2186c5f58468a2cb2a541938adc9fdb3fb45458abd06722b5a83dcb0f15a628cc5b54fe78dba31269028c488d6f378c2cd86b716d232743178f868d6f1ee43e0859b0d6e4dbc7868b590dba34f40f28bb702224554934907b138e2734479885726764c348b24c3b8f72) (q (ReplayFast.packedGroup 6 0x43849bc8bb51f964a22027c47f255a153c09289bb10ae26bc5f189b7130a26c429991c510264e0435f8da30e221f140279379233e423c4c8888325120fa40a38ba308561cfc7df49918f8a04944d88c0d0a66471440983a50fa21744870899107be3c62027c533238a31c40274991824a26bc5f18533238a204c9c08fc1215624ba23fd3810a6647144098125135e2f8c9db89b1181a1b0452e83711cf24c621b8c3e91c31013e9c08533238a204c09289af17c64edc4db89851362262c35f8da319361b0402786c5167a29bc882871b1f8237e46b383e908fe217498c8da1118e14741b88c3488ff14cc8e29381009e1b1459e8813024a26bc5f189b1181a3f048ba87c5074a1f442e893ea809f08549c08533238a204c09289af17c64edc4dd8857136e261435f8da30d82241c441847f07d24c64890804f00920e940bc92de88ff4e0429991c5102604944d78be3276e26ec42b8c9b0d8240e4497902f16fe4c6446b814727d1119e1d285d7178d049609292630b264482092cffd27021b144d4879f27021b1459e86c90d7e423c36187e70a66471440987110f8a153c233847f1bce20ec64489db10ae049493786250f120adc165842b20ea4eaa092c54f22420494491d0610031049664d93810d8a29bc3608b3d0e3614cc8e286bf220a1e7c41d812516fe235c3e28de71912276c42b89d31236275447986c9211e1b0c3f388130e220a2c16382bf0f12364c212842b1c16281c156931907121f2c07793df070e0c2c3e080fd0f2a438430a85b088ff153c991906100320b1c86182b30f11119e2a79121099218dc59e871b0d7e44145378a3b0aba14cc8e2938119361b0438890fb05564ad4991906100320a2c16382010f120acc15693d307d20f7c18f846708fe06bc0d680e4899312749ae447fa242153c31b871b0a664714409938119361b041768c651246238c7a1931917c63802233d1210a9e2cf438d86bf220a29bc51d8533238a204c9c08da319361b043ca82d705b2119c0e189232632217402a88c7107a249412184c9092e11fc38688991321248e08b8fc5031a238c4738be3138e37e462387d088cf22b445888af10d220f4491886511b2132424b847f02f20a4442b8466a7a7204c8118d09024a239c07a886105de0bd445782d703854c8e3128d70a56b14cc15590fb167a1c6c35f910514de28ec8e288132702368c64d86c10f8a379c41d93d3250201f409281f12645409e29a876c9ffb14cc8e28c71175d0a76357829d0d553e661f492b498e30d1c89048e98f8a379c29991c5101220ec79f87d08d5b409c3e845338f8a118c04492d488c74f9c38886ad0a9e31c438886bf1072153c7fe88e90f8a3b148cf87a1135e2f8c02386ad0c121e6451987ed0e7e44bc3c28bcb0592002c870846324c641d432f912303160064031853313691ab63e286ad224220e447486bf0e22153c7fe8ec5233e1e844d88c0d1f320b349f74f999fc620e48f1801903123e6476a4ec590720b3c70446ad90721e64474842327021afc6d187110f8a28cc9649379233e423c3d089b1136e26bc606898517c6241c441854f27e20b345e5878f0e7e002c6ca87ef0d5a34cc87093e503da4a2402485d11d8a242a9f8d12110724fbe9e593c8a7cb1e6438881550c2e1fbc870873f00161e129ebc71b1bf23f046d08d06a5131afc6d19381120e326c3609319251243ac59e53cba0ea328a704c54f1c114b262a792c89c43174471053818d7e4f5a964c2cf10721c44704451f979641d2231c5510b9623a436087c517c624643f687f1053e280c2d7873f029a147c8009319233e118a474c7c511d24b544028a3325924e041648627059a200c2a791210caa41d49e4c59324c54e063e288e925aa201451992c910061c448f193810c4e00640c4865d0f8a23a496a854f25914e062a79148a63700648f1c54723c53b3e1ac82cf080e13bc66d8f1f062e06248634c1d869a4e02474ca1318391fa636382d3037a0bb447488e3130a2dd469987e91709307695687c5100e4f5248bc2d3183a29b235fc7c50d7e4b5436a8917106a4f243d588031fce038c1b04c979d9e270248bc7c50d7e301c96a46bf8f8a4f246f393cb238a1afc51987bb27be0f649e591c527ca1f1435f8a330eb61eec9ef93c91bce0b6c409832f122e24544798c2d22821b0c64b4917a38a4ab43dd93df10260cbc48b86c30f4226bc5ba802d00b1245e41187110f0e0adc70587bb27bd04961d28813174601f44ed8125122d1afe9e593c927ca4ab48e288130f8a379c388931b13aa30b48a086c30d7e4fb63108b68a7d71f0487046bf8a9e12945b486251f0e1afc00c53e9857e10aa98dd3cb279220ec98d8ba2a7974f2c9f3d2ad27cb165489053e39c4643ea9e5c6d727954f860c488390ef2153480953cd8c524f3278cc7c127bd118e02485d1178e04742d985b108c6147c37c84d1147e3c629efcaf70e262bca360c71d0e322cf218ac3150d814f76310862500314f6e36c82050d754f2636b84a51a1a2f3c07393c8a3c720948f153d98f0e273c3b653d796761c4c5a250afa15e30127fec6c31ffa423a9ead0a914654f4e58287c51bce29bc5048a3b107641029e8c6c30f554f3e0038468a70f0b3483a4fbd90723e1c7de9386a79712949e553cd881622ca9e5c711278e16129e4cf87079a) (ReplayFast.packedGroup 6 0x54531857b0b7e1f54698804f100a1edc5414a1b9a8a1f423cec01514c62394606839705aa1e745338435100a29643e887110b7e15ec05a82f3035e4a524f2c5bf11ca3d124c9c81117bd1e763ce801514c623941cb8f331baa292a3cec01514c62394606839705aa1e743ea85bf0c5a395a3cec71105aa247433a8a1b00d2019c032804d13ca012402588fd11ca0e5c3168bb1035e06647708d431d0e26943908993118e4a7441e462d8682292a00acc0d072e0b5483e87d51a62005453d8805086a154448e879d14de18b43718a6e8f3b23943ce8fee8c5b005453d8c0d20fa34c41cb87d50e22239434b81af0f3a366a00ac01514d6164452540158c5a299c2a88c0d20fa01a40338065009a012402582d5103e2a0c68d8a5f002a350c48e866114de1b846054015981a41f440f8a831a36297c472839705aa292c42f8015149d18b6606907d1a6223942cc8435100e18b4535507d91ca174c2e58a6b14ce41ec53d862d8c5a030c525462d8aba166c034806700ca0134024804b072e0b5417782f3064218b46c381bd1fb2293a83dc59314953d9633e8f64a0db13dc27a87d4a04b090443a500b8ba22f1a7fecd750f993f9e3dc80970dde30ec3dc85e1167234f45ab8fe7012e16fc6f18b0f02223ff4190835d15422b4c0bf83a10f823c3435650038906024c2be4ffd8f72319c04b4fe78f7231a404b4fcb87222f1a7a0c09715760cfc5aa400b8db2002a761c395048905a65b48bcf02d203a2368c6d100151ce63f2900b019e1ce2752c6671c330b844694da79b921f445ab4c078e324f5a5b0cc790e9a0f9c81249a18e3a38640ca477b906e301a339cc9120c512f618780ed0ae510de2a4848d0981042e828810a812f025c373843715a626d42478a1f263e400c63684c11b4e152c99a4437886e022458744379a7a2d5c04b8a1316720e8421b89a11b7e271c9678aa0886f34f45ab8b39102a10dc57482d30ce510de50f848f18421b9c85884c10ef641b204bca1315762d0c21b8ad316c22d2c3638089161e3cfc69e84bd16ae2d0c519809696c3284c59c8ec3086e2b4c6be8b0f1a7a2d5c1d08a1302222aec19b8b43037a2d845a88a3320f6198c35f4b61942635f469e8111086e12f63df9156886f10dc60388031a7a038c5ab443781122c3c5a58a1315764614574832b086e49fc7524437936a284c5a18b4b011246145748abb03de011c36387b502221efc21b87c11b9110de5ab8b430cc2049421b86ed107611c44c08b61097926d650991548a0f125428389b49e7f34f40884f19a73e260276cc54d1db13b9e05a8d450fa9227e44f81829dbf06248094ed98bde3b6a753d3210ed9399e6968b848ce719cc1d083231ccd3a9669e8b569d0715444d247a786b61e9a73ccb010b8a2c3270ccb630f991f2e1a886c70f95379e5838a3d14e6282c57091c9261936861cb8a6c84a3168c1c141fb810e07ec1284d93874e3a9c77242bb866e0aec1f387491dbd06965da88691f3e06923bbc0c7001245ea189cbcf094a12fc18987770d75352e6e883c91ba207646a583009af3122434d4d4b9ba207642fd87390aea1a6a3b2c1e50ec92ece2528bb299db024c0688ea499d30b4c1f28f3f16d532962e888608a0b018c83a86550a0a15da64dc7630c4d31c62df8ca2988f0acc8ae481f8dda207a5f5c18900312eae20984150c4e49c400c4ba58ec62dbe9918018940f3e5478f49919e8234c24b4cc850d811f2e484898113a62e0c83e8fc08d83049456f8ae30d821f2c6748ae11bc6011c55286c712d22ba43a0854f194a3dd424a8471190525a66f18aa519d22b8485387bb12d22eaa3e5c835180e20d457087cb0d8e2e9455247cb8f96378c55247cb95c22b743e5899115d2201c6bc4991906a1eec6bd87a912d311a45ac8abd06424daa3e5cae112ea14fc6bd8abc8d832b7c5718663024a2b5c3608c8b0f960d845098add102a038c57090a915d224fe41d8d7891d342a4574483b92ea30343428beb0f991f2e3e58c8a8d834f4456f86c10f9742a45748c37024a0d7455e8ad7172e273442b89c117c62024571883326761f2c6fc87c119d91f2e7f38ae08d831b0c1b08aa50d8e2b843d2880301c51afe4e3897711ce1a2c6a582f4824b44843e2804f25aa4f543e2804f25aa14cc8e29381101225a46f3883b065a264441992ad02fe23a487d8c0326f207bc3e58a0704e60e940928fc113aa23cc694830f179a30d2092cc9b0d8204945bf893f0a66471440493810d7e28fc59e92a50e9a1d2c76c921b012227643098e72940f14cc8e288092702326c3608d09147e29dc59e86c71d051f2e40487cb0c723b9c21348e98f8a013c96a899110664ab429991c512d2379c196883b10121afc1d082d301d623a431c808092d314cc8e287c5009e4b543768c6f21f60e8440493810fce1b044c88c6910664ab400384690f8243842e2860d1ae6357c4b489c10e821d343a58cff17c628fc53b809106e22dba4b4c533238a20249c087c5009e4b5437686bf0d8225a44b38c0d17c60a7c040837114ba4c6463793e293231f140278c3725a911fe89a876c809f44849e491210f8a013c51985330b2a4ab42a788230fee46d2092c6c100ca019c0349318809f14cc8e288130f324e0435f8da30f8a04944d889b7135e30344c28be3009e1b0c00586f11106))) (q (q (ReplayFast.packedGroup 6 0x1f8c606839700421ee436e879d0b8a1f54388819110222f6459f4c3b8ec2302e318880097b31a5c3728b899e422ada3f1c0210dba20443f188378f6e2d323f1cc0d072e00843dc86dd0f3a17143ea88e5176209c40d787110322204459f8a111486005448d88fd0e321f8c2a885570ab22c6c4158ab703621ffc42090ff0e0216cc11f860f0c162d92415c6e50c751f8e4728bb1035e0e5c16a8c0d00421ee436e879d0b8a1f54388819110222cfc77087a9934a2d1a3cecb2910222c8236ec7b90042239460683970f8a0b543e885bf2666387c36e8e570f721e6e1a08a928dbb1ee40108c0d072e1f4470f819113361f149998bdf0dba1dee1a08a948dbb123c5c4462d91fa3a2c37f877a87a3168c4a0819721fd06463dc8675181a00840c88b291642204436e41918cea30341cb81910b8a18b20c8c02103221ee44728c0d12ea0e5c59a83d10faa1e740df8d9b0f3618043db8a448f3b30341cb83d10faa173c2e88a0514721ee400a898b05aa21843db8a450cc624742d0894104821c2a1e8c67507a11dee3ff8382832319d43bd40218042064460683970c5a0b541cb88e50d9e1e7440185bf0af622043d4479d804206443bdcc0d0dbb0f4452c427984e243447b2402184f2008460683970f8a025c36e8fd91b4d1b7604b88031a411b3e13c8021181a0e5c3678097165a2c7c7d388030dde20ac3d646cf84f2064460683970f8a207c999862d8faa0f463db812484f300843dc809704f21b7461d80210f72025c13c86dd1fce23941cb82d512c109e60c880210f722d0c7f388e512ea0e5c16a8b4b0b3619842bb827912c106464728c0d0dc21e943d5880306423d8452c40218042064404483d120122c121e8c0210322022441988e51fb22aa44b7833d064a3be2010c19111ca0e5c0108b03106a0f44597862d1b363cb45578fdb22c918b60de877a87a30644010928316050086606880714b21c4401086e11d020084370839711ca3dec6cd4021981a0e5c40387d10b7e296427c87111c462f7c1e88191002a23f447282d5024a1bd43168b051646282441a8ff104e23d5c17983ef016a2b7c2bf802117b118b6606880714b2049437a83970fa213e47118bdf07a2064400a8e770c5a28045808865109620d4467887f0d9e06f46f18aac8d9f157447e88e5072e0b546cd82f30eee0c9c19e8adb1fb62ab2316cc0d100e15a652c87bd024913f6038810687a3239460683970ad218b436783d109fa1c4e2e988071a6113f659787e3257e2b721e8c569106a13f42cd8c0d0daa19d4316856907a2201c389877b9bc62aba389c8e5192a25ba1e8c3970f8a0f42367c62d0ad213f43f38c0d072e1f1445486cf0cea0f42367cc0d072e2964388859b11ca2c543678697035e366c1908835208518b62b484fd0ef6166a2b4c4fd03221f9c60687c505ce0da496592ec89fb064460683970f8a13f49d393b116022bfc3ea8713032227e4517856889fb06443f38c0d072e1f1427e93330c5a1f546988807115228e450285510ad21c4a27ec77b03221f9c4728c0d072e0b5427e879d16222c8c580862d106e2a4c6d0885f15b637a4556462d8f8a4ccc316479d89fa06443ce8aff162a1b843f18ad92732302c589479d83221c4e1cb8c0d1f4e200c2e582d50e262c144728de31562217c54b4713981a0e5c3ea871111ca1b8434b81af192a366a27ecc0d072e1f1427e8a0b162e28f459290f727221f542b4c7130e3a1c7c00a88fd11ca0e5c16a8e411cea199433e87ff048a3bec82b44fd83220e5c16a8661123a4e9c27e8b110ad2378c9c7462d99ba34c22b4c8e512ea06f4363856905e513f6472839705ce15446f191e515563cf46cd419191fa303416a8809172e0f7c68d871123fe31cc11d862d0cea04943ce84fd03222c5c2cd86611e662c420c8c2d5181a346c5cb88fd07be18b433a812510121e74472895d18e6047c27c8f5708461f9c00a82e706d206442cc8e0513da3d0c31b90309c0b303416a8d1b0b7e23941cb86ef12c31eac2bd8881864238120c8cc0d1a362e5c38888fd07be47fc11d862d0cea049427e8c730846220433a88e505aa0b9c1b481911e8a4012440c80906d21bbc3f390ae89fb202421187e70f8a0da436a875318b632f438787bd26c201847fc84fd05461e1416888331f723014999479d91ca0e5c16a855d19ae1ef460683970f8a4eca316cc0d1a3623f41ef8c73023e2e5c27c871105aa20247ab801511ca0e5c3e2862d17a62ec41778865035e265439086f5024a3b843ce855d0ace166c94590f68f3b30345cb82d511fa0f7c4048f571a3613e400a8c73023e23943168bd310ca26543908bb123fe1bfc45881970386085402a89610bbb303468d88fd07be31cc08f8b9709f2202416a8003123a18dc2d185dc8c5b0c8419b862d143e2ac2316c32118cd0056606862d14f61e7452f8015150610d440f888114d500563ce8a5f002a298c3168a7b011a23946068809172e346c38885bf21f6293c2bd80b5187e31a452b50fb87be2024034806700ca0134046804900960e5c4ae833714de2ec40d78e6b1dc2486c6848d428f3b18b453d88e5106a1e745d88de3149e06f46108a6ea14f2a0c40f8a6a8f3b378c525833d149d18b6472839705aa1e7405a862d05dd41f646582449e8b1984799c5a312391e761cb8c0d0f3a) (ReplayFast.packedGroup 6 0x4a401f8ff10f521c4454e80c31cb22c6a235cc0d14b2008447e82d5123a00bc37f91fe807f239416a839705e630343e8856d11ca0b541cb82f311fa303452c82670706027407e8f57029a1c6c0d187d102521c4405a8d9b05ce13f419f8ce7068239a406388791116041c2cc8bdf23062a4437283690d2e1a540e58489016600fc54a8a9b151e4db441c846a89fb008458d8c0d14b21c446b581a287a3239416a839705e630343e881290b7e296405a8d9b0042005447e8567014213f41338f57070605342d18107111e21f41e844fd8142159c09485bf09f202d4013884b10fe0f4606383410a4d068e47282d5072e0bcc60687d10252009c6cd81a30ace02841e880f9018d07e62d181f887a330341cb87d114b213e400b801511fa0b5443c887f1116212c73b82671eae2d0c1c183f30b46041a0d1c8e505aa0e5c1798c0d0fa204a452c84f9004e366c0108015123a068c1a080b914862cfc7bf8fe083470b5448e8c0d14b2049437a88e5072e0bcc3e8812909f2009c6cd80170042005447e82e707a22cfc51d8b431fe20cfc8b182671eae39a47dc838316760274336866b108e2124448887f119e068c1eacfa7018d0f4660683970fa204a452c84f9004e005447e82d51cee39d44258865112221fc4678777048a172c60681bb072e1f4452c88fd05aa159c05e891d020e05341e841a387e20fcc0d192f687a347fc63984fd0345064660683970fa2174452c84f9002a23f416a83d1032106667b591fe832309e448e401783221ee400a88e5181a0e5c16a83d514b21f4438884f90332005c37a871b024a1c143f18bd317620bbc70a801b00aa265c41588370c5a28d47d38a308c5b0b543168b110ace02f46f8891c906f1c6c27c8005265e18b42b38b109057064460683d514b21c440cc80170dea04943828eb70fc7208c1738321067e39a416786e523c61e1c3b1801908163f0a316c4f9002a23f41cb82d50c5a0f4448e4705981a0f5452c871103320e5c3e885bf03221ee401088e505aa3e4472b83210e0a1e76572832715391c16203831711ca1c1499190c6833300843f181990f3a30341cb83d50fa21ee4010819913ca3e423cec339153906663f1879d181a0e5c1ea87d114b213e40c88823002a23f447282d50676339c48e8bd305de38546c98fef033221847f886f5134a19bc37f812506fa0e0c1eb83d9013a211451e8a290eb61b3450347e38f3a30341cb83d50fa2296427c87b9002a0b544fc8a2f1602247431687b7161118b6338871b0c591e76606839707aa1f442df819110461ee447e82d50f3a2c042d1837f0c462fdc1eb91af0cb24d242a3815b24791e76606839707aa1f4452c84f9032218dc3dc8021002a23f447282d50f3a3e4419d8ce717a60bbc70a82710ace3d0c4308a3107a11e76606839707aa1f442df81911046188c5fb865902b641942bd4417882e290a3bdc44d21ea4bba3bacfe30ec22fac7eb43d587aa064460683970e221f542df88230c46328a1eac19107aa1d843b180190c4e208c5fb815b17f1076e3b186270ec2076c00c43d583220f549a481911046101c5d546dd948628445b345bb9652204c5804417902628ba1eac6dd0dea064441187b9181a0e5c1b4862326920f543bd86cd0db204943ba87d50b7e172c3ce85bb0f16435432d843d082d16ee0c893490f3a188c01088e5072e0b54173854712e248047f185bb17620bbc05a857f23b11e760c8816717ed1dee0c886232692208c3c38c9f258236bc00c43d58dba23f40c8934907ae47fc11e824118e61ee40108015072e0b541ea898b11fa290c5088b2915ca2d1c745810102061ffc78a87190d710f560c893490c46208c40980791fc6102c1ea91428eeb00844728b29155a48ec591470590461c1431391490c8a19342bd888126f91c16411880126be478c2a382cd087a41d432d46dd8042005c3db8b4d10262c2200bc1910f72008400a88fd11ca30341cb82d5002e1edc5a68125164e28fc5068b3d0dba48ec3ea8bb1156a173c2e881bf10c20f449c586d9279a3ef200bc02111ca0e5c00b81af1b361edc36ed1131699005e0c88823002e102c20480190c4e0f568f18547036310f432e40178322208c0d88fe3231e20043b0801703b71a5c41181890ee906c6311819183b606443db8b3283231c14472839705aa00840ed8b350ef62abc19f82ef176206c473e86dd03222cbc1ea8a0514721ee43ce8015181a3a2c3f187d50e3218b448e8559037202fc54a47e3940a28e400a88fd05aa173c2e888611dc20f444d28b308e0b076c3bd8aaf11ca008459a833f176206c473e8191165e281451c87b90dba1e743e2915f002a246c47e8c0d072e0b54388872718da1f5452281170b9e3a2c43087ff07a20dfc87f89a5123a0f5c92a8705116618242db477b8f8a00840c881db165e239459a83d50f7230341cb82d505ce1dec17780b50fc61c443ea85bf27524cca3f1c82b17222c4a1eac397035e1dec6cd41db80421b7440881db106d0a0e372901a83b72f643f18321181a0e5c01087b90dba1e742e287d510221f148af880305ce0da438c871b181622940ed8453089a04dc14183d483b70c8417382cf059a2adc0ed8325034e4842605c0210f721b743ce88030a261d8464a83d7181532560108a111486005447e91ff18e608fc07f939a97b3)) (q (ReplayFast.packedGroup 6 0x194033804b00d2012402692a11a8608541738337074249ec48a88bf0eee361c3638d568eef0e8419b867d24f6244c60687c5254235cc2df8a131e62166c9994721906a3922389c5950b2629ac2f88a628e0b200c406880b100a297c5358a7f0be21cbc81f46d19a7a29fa33ec8151012429a335cfb324f518b64098a7f101a17763d78a828ad3011453545278a4e1e822b3c7bb150514f619f880508c914b63df8a5a89ff1d4c3de870f09fe14b465e452797b63c1a27ec1e518b511ae1a48a4a87e32d5c5ad92e287c72a8404b8b550b262c7a1f0c021067e3b4a1eac0cd0af50f464fa81e9189e148c24c42f38312194c9b6912e84f30d6463a41b98e4e1b4462e4199833217442e7886483331f443e683a50e3a21920c8c063015341d4618409781523f6404b40a9936a064459c80971bc62c3c550817f1e7e2b4c0cc8fe70af602d40548dc68333025c5508c6915d20b4c69e8b571bc62c3c1d08339167205fc13c8b511e7e085450b8a4915062cb46e481b90332369c3568c65017e272c4e683e107c6215c2168cef0afa0afc84b847111aa235c4348b7f0a7a1c644514279812e378c79f8b0f1a7a2d5c59c87bd1b922a840c8817f15a60ce463483a10d5a1efc78641b9816a066669e8dc9012e378c79f8b0f16ae06445698c6925522ba20c8cc03012d02a604b8c69187e2ba201fc8dd057d0086472839705aa005c08f803f00422d5455d923b16863d0417780b505ce06047588b1e807f005c010811f16aa0b9c10a81b9007e06447fb919707e100fe0dc8215002e008408f8b55007e00a400a88fd181a0e5c3e282d5167244444c98a590fa209c427c884b04f2224448e8199015200240cb91928323005c08f802116aa064416a8021002e047c472839705de25d46068b55016a3b1480087110faa2a842df80c3163e06045a18579224611c47c39089169506e600b811f11ca06e46758aa08373005c08f802116aa06461a08aa0823f064408f8c0d072e008400b800b1fee1f4447282e7216e38dc00183d109f9064608f8c0d072e008400b800b1fee1f444728215032238540d1c34106762a3a0c8cc0d0042005c0058ff714b20e5c3e884f9007e09c4014801511fa0b544258279112224740cc83f307be28bc0c880a900124be20cccc0d072e1f4401f88fd23fe31cc0cb85a30151047e6068021002e002c7fb8a59072e1f4427c803f04e200a400a88fd05aa290c58583df23fe31cc0cb811f10ca212c42e899512be066448e85a31d7202a410a85dc833309c433e86ff0e4102a601f8c0d14b209c41cb87d109f200540148865119e2184457884b112223f416a81c319e20914054810700e205340cc400b804230341cb87c5034644040dc8003042a002c1798bdf14720642179ca9303f31654590400b834600843e291010006303452c8711007e06bc0058697181a00843e281a3220215a20dccc0d00421f140d1910114b20e5c3e884f9007e09c43888029035e005c00a88fd05aa387c59a82f30e26388c58d8865119e06e413c891d0c762cfc96a81b719e207e412241b985ce085488141a38042068c2358a9d07aa00841cb8c0d007e06bc0de8b3f11ca0b5442f833d05de02d44fd8e17002a06e42938b290b9e353c3ea45279636178429341b9963606f459f8a43005206bc0dc85671e722ca22b3ce871d162d1c7718b4c87ab00842358a9d20c21f141738369156e0f5457283270acd0f5641c835307a9159e606839705aa008423588e5153a0bbc0618b1b1dce4b2455b446ba0c218dc4728c0d072e1f141b488050fa20f4423584fd9c2a0fc2235c83905ce0c848c183d51cd10fc616a8015007e00a460683970fa2296427c8279123a09c431b88e505de159c7a181911d6e28c21e8c03f181a201452c8271072e1f4427c8029002a23f447282d52476342c19f8c7305de38547f8846b0ace13f20d1c637007e00a400a88e5181a0e5c16a86c307a2201452c87d109f209c40d1923b1a160cfc70a8baf1fe230b47a541a3900a00840d18a21150e06440058a92832300fc6068a5904e20e5c3e884f9005200540c88ca4834700fc606880514b209c41cb87d109f200a400a88e505aa0d042c98e1703463d0c430806f03210f4601083d10de22ada1e8c021007e06f43718b3e85e71b4400591df167d068e01f8c0d100a296413883970fa213e436180290042005447282d50682385c5d78f43136e3d544c283f3005e39541f88279120e288c36c8d42807f005c01088e5072e1f1416a82e706d2366c1798321007e200c7fb911103460f4454e832701860cf45728b1b156e0b3c37283d5139e305c2a3873318da41d491a43d1802e00841cb88e51b3600fc0d1879d0042005c1cb88e51b3600fc0d18b3f1712005c01082d5072e23946cd82f3016a00fc0d187c5222218dc7fb8803004e0c8400a88fd181a25d41738369059e2a7406180bf16360f441ea8547139e1e34388877b0eae33443ea868b07ae2d3448e906d23fe31cc11e84fd8b463d0a1eac2cf235a1dec76243d192ea1b0c36c8b470cc234920d1c341100a2a8201fc8e505aa0e5c17980271b36005447e8c0d14b21f4427c8129034619d41e8803f10963fc4448887f09fa0d0448e86ff06fa0e0c0a6809d07aa041a27ec2d500420f4400a8c0d072e1f4452c84f911ca0bcc01381a30cea) (ReplayFast.packedGroup 6 0x7c52786f114be010452b82530a9e011453f80ed15060f9481c891117c632243d88a7681db297c00f8a4f0de2153c2ee804584a6007c5278045122a244c48888f3185a30345f187a101da2a0c4118dab0f76189c52d86550b7e2302076c6c514de010452b801f149e0f946448ba314ee1a943938f6d17ad01160208a5704a6023c046842b1c160f942b38a5a802b005452d8533003e293c525825301da1e8402285930d8a29ac5318a6f1d8a1ccc1e7d0751e6103b600f8a4f136226bc6068be3008a29ac41c90011d8a153c3bb873f0e222a0c3e683cf0fd9005600f8a4f0e5229fc378801508c620e42b44015803e293c3948a7f059e1bc40208a5704a61e8402286c514d629bc7628be70e22294c5258a71002a1ddc07688f11cc62a0a231c01f149e0b3c0208a5700d2019c032804d0092012c4d889af12ea00845f18a5306b22f9c1198d87035e1b145d6871108c6406c39f875516da2a0a394c82f0e522fbc1e3801f149e1bc41678b7325351ca600f8a4f105e1ca42b4479d83ae0bea296c803003e293c405880d100a29ac52f8a7f027f3b14394873517dd022e04586c51b0d022e0208a5704a645046159038808315a40208a5f027e294c129801f149e022c0468a4b0b26298c8309323003208042968a5b081a1eec18f8a8301aa20343ce89151226221c60680fb016a3c9453f8d451a351e7652981310a671ed453f452d8ad2010452f813f14a6094c1c5852d0c5a49ea296c2d5122a244c473801505de29fc05a8f24808315a40328067009601a4024804d0a5a007c52783530082350c2998a7f0f3a14b409f8a53003e293c1eb83fb080e46b452d8a83001620144e98fc10dca0b3c41c89cf0e4e29da299c7a90a5b0114535852d0a651e7600f8a4f06320c5c02d80e70e27080479b910a8a67007c52783531496164c53186f10a9e13242b2452d80960134032806700d201246c3804514d604fc529825307f6101c8d68a5b150614b46a186c50a8e1c4c4d88baf0a651c4e2a380210a6729fc31088390caa1c4c525452d803e35fc52742ff869e439209fc01f149e0d3c129808b011a292c2ca859314d6298c991906100323604861820108260f5c8d6894f1506297c06a880d2072245444380fb016a15ec79282ff027e0bf2129c2530ad1149e3ae934488d720e416789b1135e30345f187ef07ae304c887844d03120e249b687cf0a6610be3728c5687c320e4167877b0786074c67e82a99b9e062c5b9937684a7094c52f83471495094e525801f149e0d042c98a5314c6014e619916a803f007c53d846b05520194033804b00d2012402692a11a86007c53d86c900a629fc4028baf1376215c129874114ee0f8452f927b072214b21f0c2a900ca019c0258069009201349508d4304a61d0453b808f0116007c53d86c900a629fc5d789b710a6089c0f78a57100a10bc1a68a5307c214b2217ca4b00ca019c0258069009201349508d43011e022c00f8a7b0d920aa40298a7f175e26dc429822703de295c0f289b91112201429381af011a424c52d83e114a60c5c18d80d501f602d4217425380ca019c0258069009201349508d43011e022c00f8a7b0d920aa40298a7f175e26dc429822703de295c4028d950c1207944c28527035e16142c38495093a12840738d0701ca006453b82530359014e154801f14f60194033804b00d2012402692a11a861ed43d88a5b24361d040298a5f101a359c5f2882a80a70aa40258069009a019c024806500a6294c3d8921b003e29ec9508d430f6a296c5ae8a570d92022c0468cb1069a1dec05a81af1e0e22ec461897f11122e0c0f2879d063520ae0328067009601a4024804d2542350c00f8a7b0fc71b243d0477b87864452029c06500ce012c0348049009a4a846a1801f14f61b2410a82e70ef626dc4298d570552007c53d82150fc629ac85b80528fc7007c53d87a99496164c4668a628ef7007c53d82e705520194033804b00d2012402692a11a861b2410a87a1101629ac3d987b10f6a299c90d8a5b05aa1dec7838d57035e1cbc37186968ef70aa40328067009601a4024804d2542350c00f8a7b0d92022c04688bd1176230c4d2897f111215446838a63092a3c943bd85888f3b292c06a80fa8bbb1ebc53f42a98552177453f42a99506007c53d82a91026204452f8a6b0eef153c5fb862320be2ef47f1933c8553007c53d806500ce012c0348049009a4a846a186c9055211ac3d042a9803e29ec23582a914a626ec42b89b710a62a0c0328067009601a4024804d2542350c00f8a7b0d92023c045822703ca07bc52b8a8514be49ec1c8822085532a0c0328067009601a4024804d2542350c00f8a7b0d920f84110c7bb14b5007e00f86d082630e8493d401f803e022452f401f803e0d0c525401f8eee294c33e92a1042a088493d903907120e441eb8a5b003e295c1f28566803f340c9198df7183e069c10893651aba0aa41c387c10262007a110c77714a619f40328067009601a4024804d2542350c047808b122a244445f8be30f3a1b0c3638a6f1b722a0c3d48c6f035e295c0f782208f530194033804b00d2012402692a11a8639ac90d8c6f1932295a3cec8bf110e294c0328067009601a4024804d2542350c047808b011a3c1c11381af03ca07bc52b835117720bfc3bdc0d5016a03ec52547778cfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28c40228a430b262882036c0451486200c01c80370f4226dc4d7898516ea420c4834005808a290c5178803007200dc01d8221198e28ec09889af16ea0014514904700b20f94516806b8f762922002c045148600ec01c8803198e28ec09889b7130a214c10988ff00162894037806d006a001403582ff14461b241138225120e0af43c98669038a28fc45688b10f6e1efc463893314923dac1ef839106f9088651781cb1485084e0228a43007200ec6948c2d042628ec3628c4e84270114521813103970d1c5104131808a290c40187a1011f1b0c835400b808a290c0058a490f7228d44118825103628e45178a470b8a0cec66c89c7185a023a005c0451486002c1a08a20811b1bac835400b811a28bc01c803b107220bc51c8a47011e26c44db800b130a03b60988a2c811f00ec01c80451486200c6638a3b0f42163c361906b146102360228a43100600e401d833b198e28ec0468a39011e20b452380ed147e30d44c08c0d1a3616fc51085931e6228c2076c04514860cec52380ed136200843df8a2c81db00ec01c80451486200c6638a3b0e4e1e8436186c909f61a5c51181cb0a9e121414a80e52646328400c408f811a28e401d8039008a290c401833b198e28ec51492c511e223d447b88e5130a26ec61a9141147e1b0c393882d0d2e291c0d78a78811b011452180698b2a2882032c7b514590116034881d00ca28ec4018d3d106a20cc51c8a2f148e292401c8035007601146278987118a23dc8798a4d144631a45144045806e1b0c3638a230f560d5c5108a2902fe0f940224069903a29240328a3b100600e401d8a25106a20cc5178a3900d21d0451f808d189e1b1c6018a22811b292434f8039006e261c4c288f713ae1efc516861d206a28d4514925f18dd01a6330803900761ac44c289d71ace1fb4234860d011d0196046806900ca200c69e88350fce00e401d86e1176e001c23480ed026330d43df8a3e81db1b845db8a39144a28bc5238981181a36fc2e2808f8f8228d2034c0691a7a291a034c069011b2074524406980d220cc51c4069944201a43d18a1e80d300e401b803b0f5631bc190835b145228bc1f2830f11ea23cc4c28915186a29a451f80678f7e11a2032c065201e2892032cd3d148e2074524869f00ca28c42cd8a350b96019c41a8a2e80cf34f452380371b3a32cc51440659a7a291c37480370f5632cc4c7832114524b1451782d31b3a23c41d085bf11ca2582027ca231e560cf4510404d85ba4a7a025c6d7197d0126378901a808334f4594401f9a620e5c4e388e72521005600a8a7b0da2007c527801514f6012c1ae8a5306ae295c1698a4b0642012452f8041074204c448a891311ce30341778cd7016a286c531404b802a29ec00f8c67149d012600f8a4f002a378c53d4041802a29ec368801514f6007c527867d008101161918fb08083378c52f40158ad2012c026806500ce01a4024808d1b0e013c3628a73003e293c2a7801514be20e48008b811f0d00561098a7f009e153c361804114ae094c0478813008a005454188230f761e1452d871120d100561098a7f1026012c026806500ce01a4024808d1b0e013c3628a73002a07940208a5704a603b41f28915122223cc5f1830f190e03543048ca684271ed4416801f149e04fc52f801503ca010452b825314b61ebc6dd8a8311e6203448a80ec808b012c026806500ce01a4024808d1b0e013c3628a730e7e1d6c541880d0089013e027862d009e084c5418803003e293c3d78a7f1022022c53542138a5a013e025804d00ca019c0348049011a361c12987a1136226bc4ba8c0d16ea084c90d866304421f043da8a6714fe013c6cc868520c616fc238857714c50886025804d00ca019c0348049011a361c90d8c0d002a07940208a5704a6296c16d8a81061a2a0c21a80d517ee1ebc5358d2314fd084e12987a1135e2dd400a81e50082295c3df87b714b62a04541408d8082295c129801f149e023c83d8a630e0a297c316808d0e221cbc3988c6d14fe19ac83483a114b6294c0eb80cf22890236382862d14be1ca400f8a4f0dca00540f2804114ae094c047808d0bba2a0c10983d7085624544798dbb04411776382862d14be007c52786e50eaa2f5a109c823270a3c7c3ad85dd04251c1600f8a4f0e5220e4382808b15051c16394907b14c6007c52786e510720b3c62b87050f521ccc6369075108f062c7fa4837936226bc6068be30f9e337c5d1482b8ee2197a3d4c839003e293c167801503ca010452b82532036273c3c7873f19764f8452d82db07de34ba316c62d14bd1d5600a81e50082295c07683e523ee2452394ca6b003e293c372858f20d6298a2eec1a70d2d159e65b8eef0b0d14ce2a38c170ca9118e2a38018837317bc45a40ed8082295c129808f011a0f942154015803e293c00a8bc314e501160208a5704a60f9481c8e6f0fdd005600a804514d614b45418803003e293c0458a5f10261772045c6f10a9e36ac31390011d8a0b3c3b0801903123b5402b865a808b14b454188110bb9005600f8a4f002a1bc40228a6b01da005452f804514d6022c541804114ae094c047808d1376215c21583d9044103b6129858f0f42298c362906b14dd022e0208a5704a61e64034806700ca0134024804b07ca40e44888be30b1e21446448a6314ce29dc0dc808a808b) (q (ReplayFast.packedGroup 6 0x72421d45118bf21cd4245851089532dcc3f28dd1059a12a228ac4910d3913b639f8e4c82ef33fc27685150a4a05da01fc077007d29164288d2d1f110e763d288331b720e72521c05d25f609f45d34a3fa66a445a209c413252528f6067925100c5002e0eb834f0016405234ec7310d3928ee50b8a0b0e82283251cc1c904f128d61378a3182561f6a517d08f1ff928b609287cc94532d545a18be1169528960e288d294474c5c7844a218e361c6421a4a1b8b6e16cc42585c70a59286639486d0917f383c58b48a392b6271c4ea85b10b5e271445f4323864609b447988a2940f1c1421a43c19302261460689d720962ed40ccc67d086901361e08b3a800b00140264015802a066236ec0150db927ee00a8ff093cb00546034013800a005400941a5800a00540d249b5802a001484b499f802a001478b4997802a00149e1490b800a005448548d1802a00144684995802a0014986498f800a00548204971802a00147184219800a005410c4473802a00142394127802a049a4b0c015000a4cc24a0c005002a267a499c015000a408a483c005002a3de2466c005002a34da15cc005002a0ae2461c005002a47ea45fc015211922ee00a800526490eb600a83ac8233001400a8118916300548c6401b802a006a391c0150e4522b600a80052501228e00280151de9223e00280152509222600290e2910300540028fa090e700547c9486d800a47c2434c005002a47ba0bbc005002a05da30cc015000a1862267c005002a133a432c015000a3352431c015000a43b23ffc005002a1ffa136c015000a09b2430c0051efd217e00280151f3d217600280151d99212e0028940909300147fd4845800a00546aa4841800a00545bd4553800a154a41ec005002a3d4a40dc015000a39523edc0151e851ea600280151c7d1e8e0028848801f0014007479d800a21023aac005002a39ea394c00510891c16002883c8dd3001400a8b648da3001400a886c8cfb005400288688cd7001400a88728c5b001400a886280ef001400a80768bbb00544254569802a219202ac01500a914b600a88608a4b00545bf4435802a217220bc01514311046002801519a50f8600a8b8a87832b2c5598de716910e4e002901e83972cfc58d8b470cc215440e5435b8ec64d22129c78b21aa0b42110c6d7267d084e56e8ad7102a077669e8ae683972be45858ab71a9a2b920e2d18b15f104fe8bf8b4a82631bc425b40a396aa2be45a38b3f15ca198471e406fa02e3572036cd0103b901ae00a800511fa0b6c5b689c507de398c7c58f9d0a4a38fc03b80a50146233c48e8ddb070a0994794404f906204fa002c005254228f2022c6251f0d00ee16786d9277100e61668dce806f3e1c65740358c4e22ca002c03b000a3af401d8005006a19846108a3a806b241c4c388c5008a00d40278035120e261c47b803b000a30e41908357258900d601d8005144a36dc01d8a25120e261c0028a23006a310451440358076288447b88c5007200d401b8331061a0c3c11282db035e11a46f08a2f07ca01aa022c03b000a308201dca2114860114524803b145e165451c87bb00da28b451483d900dd01b60028a43008a29240368c3b174a4d22036ca43007628bc0028045149201b43dc8a3507ae01bc51484150822104c516933900321ebc52390a324e228e2037ca4300de290c0028045149201b401d86230f7628b409887af148d04c601b8039061e23cc48a88f1181a28bc20b88c1072216fc7d28426807700140228a4900da00e401b806f0c461eec516803b07ae101c9af8a290f5e151c1878a4711e200849e08a2480771eec51686231fc600143db8a3f0cd200e401b803b18764d243d780190e7e291c0c486b11302261c01088f7144a304c60e8ca9145101be2ca8a3880db0cd41a08347069228a45128a2f14463b3c8624045808a28a4510833500da288c364806e80db0cd4098806c80df00e401b803b00de30d43578a3f0f261ec41868a4711ee26ec5d74131807200ec3628c4f00df261c4c288f7136e00dc01c9035145a2ebc3da8a4680d318945fc4045807200ec510804514461b241a48069144a16542c98a39146201bc51d8cc7100a20345238a2f01db17c4955937680df48bc466848f1e62430452385bf03b220147098ffc80d328841a486c90b2a164c51c8a3100d2201452388cd0f6a28ec51682d5072501a651085931462165451c80390076331c3d08a3b136226dc4668f31181a261452385bf1a6203b2022ca21007200ec0228a25068201a4663806d947616542c98a3914621bac98f848f2182075496d4069800a2014405880d148e28e409f8a2e808b011403480390076165451c82ff20c228ec8698cc7068e28ba034c805101620345238a3907c228ba022c34f0632430c02d80e70032039425385950b0a188451c4005800a0114521883900d228e2032c3590f3a1b940eb83c1174d002e3988e28800b002c51280451486200c01c803b145e0014523806514520cbc6638a3b00da1b0c3648a230e5e20b40eb863b026101b6517804514860194514832f00d901960028a47103600145238065008a2924521806f14461b240028a47145e200c01d83df22723aea037c00b144a01bc51d8005148e075c3ed919480df28bc0228a43100600e401d806e826328e42c78a3080df072c6634005800a) (ReplayFast.packedGroup 6 0x4445bd8003180a2d7c020400382162bfc3768a13160e2dec8358b0515ae42a455486c700050106173810b15fe1bb45bd906b0f8a42a4645809702222c0c1b08c050f7e2c245168041012d2dee0858aff2152025c3e2811116060b9c634800708d21efc5848b5f16f601064e08be3272a1f040204b7b988a28b25afc7c11cf1000e50987c50222025c00184690f7e2aa458381ef064a025c50987c502222c2487e8d970c12261c2c388f716bd29d60b983e91a11293e1d08809138e275468d87cf0f56174451049539c8a2332475cad918d6216e1f2898e8f572ed4700867c8d6f0f9456c409b81360c2a33dc0190c4247d229dc2f111c623ac46988550cf615ca085ca13021513b601580270ae5009642d802487272a1c9d28aa882831ffc1c9410ba15205046428141230a042c78e853b0216174c04b927309da0cdc3068eed08d2201c68d859113821efc5f19219153114ee939810b0ba6025c27683370c1a201c78d873f1abe0e8478e44ed8282042c04b88070ba615742cd87c10a7611a4003902109da1ada367c60d17c624643f8829f14ba16c40a6890a89e7027408d8104820f041c44686e886bb145c3214141821649343e2835d0112287c0a0810b0db60c8404b855d0b360cdc30688070ba613cc23489f11e1a294c77682db13aa2a3c55488f314d513ce33a860d0aa2201c2e986cf13a6303448d8a751f4e16bc2d8859104e613cc08e89e9150e27ec2968a4f099a0012367c7bf01010d7608592af02161b6c6c2810b0db6025c2ae859b066e18342a888070cc20d746bd86cf1c7a11a477e82390f4b1efc09246cfa49a042a1aec10b0db6025c2ae859b066e02241ae8f1c8bfb1efc5164141821605043e083370bfa025c6f1835d86ba3bf20a0c5fd0216025c403855d08d21b3c4e987a50c1a050475a47a5812e378c4f845fd8216300c78e435d8ba6346c64b924c8217157408581418db6166a085c6ed1b721f14044810b18d22abc3d58351158e2e4454a90b102222c0c3d2855d066e254c2a88b7d138e2534473857317fa11c40d781bd1eea318c597410b95ba2dfc16d84690dda1eac5bd8ac706ba36e42ae853b16621f14044811102161efc768410b95ba2dfc16d84690f8a15743768db916f62b1c29d859b0bfa254c04b808916060f94088929725324044031810b0e221c9c9028c9282171eac34a8697090a074417b810f021605025bfc55d0dda36e45bd8ac70a76166c4a987ab06ba42045578b31152a025c0448b0315ba0f9419087c5022234bc5358f0f11e230343df923096f71bb46dc809701122c0c56e8a0505ce2e44466493d9a7a081a450c2e306ee1e743fa86170dd120ce26684c5047a281a373cbb5053e1ba235bc59b1f721ada1cec8a10305081e10380890dda0e72103c20714262cda103d0a916ae24f45a486e7168218dc6428c69228e2ae402386ed10661b1c637820722d21efc5a78b5b1bf227544bb8d2925ca35dc6284833a15231a43768c6f186e20cc3e08dd6927b2dec49e8ab896f7378c9b78b7a927b1b5410a804716fe2b9c189c7a506261eaa28bc51712792186430868896ff0c146be8b7b8daa0e72450c62d114124ee3308f191a6520ce85488031066081a410c7bf15f51b9e3738bb7166e2a7c62291be82271b9c6248112842324ec6178058834f069c10847318e6220825bcc8c90dd102f605e80c5140d2d9e396930683ef1e8c0fb44df894e137a5b2c79305ae0b64344800f19e929ee2fd8b7294e70cfc0de8bed08c925be39f8c50906b15a446e481d87420bd477280b50d1211c45bc48158916018a3d6cf1b16491e9e25080188b772ca458085bb101a2cac3d78b2c866f1e9c56287ad155a2a4c19e8d3d16560cdc41a87e714f62c8c3db8d69164e25bc5f485708f4f35ec19b881d16021e9c6208ada8f4f29cc23487a7164a34f45958337103e2c843d68aad102a2a4a539c33706d229ca40ad2651b191e9e69e8b2b066e207c59086d50f4e038c40a8b00906b29ec3d68337155a2c8c40e86c71d511e6689785470a9a3b7c00c43378082284c59040418c6e025c3d6879900822cac403833708d2001c549809714f62c8c3cc80411656201c0718b25066e11a43d68aad140235ec580911b22a62d841a187cb9ece184430985d50bae066219bc089066d1afe403920e866f025c3cc80411656201c53d8b231d6a2c443d68aad16021f2c56281bd066e0e843df8b2721c2198c35f8cf08f97025c3cc80411656201c58080e3164a29dc3d68aad14f62c8c3a087cb13062b6a3d6c799008220d45b29333103e025c5958b1114021bbc4198d1315262b140618de30f5a2c041ab8b6690b7216c36848359a4220d46018ac4906b2d942df8a01105215ec59580b5106a2074580809718d22d9e4668ada96cb34846018ac5100634f441a881d10662cac580809716420e8468d89cd10ae2a4c6558c69041d2a0e83887ee94ff1d343f74a7b984220cc6228a93162216445904a778f7e2c9a539c7e71ad129be36888b703e929ae1988b8494d3095c38786b31f69299e4cb843494c72fbc9ba4a5fa556213252dd1310ff5295e11f823d13692496492814a94a72d245988a991566446c5834a4f951e2a545458a9914922a4a526c0e51f6d292e2068f628c6318c482f4a4983de291249ec67d1279291e1eb91388d3b))) (q (ReplayFast.packedGroup 6 0x2a602980a915b502ae2cd834d10720cdc59486c301562ab436486cb164a2c8c94c8cbf053a101488740ab866e2ca416782550a4e2c94032880680a702b419d8337165202ac4ea8c2d175e1f2c588810900a62ab2087cb230d8a2c92084c33716521b243658b250ffa2c8a055c839066e2ca4055873f0fda1fbc5b6860907ae2bbc1d782a9155a0424364810f164a1dcc7758f8685530b3c1ac844c821f1b0c1d78839015a1f1419b8b29155a1b243658b251646153c7c3875318ba011c0c492990d2e4a5c6ef865b0c0a07440878258821302ac19b8b29015a0cec5d7815302122ab20a9c35908d5042619b8b29015a0cec5d789b7130a02ac39f87ed0c1220e42a7909b26da3e1c08440ab82a60ad42a78337165202b419d82a9175e26bc31b89b1181a1d944748369152626dc4c2883908461e3489787111ffa1f3c0558b231ba61b343938aad02132c946cb8b26815704ac4ba82e714021e640d7826f10e60eac63089050f221e4c333866511161c1408480d9234202aa3cccbad0dae2c923b2c38921661f3c2a68711225d1ace38e8524856b0b3c55682c9059a0cdc59480ad06760aa45d789b7130a20e42a793dd1e361974592818b0312365c0318019164e1354250853885530cdc1548b2882a702b419b8b2907ee2e8c39f8153055309541678aad0d921eb212ac6c31bc9054e19b8b29015a0fdc3f8815317461cfc0a1833b175e26bc5ba8e63061e2bbc0f286b3055200641fe825505691ace19b8b2917461cfc5938fc10f590aa619b8b29015a0fdc3f88a93010e054c19d8e6315de0ebc1878ba30e7e20e41548b2503de2ab41678d2b0f32062c71342a981b61d9418740ad965602b43bd8adb0f622c9c19b8b2907861ed48438aef05f60d6453040ad9656295441883c316421f947b88dcf04fa074c0e682a915b60d342cd80ad21de1e3c18d86b31f6d2c863ee883105522dcc56d818b069a166c87393dd24690aa63d88b27066e2ca43da908715de0aa4530caad16ba4a8459242a9878634ac0e982a894ab1ec4593908714aa07646e7937e94ab1ed457783c3066e2ca43bd82fb15b60d645568b5d1a3e2c924f5cb69179e15ec312907691d32bbc5ba8be3066e2ca453082db1f1502a605481f98f962c42054ca93066e2ca405481f88f370d348d6844b213a056c90540a9869a37ec054901d05f6011c619911d147e018c06692c304fa120c2cd912f1fa64cac88740a9877e02a4859433b85322dfc3e58b1106762c04190833716522a4c19a834915b62ab4219d16b0bde166c41c88b50caa1e6c219805b11b7306c1ea42f985f215ea3cdd16b059e11348d6924323b90cee19b833b165111ae39f846a86770d1c54942eb8cc2220c4684299866e2ca43cd8ac484231a1c17587ce828b0da46b4411994aa0b741844107866e2ca41088b2d06d2108c9c481451ace0e2c19d8275184e041c08c8426820f0e2c16a89151226239c47e82ef06fa417414c814f013a046c0834119866e2ca41088b2d06d2108c9c48145184e359c1c5833b028e23a408c8913084a0a4c009411987160b5447288fd05de0df482e80f5053204620a2c38b05aa0cec4ea89d313b6239c61688fd10ae339c17787a106fa417421389eb084a087c090828d028a236a108c21111d2188c5904bb98d922c92108c21102de23a4590882317f1084619b8b2904222eae3608b10842308445bfc8e91641084619b8b290676108c4118bf701aa084456d89f38a9e1fda474c3371ca1207e3368728900f1b1459147cb866e2ca4360c5931525181e5a587b916490ef659187b91685096612c8386853b3e1c1de40cb8aee15ec24580cb00c5084e3308c4f053a29ba0eec5cf16fd019e47481dd1426181c5d5821315c21b0456f881f154a2a2c4f98add100e022456b93a322a62d8403387cb2235181e6228baa842735f4109881f1a7a1b5457380e30c0d207e40f8d3d15ce042c56c87fd1a7a2b9c0858ad9103e3b2c360481f9bc634f45738c03157a42a4020421395ae084c49e881f10122ba25d5cad9021607725d2ce3b0c6222925c8c5ad0e152e2e7418b1a97131f3c3ea8ff70f723e425c0d20726092dfe4ad89c7213d2dee5dd884a96ef0d1436481ef0f422ddc8234b5f894a1b5c686935901ca1622530ca9315de0cd41f782db0066004a320c9db10ae1902446c82305921dcc78f487b9d9e3072288c2cd202513a61698bdc878b153c41685f10cbe1f7c3d883c50af6062c049806309d21442379c54f2292189c9e5865d059a062498d46e78dc6123c2a783cf0982075402345c9898a17242d7459b869a15342a391ad221d13ce2a78ff506bb43bc6e741b5935e2dd45f189b11502079c035411190721b9416792bb2035031e001809714261f1408887ed05ce0104003846925a20cdc3df9205012e346c4e5896d0fda1fc41f4829f021628ec2cd80c700a205f41ae40c78dce21ec4468d1b139625b44e08919138e239c3f883e9053e0e84279800905ae041417782ed0b66031c0da81768b3729743a38b4489e7346c4e089190fe20fa414f83a10dce1b44446884b0b6213cc34782d90209010604b8a130f8a044400183a1021631a4020859b15222b649a78a6080831f1450986f318d2319c1908111012e000c60287bf20d6049467486c08007284c08587c516062bfc58390a9012e) (q (ReplayFast.packedGroup 6 0x18249ee816b025e1034361854f021e107a097c01716020cdc5948b2d101a0f5c0978adb08320cbc3da8299866e2ca45958c23175d04be00b8b01066e2ca4406840d15de09d44ea8c2d15260d1c3d04053866e2ca436586c5155a4f6c59240458a6e014c14c8045025e2ab20a2caad002e0cdc59486c30d961b245918b250a9e1cbc68f9279256504be00b8b01066e2ca41a2880d0e7e18246ca86c90569011600b8b01066e2ca440681450e7e18240228aef0fda4e244ed8857025e2cac19d83911f4610943888161856e3822097c3371652005c580880d008a2bbc0838ac51c961cfc19b8b290c12005c580880d008a1fb44ea8c2d1a522bbc0838ac5164604bc56d8ddd069e2c9436291cc825f0cdc5948b23002e2c0440691410d8a08845924045867e05140b08adb0c121cfc00b8b01066e2ca4406820f0fe6275461689d3181a14dc022812e840b0e844c782d31f5104be19b8b29002e2c0440687e7164a1db415382ad2282005c58083371652203439f86c516461ed47048b2b0e2231b46498b970b7e2b14415812f0d69058600b8b01066e2ca440687e70a6e1cfc304833b1b2a1b0c19f8205164a1db43628b2321b205842a7858301ca121425b4205840a34147c3433f8eb24f720a2c7f9165a200c39f8609066e2ca43f689d5185a20b4595833b175e051459186c5056b01145924145866e2ca4087c6471e622eaa029c2b326d1005e00b883900a61dc40fc8b2b028a16fc32a80170c12043c14ccc9b1659043e00b805303f22cac0a285bf067620e439f833716522014415810f1b2907e63b8877310721cd45b98bef0bee4ef20a2c01700a61dcc41c8337165205144028b2d0ec61d8431380190eea015c76a41458676005c02987710ee61c4441c833716523ff4087865f2642197402b93ba821f014c00b83371652062c0c48c6d1f0e043a029c839002e0cdc5948ec5155a014c3648b251f0e06245fc833716523b1455680530d922c9436193c680a705142df82991656153c41c83371652014c56282b5136230340108aef03f21bcc83a8b2d059a20143e6878f0dc61e9215ac29916560cdc5948053158a3b14556833f10722ebc59686f31755051614c8b2b066e2ca40298ac51d8a2ab419f883915260ad40a28baf165a164c3798b10828b0a645958053158a26c40108aef056a0a6459583371652014c5628ec5155a0cfc2a78839002e1cfc0a291cb0ca90ad65498ec5155a0cdc594810904a90a6619b8b2900a62a4c1e282558b262c420a9c2cf085d0446731803301b20f82054c1550536186200bc053158a0cdc594801704aa2cac0a980a902222ab414c8b270e4e100459286c907f90a6600b815301520444556825516560cdc594829908022c94364846b0569149e2a786e30f0911ae14c8401164a005c0a980a902222ab412a8b2b1072014c5628423066e2ca44d889b7135e00844c28be315de10fc59688011e3e45243268da8887f1b248758669100a220c6cb8fc11bf205544854401815220e4366854f0f090a6600b815301520444556833716520a643648f5916490a6619b8b2904aa2cac00b883902a602a4636818b08a2223459688050efa1c4419d82991ff902a60548b2287fb0ad44d8802107571efc57740a9875609545958053158a400455680a9136225d4010857114ee2bba054c2551656005c0298ac5066e2ca429e80a887570cdc59486cb07550ad619d833716522ebc05441538a9e0e2441c82b50e22015c0a98b23244e31b20a9c15307574004556415384aa2cac19d8017066e2ca40298ac50d9606f477989c702a61f3a15ac38904aa2cac19d8839002e0cdc59487850f161b0c22282c91e3e2cb44028bc7053316fc32f4255802e0a6441c82b507560954326877d08a10eae15a883906ba48a43f242b590722fbc2fa854d0e6a210c3c5429990720a645f785f50a9a1cd432d84450f150a6641c80ad04aa2dcc3be8e1084ab153441c905314c61e0c6e040ad90720d743f2923516e5005e029829907ae014c5628637066e2ca400b8b2d04aa2cac40280ad0a8e46b40d88adb15de369401088f113a60ca47c58012815b20e419b8b29002e2cb412a8b2b100a02b41eb8053158a18dc897878d0e221b0c5d789b1135e30345f18b75262a2e8c1fd8adb05a63e7470e801284ab02b4418854f225e0d7491441b187fa4d3200bc3d7080e100457787af15b60cdc5948053158a2cac00b88f1005a449a056c54f015a0a949ee40ad887a10fc32e405390720cdc59480ad00a6201459681b10ec61d843138019031219742a6877921663b520d8c839066e2ca40568053100a2cb412a840b081202ac31381b1066e2ca40568053100a2cb42048627081602ac41c87c5225e1f2c32a8163162217cc02b938305f5095619b8b29015a014c0a9c80501534d24596405390720cec19b8b2900a62cb443d8adb01522ab40a98b250d9207bc3d089b7135e26145ba82550c4620048c7873f22322c9a12ac3d7080238cc57741539072014c596875b279a02ac0a982c90c4e06c478f415380a62cb49e680ab0eb620e436b878c815720e42a3854d003242cc7f1840905924662054c83900a6022c5964053907202b419d83371652014c56d859b01562ebc4d889af181a2f8c05482cf02a644bc3c687650db20aa46958b2507ae062c7e08e27164d) (ReplayFast.packedGroup 6 0xc2348d3d040e042c1c88b132152025c79f83df04162cc4003835100ce311484082db12ae46dc5978d2f057a109c727874b02e61c74461420b800611a45098b0302ae34f410390a9012e0f7c79f8c8b018e2abc1a186d5043e487456383610042274c10587f30c12330c2c28ccb0b0d082e36a8d3d040e000c23483910e7e0f3411c88e712ba0bbc5d88b2f016a06bc2ff8e5b174e082c51142398daa000c23483df1a7a081c0858b13072223fc4e3837d172e346c11d86fb0e2216fc59984ff0aed087e69e80e3040d055e633893d14260d5c001810b16261bbc6dc80971e7e3012063ca131529020616d817501b60fb4080830d11e6055a026cb790485000e36d87bf018e019c1fe80031a7a1eec1038097024a3834044804d160a496c89983e50d86324c5db87c113350136044844b1c1a1efc1fe8d3d040e04943dd809700061b6c0638067083e2c1c02686c3176e10bc11c8400809b000c3df87bb012e1b6c10f91d7018e019c044841f160e0cac5a287470e92472469e83fd009a28ec103844b1c1a04946d1883b11e2244c4e98f1121221fac04082df0c12161c06a830f06aa25e44e487cd0b7e15ec2bb80cf20f23234245805308364d5403143558d0e1a1410b842b1f1a051c1aa441f80061efc3dd80970db6087c8eb8089089638341fe8d3d040e04940638da300ce1d040f786c71612473c41d832b11e2274c1878e9923b5087e044844b1c1a1efc1fe8d3d040e04943dd809700061b6c6d1821f08d62c2420f8aa888d7087c69e8207089638343df83fd024a1b6c06387bb012e000c6d1806707ca260c9528c930fde010c4f685bf13aa274c278857712a625dc606898b08e21f3c7a387090d1604ac0cb88b0843f34f41038089089638343df83fd024a1b6c06387bb012e000c6d18b071566472464987ef0b7e27544e989db0aee25dc41d885708e22a643458a13043e3094217444b9c1a1efc1fe8d3d040e049408586db018e1eec04b80031b46019c3e09259162227f458c8b1715562c546ad86c71a6646f45898981187a22ec561400388960ff47ec87bf1052081c09280c71bc6300c3dd8fed2296000c200444b9052081c36d8de308950ff60448c450db60ff469e900f040e042c561844b8f7601021feca1f064230844018c450f82005c36d87bf018e019c3da8a13040e4ccc08589fd16322c5c5558b1315fe1eec04b925907fa4d3c9ca8a490e36357c4e9879505ba0b7c1d2891b067616ba001c6db018e025c3df8067089633a4001444ba4ba0ff456344018f82005a1fec60d217a397a1aac4730dd10c4e28785010e1d031e3e087bb127a031c1aa9287018e0ff418287bf12d1031e20087c51426025c8a38313002e0ff43df8c69085e183400b80970f8a451c09290bd13a617143f680c7230a0822217cda3024a2cbc5998b31155e107e363893e8833404498e44018f8a284c1fe86e1091e287c85884c10a96269a189c6d526de011c18943fd8f7e1eec69e82070f820ff42008a13012e081c0859333269e025c08586db0dda496463793971abd100669e820707fa025c0858b190f822bfc7a8835521264d3c0f292cd0e421b0c6c48b1687fb025c085880911523d4457f43e185aa040446f9252878b009c01482f4875711a457c433f812e2d5219dc4cd098a281a065cdd101950cde165828886370c6c68a8fb6856b1494814409b842a1b241b391bb170501ae04f809a8013309c16d806b00121ea2157c3df102e190431c8274801f003c453429b85b21ca214cc6130e9e1fb212ac29b1215083e42f8b6c841b0d345fd844b01ce42720b5d28f2671005e00b8b7e828b3e2c432412f824a40ea084c54f23e9005e19b8b290d82005a083cced0af5032e66680ca802f2c4400b8b23008b1b8c79890750dce1ccc31d4017808a2c443ef8b2b06760cdc59480170b76041c5928b010c6e280436286610f4226c46068109025e1f3c5e3871f0e3a16fc3ed8ca3125e208c59687bf271104be31b8017066e16ec0228b110fbe2cac5948107164a1b14330810916020e441d54109866e2ca419d87a1136230344ba867514022c9c516902b19e2318451a4107808a2da2029cccd07a901160838b2b06760cdc5948623165a005c580880d27ba0114304812f0d86014c56d820f190e27544e989db12ee303442b8145074a0e8c549859316220424556816b058e1c44087416b96220cdc594863714021f342df87db1e6227ac27a8b2321122c920a2c7cf084a1c4415b810f8f0e192c3c44053825e1b0c19b8b2927ba043c02281450b06014c5498b2320d609520a2c3371652436418f8aad041a2ee2097c10706760cdc5948623165a005c580880d27ba043c30487a11b2a0a644d7820f27122f8c3df8b270e822c941069151063d041e00b8b01066e2ca43118b2d101a4f740878609105a04bc56d8107158a430c3da8145240e2bbc81b87a0820f005c58083371652188c596880d020d04be00b8b01066e2ca43118b2d101a04bc5628107820e1ed4577412f866e2ca400b8b01065e20b43118b2d101a01143048c870f6a275457788f3185a36ec3d081e502d605147258b22821f188c9ee82af008a182400b8b01066e2ca4596880d025e05ac591810f15de10640838ac50bfe2c9436482ff155905ae19b8b290d961b145568c9d1649043e19b8b29002e)))) (q (q (ReplayFast.packedGroup 6 0xe0419f84ff07be1524306874f09ea1c5c38a86630a021fcc4ed885706c21c34020823f0482171c105856906ea23742348b8702fe0d0c2144361923623f41c0833f09fe0f7c2a4860d09ea1c5c33185010e0212ac7ad83610b4a0e1417182e106750d862a4833f0c1a13fc1ef88fd0956246c1b485b106c23c4a255c7950b5a0e12020c70d0b5e09042ab804088371d1c3a486f90b66040407f81988817274c30e43818cea1ebc370436187560b8404b431592360c5426685ae862b246c48e8a0305c21ffa0b5d0bb069a209440b816a84c3104c3b4876b09560c542c64035a6961edc01a4171861207c41348360806b00d42058ac90f761ebc20d414987ba04041c0837f084a109c13082410f2a0b8c0b88149067616da20dcacd08d62b2c3628ac115a21dc440991911aea33c2205c40b0836011456141d58cd20a3c87441cf8dca0b2c0e787870c52075419b4629855a097220dd05508d5102e2358ac70b1e479c561429d92364cb44d282df0676106a01ac0350f31012e2038fe32176006439f80e71f8e4c442c64035806a012c3148d708097209c01a840701c500d601a808b154500d6235829d20b621ac41386c91596153c0258034853b11ac82d886b0d861024313890f0816209c23587b70ec2151c3c68785087a0b3c166865b15463314364829d159521ae0458aa3157a1edc56687bb0c46161c55f858501aa125442c8acb116612ac487485983de216443548a7a672039c5e4483785ce0d043d68021153d1fa62a88f771f4d1f0e2c286210799180e16a8a40801b1b1c0064325864a1fa2000c2d70001106e3ca841a8b33166430146358b321f0a302c5990c69139e2cc8604803b166400e44e58b32139a270c59909c913762cc84e0822b166408a401789ba005a2f4c5e9002d17ae2f5801689af135c00b462f8c5e005a30fc61f002d186e30d80168bcf179c00b45e58bca005a2f1c5e3002d17862f080168c5718ac00b44d389a6005a3d9c7b3002d1ef63de801687a31b1c49d432387ca0c8a006c00d07a1049e40288368003000409348a5904646d2183c97f060d1a36346899e91031afc440489d8b8a401a196c32d274910ce1ac8432803f0b5400f488d80be3b62143c28724d921ee97a847290874b6425d483b8ef226f2407c6e525e117262a885c8817b009c05e400b8dc6002a1b8c80f06e120c640693b69057205c862402b8056241a414c0291161128e36b84a2811720940454817904621ea0fdc08303f520264138ed4900f0d34905413980ae04e23fcc34f201900f65af803c8fd73b7425d45ff8eb617fa2fcc5f918611f6e5b993828f974bac21747c1a196112a3dcd22108951eb691683aa8f53495c1d547a5a4aa112a3ccce8908d51e0e85584f48efb37ac25d47799b960cfa3bac9a9085d01e603c84fe8ee739a42dd45bd8b7a005a0d1c1a30ee32b041a38a88854b066c77f411f854a0c7a04dc9c5023e274a001c00301351d960018b888ec7000c44e475980062e923a8c00317151d3e0018e3a8e73000c514473580062892399c003230d071600181c48dbb000c36e40a38006028a390c0031e9d1bbe001935a8ddb000c76046e780064c4a370c00325a91b6e00191608dab000c92046c18006229235ac00321f1199e00191e08ccb000c8e1464d800647a2325c003222119060018f5c8c77000c8ad463980064252303c003220117d6001906e805f000c01745c3800632e21b2c00306c90d9e00183668b77000c55b454980062cd2280c003142113fe0018b0a89eb000c5a6436380060d8a278c00315c912ee0018b5288e7000c58d446b80062b3a234c0031539112e0018b46885f000c59f441f88e2422220dc5af0b6a053c7e743fd83e237fc66385230ea1072e00181ca840f081c3d043cd800639b21c9c0e50b0d0d8648e8e87170a15643828f8286af204c7e54355800642b4572930b16150d465798a9715be2ac416d8a6a8657000c5a98b4d167e470c8e0430f9b464b9c4d8898b0e122ad459e8d11159908e60018b53169a2e7459f421f9352081e362910c82af152425d414188e2250a085c3471541038e9a48c3b0ec60062063c62306a60b3c2038cdb1fc630ec5f540a7814e13342628140812f000c5088af9169a040c07f833a81132ce489d833e80cf0f0c6a587388007022400140418ffe082a001c0410daa36e4001846901c6284c79f8007012e34f4103810b000611a407180c700ce2b0c57f8021122634fc548406780824dbc5098f3f012e000c69e8c05040d01060018d3d040e038c0638a132152025c79f815718d2019c5ac8fed236e01047174157942642a479f80e300064f3a089c7b9002d038e8c280e3142634f4622811302ad038e11c80e3018e000c234821f160e2a648c28067065a34f4103812520fe4e94303421f861e087c00b430f8472284c00184690f7234f404b8f3f1806081c645812506420d440338f0d05b646dc78891a7181a1d04697903b1de1087e8c28c030b32038c69e90a9043d055e103815702164a9a11ccc0301c6461469e90a90f7a087e0018f0d14263cfc04b820708d2019c16d93a3018e005c3068a5313e2399c1c940e39a7a038a105ca1b0b8616ca0b9c70914ae1c1a0abc2070216284c0018469231249f2071c207142636b479f80e2818f322c0638a131606055c5578343140a) (q (ReplayFast.packedGroup 6 0x6c0208711038624e41018c9f0032072c33385f50cca01f20e5c6e510720b3c0c48c572025070e06e85c108e6172c2a8801b06d2010427a871108963b140a7c33f0e361f14278850109fe199c2fa807d0fde0e944e98a2111160a7206ec7bb00370104388801b03961b8406e88390a9e149c8a48761003206245de40dd89ea072c25d87190e3607141d585c108e613c4280833f07de03742e581c313aa02f43e3839b16da27146138a210e92185c33e40dd83961b8400d80410e220374366814f1f79027604e8572829f187c5b440dd81ba0eac278833f07de13d40e584bb0036071402086370e22112c3b186692516269478987970f8e26044818ddb06fa053c11f86190a421ac40f78ec50b75037619f81cb09761b8400d8041107207141d585c108e613c427a8711041e0884225876301ba149c298826281bb15543c883ef0a021c4434d8695035e1b0c37285bb03de16b443591a914b626044c383310f8e23f447b84291bb60c442a9814f01b9098e225861b07560cfc27a846904c6178c8b685bc84c70fbc031880f0b76098c535420f8082186c00d8839041d098e47888f50042261423585ad252d083e0c585e70cb1073e236852e8397006c02081c50756170423984f109ea072c21787210f66083c2a881ce841f0fbc10241cf91be27543cb89030e2e1c543e284230c6e14040e7838506fa047408084350a4a277c40c87af041e0cfa0e7c7c5084618dc0e782058f5e0cfa0e7c6fb039d072e0e58468839f237c78989d50c2e185410241cb875613c400d80410f5e0cfc1f787110f8a1ecc33a81c50b8211cc27a8501039e072c12f827304ce373c1be937711fe11ac4738a6c839f1c44020801b04c60eac27887af067e0fbc2e0847310721f143d985510846071431b84f509d613e427b8a6317de373c0e785bb066209c44ea894d11e638e42b9427186620fbc2a885010fea2db430b8615103227744f0867d03d638cc7a688f10cde19c44a587a3017615ca131c7af067e1cfc3b186cd20a5081637d823f16da19f44ee88188397154431785cd01fe070c47f895b070a1c042da41c38aa23bdc46f86710dfe1bf43ff88e0817b23fc4ea875e8037070c7f6846b09e20eac27f83d90b8211cc27a80bd0dc212ec33a80211226274c0e581130aa20084478871b0cea0e2c27883d90a023db40f285ff08961b5433481f11dd2180c47180c5003629e20e5c4bb09fe13c4280833f0bea09b47e088e7040902f63d983ab09fe070c235838b1fda13c41ec81c50b8211cc27a85010e2215440e58263089619a43a8873507c2180c46f8f4d1302238c06288ff03e607c4532837d035e09c437d87df0e2a1a0405e84350d56125c33e47df98fa10ba131c1cb042a17042398551075613fc0e1846b07163fb427883d9038a13d4280869f0f5e0cfc3ef8e411dd2237c7a689d311c623fc532837d04e2098c38a875e8fbf0eac27f81c308d60e2c27883d9038a13d439086ff1a3e0df40d792ff11fd072e2e084730aa20eac27f81c308d60e2c27883d9038a13d42dd81cb0fbe112c68f81af14ca238c47d93031dd11f7e3348d4c839716ec2398551075613fc1c584f1085e1c8495b41c389e20eac27f83d9038a1704239804109ea140438881c30dc210bc390882d0f5e1ecc38a8717067e154446f88ff13aa1d7c1c487e51b9e1f7c0e5863904fa153c36b878e8fbf0b2c704475f86fe0df408080ff0df608fc21a87f50c2a19f20e1c3ab0b8211cc27a871103863b843af8c7f0b75070e0eb85bb0756170423984f503861d7e27884ff07b2112c36a86691a9a23cc2a889d502261ecc19f85f51f81070e11080408037070c457801a86bf13fc3d785f1109a1ed419f85771e4a12441af813b0022203c68f8ba708d616ec22586c323611b4e0c585f308a219641eb8ce0864f0c9c23446bb911a00422e0c0410e221704370815f8fbe20b42f8884d0a9e15dc32f857b0276122c0af8a63031917060228040895b044c2e085510c124ce450185af1eb60a2c08089b484071b4c3af8203058e1aec3c484ad0d290bde17b869683bf11cc0ef854891530cc4234486b87de36ca026c297009912262448694904f0fec01847f38da64a8a3b8c7b509751dae27f835506860bfc2dd4041879a01048f3842e899f133c7e0476985aa1c963dd83aa8c5f015439245ad8d861b342d64629869a37ec85f8a3e8bf71e543068eab0fd916b66cb844a81a3090436e404181a20102259c62f0c560062214c241085112ae3318241036e10a60f8887688370cf4234438190ee261a0efc59108d103462ae83cc80834a8433a86e108e601041c087110852106c19f844b0f6a0eac2e1882f0cea13d43f285fb1ba20b342558085010649bc65b93d917961b0c25986f10afa16ec52d84f1100e03440ef44aba0be20bc3f28dd10bf6112c3da83ab0b8612aa2d2c1c51e4512ae16685870b0a12ac2dd86c714b613c48d68ea2895700642778bd1095a4e32214c6750dc211cc02087b3105e0e0438884290fca374416691dd1dde1812214c6750dc211cc020841b8bf22fba020c6750dc21ecc33a86e10082102e3da83aa86c3212c29640418a920e0419f84ff08160e0419f84ff07be152427a87170e2a1404020891b11fa18343a387490df61be420d85c70a4a1ba408085b70f2a0e12020c98b1236) (ReplayFast.packedGroup 6 0x197a09dc82d0fca3c942bb813b039606442a784af04fd072e792813b105a162435d849a82671b349918f8718963e5400c854726e21e2201bc041006e04cc0e580ad105a02120edc55107be1fd44e9891b0b920c520e5c0410c4200da099c041006e151c056801b0e221b8409980870eba1b34726878914860b420d3c19d030f363c61a413389ea112c3348133067e1d8c25d87190e3602b42fa86e1008200dc2a385130b7e13fc00d85010e22011423986ef030e10042df86ef08e61b8c2898087029e154446f81a700160b443c48535008e12fa0d3c4bb067e13fc81085f508d6199468d82d905ae1bb403e89c90c2e0f9c476804d0dba13343864085810a04220c3c9c713aa133a099c041006e151c04380ad00361c4408988230f5e1d843708f1f0f0a1b9412987f7029d00de2df80ad0036010438881330c8e19140c385e10be217bc83a86e109c212ec30484ff09ea188c9ee8625067e17d416280370f161e3c2258763055a0ac436186691bf227544e98d29181a1aac68d849508d611bc2c493a101c9061e02081330c8a191c30485bf015a13fc27a85010e2211cc30d862327ba18942a8833f034e373c12f82c50f161e3c39f8f87089619a4371842f0e2a061a0d3c71121aa0cfc056801b09ea1b8425d85f5006e112c3b18df90dde274c9bd82ad04ed061e3da83ab07be0c54785416d9c3222220a7c06100ba139a099c0ad0036010409986e12646053a099c01b008204cc5b78041015a020c0a7c82d021104ce00d81cb08e616fc05684ff008213d438884bb03b6080c0998019006e0a2c0a7844b067e17d43b186ef0db611a40b682ad0542161424a86e3030e19443c3416d8a02363c0b64187851611cc28087110dc605b415692dc82db408433485510e321c6c0b68c3501824e743f640c18e36185430b80770cfa233c5108f35074a412c06081791392272c43888ed0b561c320b6c55113020f0430a937a82670104388801b015a072c0ed8203097616fc27f84f50106039c12c813309ce142c0b684130d361a547e3822f034d05b622584bb09ea0cfc2fa87630dde1b6c18f831903ca05b43e889c71a52130c61a416d8cca0d3c0d3869a8267050c2df8501022e061c0998a2102da1b6c20a83ab067e217c81042598036039c0a181cb008202b425d85bf09fe13d42808259022e061c0998a2102da0f5c36d826107560cfc2fa839110be01f212cc6cd03b6080c39884e683b716fc030805d09ce4c8c089833f006e1d8c20086ee8397072c02040378d9a00da0a7c41306b502b602080ad08e6053c0e5c5f1008a1b820a7c14f008102b602080ad029f053c88f40ad8396053c020883900361c442df81db0bca373c2a882cd04b2099c3298469015a09c4226832106a60d342dd846b01861b8c21781bd0a760b542054271831246b45cc855d0f85099e02081db1b9e0b3400d81cb029e20e422892b92359096641c878f139e194c12c41db8082006c5af81da8407178c2f3806283b71b840a7804100361c4437188390a9e1e3c1648ec5008e149c0ed847e8397053c02088390e22072c9c986e10a9e1b8c3c784450cb9072e00d804116be099c0e5814f008220e400d871103b6080c201843127b1080e133801b008220e438882030f0a1e1c2a382c90882098e7ee801884071c44020801b0396053c0ed8267107249bc101814f0082098c00c41db9072101c40080e31fc6031c0ed81a71f8d099e37181ca84c720e474741cb829e010441c86e1177e2fba0a7c04100361c440e5814f0dc109668d68450829f20e49ee84030592096453187e50a9a070c0a7831684b319243f08450807320e42a786e325321e3c01c8a6283971b8c38880411072072c312801904070b242a7878e8397151c29b878482a720e40a941c385920ac43c54157a132424c0a7c4431169037616482ad0f15006e00d80dd08010436145824281bb006c3b885c108e6154400d836909e2010427a85010e22049438d85cb01ba0cfc0e185bb029e20e40ab8a211116080c086818b03123ef422581ef053a260461a84950a9e1e3c25b82cd248d04360a7804109ea13c42e0801b06d211cc2a881250e36172c06e833f038616ec0ab85011442222c101871104c620e42a7878f059a3ef40e583ff2132018c227810d06c60bdc81e825884c713d427883690aa2172c19f85bb040620e413390991b523a9c29342038a021b342d6844b053a26020abc0dd029e01040e181250e22045c101826300c6055c37182678a9a20e43c78785059249bc00c85370a6a4bf425b41578a9a20e40c480470dc61234293878f02ae0b2429a801884c720e4166820f8a9e3592101c1170082053c41c812500361c443668fbd0312080c28880628407053c02081250e22072e3668fbd031220e46b093c725f9053e0e180dd067e170423985cb09ea04943e2855100360da4280871109fe199c2fa89ab029e1d8c37c8d6108e2072c510904b074a271c356894d024215ca0e5c74910be069430b9372829f1f142fa866709fe0cfc2e5871b0aa213c42808711029e01f43f7844b074a27544e98d6114422534479891b265a11c4445857300d60cec7c241c381ba0cfc09285c108e6154400d84f1008213d428087110dca070c3b186f71272080c64f846b003222b40e584fe8387049437280dd067e170423985cb0f8a))) (q (q (ReplayFast.packedGroup 6 0x14e0298b02810717c4416884e80bb0174065401180220ffc40180d680a72ce41ef8af08023014c2fc801080a71ec43d780531e4a317c04185eb1ba215f4241830104fe073407285890b0e02cc25081650c09020e029857a80ff1b145a14053812e01fc06785f900c6297c62f80530bd6020c92492a125ce26bc5f187b502d244f2041c0530bd6297c62f80cf0bf2018c04b807f14f64a843da87d901064b9c4d78be316ea04546de4083a542074c37882cb066e4f643c38db5010506ae4ea8c2d043e1e82041c0cd04ba1274043808320ee18142c5405394be317c06785f900c6025c03f87b50f66014c92492a125ce26bc5f1808902d3066c8b88b3280a7033c2bb85f900c6014c0e681690c722dcc37882cb066e06ac1248235096a12c43c48f730b090d7e3ca85b484ff0c040e6830103a61cca08cc1191095066e30691a28327140c272417790961b4208acf0d17fe48146ec40978f6201fc08a80970b7e17c42f58dd10792352c2178721249216ec2a484ff08d21ebc12f87b507564a8419f83df0c1a05fc27a801b0a02112c3b1939516c2342402189d9071e25b40bb40978336025a06bc6bb14bd025e62f87210f5e152427f846902fe01fc3da87b30b8613fc19f83ab07be13d400d85012542112c3b191a30af6014c35e8d090086274c4ec80b50326097c1c784cd11fa262c19d809704fe0b8c2ac80d710cd04563d88205022a066e2f8882d245e153c76d4115822a13c427f83e500fe1ed42e181c513e227544798cf8822b152427a84f109fe0f9408a87210036140403f86090fe227544e989db11e6246c4c588570f6a1ecc0e283ab148a11a40bf8033170e10ac1c6838f1c0e26d4385819b06ea082a08ac7b109ea13c427f807f0f5e1cbc19f835f0f6a15240e287b31c9629142dd81ef0ffa112a03fc5f907c1017e02f869d0afe121c0728565016601fc08a43e187c20c8400882fd05f6033c03181d317010ffe3d7864c87c313fc1f085bb068611a21f0c32106aa0f846e883ff019e17e403143ff85fa15fc245801087c30f2492443cb91b6018a1e3ca3316d62d5a1e0c06103210eee3068d94876b183c37442c58dea006c36e83b504820b144c043b58a021b4420b892b09321ac21c2c79506f216c21b1c6f50036140438388330e110d6e23985510dea006c28088ab11be3c4c476895b07e61c240b985cd08210c9e27885a507550c56150882d0ff60bde3048ca283b70f7c3fa81db13a608f4162c98b25790a86150822108950ac60a181728543373c2f884730bca16fc416869f0cd21d04053854f05421ed427f825f0a020eac0e281db0c124c8c8fa42a18d3e029c27f8dcf0e8219a42f285f108e6154412f85bf0dea006c46f88ff131a4af43da86f500361c1c266850107560f7c0ed82410c2e09fa053c44b08d21bd400d82a1014e2dcc0fc818b09e5029e02785bb105a4ddc3f283b50072029c235838907563f3421742a18896013c02385bb0a9e20b43a087e70dea006c33485010bca17c46e7939306ba11cc16687370aa21e3c01c86c3085e0ac43b6828b055a0a240d78bad12e62f8c4bf8b9b11a6341c4fa8707257a1ae422f82a0856310bc23985510e821bd400d86690a02144c29a84b908e233044e88eb308ae25cc5f1897f173631e44fa92bd05432284205429d8bba257a13fc3ab09ea006c384823f0e0e14040b984cb012e0e3c73286dc84ef0ebc1c3801d080109c60c5843d2519099e2f1820321660b3439682f308a9098e378823284c34284066425991fa3a2c2e785590b4614b439482410709094e2e58b8c84630fd43a681f3150508be01090448457212c7af872884371efc1d542118c1a1ef20d3c1a720b60c9c23541cb92ea303410841a7a0b613c20cec3c70a55061e3dd8afa8277033491793a104924302053c343067a13fc9bb846a808346e413140378dd636c42c48df501c9006e00d8041006e02f40228473014e208c99191af01c6151c20940a789ea006c05684ff006e4a8422580bd0e22010409d84bb0e360674234833f0bea1d8c05381a71a52061c4ed88571b1e30d40608d0707220f7c0e585bb0686086c21241a793aa061e6b380c188020eaa053c469014e4c8c3d38584814f12ec19f84ff0b9640842fa87190e3619a4280828b014e185406083c1030d029e25d85cb0aa217d419f84ff060a14046fc8e610dda27544e983a11a52246c2d78a03034e029a0cec13b0976112c27f830509ea1404304862327ba186c19f85f50ec637e44ea89d31a52303448d804508e61d442a885cb16fa1bbc50185af081a029c9bd819d05420ab488c86c3021d072e3728d6713a60084797846a82cf31fc2a786e3252e4aca09dc82d09ea1f943d7833f0ec604ec99190cd0cb104ee3d7833f09fe1ed41d583df089618243fa89d3027620b43d987b507561f943a882d508d600441e5854d1db502f601b80410dc202f43108547105a195205ec711006e1b84020882d0fca006c3d792a1015a072c00c876d017a00441e4854d0f161e1416882310456253c0b38316817b1c4402080ad0dc200dc09d80410dc21ebc19f8711006e20b427a842f0e2e1c543f280ad09fe02f43da8dcc817b0e241dd80bc839701043708711006e02b40e540bd88d211ac1d582d507be11cc2808cd711ce02f43d941cb905a153c04187e5219a) (ReplayFast.packedGroup 6 0x2b4c5638007957e202c00340498f6211ac2178721040a15243d9840b0c1a000c3d880ad006616ec95082d509ea112c3b1853f12e62f8c4bf8b9b11a61fd463c86b90ab2155c1f982c4807703b400140338f5e013c019872f0f6200ec024804f00661b943978003105e0b3c1418f870fe606742b3403b800620bc37287b10e5e0a0c01d81f8809f000c41783c306b20aa45fa8feb02ba2dcc3f282fb03a6373c84e40338f5e013c019808880bb1b144d889750c0226ec1ba84ab0e2a281a019c00307c220bc167805d076a000c1f087b30f6a20bc3d8804f25421ebc16781a716b201243888a7b16e615dc2bd811708e23fa41eb8033101606ac5ff40339b462cbc5028b311666481454a8add15e242244b98b9b16ea00cc0b943b5800620bc1f087b125421d8c225804f0f5e0b3c1da805d80ba1bc48d68c1720bd0ed6234846b0f6a0eac16a85c309ea069c27883b50ff634b401943e1809e0f32024c003059e1bc44178c5917de01249ec87e524de0acc97441f980060b3c41781f927b23ffc159854d17de370453140a78006029c27a43c98312101422943b5834e1ecc3da80030a0211ac19f80ad09ea1c8427884690b860eac1f787f513aa274c473898b19d605ca027c04f00050e360d8845086eb198416989b1136e26ec4ba88e511fa246c4c5891d1d162614255908b0d72156493a879d0eaa218c0b0820b06fe0e5419d4315a02e293217bc6d110961862163ca9106822b0a02ec00306a6159402d805d20050a9e2c98a8a8127120c049857e85433ab43b9406780ce000a147c1f1048e22520edc1b705d9067e743881f1239059e45f891c82c3182c1da40038f5e000a099cb3315ba2cc457882db134902465b8809080233e740094003800600441e640038f6200440018473067e13fc41684f505420c5422587630f661ed41d582f70aa213d433483df003614040ed8f130fea173417082e313a6262c1b140038f62000a080c2d507163dbc6734085901a467457a8acb10ca1fbc149921e8007067c0088d53105a0b1c39787b3020204cc3da816102ce15441e480030d86153c293878f24de0a9c00c93dd0109000e40683ff101a26dc4d7898517c6359c406830515ee2bd455f92091f82068c1eb8003051d059e163872f105a059a0b0c80d02020b1c09987b50e5e20b40088aed162e49641ef920313aa276c6168857062e2aac7258ac302c2487a18bc3450fc504ce39781331a3d0b1e0088d530f6a0dd418a8011101a0b1c18b838d0b262a643628a96871b15444068da30b260e341ff89b107c22b347208af687ff068c3d043e18e8220344d78be31ace2a321c6cacb0f722bd496987a0862f2c5458b92590d8a068c6b79202858f1ed418a8101105a00441c682c7211e0d3c2a79323268619ec32f90c30fba4352163c80d0b264c8c54b8a99151a153c08483df0cf618243108a9b0e8244e46ca9073092a0c845c081e50b120c5c37882c7188e1e321c6c80d162a2c5c92c86c52406275461687a1068e2a421bac82d0bca0cbe30d8ca2862b2d7c080c7b1020213d42788011067e088422587b5075607143d9875113a60c52080c7b102010c1e4068be316ea05146ec8c27176a20c48cd83090da207c435486a70d4a2dec1834145901a2f8c5ba8bb502890406080819f8022474a080c2210f661ed47868011065e0dd40808ad715b22b8c570880d0aa219a47e089d5185a237c3d08b590d92392c552410180f20cbc1ba872f04421ecc3da8f0d105a18dc008880d071a2d640cf87a10d8604042a883c91a5e37644ea88e711be1a8c34b92f315e90f2639f8526820327f458c8aed162e2b0c92c914d07163b1c0758d2f13aa342407f8101020607c4115889e833f20344d889af033e23945f186e51bb21a5c9048e9124b90e36406832f06ea1cbc11087b30f6a0044725819f0f421b0c39d8900833f203478689b1135e0e345f18b750f262ed46ec8c2723360c247c59209147600240cf86d1249e03643378728865f08843da8f0d065e2b5c56f8ae315c220343628fc113aa30b489b432f87920cbc03c43c98442368c3da8f0d00221ecc03c880d071a21ec2c98551209e2a321c6cf0d136226bc5f1914d1bb2154491f920886eb069c72593a2866f2c5c14dc59315310a3e3d08d95136226dc4d786150c2e26944c28be305ae2e0c4188a6e851b025c27f427f8c2a146c2d7425582aa095212ec61b0b0908de2158237084d092625286df27ba2da211ac04d1f8107de1978dba810718dc00940118f5e0044041864c8023317c008419b85aa0e5409082ee82d30b5c14d4165892e131c44c411585aa212c3ff88cb1d8614b206bc8570521032e24a896e80a70a3c0fb40118f5e0044041808880231ed4041801100a613fc23583ab0a920f7c3d9860d0fe2276c42b8d3f08d1014e04190490022020c3da87b301961e640d1855d00a6035c4ea89d313b6239c47e885717aa165454682d507be0e2c673905d243e0bbc1be819702060a3479d8879118e1c147458f6a81af004404187b50f66032c02987ed13e21cfc06b87b10335035e5e78b69094a039c6878ce30c0a039402390d680a7068c90e8af1158e014c1c5827513aa351c4ed40cb834618243068b69243a2c0c5978af1158e014c59886c50cc21e844d888fd123a16a482e40b380ee390a04bc33908d1)) (q (ReplayFast.packedGroup 6 0x30c36385bb0cc212ec46981cb122e25243e4857283f30b3c800883906a60f240fc8262840b0bc45f4868a83f3080465d93dd20bd032e00180d70a9e00f419f8221085e112c330847308d612ec0fc84710ac215bc2b5891d11a626044e088e31a360bc427f81bd0b764004065813083f3000c06b803d044210bc225866108e611ac25d846901863df42dd81f90bea19943f487bd065507e63308ec520021c4439f8eb31906154424a825c81af000c110803d089611cc235842f0976140416a82d305b20eac27880d70d861b1c2dd81f908ea11dc2b7867f0d06078c27f86650eca314c4b041f9807a0884225842f01ae1b1c2dd86c308d60b4c27882d507561e540fc800308e611ac25d84690186078c3328765138e253410541e390720fec7629001059e0d4c6648139079214cc65d40d788d6078c001844b03f21404239847502d223642b5856f05b212ec234825b037a06fc1748841040a1f542fa84ff139a05e406b425b85b20b5c5d6897d17e20bd47e283a70055081616984f108e20b640de88410b76045c3788ec5200213bc2a18e270ed9078e001846b05aa0eac3ca844b0cc211cc25d81e3040a1a144bd8855041715cc2e58400840b11ac0fcc2d503d70eac3df801a83c7030c23441df87f60eaa0e5c00308e611ac25d88d31382238c0e586650eca1a0417641cb90723b1438882531cfe186c638419d8bb22682062c3a90bb6031434740a7874e06fc04a40678e9a483201ec003007a2c541108b170d8a2c74561854f058e019c58f87b7104604943dd91af15da16fc16a839706ae2514555808b15fd019e00186c5163a27f431b880500cd00f601e87b70076049408985cb0442368c2a880350b261eec0538a8c807b00f44f141858f7e2bca01ed055044206140d3819d0076474401e8805175e26c44db89af12ea30344c28be316ea320473b81bb0652164c1758a98830b474401d8185033b1b1414d4185900a0c142a7803d0642068c150834110723b14167900115321c4439f86610396274c5d187ed07ae18242268139088d00f64028baf136226dc4d78c2d12ea3034742898517c6320473b81bb007a164c54c8a870cc2220c486864f1fe621a445c8a8f03ea33ec80041678a9e328c32f84db27b9049e41c8ec5059e40043888e270e7e4db40c2812681a7000c278833f09761404069416191a625cc47191770d15034e333899509fd029e1cb8ee924d5019e5d789b11176008458c87bf15d900f640286cb037a14f44d88975181a23947428e7703763b5c9ab84350056218201dc00306dd00e630d8b6880670ecc1c6400780062c145a0812516d5000e019800700061cbc01c4033800e1ec401987af067e4a840534033800e00f401d803300921ed49d78007007a1ec43d7806701a6057e95091d502be164c5508a8b16ba2a620afcb1f15b22d7458b4067800e00f4001806726ed034e2fb800300660584658834d0b3646b4069901724ce0d743ae8fb6807b00f400380030be2057c033c84716e500f63d8803d085e1c843d9847308d600cc2dd841b0aa200cc2dd840b037a0b5477488e31a6a11a201ec7b3007a019c3d78b1e80cf164c3d78aa0807b00cc02491fd007a47543da830516b200cc02381a7000e013c0ce8aed16ba2ecc58b404fa0aa2b0a01ec033007a01265558593150d00f68ea87b500660a8401e8a9115122a5c54682d5033900f63da804900660a8402380070006108c3658593007a27f45618aed23ca2c5c16a804f0ab2155c033897312fa40944628bf116f63afc17888d901ee3c02033c2d50cc61a2434384710e2a3f4c23c8495123e341c3828987048207a443b404f95da0b5458b866302ce234c4c089731a0e1a2424a84711fa501262c98b14800f1ec400383cd00060124417806680931ebc3d9804f09ea10bc19f804909e200cc2dd87b50756152430680ed14b602b2076c6c70159013e1e68007009200cc3d787b501da0c84027913c82ef155c2ac82db03be0c2418581eb03ce036c0bb41df87da0fac431886d1f761e720d5c1b30445013e0d5804f1ce21834405904d138a27543ba8c2d08c9013e2ca8a8a800f1ebc0038c5f009d001e3d8800708d60cfc024801b085e13c401985bb0f6a0eac1f788ef015b4a84225404f800e077a012c0ad09e9001e027804900660f343d787b503c6001c2ca8025168642dc57940258f6a2d643d887af034e00cc0fc8ae915761de47238afd037a198c9508d91169622f4478898107a22e147f28c190e860fb401241f9901642dc57b8aa7083a198c3658e9483c701243da87b10f5e00cc0d5caaf15ba2ce45998af116ba4a84598419d8aa206f436586631a4d0586001834d0ef60f0c417803323da1134166883e80930124001834d079a03b600183c3105e37ec25440ad88961d8c334835a800f001c56940878aae15643ce87550676058410540498092013e62f83cc80931ed43d780490066013c3d78049227a01243d987b1060a02b41e68b2f0f622ccc331804900662abc365921d08fa1ecc3d780031d42260402392a1240a2cc43eb86ab03ca125486d85890b0a181404385450a6e26b487780e503c6096a056c03308fa000c21187c5101642dc3068af313ee2a9c57b841d0d9611943318d95136226bc68887490e8e1be4472891b17c61c545ff83ad12161e540a685b6809f) (ReplayFast.packedGroup 6 0x1fd41eb83f719922b9a080cec508b234ea050c00325422d243628b57013e00f405081cb0d8a1e844d78be3136e26144d887bd00062c3437a86610d8a220c03388fd11ca2b445da8077119e1efc08041cb80062d2436280a101fb20e40b390a51d8902860018b570f4226dc4c28b5b225a0fc204fc003254200f4847809f0142072c07e85f5100a2d2c55d86610506260407b873f26da34cc9918ae885072014010822081fb072c050809f2542423c01e92e7136225d460688e501fa2aec0de828325ce26c40108afd04b720e416040fd813e072c05092a125ce26c48478021007a03f412d8c0d004223944ba81bd103a088e3df8aea81fb4b9c4d8908f12ea32044d78be3136e261441c82230cc2220c07e8c0d1cee050c0c4862511a2196471085e0853b20e49b687850f0e151c0b04223a5ce26c401091248397028411181ca84d72ebc4d78be3100a1eac21a8229874a402a111c09f15a62014950924b211e2b2c5d789b7130a26bc5f188830c9e2a8c4d889751a7226ec42b8b7513de028437a836906662af41118ac1232246ac1ef8f99125e2502111c03d02a34c8c07ed36d01ef20e411440a18006027c950908f0c6e00f42ae8da3024a028406e88030bea20144098b511576459c0de897312fa25fc5ba88c517e248ec07b8b4b1fca2ba499b82d303de2e14699815105da088c135874310d903de57e8b4b12fe3f9448c8b9b142e2a847e2932701fa0bb417888d301ee08940f48d69074e3c0410cc84b11b103f6991906100320b241fd879505ae086427590992446062c031824b070e03f42008e5d200600743048392843308642f0907504be07b210ccca31fea186c0c581ed04be0e9c17a80b5102a15e20f6c4350676231c98740dd824a368c84792e71a2226c44f688bb1569028609292a1211e2b4c5658acd154608244028baf17c2365418789b1135e07b40f48975181a262c5f19089128e1f3c5d087ef06da086204fc003254200f45688b4922d22d5c04f88030bea028406e829c8583059c83a85ef0e5a0b3408382f320264db214ec0031041037600186f515720374478833315ce4c8c9b6822982ce4294083c54f0a3e059a06ec003142a25d4472853f1e923afc6cd84f7072a1c8a050c00316ae027c40685f5100645a49508b4915a2423c01e8b5b01422bec06e898113a60fc489587d7092a07942c293dd05860b240ab86d3020d037600180a115f62d3c5ab8b5b15722d2450a908f0aba25d4472898b0a7e3d2491c87110e2a11c41d682d305ae2b9c1fd9323008e2d942a790611fa6115c22d8019172a0a2c0e180dd04860c7c467858301ca15a465193cb022e17841d8801d070d02860018b4f16ae2d6c5a486611572285484782d5014222f44c08fe507e227d424a825d008e2a7c7e9847125ca3df44b9897d01ee3ba45f8822910963afc0aac8d90581028616a866112ea2394720853f1e9248e46cd82f108ba1c541ca80a10a5a3a7c394409f80064a845a4866122d22ae4568908f0c6e00f42ae92e7108626c44db89af12ea23944c28be3013e000c37a8b49157245a47a484f715a220840018a15053a3afc391409f80062d244ba8f4909ee19845ab888300ce2d6c5a78d950fde34cc91c81551a16242c04f86188613048436c875b279a0b3c3c68d1d08c5048636b812085d30b545f942c7800626bc77481868003212c2ca8000853b0e5463b419f8f76000c50a87b7169e4b8442187150e2e14b4490877d006a45a455c8465136225d43448113007a157457d82d51d1611e2080c003161a2bec8b9810083074f742c2412b836e0132028cb6b00a2271c4bb88e7034901465b589c117c62ed41d089c711ce0f144e68857139223b4331812b113623540cf829100a213140c18ba10e1603d43a4874714e23f7c15f804d13fd09260ff803c840b1b649ac8753197a1d9c6c190cf27ba41442c341ff8db2153c24f81ff040a092214dc0030fd50a0e40e8b0e84431efc57e41a584be06fc7ea90751dca02d4679868a833f23544a88435052205e42cb412b976a069442f83e7174504860cf812b20ea015c1668de51f0e32dc5e7409f80061e844d78be3176a26ec42b89b1123623944ba8a1504420a0c1cf8fef1a320bb4344809f023604843ca82d706be109c2d8845b07ce185450c428380062ed450a8723086a217c9da81a48443000c50a81290441096e3df8aa6825720e436b819f0a9e30a483a4129825204ac17a4221853a177a102cbcf20a23e1a019c18b006507863de812483971efc55f419f8dae448c0238f87094637940b0c2c90031032e2a8819e807b0f34065803d08d60a34065803d08d6058420d85ba82c320e406581a706421bc47629001059e07e41e481e1050a4db402d8cc50a6646b206bc00309761a2c5b187648197088401e844b08e611ac21780cb01ae16ec001846b0f6e1da400d84bb08e6044c2a8844b0cc2022c3328f770ec9035e3db87690036044c2a88661037a0582065c221007a10bc225866108e611ac06b80cb0d8e16ec1028ec503961c442b0868302c10816001846b097617d427f8665040a0bbc34788e30abe234a102c56d0ac63ddc6b941cb800600f4110844b085e1b1c2dd866108e611ac25d8ec50e2211a40618205035e07e427881cb0aa2157c10583970181082e1778c530fa9072e001847308d6))))) (q (q (q (ReplayFast.packedGroup 6 0x26dc4c289b1181a25d4330807915a22b1c560826f06e2119c17540798006192c03c8edc81bb1654050c003153d01e603c86c50f4226c44728c0d1c460ea45818bc7028e06f409440798d8a1e844d88c0d0cc225d413789af17c626dc4c28c2d05d601e458183e9126501e636287a113623034330897504de26bc5f189b7130a0bac010861306e237e41118b088003000c028864b00f2000405080dd2279081e70e81f30e7107d638e85d51ff9037636287a1136200843308975181a09bc9508c81135e2f8c4db898512362394028803d0aba2434441864f040e388c175852d0ad201542ee84350c26386c43e88b71256233c49a87f11bf2091c0a6829901ba0bc42ad81f5216a331a178c5570b8a13442d940dd8f2a29cc06e8492853300f402886c50f424a844d8897519021984606826f004226bc5f189b7130a081c71182eb1c36108c14c840120990a662e286ce840f1b143d089b10042157445d914f15e103760de88751e924c9c22e87048123175c30685570b66190c04884d08143000c0288ac700021b14950864b0f4226c44ba8c81181a01e40508ec90bae17f455f40a180062b1c56986c50cc2192c3d089b112ea303413789af17c626dc4c282eb0c263e3c6ca8abf0f7e4972000c00300f2014432592a116960004050409f86a60fec6f6849d0ac9000601e855d254201445658c0d1cee282c59886bf1c46027c472852d000200842008af4813f00f4950805115962cc404f80a19362081a04fc09f211e282c60688e500421afc7118e7715ea14b4050891d0cee19e43e6926905e1027e5058baf136226bc60680210d7e388c73b8af50a4a266404f84008143282c169816915c2115c1a983fb0ac9027e5f1860d1a46171414c885c80f30a6c028c03d2542014401a809f0d8a1edc41180a101ba049431187bb0b0a464424a8101130226c462887a10e7e204c86480790826151c3fb4101981a00843e7881315d5037600180a100a2208c3db803d254200d404f86c5169e2c3406e862317ee1eec06a8afb05aa0e2c08088f100b22b9c185d323021104064ba88e505de02d42be90b908e20b2c4e887111c1103760018b0d0f6e2d3c50a86610d8a00d40898ab901ba1e542ab86230f76161457d84951d4225741c58d411302238c38a871718a223ec81287ff0df60e0a06ec00315722c3401a8e93030d0286028803d254200d4050808b0f6e049404f86c501ba26043118585092a314439f90c920be4d7a06ec975004214fc3dd8aa681430144045800300a21edc5a7803d254200d404f86c5157202844c0862317ee1eec2c280d515f6125442c92e315ce1cfc85d40a180062ae4411809f12ea14fc38886f2813f000c5a486370aba1edc4118125013e2c1c3e08b6b01ba271c61687a10d86153c9e28627279619741658cb50032056c5fb409f8116000c3db8b4516922acc8b3897d17e248ec3dd8af480a3000c050809f254200f408085f500a21b143d089b112ea3034640830b04432b4c587802104420f1a185c6c50f4226c410a830b028e2b04010840115d5051e36287a1135e2f8c4db898500ce26c4486866112ea303413789bb10ae0c7c0a383e9125e20d411b431f8d8a1984441806705d601dc1d288dd242e2f1a185c6c50f4226bc5f189b7130a198403389b1121a25d4606826f0c6e1574141826b15822bac45d87bf1611014600181010bea0284950803d15962d2c583830b1226153c02885e10c36195c0b790dd08024672028c003254204042fa80a116960c2c583891315960e844e98f99013e085401e80510dea1efc0424051874218dc2ae812500a22d12185d2a115962c1c1d08c0d004233c457a87bf168904562ab811484df1c7c3e7826f0d0d0a0e3628baf135e2f8c4db8985136220140e5839b2015072e60688051d2e1b143308883121a234440d8fc882030404141809e820320e401e830b254202840e5880516961b145a88ad3024a368c04f831f1302000c01e8b5115a6285c09290011d8a0c3c39f8aa108e2122c3558a2b0e7a25cc4be825f050a2e6c5f881f90d722e845748101098a0b4c4948e170a490c7e3628a1712ea262c5d68601035e06dc550900103f21cfc5748ba105a6131447289a51c2e0d820c1c4ef03050c3e2a790011a2e04c20e5c0a1024a00f40e586c51ffa1e842df89b112ea07b650e9088839720e401e830b25422d145a58acb141600f404f82cf107202842ae81cb11e226c44e987a10d863794762873f15321fb43f786090c2e0f5c65193cb0b7e04e412f8d9906a6271c4e48ae111ce23b41698f8b1742385c4da41cb9b4620e431b8c0d131622ec51686c30b7e3794299873f0eda2e8414585a1024a30344c580211cea247473b8a2d1c420b642e781ec8143000c04f80a10bea072c141c0fd0079072e00180a10bea200c9508b49013e00f41418981130a25d44eb830b03960a2c8009027061d0c2e2f0832e8397262c4ba855d00062d3c5ab8b5b169219848008ec5061e49bc29a8cbb0e22072c84486b90e0e19ac492428380062d3c9508b5716b602842fa8b490d8a027c1f8849504ba0c2c14189d512ee0c3e2a78ec502621c4420f430b8516060a141c6c50fae07940e584950506153c76281310e2211c484492250d710a0e36286610cd624b4080cec5020212643888973099a24c20e5c0030c2e) (q (ReplayFast.packedGroup 6 0xf9c5d486e90d1623240df81b7048503b6235854909fe027c10d40b9813e07aa056cc870fda13c439f8c4a813f088c01083df1226323c23440559cee1afc7118524801f03b42dd4007800200f42178057015a0cbc19f854908d6088c2ae869f0cc21b1c2dd8007003613d43b1800f1ab60da402a89c7139227044bb88ed17c64af45d08a5d1bf23f045d486130d1606fc095405586d2088c2808e770d7e388c2b480550a4a233c496809f13aa274c694898b257a2e8479a8c350a36117c24c409f94ba37e47e08613013e1ba41fa84f0800f11a436385bb0cc21b0c23582230a021bd4003800f06d21ef43068e031ab642f44e3874b0e9a1a9447889d311ce1fc41eb807509e20b4c7ce830d0da21ba406c822b119206dc44982ed04ca091a03ac2b5063a1514264400f88d21b1c2dd82cf0cc211ac111850107561b9c16a802114b202e44e989c714ba3e3c47388df176206bc0db809b09e20d4c1318201001e18342ab829f0db9003e2ae800f0966115c03a409b804223c411786a5150101d618e905f23590166111802113a61fc404d83d700970c7427840078dea1b1c2dd84230446140434080070f7a012c4e389c111ce2f8c7e280588097183411185c50a02001c1d5871d0e3e19842118e230fa201441c4814f11e601644e989d912da05d42898075056a13c4169804b11bd0ad69b384ef1b1505d628082230b8a183403982b50dd2190c0b780ef09d2209c278407380e605d415a864280b3014430685c50e3a1c7c52e829f056a0164374896723e5053e4b589d514ba0a7c15a91f30dd1001e38e871f0042001c4e9805114ba3e3c40d8a7f0dd1015e000842f007a015c05640038006053a1e1c0030c690ed60018598875b000c27343a9800620da11cc00304710e9e00183f0873f000c963439580061bba1c9c0030dd90e360018f8086eb000c972436f80061f2a1b0c0030f490d7e00186b486bb000c5ad435b800618fa197c0030c950cae001912a8653000c320431f800645f2178c00322e50bbe00190f4858f000c30342b9800617d2155c00314290a660018b4e851f000c5734223800612ea110c003161908660018ad08417000c58e41d580062d220cfc003166d05f60018b56829b000c1e9411b80061cf208bc003168103060018ab8817f000c57d40578006192c19f854908d612ec34f8057003613d43b18d5b017e030206acdf91b12274c79a91c6817f198416a8021072e08bc4a2898113a602544418b8300ce3e3c0db8a6e80af000c19f864b0a92157437a87bf00ad01663068be30fe2246438e871f0b8a015402889350dd2386c0a682f10d9d015e001866108d612ec28083ab05aa00841cb898113a6220c0338f8f0da201dc374887d119e015c02c87cf0dce02544e389c11ed6237c47d90ff0236124a02cc39705aa1c7c0288e230bae27043478c6511f6046c90a4057800612ec23583ab072e140400380510f9e1b9c04a89c7017206fc4bb868c80a31c7c3594007872e0b542eb80bf0d1d0006001800115922d0401e80070f6e04940288b0510262dac4e388f30eea208c5fb854f0f761fdc06a8af300b22b7a028c0032542001c3db8da300022cec5648b410f762bcc01088f1130226a43118bf70b0a035424a80510e7e1aac045908e80a3432485d83d7224e2b7a003c00300022d0402b82ab160a014431b8b43100a4a8459d8ac91412045c92d8da3167a049400389c9138227344768be310ae1c1c4188df91f3214743688619099a169c0b488d2822f000c01e80011682015c58280510c6e2d0c40292a116762b242ae81171226274c41887bd0f5625442cb87bf00062c145a08a0915e645d416a8129857203d486e4117800600045a081291591015e001811700a220e40008b41168620149508b3b1592282401e817d24b6368c59e8125030a1b0c8478ec50a9e13240c389d31f8237e41eb8609063a328c9e5918100ae09ec0cdc387191a161a0c3c125181a262c7108a2d22121c1c2e7852d099a16840b4891c830b20145d78d951ffa26c42ce91f882fb0144950803d02fa03f4847417d800600045a08b4315922ebc4d881298042061208bc05100f300f402ec5e110720cba028c77500034a8402880012219012e16986610a5a15a442588cf036e0a3a000c00300a21fac001804b00a2000401a87bb0f521edc362803d10220494599921d072e017423889d112fa25e45f889c91dce0bba02ec5770afa16fc05a820a8097000c00087b70cc21b1401a811300a24a8401e855d0f4226c44db89bb12ea23944c28857190201e459b8b4f058e18043ca804b161a01741cf817d03aa0bb421681bd036e086415f405d8006044c36287a10cc21edc16389b112ea2d3c30089bb10ae26dc4c2898b123623940c386c50716339c0ea81b7010e212c35c87150a59012e001803d0aba01440008113006a1b143db87a113624a844ba8c8100f22cdc4728c2d0f762bec02581170b8e0e540cd80ff10de02d42be857b0a161662025c003007a15740288001022600d436287b70f4226c49508975190201e433082c70f762bec41285570ab21e545a78b37136e26140cf805d15ce101c2c08c3b2672012a03ccc0d024a380c45d8b3280030144950910d00060004028864b25421b143d089b112ea3034640807904422d5a03cc0030c961b143d089af17c6) (ReplayFast.packedGroup 6 0x14c3d080b9004202f448989d3168a2acc583919d0576004a029c9b1136e26bc0538c0d11ca014c0108101130a2f8c0dd8bd515ea2a9c57b88310d922792063c7bd015a01342a7861b00020974250849d2532203c27185e70b7a056432b40bd8d92012205ccaeb15ea0c5c55340139f32004a056c001013e0132053c9b1136e26bc010898517c62bd4553843f15ed027e41c861b1946027c2f38c6c813f20e430d8ca3041e0b34101409598da04d483340798e4e0a72035c39f06bd015e21f8a8680a7082c0108aec809b00bc1e6404b90363f02020c6e50e4e1224108805880631ef457b402fa3ce0002016c9b7135e26145f1843e801f0fec1a986e50aca360402d87bf0912389463683b3006237141c340079f8237e412a8b828003000400787250002088c01784ff001e11ac003802111e20104278802d19ed01060078007005e00f441189f2805f00040078007104600f40178309089500be000800f0f6e02f42358007085e00bc04585ba805f1da41118945072e1c92011c823018d003e003803d005e003c02582b8801f00bc00786c300020cfc003846b085e088c280804d09fe199401183ab0082088c19f84ff09e2025400d92b116d50136003803d0097092441c8120805f003c3618001067e001c217803d0896198436385bb005e200c15c8ec5009613c402683ab017241d40a890610361013623582d31d8a1c44800873f044600841cb83ef13a61fd43048ca300ba03f42df898909e9012e0038ec50e22400439f82cf000210bc330846b044600f41a981e307920eac9b682d500420e5c27a89d3009616fc2f0813913120f5c3fa404b8002088c235803d000e078c1d5802113a640041a982cf07924db402584f4805f0004225800f067e11ac21782230a0200bc27882d3009a13fc333885b12e21a9434087ef19222daa026c001044611ac19f800f089600bc278809b0756001c01e842f0d8e16ec330850110724004762873f01fa13d403c818713a61fb47e0860907ae04540a893ca805f001c01e8001001e10bc22586c70b761b0c19f846b044600bc1d581e309fe1994029801b09ea1d8c11c8b6b173e271c4e089cd12ee239c5f18857034a3e643f68fc10a3a013416b81da80a711ac19f85bb043600be2a782230a0200841cb89d3004613fc41c90011d8a0d4c39f87ed0fde18241eb81390ca9003e00782b90002088c33284ff067e001c31b846b085e140401e855d005e1a7c02b84f10cce034c169885b119a09b42dd897112ee23cc36c81b700d6025400d84f50e421a1445d88ad1226117402940958a02088c27e885a80af0004003800f0a02088c217846b067e13fc33282b900460eac0178041a7da4c8c36d8041003234741b3402f8002088c235833f001e13fc33282b9000e00f42808223085e008c1d58401089618dc2ae84690f7e006c27a8763014e025445d8a75173e08e40db89d3099608d2011c2d500420f7c48989d30fe227fc3f789711f32265c14981bd037e008a007c00f100600bc01e8057000d00be000833f000e11ac2178223007a112c017801b09ea1d8c04f85bb037a15c44b9897d12fe2e6c5f88b831a0e365c95e8bb103ca1254278823b07560fec2c293dd0586055c056409f80020cfc017876309ea006c225800f1006001c235803d013e0eac07684f105a604ac83a85f3059e153c76286f10fb605441eb81b1171e18840f281630465054613d83b1261219240cd412b800e02e401e4115995a196432a818b0312153400c909900c6092c0cd40ed83060fec15a84a7063902e616790011d8a1bc4651853327ba06c415680ad26824262056cf69070d027e01e8007000210bc330846b044600841cb898113a60c3c02584710b7e27445b187d48097328c2a790010de218249ee84c90ff60acc025402f80020cfc007800708d600f40178803013e0b041d5409f8b7610bc225866104460e5c192815109e100be01e80fd000d003e000833f001e00f40008007085e20e40178057824200f40ff8006805f157423585010c6e088c27a88bb13a6260471a844a801f000419f800f000e000423587bd085e086c37a82230a020e5c0178095089606f410285ba805f198416a8021072e29644c089d3012a271c4e0888300ce06fc0db897711be23ec02b8c610229003e003800108d610bc11185010f7a003c10285bb043606f40108c09005e22f44e985d10fe21fbc61380510c2e3c14374400f8002088c21787bd0e3a1c7c37a846b0896198400787bf08d6088c28083ab0c760b5460489c7138206dc46f88fb0229003e217844b04461c7438f85010ba2014410d8661004226044e9888300ce206c7e486e8800f000423580070f6e1c8421787b70ed213d400d85490446044c2e285010f764a841d5844b072e1f544e389c91382239c46f88ed123211a45d885590d72385c007405785aa39fc425875520f9003e0df81b7010e1d141b14007800e00041118665065e11ac00789d3181a00840f587ce801f00f4000842f067e0cbc0038057013e13fc19f832f1aa202b4007409f8446199427f854908d614042ae844b0d8e027c4ea89d313b6239c60688571cee1afc71187cf00aa177434088d710fe0bb417a829105b238b204fc4ff0a920dc42258a5d0cc2088c332846b0aba027c05c8b6b138e25dc07684f50ec64e547e08b9f173a))) (q (ReplayFast.packedGroup 6 0x11ac1978001034e00f4234833d067216ec27f80eb0c1a016437880d3099216242c2854500e9016618e805903bd03ae235800108d20ce427f833d0b76069c070c0d30b0a13bc259409b83fa4eb2026c04d01360f32069c49d094246b418e409b80020234150404d8f320134000803d03460cbc0d3832106822a5c5508a9515321834362809b212607946c48f0281370d040508a9515420a840d1832f034e1eb41d48d6313a60f5c9ca831d1536127424184df0b12161403ac0e70c0901360268e8880ab30347648f8f05d5013601e800103460cbc1a08a9715422a5454c8001054215740d386f1009a0fec03a404d8d8a19841a089e901423ab40d383050f5a0ea416a898113a6193c52e8f8f0da21ba4316892b00aa271c46f855b216a084a000c001009a026c45280011046188c18540c7808e03163718181091e3cc409e84c10a960ed2061cc6d1c52018a04dc0010eee013201bc20b0b1e067a013c24117220e0a010c49d1c55004e37a89fa8003004c02680010c4a2da2000c0011f0e3d62009c013004200dc111846b067e009c15c84ff0cca1efc2258501044613d400d87630cd22dac4e489c111da2f8c95e86b90e0e2ed46fc8fc1052e13342ce86d102d22622034c6730fd9013e33489b1135e30344c58be30f9a1c1c2ce8df8806f01340008039009a00040228337009a0004022803b009a0004022804f009a00040228037004e0ae401080131aa60e840348367010a026c2e58bc7017b164c05e408581ce103c18c4069808a1b8c2a7932300d202142a8859313d20c8c545408587422a444fe8ad910b60f9435280eb174501a61d08baf178e172c034406b8e223ff201bc037009a000401cc04523a500de0268001008a013c0268001008a1b8c2a78027057200840098337006e0d9c02384bf0942127400c808500d601340008045013600e42c98baf017b1b24543409b95fe27f447540859496293201bc04500761efc10a80370b9615442c98a8f153627a41d08b7d0e820c8c4e389c100fa239c6948be307ce0fa404240378f7e011457f8a9116320e8401b8ad907ca03ac6444037808a2bfc1d08a910f7e2c6453a89fd042a0da418280370516293c4738d29210a02144e989db181a246c42b8e2119b22dac88485cf144226d42b4888b0cfa23740828615052216dc07a8dd4810b38046fc86d10c1222dc2c284951f5a30d201bc6e30a9e00649ee867b0942150c01b84850ede064c29c406993fa26c44d789bb181a2f8c42b8e2119b22dac41887ab0b7e173c3888a21086a2c644f3829502de4f7432b40398b960da44d889b7135e30344c28be319b22aa421f87bf172500ce3128189107206e432c93872025009e02680010042004c012c029004a011c05380450dc6153c41c84bf086e12841d68019059200ca012c0a7008a20e40a982cf20020eb40c5932100650086009804d004a009c111850108d60cfc22583ab05aa00841cb88f11226274c01c82b909fe359c1ef89710e9a109413487ab11aa0afc99186d4804f01340008027008a0f8a013c027009a026c000402780d200e415c8013009a46440138ac107be00042a786e3008a2b0c2e58fa72042273439f820910ae1c9c7df8424804f01a401c82b9004a050c009804d232218dc0008045018e009c01089d312260b548c88b17160e467404285cb0fd2359c3818990804f00844e982d526c6380431689550b2e172c7d3868f138e272c013810080d303140264039804a0134014c189107201a2012c02907560004026801308d6088c1cb82d508960cfc31b86e3008a11cc2e580bd00f213d400d8763004a19a44c44029809a000402280390b7e004c0148b4b02fa2b4c57e80e1163e0e5c2a880c3057230243f481af0cd2034c5a840c382fa0e5c0228b1f0dc601e45a886690c06030c5504029809a000402280290075026e022803a805301340008045007216fc009804f100a00040228637018a0b5401083971a62302434789d3178e271c4e089cb035e00a447d809b01a6468c30b80c70c2a040458b8b45160e46743f490210e060ba2080c02113a620149b181010da1031e4028593018d040649b8885072e0b544b285971e4e1fa4336822a81a71b8c28c409b8002011419b88050d92026c06981f90091034e1538ad8818b000402293ae8073013400080450a9e004c05382b9018a2b4c10c8abf15862b048c885cb07be3bb401c86ac818b000402680a70572011400983e3000201149d782d5018a4644010833713622ebc06385cb0b261fa454786a12041031e010891305aa2bfc4fe8a9107be04a2062c2d5008a1b8c2a781d504420bc4105838b0aa2031490f8427056e05bc32b86091cc20a64393936d021d031648a8911185a237c5f187a10d42359a053c54f10723fd432a818b27ba31b4164820e807318249d54013809a00e4009402f814e01f2009c401002500b61058aab16321b240168bae802700bc1f1802f009a18dc009846b089611cc1d580bd013e000205ec2230042274c489839705aa140415c84ff018a223c1ef8d671f32109c613874d073902b641c86e30a9e1c9c03c820f0312187c16682030cb5004e0178013007700ec1054013809a153c05682b90c3646440098acb15822afc1ef87bd04122b3481080a79a12014e2df93aa802702b48c882b9009a00bc31b87bd018e) (q (ReplayFast.packedGroup 6 0x408b86c50f4226dc4c28661135e2f8c44180bf26c626ec42b922f00fe08548ca838900be0884178814d1f32109412f803e80bf10cc00040138002008c917807f00be004c40182b906b20b3c03a80898842098c0148c4280ff00040e981c920ea0f2a03ac001059e0d6490982a9182615342f7934105f20624656912f1976098a009c00100be008c0488075245e02240c8825f00c245ac786801300fe2d2a009c09301362cec56f8013138e27044798be315021a946ec40139412230481d85d10b9e004c092409b87221b145708a9905b6026c47889131cc603bc213409b8722303447e88c120760dfc33b8f32812727e4583828316090226010805f0046024403a87a1136226bc4dd8975181a23f45ba88571902024c5a58ae916860b6c3308e8704de02247868c11161e05c40f88391118240ac00f408981120002049c7a1136225d464089af16ea2f8c02f8023012201d40498009801e0a0c7008adf23020b6c1f78a8100123a1c08840939d5e2b8202fc0010046024403a922f26460d3c02f82b901261b0c0c8854f20c2074c26480190876071c0664093804208543d089b1135e25d460688fd1902024c5a58b430cc209bc5878391118216fc2e885cf0aee11c4344882905c23a940cb825080bf00041a7932309de45ac9ee80190bde017c2c28541094e111c13040939376215c4d78be31362303404983911182025e81d83df084a109c2e885cf205e149442440938002024c14184331609024e0008433160d0246000821515ea27dc57e8af3100a051c3628aeb01131e8416789b1181a02242bb85bf20ea3ff451683bf0e220bcc69540898d8a1e844d8897508e24b2484440758002008c91785e10c36153c020865722d64d4c0c6404d8bc2186c4018ca2807b1ef40928da322f21a148828b6c8063186c991825d015e16f43de8d9f09a6073a011c021065e008c02c803d25ce423c4d889b7135e26e46168975181a246c4c28be312da320403a804d15ea2b5457e8aa715e22bcc700890d1b2e34e470d899310a2171430688d1024604740184075a11e0cbc97389b112ea32044d78b75136e2614606910700ea2d2c5748b39077a2aec41d866105b607d47648d391a662e14292852310c501d6847832f25ce26c44ba8c81135e2dd45f189b7130a01d459d8ab106662b7a03acc0d065e3a5c03a8b3115c204fc0fa8ec91f1e0b6c7c58611033101d66068e9700aa2abc1998adc80b30cbc0ea80bf02fa045c0cf828f063e1b143d089b1135e2f8c5ba87ef1f1e1654004403d842a0cbc01e803500b226a43628b4b07222cc454c82af1ecd01661c8802308463c3419787a106ae26c44d789bb125e25d46068be310ae320481d8425084e40bc27c85251092022201ec023007a4124025821f009b0cbc3d089af17c601345a18b2f15be0fbc5ff404d865e1e844d88975190226bc5ba8be3136e2614606804d07320e6c02c8b4b15d22ce433082db03ea348c103891d0a5a15a4425899d07f9016619782831662183409f404b800245ac020c5e9186100f6010832f15ea27dc56a8afd15e22bcc33086c50f4207d44d889b7135e26e46168975181a246c4c28be312da09bc4418e1b11a2175c5e38a2d1b32048c08e87bd0c1a00c604888a28047008c06e819e8047008c8478031220e0e4402680310046423c197803d220d00c6011908f065e4b9c4d88975190226bc5f189b7130a412401891070eea44f4141910c806300c4000908f12ea3204606832f069a1ef40928da3145a01043e78b3b16862cbc59e839b0732220c2ea804a80632bd457e8aa7087e00c2020c001181a25d41978909168a2d44599826f00a9008e10a832f0046412401a83910082013402c86c516962cc454c919d214501665a1889d165d013619787a1178e26c44db89af0b8a17444c28be31662281459c81cb165d010610f803d8f4226c460681e1207500d657a89f715fa051c5794023800245ac06980e1091616242c280e70c0a14a4098402185ce000200fc5cf0ba210d43ff88c70489005e1268386801f0fcc7e440018002003c0d184ff012e11aa007c001034e003c6bf8773002e106c23540178002003c0d38d7f0541003e000800f006a007c00b800f006a00040d380230079005e000800f006a007c00b8001001e00d4010803d8ee611f420d40218002069c1908825080e1eec16793bf08a60bbc09b880e802f003c01a8001002e007e0d1828c802f00040d3800f0f6e1eec01a81130642209420380170446112c2a4801b075610bc2e283970faa271c4bb853f0b760b3c9df8453026e063c0ad8318802f00040d3800f0f7600d423e8825059e4efc17781130642101c2298137076a00f4049831c801f0004007802108d60a342358001034e11a419e85bb002e11ac00081a708d20cf400f85ba8043003c00081a703460a8400b8001034e0a8400fc03d0a9e03f476280d303f204c428682850235005e2a78ec501a607e43498130801f00040d3804d08d60164234833d067216ec27f8017001e0f3200bc04d067e15241978059002e183411185c508d60004234833909fe0cf42dd87ad072e0e4c3b18591008211ca00bc0010642069c2358469067a16ec19c84ff059e026c2a4822308021eb404684730ba6007c0d78263040212cc069858d01ce039400c8017004101660268549067e) (ReplayFast.packedGroup 6 0x1e49b68691225e137c0b040918122027c003409b8002019430d834d0b360c6c4d98a7d149a07641019235147e02c426b85bc81230f3402ac00700aa0244049c001245e43040308a3f077e076441c8c6d059a35e4144922b225204ec51e93dd174e15d46568beb0efd0246000800700ca031a035c00100ca0d346fd8a3f18da01842488f97149a12241e184d909be29a48d691ec80b300f40034055800e201401e40539bf628fc2f48628807b00042478f310302010451e85bf00d500d6171870480632ebc1ab89b1135e26ec0098c0d17c6215c81d8fc1004740bc27c89fa80270f7c49740078026001c01d400980020d6430d8ca31d8a0a1c1014007800e004c0494007802647f4003803d00463c34009800916962c7c57e8b0f15d21984362839105b61fa43d089b1135e26ec4978975181a23f47d58b7510ae09bc678837d06fe0a947194009800e00f40118f0d002600d40048a0b15c22c1c58b80a5234a153c04d8637160e0e4430d8031138224441fc801180a6109a004c007007a008c01a8f0d00261b145d789b1136e26bc4ba8c0d130a2f8c5ba8c811d2e193c0048055002200c40528ad6806b3c3457a89f715d62b543628035175e454c5bb89b1136e26bc497898517c63e6c175403d800e004c0ea80bf02fa045c02c820b051e1984362863705b61e844d889af123a154401840238026008c8fe403187de0b6c5f18b75007a2712011c0230c6e001c009803116962c7c50b8afd15d21984362809105b61e844d8891d0aa202ba018c01300620cda04bcaf515c20fbc16d8be316ea04fc01ecf8b184e00f2018c023012e18dc3628baf136225d4640890d050602bc018401195b2283c16d8010815f000430d81251072153c01481670cba019c2248266807b3e7430c4007800e004c01d4007802647f400382b9004618dc009803d16962c7c50b8afd161e1b140488357024a172c3de403d802600f419b40a587221e841ab89b1135e26ec49785d9181a2f8c42b8e9704ea359c7cc8a67084900f600382b9004618dc36287a1136225d44868c81007a025e00993ae800f004c8fe8013066e004c0038093900a474a003c013000e474a048c6610d8a1e844d88975032a3ff42e5803080cf1c44092936d0f15001e36287a1136225d464080230c6e004c4868007007a019a041c001264616e412e406780020d34553831b1366011c07381af1e9211c42dc8fd2800f1b143d089b1121a25d464080230c6e001c01ec28303c200c636287a1136225d43308c0d04de26bc7fe87cf21120e6c5188475086a0a040b64007935e2f8c33089b7130a1b144418423060a001c0938af680470f34009c0230026423c01e81d5017e05f408b80c10cc200c4147831f05b60ccc5ae915911ea0a6415c89851a66013639f80f68063030405f8031009a00fc15c404d80024c8c0ea866102fa0aac91787a1136226dc4d7898517c6019c441800f0da200fc110818d04ea359c304873f06ba16142c38e27092a1abc0f4884b123a0b8c20b845701ca064496b824f26c100fe41c803e807b0004009908f004648bc01e88030572204c402804d1696285c57e8b4315762a84330803f15d20b6c0f7819104be022441d8d330106148c4b9897d16ea234c462830d01e205da044c1ef0cc226044c3891d118a23dc18680f1044e08940d9884b170a17b40aa408395d22d2c5a18661008e2aec41d8d33092a1cfc7e980f708e228aa01fc001245e4c8c01f91ad08061884656910b0a0a17bc0e69116807f00042cd834d245e47b48878061268214140e193dc807b004c84787a1136226dc4d7897510a626145ba8c81007e00f45a58dbd15d22bf45a18abb1076108c16d866103de34e45c28207061a34cc48e83ed0a461184052886d0da206ac394403d807e004c84787a1136225d464089af16ea2f8c4db898511fa303401180891e1a27c401e80af0012024c57083f90722167c6ed403da11e17842bb8471007a2bd45538af315d62b54546864f16ee036c0414089807e004c84787a1136225d464089af16ea2f8c01180910112003c0048ab315c204fc0da82db16da2a0473186151f1602cc0f380d90dd23a2c3ce408980520222048c9af17c626c44ba908f0bc215dc238803d136e261484787bd203100fe0008013211e1e844d8897519023034011922f264600c40488b4b15fa2d0c55d86611a7200fc5878357207604bc2df85d10b9e1c449b6857b0aee14b42388f490366212c48e82e3108a115c06681910916418412784dd0e1d00fe0008b43264648bc1a68839121200fc5a84091804600c4009908f0f4226c44ba8c811376215c4d78be3181a024405780930722025c1ab40afa11e26c44ba8c81135e2f8c4db898515ea2a9c5798aeb121a193c69c826a8123000401180312646004c84787a1136248bc1a6808901222cec4848839007e2d12048c001211e1e844d78be3136225d4640922f050620e42cd809107ae46b45d186210e7e4414138865c812300041a683c1221d02260008423135e2f8c4db8985245e2bd45538839087e2bdc01fce2726da041a018c5e10af600c42bb40138002008c917807f002607540be803f10060ae41ac82cf00ea10cc044403f822e198436280bf055618dc3d089b1136e26bc4c28be316ea4d8c441803f051e0b6c4e28a811f3a24740f882f6807f)))) (q (q (ReplayFast.packedGroup 6 0x208c3118bf70212153c0ad8bc48047001c089821f0e9e04943d08ffd136217146068b03025e2bc2008c0070eee0f3400380110026423a008c0070f6e004409281130046012459883610b8a3ff2008c00700460044024c001245e205c412862317ee14141df82cd101202ac071907901d2058c4b140118046423c00888110846001c3db8da3024a044c1b78af1140a2abc01e908115ba0b6c0238a95009225cc4bf8b750d5e2f346544049a11234e423880890aee268c3578507076900f60008825080e2a1462a816b01ce30ec65d403787361f52011c00700270004167882522d64d04378929a8023108c00387b71b46049408980110046423c9738a2f136226bc2df85cf0ba225d46068b7519021f3c009803703da0d4201bc98b12ea0dac1b6891d1d0e15642d0870b167a2ad44228bac8047001c01186c501161dd2011c001059e0d640038011104a108c3db8da3024a044c3d08ffd136226bc2df85c50b9e17444ba8c0d16ea32043e78389265211340ae83d70812004c1cc852d004602ac3138654804725d46408b2f0266046456e401380422bcc1378872802300043db812502260d3440b8011211e4b9c51789b10b8a25d46068b2f1ada2cca008c82b0001001e0008013002205f401e82f1017e075415c80070046082c2a88037051e0ca416d8c7b06ba0a646e18dd8806f0ae40be822103aa00c40608317006e26bc5f18fc11ace0a6439f872700770004371854f09f62d9c34b8789090a074416882a301ca047a011c013002205f401e8221017e075415c80070046000417f80c1062e26bc5f1861d008a067a009c011002600ea018c6e50139004e008817d007a0bc411082b9000e004c011c08d0651004e000817d03aa0bfc0608317135e2f8c7e087bd053100460008011007a0ae4003801316962bf4587839100622ba478682db22b22aec63d8b510cd21fa458f8aa1065a008a018cb0f00622c7c2e583570d861b2404e8aba8063000417f8abb0d920d5c2e28023808a2ce2009c011007a0ae400380491e1a004c57a8b0715c201641c882db008a2c5c2e58fa70fd240844e088fb028a1c0c4df4013807a012478680110572001c0188055012e0e440118013175e029c4e089111f4e40ec46089fd15b22c648a6902f0ba20b6c4e982592515008e0008055072219d437a8c7b00460c5c5528aab05b63e9c18389c0812f00c49d7405580022bac56b8aff05b615448ac928b155231ec5844031800200f40248f0d00220ae4003805500623a340098baf0d86029c4e0903b11821c442df848926020f52018c055000e00c4046809680ab00f40248f0d0572001c5758ad705b645640468aa8809300f4003804900b2011419b4049802200f415c8007009201546a9809b00262ebc18b86c3013a475c55585cb204102763fc800081374ebc02ac0010092004401e82b9000e0bfc02a8097113a004c18b8045155d004e1ef89b1135e26ec0098c0d17c6215c81d88c11c023f040079363205e13e490d4097802200f415c89f724122bdc05c8aa7136e013c36489850e361c64875826a80ab000400382ff0092004401e82b916122aa43a086c90776011458140498002004401e82b9000e19d437a8c7b0062015404b8023062e0122011c3df072226c44dd8013181a215c7d3903b118227f40114097802200f415c89f715da02e455385cb0aa226c44d78c2d0d922f1c7fe894b17c60e8c1d28e01176a20c4135862d03ba13dc448809d0209015657589f915fe2aa41c685510d922f1c7fe8baf07320e6c4d889af185a27ec5f181dd1c02003c9b1810306e6032c36840319d1a001a008c0550022474a017c3dd2059004601e8011160e2bd41c8802f1e1a026c31b82b90c36025c4e0891107f2109c2df816f20b1004601e802f1e1a026c31b80550572186c3de8031014e2704488803d05723c342a793af1aa60e4400888c0814f2f8c5ba8dd91f82394c352920903ee2b8a017c055066e026c31b803d0572001c3de80310d9200043de861b0a9e0bfc5548aa7156a475c1c883df005d00c601e82b9000e19d45d789b7135e26145f191a3006219a45c18fc1110602a2018d16f15ee2c245068030813701541e6405995ea2c1c8ce8b3107220abc31e8eec80ab001c047803d0572016201ec001007a05f405f81d5000e0194060809b006e01541478b5d00f20a6202ac03d00aa001c04d80a5006d026e0038093000200f40038065018201540be80bf03aa0cbc0cf860d01360a3c1998d2d1389026e02a806b000d0156000803d02fa02fc0ea800700ca030402a835b01360a3c5ae80ad0531026e003803d017e015404d835a80ab00040ea8065018205f4029828f16ba3a3414c403d8002015457e800700ca029c01e90f1157601e40af403d807a01540538007014a43c2053c055000e024c89e403d80aa001c01e809f21e100f6000806501262d2c55d86c9065e00f2029c001069a014a02ac00101660154361800700ca41ac02383cd014e153c03c8437098202c41d68693027a44a2059c0550d86001c04f80afa0d60f32048c60d15b90156000809100aa2ebc4d78b7513623034402800700ca0f340528047015e418c03c8711016320e4371854f041e149c25f82c9204d02be58b8a0f248901e6371802900f102960008065069a166c53e831b1366293407383c30e4e) (q (ReplayFast.packedGroup 6 0x760d9884b11a5005e0998007002e1eec00080a104420d1c0be82b906ba1e846ca89b70c1226146c783a6802f001c3dd8007017e004c00081d50266045c0be801d0066011c01f832b130225d40888191002e0b34238848306ea42240d7871101b20a2412680cc806702ac003401d8536000695080ad0002004c099812500ce0f3402f91d308462014016809d181e418a000c0130266368c092806700022e0415c811d014d000600981331b46019c0238007017e01b44018805065e2aec5a58111007e00cc2a7819115d20184166801708e2120c515897312fe34cc39f878b04f6042c14280d90aea033451b8000802f04440c88033017e3f4c2be849d094203340d8801d002d01b60998da3024a019c0368b43012e0472036c0130266368c092806700da00fc6f9811d167a44140c2406d8266368c092806701da0c846f98089011a380c54c8e9d153500b6003836900da2c7c0168b1681db0cbc08e8774810b0144374405f8572019c5c0805f178e28bc13992e7136225d464089af17c626dc4c28d53074a47f419b808523a5017e15c805f246d02769738321000637ca042cbb505d5019e05680670572027410a808506aa44dc4d88975190203b415c8d530b262a8454b8147153103b60768a90810b027404240ed85722bfc58f8b15026e2c5a042c007015e360404289230799019e003809d0a12019c40291d080cf001c04e85090162004c1e6859300ce2a8204ec0ad000e027415c832f015702c408c80e700fd027609a80ed0266368c00980a7013a0d5408e409d815e0272053cda316862cf488280ab0309027608e80a70f0602740838e9a823b3ff43d085bf136205042bb40ed826a001c167811d00b204640d781331b4603b4091913f0d0e25e409489c91f5d048e7fe85bf025103b605f83fb01da048a09bc347028d04d609281338f7e001a000c277000104c63b58000825f31fc000412b98f60002094c8db0001049e15480008247083400041218f36000208fd3510001047651c800082374074000400b80160002032c0650001046613c80008193032400040cd819a000208ad09d000104469178000821f1af4000410b88320002084cc130001041e4848000820747ac00041019a56000207ed145000103de859800081e329f400040efa0660002075cc15000103a680a80008043008417240e79bf60002072cdd30001038e1a68000819f033c00040e185f6000206ec0210695036e01081c081b30c0400040d385fa0002065c3b70001031e1dc8000817f0ebc00040b983b20002059c1d7000102c61ac8000815f0d3c00040ad8f76001a054c6b715fd01f655586c9162d017e84785cb071a173c4fe8aab162a017c58b915316c209aa009c401000d002602a83cc800f001c009835517020c84004805b800218c4209805b2186229c18c4013800e004c004803d1be5004e0048777079a004c004405f80be2bfa036caab06922a4202cd16b00010026950800900b20d5400340598012001c02c8b8080bf0d1455540598012001c0368007064201640038009013a02b4003800900be029c04e80a9057202bc00380a7042a0c1415c8d53068e2a3454b8a9107be0e4433085cb00fa1f443f48eed0e96271c17086090c2e34a46c78212815f001c04e8001264609743de8923092a1e0c52390c2815b1b14055ca97068e2c12054c00900be001c190809a814f042c587409d95320d1c583409b80024c8c917807f05f60534165826303fa1c4a02fc00900be2e04003405f8012001c02f806d84420d1c050405f80be00240039049068e2a84546889d1529017e000800905fe001c3de812520921e0c1a38a9915422a343a08fa28013002400380a10692030419a828f00da017c04cc593041501b6004829a801f000485992131a5610841598bea8013001c0048df30012003c0038321007e020c05280038002011c01f80290b723f4c04c80030a1642cc1d6806d0605026600080290b72011c7e98839194632b49ee91ad1ec6443c2408a4c812f2aec1a48aa08013000400780070642019404b8009268e201403a8def00cf172c16788390a9e40040148ec500ce1cfc0348c930c120f5c09c8ca280eb00041678839245e01fc03a82630842310c0c481b922d5002600788390011025e167800f1072001c1908091879213bc491408b84ae098a044caaf06922a5201bc0011b16201a007d107000e003c6f983cd000e0004167832f06421bc49a3916b0082152c245934109921e242bb857d0e7e16fc1308389199e02446af400fa20e00dc0448001000e0234190808b0f3e0cbc3ba83cd1bf62a6455089e9152a2a1c33085c50c1a003c4b989c11a7228b476489930d7e10d4292852d0712249c0a791151a5206bc04c800d0d12212c23888df0aee0dcc2fd83b50e7e0c4a007c60d0b8a19845f1897f1232193c700800f17fe19ac3688385125a234c006884a811b0d242ca8aae811700041e680411bf642cc88b806304fa1e6c040c62b20bd00de00086f101a60f348b5854b091612da01ac5d1006d007e2e885cf086a00d400f4007a542001a008c0ff0b9a0e3c7e840078022020402a80068103001c3bb801180220a6a011c60f01010046011800700aa0044044c6e3015d016687280008047001c3bb8001002201940238007022603141e64011800e1edc008802300ab) (ReplayFast.packedGroup 6 0x11a4217833f0896000c27f800f0b76454c36383ab00260f7c1c882b90cc20044239819d003a172c7d383951dda27343a5861710ae230a008c001000e002c27f8469068610bc19f82b916c21b1c37a83ab07be0e4433087bd00220e5477688c10d5a1d2c3048617138e27340bc85850dd225dc694885700a212542128687042e1aba008c00b000e0d0c5b0915307be0e4433085bf0ba2173c2bb84350a5a11c43d589d513a627644ed897711fa215c7a4802f0366230c4258165003d003e000844b085e000c10a800f08d2005c003800b000211cc19f84ff07560f7c1c882b90cc21fa42e585511f4e0b8c17083951dda271c4e6874b0e9a185c4a6885700221b4437486dd115e014423a80d70ae6036c07c8268801f000400e800309fe0eac009800f0dea112c0888e2700520d54019403782f21ab2019c0010016001c0e284f1067e13fc1d583df07220ae42a786f10322097c16587890e7e0e546ec8d2f13a607c447e8e87003d00a6057809a803b0004001801789fe0eac3de8012801f000400184ff0756003c009c001000e0cfc00d87631f45003e0008007075613fc19f8549113a1ef2001c001002600cc00b800f003a0cfc0008007001611cc2a8844b085e16ec36383690cc2153c01480470f7e13d400d8763000613c46cb8c0113020b744ba898b1a72289c384847108ea12e400284a11196043400c40338002005c007801d067e0004003844b085e16ec36380bf1072198412d803f09ea006c3b184f11b2e26044ba898b19ca289c38481af08e208ec070857720ea1e040a881b108722f0200ec0bf10720404093818b036202ac31080b110723b146508ca30fb603ba007c001001e16ec009801d08e615441d58017089610bc330833f000613c41f781ef11523d32001c0e30005003e0008013003a005c225800108e620e419f8033006e18248008ec51946143c0074037800215442178661064e1cfc8004033859e02c441c8090803b000400b84690756112c2178661067e00fc27881c507de00742dd86c714d623d44c28d971a66013427a401d807e02c403a4017800e0004009842f067e152419785c50c1a00b43df83cd0026005c00085bb067e1524197844b08d20004003800b085e1b1c1d5860d0b8a198400e8d5b0fda357c38f871d13aa274c1cd8d29123614b463c89f50d56212c13f8032803b000400383ab0c1a17143a5874d00660004003800b0e9a1d2c21786c70c1a17143308e03217a271c4e089d312ee24647c787f1175a0e1400e86d080670004003800b085e1c7c38e803313a62764606896d1d9201cc0424033800e002c38e871f1f1e1fc428b88811036272c0bd8e72802f001c0058001075610bc19780130a92171419f860d005a108c2258215002e13c40e280a307de27142ac855713aa274c4798c0d217a1afc7648e9700a210d447c870503e238cc18880f301b900b60008007067e13d43b18d58802f0164395806101620b3c27780370eae135438781a90115004e200800100260cfc1d5801709e2071401685bb0002112c0f7842f0d8e0fbc01984f50ec622a45c74033800210bc36383ef0cc211a453588f5130a34cc39f88390a9e059c4e18202805b005c009861b1072400465185e3001d005e041801388020f340008013038a13c41d5832f0a920cfc225804b0b7611a40008007001610bc363823103de0fbc1988a6b1a5e23c4479874b12ea30344ea8d390d7e3b247c7819880270f3407180e7008203dc03182cd01020482005c0010a01001e1118001a542001c3dd80170002001c00580a103aa1b24060804f0131002e016800b000201f405e83368017004c00b812b016600e401680010d86001c005805f01b21a6405a84710066019c2a885731aa6474c2c9894917c6015a033c033002e001c005803902560ae401680010d862c7c92c80a919261c446d880668067005c00380b300be036401980010d8616fc0338db103f64f7404a4067802e02cc00086c300be1a64242848d01b20324407405f80021b0c00380cb018e030a01cc017000e00cc012801280670f34016c017011e000200bc017000247f43628336802f000484786c3000e005c2a781110992064403f8061020603f4066824d035a07ec830822d003213042ba9352802f087c000c0070f76005c05080990002011414d80178002005c4028039065d005e0008017064200cc02f811f1be600b45c0405f8066005c000805f00022e04018835480bf0c840788007017e03940698df301d60c52019c0170002001c0278df3170203ac6368d6a805b001c05f80e301d6046c078806f1899005e950802d0aba005c09991d3000e00cc200405795322a6c6448a8a80671e844d88c0d1296172c2a884ed112e412c2c98a9915361d04019402d8266005c3d089af17c60004003802d00ae013c009804706ca017c1e780c480bf018405c80e880af2c7c054914c809f02cc372812f0a2a31b406780fc805b04cc00b87a1000e00b458b8b1f13fa2bfc92c8b19080208a4019402d805a0002019c9af17c626dc4c2883113ca013a016c031008e001c20080450189005e3d08001000e108c072802d002e164c0194017802e0002016c001000e0394211801723ce00b2019c9af17c626dc4c2800706d22a8454c80571535005e0038e8d079a009420040018002028404c92a1002d))) (q (q (ReplayFast.packedGroup 5 0x49dc0874005800e000400580030c621b0408985490b8a1eec234855d007a071427883ab085e209422587b709ea19a400d873f0e861d1440086090c6600142dd86c703de0cc401186d1124224ac007884b036600341208380801f00042178eb311be052c4ad85ae800b02c408a8108800700040038015057213fc007801308e6172c2a8800506d2000c33a833f0896004427a801b0ec619a403490631926094c30b8615138e27241f283e7129a23b4368862d0e121c1c2348921034213142668021017611ec2b940158002001c19f800f0022006c3b18d5b0a92000c01280048027001c0008003067e003c008801b0ec6356c022854880231efc002c001000e003c00183ab000a11cc2e5801109fe0ae41ca801311821cfc393812b079a271c2dd88f300761b52008c001000e002c007800508e615441d58003067e112c00884f500361d8c3348d5b0a9202940e28735064e237c4e08617131a00d40b940118006001403c83cc800b00041d5800509fe004c7468002800b00041d5800f000601ac04984f1038a0cbc0028468801f100400080170002000c19f800f013e0b1a007c4010002003c001833f08960eac3de84f500361d8c008809f0a910046000800b000e19a423985d300f6324c4e489c111da2f8c3848a5d04820ddc41e85531cfd003e000805d065e003c23440058002000c03285bb0662112c0f78005067d003e00180530802000400180650b7613c4198844b03de0cfc1d581c5000b0fbc6978e8d0ec5000e0038001085e0cfc00184ff0572112c00285bb16c2454c3638011001e0004003800b06d2112c2178661067e1efc27a801b0ec600742e885cf002a10d430b88c701a90076000800709ea10bc19f844b145a00b44e3860923650056003800b0ba2173c29284350dd2231c30a80d4800b0004003800b002200740078003057213fc225842f0cc20cfc002801509e2199c3df84f500361d8c7e08c93008627544e985d10b42237c606932d05be3d1c19d4015822201fc057932302063604074818d20ea4f746fe40058002001c10a846906d20ae427f842f0cc20cfc23985510b96007c27883550cce005430b8615000a08c43a681f319261fbc33f89d5129a23cc25e4005800e002c2e580290aa21b4403b86e911ba01441299063000a271c4e68475129a215c2b980f5046d00a600383a5006d0056003800b0b9615446438a5113aa274c4ed871f0e3a253446f8c0d12363eac42b82dd002a412c50188dd005617742b9889101ea04140388236803f02bc9918d81124500760038001001e000c15c842f067e152400885c50c1a1efc01640118802003e00080070016) (ReplayFast.packedGroup 4 0x140048001000a003400187b709ea006c27f874f0002152408987bb0002001c00584f1089617143e689c911da1ae44e0891911f619a41d581c50e6a0e441ec90df06fa03fc11e8241047e021a006c001000e002c00284ff00061edc3dd83ab07220c142ae801b0226112c27a85490b8a1d3c3e689c911da1ae44e688571382246447d89c7110e25dc217800d0b761b1c6728469144e06cc1a1817f07b6256423881490da208744428921109615f40a580b50b6a037c07d400d800602bc02d400580061ddc00080070016000c08985490b8a209422587b709ea19a400d87bb007a0eac0e2800508e61544129873511be1d644e0895b131a30ec01a87d5073212b47f1880100321cfc1584005a3ce000c3bb80070016000400187bb0756044c00284730b961edc00d844b09ea19a401e85510e6a27043ea8399038a237c4ad825309e210bc4128549001a1d6425685bb10021b1c39f8c00800b000c41280050092188c02c811100c21412006c001000e000c08985490b8a1eec01e81c5104a112c3db84f50cd2006c39a8e7f13821d643ea8389024d0016000854900061eec234803d038a13c41d5842f104a112c3db84f50cd2006c0898005001a16ec36381ef1a660cc46008b8f1302008c2ac855707d6262c35c82c4801b0b3c378805900c2)) (q (ReplayFast.packedGroup 2 0x13fc2a4817f001204c400181130b8a1d3c22587b709ea19a400d87bb00620eac2dd87d3072227244e089cd11da23ec48c88570d7235241ed895902921b4415e800d0f2a009c425400d80160004006800f099a26d407f812d070602dc068400f8b6a0dec385400d80020b8c17083790dba13342da40098006) (ReplayFast.packedGroup 1 0x2542000c000800500a9000600080070006044c2a485c5000a1d3c27f87b7003611a400484f10e4a001c93087d280130004003800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2451166 : (runProg 6 (evenMask 217) (s2451166,get4 s2451166 0) p2451166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h58 h59 h76 h100 h107 h120 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2451166 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3262 u123 123),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z929,Z3921,Z929,Z929⟩,Z1564,Z2378⟩,⟨⟨(R u71 Z309 71),Z3418,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1099 70),Z4012,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1720 100),Z2554⟩,⟨⟨Z596,Z3595,Z596,Z596⟩,⟨(R (R Z1320 u89 89) u122 122),Z4093,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1940 70),Z2710⟩,⟨⟨Z760,Z3786,Z760,Z760⟩,(R Z1452 u61 61),(R (R Z2169 u108 108) u122 122),(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3297,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z972,(R Z3943 u76 76),Z972,Z972⟩,Z1586,(R u107 Z2413 107)⟩,⟨⟨(R u1 Z377 1),Z3472,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1139 71),(R Z4031 u76 76),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u107 (R u100 Z1777 100) 107),Z2595⟩,⟨⟨(R u6 Z644 6),Z3635,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1375,Z4132,Z1375,Z1375⟩,(R u7 Z1976 7),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z809 1),Z3830,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1494,Z2281,(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3319,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1022,Z3970,Z1022,Z1022⟩,Z1624,(R u44 Z2448 44)⟩,⟨⟨Z434,Z3512,Z434,Z434⟩,⟨(R Z1187 u56 56),Z4050,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R (R u100 Z1851 100) u108 108),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z682,Z3697,Z682,Z682⟩,⟨Z1391,Z4151,Z1391,Z1391⟩,Z2039,Z2817⟩,⟨⟨Z866,Z3873,Z866,Z866⟩,Z1519,Z2330,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3375,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1060 6),Z3990,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1655 1),(R u57 Z2490 57)⟩,⟨⟨Z512,Z3559,Z512,Z512⟩,⟨(R u57 Z1234 57),Z4071,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1900 u69 69),(R u120 Z2684 120)⟩,⟨⟨(R u71 Z723 71),Z3749,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1422 u76 76),(R u44 Z2119 44),(R u120 Z2840 120)⟩,⟨⟨Z896,Z3891,Z896,Z896⟩,Z1539,Z2356,(R u125 Z3194 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3268,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z937,Z3925,Z937,Z937⟩,Z1569,Z2382⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3437,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1105,(R Z4016 u76 76),Z1105,Z1105⟩,Z1727,(R Z2565 u58 58)⟩,⟨⟨(R Z604 u5 5),Z3606,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1344 u59 59),Z4097,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1947 70),(R Z2722 u61 61)⟩,⟨⟨Z775,Z3801,Z775,Z775⟩,Z1481,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z3301 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z977,Z3949,Z977,Z977⟩,Z1611,Z2418⟩,⟨⟨(R u1 Z386 1),Z3483,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1148 71),Z4035,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u107 Z1786 107),Z2613⟩,⟨⟨(R u6 Z651 6),Z3644,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1379,Z4137,Z1379,Z1379⟩,(R u71 Z1993 71),(R u120 Z2781 120)⟩,⟨⟨(R u65 Z824 65),Z3839,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,Z2289,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3325,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1031,Z3977,Z1031,Z1031⟩,Z1630,Z2465⟩,⟨⟨Z453,Z3519,Z453,Z453⟩,⟨(R u120 Z1198 120),Z4056,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1864,Z2656⟩,⟨⟨(R u7 Z695 7),Z3707,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1395,Z4156,Z1395,Z1395⟩,(R u100 Z2048 100),Z2821⟩,⟨⟨Z873,Z3877,Z873,Z873⟩,Z1525,Z2334,Z3174⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3382,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1069 6),Z3998,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1670 65),(R u57 Z2499 57)⟩,⟨⟨(R Z521 u76 76),Z3568,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1274,Z4076,Z1274,Z1274⟩,(R Z1904 u69 69),Z2688⟩,⟨⟨(R u71 Z730 71),Z3759,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,Z2126,Z2849⟩,⟨⟨Z902,(R Z3903 u76 76),Z902,Z902⟩,Z1544,Z2360,Z3220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3276,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z947,Z3933,Z947,Z947⟩,Z1573,Z2390⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3446,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1118 7),(R Z4021 u76 76),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1736,Z2583⟩,⟨⟨(R Z627 u69 69),Z3614,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1348 u59 59),Z4114,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1952,Z2753⟩,⟨⟨(R Z790 u76 76),Z3808,(R Z790 u76 76),(R Z790 u76 76)⟩,Z1485,(R u44 Z2236 44),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3306,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z995,Z3957,Z995,Z995⟩,Z1615,(R u107 Z2425 107)⟩,⟨⟨(R u65 Z405 65),Z3495,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1155 71),Z4041,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1829 100),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z664 70),Z3663,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1383,Z4141,Z1383,Z1383⟩,(R u71 Z2000 71),(R u120 Z2791 120)⟩,⟨⟨Z847,Z3859,Z847,Z847⟩,Z1509,(R Z2299 u61 61),(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3333,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1041,Z3982,Z1041,Z1041⟩,Z1637,Z2475⟩,⟨⟨(R Z468 u76 76),Z3525,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1210,Z4061,Z1210,Z1210⟩,(R Z1875 u5 5),(R u100 Z2676 100)⟩,⟨⟨(R u7 Z703 7),Z3725,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1405,Z4161,Z1405,Z1405⟩,(R u57 Z2070 57),(R Z2830 u56 56)⟩,⟨⟨Z880,Z3881,Z880,Z880⟩,Z1530,Z2339,(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3388,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1076 6),Z4002,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1693,(R u57 Z2506 57)⟩,⟨⟨(R u44 Z536 44),Z3574,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨(R Z1293 u58 58),Z4082,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1914 6),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z742,Z3773,Z742,Z742⟩,Z1433,Z2135,(R u120 Z2888 120)⟩,⟨⟨Z913,Z3908,Z913,Z913⟩,Z1549,Z2367,(R (R Z3234 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3290 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z953,Z3938,Z953,Z953⟩,Z1582,(R Z2404 u43 43)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3463,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1126 7),(R Z4026 u76 76),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1768 u36 36) u43 43),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3620,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4118,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1968 7),Z2761⟩,⟨⟨(R u1 Z802 1),Z3820,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1490,Z2276,Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z3310 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1003,Z3963,Z1003,Z1003⟩,Z1619,(R u44 Z2436 44)⟩,⟨⟨Z424,Z3505,Z424,Z424⟩,⟨Z1164,Z4046,Z1164,Z1164⟩,(R (R u100 Z1847 100) u108 108),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z674 70),Z3677,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1387,Z4146,Z1387,Z1387⟩,Z2005,Z2796⟩,⟨⟨Z856,Z3863,Z856,Z856⟩,Z1513,(R u125 Z2305 125),(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3341,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1053 u69 69),Z3986,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1644 1),(R Z2484 u108 108)⟩,⟨⟨Z477,Z3547,Z477,Z477⟩,⟨(R u57 Z1226 57),Z4066,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1884,(R u120 Z2680 120)⟩,⟨⟨(R u71 Z714 71),Z3735,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1412,(R u57 Z2083 57),(R u120 Z2836 120)⟩,⟨⟨Z889,Z3885,Z889,Z889⟩,Z1535,Z2346,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3412,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1089 70),Z4006,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1715 u36 36),Z2545⟩,⟨⟨(R u44 Z543 44),Z3582,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1312,Z4087,Z1312,Z1312⟩,(R u6 Z1925 6),Z2703⟩,⟨⟨Z751,Z3780,Z751,Z751⟩,Z1440,(R (R Z2165 u105 105) u108 108),(R u120 Z2895 120)⟩,⟨⟨Z924,Z3913,Z924,Z924⟩,Z1555,Z2372,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3264,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z931,Z3922,Z931,Z931⟩,Z1565,Z2379⟩,⟨⟨(R u71 Z311 71),Z3424,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1100 70),Z4013,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1721 100),Z2557⟩,⟨⟨Z599,Z3596,Z599,Z599⟩,⟨(R Z1321 u122 122),Z4094,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1941 70),Z2713⟩,⟨⟨Z761,Z3787,Z761,Z761⟩,(R Z1453 u61 61),(R u107 Z2214 107),(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z3298 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z973,Z3945,Z973,Z973⟩,Z1587,(R u107 Z2414 107)⟩,⟨⟨(R u1 Z379 1),Z3477,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1142 71),Z4032,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1778 100),Z2598⟩,⟨⟨(R u6 Z647 6),Z3639,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1376,Z4133,Z1376,Z1376⟩,(R u7 Z1977 7),(R Z2777 u56 56)⟩,⟨⟨(R u1 Z811 1),Z3833,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1496,Z2283,Z3096⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3320,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1025 u5 5),Z3973,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1625,Z2459⟩,⟨⟨Z437,Z3514,Z437,Z437⟩,⟨Z1191,Z4052,Z1191,Z1191⟩,Z1854,Z2647⟩,⟨⟨Z686,Z3701,Z686,Z686⟩,⟨Z1392,Z4152,Z1392,Z1392⟩,(R u100 Z2042 100),Z2818⟩,⟨⟨Z868,Z3874,Z868,Z868⟩,Z1520,Z2331,(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3376,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1063 6),Z3993,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1658 1),(R u57 Z2493 57)⟩,⟨⟨(R u107 Z513 107),Z3563,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u57 Z1235 57),Z4072,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1901 u69 69),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u71 Z726 71),Z3756,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1425 u76 76),(R u44 Z2121 44),(R u120 Z2841 120)⟩,⟨⟨Z897,Z3897,Z897,Z897⟩,Z1540,Z2357,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3270,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z939,Z3927,Z939,Z939⟩,Z1570,Z2384⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3441,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1110,(R Z4017 u76 76),Z1110,Z1110⟩,(R u100 Z1730 100),(R Z2566 u58 58)⟩,⟨⟨Z607,Z3610,Z607,Z607⟩,⟨(R Z1345 u59 59),Z4099,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1949 70),(R Z2725 u61 61)⟩,⟨⟨Z781,Z3803,Z781,Z781⟩,Z1482,(R (R (R u107 Z2221 107) u108 108) u123 123),(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3302,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z984,Z3950,Z984,Z984⟩,Z1612,(R u107 Z2419 107)⟩,⟨⟨Z391,Z3486,Z391,Z391⟩,⟨(R u71 Z1150 71),Z4037,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u107 Z1789 107),(R Z2615 u59 59)⟩,⟨⟨(R u6 Z653 6),Z3645,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1380,Z4138,Z1380,Z1380⟩,(R u71 Z1994 71),(R u120 Z2782 120)⟩,⟨⟨(R u65 Z830 65),Z3841,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1502,Z2291,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3327,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1032,(R Z3979 u76 76),Z1032,Z1032⟩,Z1634,Z2469⟩,⟨⟨Z454,Z3521,Z454,Z454⟩,⟨(R u120 Z1202 120),Z4057,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1866,Z2662⟩,⟨⟨(R u7 Z697 7),Z3708,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1401,Z4157,Z1401,Z1401⟩,(R u120 (R u100 Z2049 100) 120),Z2823⟩,⟨⟨Z875,Z3878,Z875,Z875⟩,Z1526,Z2335,Z3178⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3384,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1071 6),Z3999,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1673 65),(R u57 Z2502 57)⟩,⟨⟨Z528,Z3569,Z528,Z528⟩,⟨Z1280,Z4077,Z1280,Z1280⟩,Z1905,(R u100 Z2689 100)⟩,⟨⟨(R u71 Z732 71),Z3760,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1429,(R u44 Z2128 44),Z2850⟩,⟨⟨Z903,(R Z3904 u76 76),Z903,Z903⟩,Z1545,Z2361,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3277,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,Z3934,Z950,Z950⟩,Z1578,Z2392⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3454,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1120 7),(R Z4023 u76 76),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1744,Z2586⟩,⟨⟨(R Z628 u69 69),Z3615,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1356,Z4115,Z1356,Z1356⟩,Z1958,Z2758⟩,⟨⟨Z792,Z3810,Z792,Z792⟩,Z1486,(R u44 Z2239 44),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z3307 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z999,Z3958,Z999,Z999⟩,Z1616,(R u107 Z2427 107)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3498,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1156 71),Z4042,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1837 100),Z2627⟩,⟨⟨(R u70 Z668 70),Z3668,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1384,Z4142,Z1384,Z1384⟩,(R u71 Z2002 71),(R u120 Z2792 120)⟩,⟨⟨Z849,Z3860,Z849,Z849⟩,Z1510,(R Z2300 u61 61),(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3335,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1043,Z3983,Z1043,Z1043⟩,Z1638,Z2476⟩,⟨⟨(R Z469 u76 76),Z3534,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u57 Z1220 57),Z4062,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1880,Z2677⟩,⟨⟨(R u7 Z704 7),Z3727,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1406,Z4165,Z1406,Z1406⟩,(R u57 Z2072 57),(R u120 Z2833 120)⟩,⟨⟨Z882,Z3882,Z882,Z882⟩,Z1531,Z2341,(R Z3182 u61 61)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3390,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1077 6),Z4003,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1699,Z2511⟩,⟨⟨(R u44 Z537 44),Z3575,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R Z1294 u58 58),Z4083,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1915 6),(R u100 Z2693 100)⟩,⟨⟨Z745,Z3775,Z745,Z745⟩,Z1434,(R Z2142 u58 58),(R u120 Z2889 120)⟩,⟨⟨Z916,Z3909,Z916,Z916⟩,Z1550,Z2368,(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z3292 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,Z3939,Z958,Z958⟩,Z1583,(R u107 Z2409 107)⟩,⟨⟨(R u1 Z370 1),Z3469,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1127 7),(R Z4027 u76 76),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1770 u36 36) u43 43),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3629,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4120,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1971 7),Z2762⟩,⟨⟨(R u1 Z804 1),Z3823,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1491,Z2277,Z3070⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3313,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1004,Z3965,Z1004,Z1004⟩,Z1620,(R u44 Z2440 44)⟩,⟨⟨Z425,Z3508,Z425,Z425⟩,⟨Z1168,Z4047,Z1168,Z1168⟩,(R u100 Z1848 100),(R Z2643 u113 113)⟩,⟨⟨(R u70 Z676 70),Z3686,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1388,Z4147,Z1388,Z1388⟩,Z2011,Z2797⟩,⟨⟨Z858,Z3864,Z858,Z858⟩,Z1516,(R u125 Z2318 125),(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3353,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1054 u69 69),Z3987,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1647 1),Z2485⟩,⟨⟨Z480,Z3548,Z480,Z480⟩,⟨(R u57 Z1229 57),Z4068,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1886,(R u100 Z2681 100)⟩,⟨⟨(R u71 Z717 71),Z3737,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1414,(R Z2086 u43 43),(R u120 Z2837 120)⟩,⟨⟨Z892,Z3886,Z892,Z892⟩,Z1536,Z2348,(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3413,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1093 70),Z4009,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1716 u36 36),Z2547⟩,⟨⟨Z548,Z3589,Z548,Z548⟩,⟨(R (R Z1317 u89 89) u122 122),Z4088,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1926,Z2704⟩,⟨⟨Z752,Z3782,Z752,Z752⟩,Z1442,(R (R (R Z2166 u105 105) u108 108) u122 122),(R u120 Z2899 120)⟩,⟨⟨Z925,Z3914,Z925,Z925⟩,Z1561,Z2374,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3265,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z933,Z3923,Z933,Z933⟩,Z1566,Z2380⟩,⟨⟨(R u71 Z312 71),Z3425,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1102 70),Z4014,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1722 100),(R Z2562 u58 58)⟩,⟨⟨(R Z601 u5 5),Z3598,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1322,Z4095,Z1322,Z1322⟩,(R u70 Z1944 70),Z2719⟩,⟨⟨Z768,Z3789,Z768,Z768⟩,(R Z1454 u61 61),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z3299 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z975,Z3947,Z975,Z975⟩,Z1609,(R u107 Z2415 107)⟩,⟨⟨(R u1 Z383 1),Z3479,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1144 71),Z4033,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u107 (R u100 Z1780 100) 107),Z2601⟩,⟨⟨(R u6 Z648 6),Z3641,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1377,Z4134,Z1377,Z1377⟩,(R u7 Z1978 7),(R Z2779 u56 56)⟩,⟨⟨Z814,Z3835,Z814,Z814⟩,Z1497,Z2285,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3321,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1027 u5 5),Z3974,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1627,Z2463⟩,⟨⟨Z440,Z3515,Z440,Z440⟩,⟨(R u120 Z1193 120),Z4054,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1860,Z2649⟩,⟨⟨(R u7 Z688 7),Z3703,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1393,Z4153,Z1393,Z1393⟩,(R u120 (R u100 Z2043 100) 120),Z2819⟩,⟨⟨Z870,Z3875,Z870,Z870⟩,Z1522,Z2332,Z3158⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3378,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1065 6),Z3994,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1659 1),(R u57 Z2496 57)⟩,⟨⟨(R u107 Z516 107),Z3564,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1237,Z4074,Z1237,Z1237⟩,(R Z1902 u69 69),(R u120 Z2686 120)⟩,⟨⟨(R u71 Z727 71),Z3757,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1426 u76 76),Z2122,Z2844⟩,⟨⟨Z898,Z3899,Z898,Z898⟩,Z1541,Z2358,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3271,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,Z3929,Z942,Z942⟩,Z1571,Z2385⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3443,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1113 7),(R Z4018 u76 76),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1731 100),(R Z2567 u58 58)⟩,⟨⟨Z609,Z3611,Z609,Z609⟩,⟨(R Z1346 u59 59),Z4100,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1950 70),(R Z2726 u61 61)⟩,⟨⟨(R Z786 u76 76),Z3805,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1483,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z3304 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z985,Z3951,Z985,Z985⟩,Z1613,(R u107 Z2420 107)⟩,⟨⟨(R u65 Z396 65),Z3488,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1152 71),Z4039,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1826 100),(R Z2616 u59 59)⟩,⟨⟨Z656,Z3651,Z656,Z656⟩,⟨Z1381,Z4139,Z1381,Z1381⟩,(R u71 Z1997 71),(R u120 Z2783 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3854,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1505,Z2294,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3328,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1035,(R Z3980 u76 76),Z1035,Z1035⟩,Z1635,Z2470⟩,⟨⟨Z457,Z3522,Z457,Z457⟩,⟨(R u120 Z1204 120),Z4058,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1869,(R u120 Z2674 120)⟩,⟨⟨(R u7 Z700 7),Z3710,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1402,Z4159,Z1402,Z1402⟩,(R u120 Z2051 120),Z2824⟩,⟨⟨Z876,Z3879,Z876,Z876⟩,Z1528,Z2336,(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3385,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1073 6),Z4000,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1679 65),(R u57 Z2503 57)⟩,⟨⟨(R u44 Z531 44),Z3570,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R Z1291 u58 58),Z4079,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1909 6),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z735,Z3762,Z735,Z735⟩,Z1430,(R u44 Z2130 44),Z2858⟩,⟨⟨Z905,Z3905,Z905,Z905⟩,Z1546,Z2362,(R (R Z3232 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3280,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,Z3935,Z951,Z951⟩,Z1579,Z2396⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3456,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1122 7),(R Z4024 u76 76),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1746,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z630 u69 69),Z3616,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1365,Z4116,Z1365,Z1365⟩,(R u7 Z1962 7),Z2759⟩,⟨⟨(R u1 Z795 1),Z3816,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1487,(R u44 Z2242 44),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z3308 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1000,Z3961,Z1000,Z1000⟩,Z1617,Z2432⟩,⟨⟨Z421,Z3500,Z421,Z421⟩,⟨Z1158,Z4043,Z1158,Z1158⟩,(R u100 Z1838 100),Z2639⟩,⟨⟨(R u70 Z670 70),Z3670,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1385,Z4144,Z1385,Z1385⟩,(R u71 Z2003 71),(R u120 Z2793 120)⟩,⟨⟨Z850,Z3861,Z850,Z850⟩,Z1511,(R Z2301 u61 61),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3337,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1045,Z3984,Z1045,Z1045⟩,Z1639,(R Z2482 u108 108)⟩,⟨⟨Z474,Z3545,Z474,Z474⟩,⟨(R u57 Z1223 57),Z4063,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1881,(R u120 Z2678 120)⟩,⟨⟨(R u7 Z706 7),Z3729,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1408,Z4166,Z1408,Z1408⟩,(R u57 Z2074 57),(R u120 Z2834 120)⟩,⟨⟨Z884,Z3883,Z884,Z884⟩,Z1532,Z2343,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3403,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1079,Z4004,Z1079,Z1079⟩,Z1701,Z2541⟩,⟨⟨(R u44 Z540 44),Z3577,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R Z1295 u58 58),Z4084,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1923 6),Z2700⟩,⟨⟨Z746,Z3776,Z746,Z746⟩,Z1436,Z2161,(R u120 Z2891 120)⟩,⟨⟨Z919,Z3910,Z919,Z919⟩,Z1552,Z2369,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z3295 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z963,Z3940,Z963,Z963⟩,Z1584,Z2410⟩,⟨⟨(R u1 Z373 1),Z3470,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1129 7),(R Z4029 u76 76),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u107 (R u100 Z1774 100) 107),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z641 6),Z3631,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1373 u123 123),Z4121,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1973 7),Z2770⟩,⟨⟨(R u1 Z806 1),Z3824,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1492,Z2278,(R u44 Z3071 44)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3317,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1013,Z3967,Z1013,Z1013⟩,Z1621,(R u44 Z2442 44)⟩,⟨⟨Z431,Z3509,Z431,Z431⟩,⟨Z1174,Z4048,Z1174,Z1174⟩,(R (R u100 Z1849 100) u108 108),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z677 70),Z3689,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1389,Z4148,Z1389,Z1389⟩,Z2013,Z2804⟩,⟨⟨Z860,Z3866,Z860,Z860⟩,Z1517,(R Z2324 u105 105),(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3372,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1056 u69 69),Z3988,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1649 1),(R Z2486 u108 108)⟩,⟨⟨(R Z496 u43 43),Z3550,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u57 Z1231 57),Z4069,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1889,Z2682⟩,⟨⟨(R u71 Z720 71),Z3739,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1416,Z2117,(R u120 Z2838 120)⟩,⟨⟨Z894,Z3887,Z894,Z894⟩,Z1537,Z2351,(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3415,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1095 70),Z4010,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1717 u36 36),Z2548⟩,⟨⟨Z580,Z3591,Z580,Z580⟩,⟨(R (R Z1318 u89 89) u122 122),Z4089,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1935 70),Z2706⟩,⟨⟨Z755,Z3783,Z755,Z755⟩,(R Z1450 u61 61),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u120 Z2901 120)⟩,⟨⟨Z926,Z3917,Z926,Z926⟩,Z1562,Z2376,(R u125 Z3251 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3267,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z935,Z3924,Z935,Z935⟩,Z1567,Z2381⟩,⟨⟨(R u71 Z313 71),Z3434,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1103 70),(R Z4015 u76 76),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1724,(R Z2563 u58 58)⟩,⟨⟨(R Z602 u5 5),Z3602,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1336,Z4096,Z1336,Z1336⟩,(R u70 Z1946 70),(R Z2721 u61 61)⟩,⟨⟨Z769,Z3792,Z769,Z769⟩,(R Z1475 u89 89),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3300,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z976,Z3948,Z976,Z976⟩,Z1610,Z2416⟩,⟨⟨(R u1 Z385 1),Z3481,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1146 71),Z4034,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u107 Z1783 107),Z2607⟩,⟨⟨(R u6 Z650 6),Z3642,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1378,Z4135,Z1378,Z1378⟩,Z1979,(R u120 Z2780 120)⟩,⟨⟨(R u65 Z821 65),Z3837,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,Z2287,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3323,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1028 u5 5),Z3975,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1629,Z2464⟩,⟨⟨Z443,Z3517,Z443,Z443⟩,⟨(R u120 Z1196 120),Z4055,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1863,Z2651⟩,⟨⟨(R u7 Z694 7),Z3706,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1394,Z4155,Z1394,Z1394⟩,(R u120 Z2045 120),Z2820⟩,⟨⟨Z872,Z3876,Z872,Z872⟩,Z1523,Z2333,Z3173⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3380,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1067 6),Z3997,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1661,(R u57 Z2497 57)⟩,⟨⟨(R u107 Z519 107),Z3566,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1269,Z4075,Z1269,Z1269⟩,(R Z1903 u69 69),(R u100 Z2687 100)⟩,⟨⟨(R u71 Z729 71),Z3758,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1427 u76 76),Z2124,Z2845⟩,⟨⟨Z900,Z3902,Z900,Z900⟩,Z1543,Z2359,Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3274,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z945,Z3930,Z945,Z945⟩,Z1572,Z2386⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3445,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1116 7),(R Z4019 u76 76),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1733 100),Z2579⟩,⟨⟨Z612,Z3613,Z612,Z612⟩,⟨(R Z1347 u59 59),Z4101,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1951 70),(R Z2749 u113 113)⟩,⟨⟨(R Z787 u76 76),Z3806,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1484,(R u44 Z2235 44),(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z3305 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z986,Z3953,Z986,Z986⟩,Z1614,(R u107 Z2421 107)⟩,⟨⟨(R u65 Z399 65),Z3491,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1153 71),Z4040,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1828 100),(R Z2618 u59 59)⟩,⟨⟨(R u70 Z661 70),Z3661,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1382,Z4140,Z1382,Z1382⟩,(R u71 Z1999 71),(R u120 Z2790 120)⟩,⟨⟨Z845,Z3858,Z845,Z845⟩,Z1508,(R Z2297 u61 61),(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3331,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1037,Z3981,Z1037,Z1037⟩,Z1636,Z2471⟩,⟨⟨Z466,Z3524,Z466,Z466⟩,⟨(R u120 Z1207 120),Z4060,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R Z1874 u5 5),Z2675⟩,⟨⟨(R u7 Z701 7),Z3713,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1403,Z4160,Z1403,Z1403⟩,(R u120 (R u100 Z2054 100) 120),(R Z2829 u56 56)⟩,⟨⟨Z878,Z3880,Z878,Z878⟩,Z1529,Z2337,(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3386,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1074 6),Z4001,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2505 57)⟩,⟨⟨(R u44 Z534 44),Z3572,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R Z1292 u58 58),Z4081,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1912 6),(R u120 Z2691 120)⟩,⟨⟨Z739,Z3763,Z739,Z739⟩,Z1431,(R u44 Z2132 44),(R u120 Z2887 120)⟩,⟨⟨Z907,Z3907,Z907,Z907⟩,Z1547,Z2366,(R (R Z3233 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3283,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,Z3937,Z952,Z952⟩,Z1581,Z2398⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3458,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1124 7),(R Z4025 u76 76),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1758,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z633,Z3619,Z633,Z633⟩,⟨(R (R Z1370 u89 89) u123 123),Z4117,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1967 7),Z2760⟩,⟨⟨(R u1 Z798 1),Z3817,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1488,(R u44 (R (R Z2245 u36 36) u43 43) 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3309,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1002,Z3962,Z1002,Z1002⟩,Z1618,Z2435⟩,⟨⟨Z422,Z3501,Z422,Z422⟩,⟨Z1163,Z4045,Z1163,Z1163⟩,(R (R u100 Z1846 100) u108 108),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z673 70),Z3675,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1386,Z4145,Z1386,Z1386⟩,(R u71 Z2004 71),(R u120 Z2794 120)⟩,⟨⟨Z854,Z3862,Z854,Z854⟩,Z1512,(R Z2302 u61 61),(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3339,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1051 u69 69),Z3985,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1640,(R Z2483 u108 108)⟩,⟨⟨Z475,Z3546,Z475,Z475⟩,⟨(R u57 Z1225 57),Z4064,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1883,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z709,Z3733,Z709,Z709⟩,⟨Z1410,Z4167,Z1410,Z1410⟩,(R u57 Z2081 57),(R u120 Z2835 120)⟩,⟨⟨Z886,Z3884,Z886,Z886⟩,Z1534,Z2345,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3408,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1086 70),Z4005,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1710,Z2542⟩,⟨⟨(R u44 Z542 44),Z3579,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨Z1309,Z4085,Z1309,Z1309⟩,(R u6 Z1924 6),Z2701⟩,⟨⟨Z749,Z3778,Z749,Z749⟩,Z1439,(R (R (R Z2164 u105 105) u108 108) u122 122),(R u120 Z2893 120)⟩,⟨⟨Z921,Z3911,Z921,Z921⟩,Z1553,Z2371,(R u125 Z3239 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3296,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z964,Z3942,Z964,Z964⟩,Z1585,Z2412⟩,⟨⟨(R u1 Z376 1),Z3471,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1130 7),(R Z4030 u76 76),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1775 100),Z2594⟩,⟨⟨(R u6 Z642 6),Z3632,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4122,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1974 7),Z2771⟩,⟨⟨(R u1 Z808 1),Z3825,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1493,Z2280,(R u44 Z3072 44)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3318,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1019,Z3969,Z1019,Z1019⟩,Z1622,(R u44 Z2446 44)⟩,⟨⟨Z433,Z3510,Z433,Z433⟩,⟨(R Z1186 u56 56),Z4049,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R (R u100 Z1850 100) u108 108),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z679 70),Z3690,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1390,Z4150,Z1390,Z1390⟩,(R (R Z2034 u36 36) u56 56),Z2806⟩,⟨⟨Z863,Z3868,Z863,Z863⟩,Z1518,Z2329,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3373,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1057,Z3989,Z1057,Z1057⟩,(R u1 Z1653 1),(R Z2487 u108 108)⟩,⟨⟨(R Z500 u43 43),Z3555,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u57 Z1232 57),Z4070,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1890,(R u100 Z2683 100)⟩,⟨⟨(R u71 Z721 71),Z3746,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1419,(R u44 Z2118 44),(R u120 Z2839 120)⟩,⟨⟨Z895,Z3888,Z895,Z895⟩,Z1538,Z2355,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3417,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1097 70),Z4011,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1719 u36 36),Z2553⟩,⟨⟨Z590,Z3593,Z590,Z590⟩,⟨(R (R Z1319 u89 89) u122 122),Z4091,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1938 70),Z2707⟩,⟨⟨Z758,Z3784,Z758,Z758⟩,(R Z1451 u61 61),(R (R Z2168 u105 105) u122 122),(R u120 Z2902 120)⟩,⟨⟨Z928,Z3918,Z928,Z928⟩,Z1563,Z2377,(R u125 Z3253 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2451166 ok2451166)
