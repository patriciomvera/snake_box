import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2438093 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 69826572574767) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 3195205) (lf 1368103) (lf 1368103)) (node (lf 9298023808194401697964) (lf 131956831289446) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 15101272217)) (node (node (lf 1695919) (lf 811091) (lf 1695919) (lf 1695919)) (node (lf 7315234859) (lf 3539315) (lf 7315234859) (lf 7315234859)) (lf 141300197728417) (lf 140202833862863)) (node (node (lf 88520954929289) (lf 141304224653501) (lf 88520954929289) (lf 88520954929289)) (node (lf 3959840787) (lf 704519) (lf 3959840787) (lf 3959840787)) (lf 1044953874766020804) (lf 59930162520101)) (node (node (lf 86441664369572614550798358) (lf 3260685) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362543129) (lf 123157382692916) (lf 4362543129) (lf 4362543129)) (lf 1712209) (lf 1974505))) (node (node (node (lf 873787397950718084) (lf 140203907735727) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12416508069) (lf 3408215) (lf 12416508069) (lf 12416508069)) (lf 69823216705583) (lf 122610245001371)) (node (node (lf 10134659219) (lf 2072821) (lf 10134659219) (lf 10134659219)) (node (lf 15906349229) (lf 3473791) (lf 15906349229) (lf 15906349229)) (lf 15235326147) (lf 12986944728738600517712)) (node (node (lf 50031738724379) (lf 14093884494345342271550) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608782372) (lf 17046683655) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206375243971) (lf 134705543946405)) (node (node (lf 87046200935750735069642768) (lf 3195163) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 94905178124558541550665770) (lf 138550679928886) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6107619411) (lf 131407411765419))) (node (node (node (lf 1253513) (lf 62129856913489) (lf 1253513) (lf 1253513)) (node (lf 15637881009) (lf 3473761) (lf 15637881009) (lf 15637881009)) (lf 140200551866543) (lf 123709890977997)) (node (node (lf 10268876947) (lf 17114783975) (lf 10268876947) (lf 10268876947)) (node (lf 16040468655) (lf 12885426181) (lf 16040468655) (lf 16040468655)) (lf 15369609413) (lf 141302345474209)) (node (node (lf 981886983818403986) (lf 141304359002353) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9002857884217955877012) (lf 15033171985) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7315529805) (lf 128108608643271)) (node (node (lf 2617548835) (lf 3195179) (lf 2617548835) (lf 2617548835)) (node (lf 846779546229620890) (lf 126456722931776) (lf 846779546229620890) (lf 846779546229620890)) (lf 14832836757) (lf 68727060930605))) (node (node (node (lf 918828892453732484) (lf 141303419347153) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 3441003) (lf 102815948431523) (lf 102815948431523)) (lf 35737953509409) (lf 1826911)) (node (node (lf 100615582834835) (lf 8523833435) (lf 100615582834835) (lf 100615582834835)) (node (lf 16174686383) (lf 16912449541) (lf 16174686383) (lf 16174686383)) (lf 13356277897) (lf 6913024035)) (node (node (lf 12684894365) (lf 3187075) (lf 12684894365) (lf 12684894365)) (node (lf 7010591510958326464662) (lf 102264782405656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 5436465223) (lf 9076870067985174806694)) (node (node (lf 1351717) (lf 3473719) (lf 1351717) (lf 1351717)) (node (lf 106115557187757) (lf 128657491050586) (lf 106115557187757) (lf 106115557187757)) (lf 52232775721031) (lf 139104396091597)))) (node (node (node (node (lf 548883) (lf 69826438324271) (lf 548883) (lf 548883)) (node (lf 11745419427) (lf 3162439) (lf 11745419427) (lf 11745419427)) (node (lf 9298023808193998979228) (lf 138554169589866) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 52233044189259)) (node (node (lf 663569) (lf 2023669) (lf 663569) (lf 663569)) (node (lf 4094009381) (lf 3219847) (lf 4094009381) (lf 4094009381)) (lf 9445602264933595545776) (lf 1144037465621479630)) (node (node (lf 88520954912905) (lf 139104127525053) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148170899) (lf 15033171975) (lf 12148170899) (lf 12148170899)) (lf 1044953874766020744) (lf 13134550210374361710628)) (node (node (lf 14966595743) (lf 3211535) (lf 14966595743) (lf 14966595743)) (node (lf 12953526455) (lf 131953475846196) (lf 12953526455) (lf 12953526455)) (lf 12396716465226540220432) (lf 109412288176133265261609002))) (node (node (node (lf 565253) (lf 140203773485263) (lf 565253) (lf 565253)) (node (lf 11879637129) (lf 3178841) (lf 11879637129) (lf 11879637129)) (lf 106115691405495) (lf 999920078253801626)) (node (node (lf 10403111059) (lf 2007221) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 1089543) (lf 3288719399) (lf 3288719399)) (lf 15235375299) (lf 12986944727638820388896)) (node (node (lf 87421711769747) (lf 141304358887647) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464596172608667668) (lf 12080021521) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314800843) (lf 9003056068993060733092)) (node (node (lf 123705863954585) (lf 3178785) (lf 123705863954585) (lf 123705863954585)) (node (lf 105016045559979) (lf 119859250413626) (lf 105016045559979) (lf 105016045559979)) (lf 6107586579) (lf 1071986469458493610))) (node (node (node (lf 368669) (lf 13577312605488242360368) (lf 368669) (lf 368669)) (node (lf 1044936279761125512) (lf 3391845) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 7084410014100092207262) (lf 16980353243)) (node (node (lf 99516339658901) (lf 7986815065) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 14630469637) (lf 12819226791) (lf 12819226791)) (lf 56630687883331) (lf 8302034753247350751392)) (node (node (lf 1946378261) (lf 141304358904001) (lf 1946378261) (lf 1946378261)) (node (lf 31339772698647) (lf 15435874321) (lf 31339772698647) (lf 31339772698647)) (lf 13758980293) (lf 131407277777063)) (node (node (lf 3422871587) (lf 3211569) (lf 3422871587) (lf 3422871587)) (node (lf 68723839311931) (lf 139650862661696) (lf 68723839311931) (lf 68723839311931)) (lf 16443482309) (lf 132507057873125))) (node (node (node (lf 253959) (lf 9445818464107210014928) (lf 253959) (lf 253959)) (node (lf 129204361715875) (lf 3309935) (lf 129204361715875) (lf 129204361715875)) (lf 11806208975238779502624) (lf 69825498701911)) (node (node (lf 819738705199775878) (lf 8255135803) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 132504104607917) (lf 139271) (lf 132504104607917) (lf 132504104607917)) (lf 15638143175) (lf 15772459235)) (node (node (lf 14832607389) (lf 3260675) (lf 14832607389) (lf 14832607389)) (node (lf 9076653869361651826838) (lf 123155503644696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7449862223) (lf 7584161895)) (node (node (lf 10773348923200854310916) (lf 3391803) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 103916399665309) (lf 125359358771296) (lf 103916399665309) (lf 103916399665309)) (lf 103367511432038939215151174) (lf 9298240007368016167116)))) (node (node (node (node (lf 1335429) (lf 132507192090855) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 3162443) (lf 15503581351) (lf 15503581351)) (node (lf 69823350956091) (lf 139654889193596) (lf 69823350956091) (lf 69823350956091)) (lf 104576584825608357357961242)) (node (node (lf 1712273) (lf 2023651) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 3441021) (lf 11611234469) (lf 11611234469)) (lf 9445602263833815416992) (lf 1144036915530023070)) (node (node (lf 119309428072601) (lf 1153060608667254972) (lf 119309428072601) (lf 119309428072601)) (node (lf 12550824099) (lf 15435874311) (lf 12550824099) (lf 12550824099)) (lf 58829979623499) (lf 128108474425541)) (node (node (lf 12819095703) (lf 3326223) (lf 12819095703) (lf 12819095703)) (node (lf 106115288703129) (lf 105565330604086) (lf 106115288703129) (lf 106115288703129)) (lf 16174948559) (lf 109412288176132714901618730))) (node (node (node (lf 1613957) (lf 9372026984762366017742) (lf 1613957) (lf 1613957)) (node (lf 15637733513) (lf 3490139) (lf 15637733513) (lf 15637733513)) (lf 106115691372719) (lf 68725987057755)) (node (node (lf 14161240211) (lf 974935) (lf 14161240211) (lf 14161240211)) (node (lf 4228243499) (lf 1187973) (lf 4228243499) (lf 4228243499)) (lf 1459208065340948484) (lf 123710025179345)) (node (node (lf 120407060603027) (lf 140204310388927) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996995733) (lf 12482723857) (lf 103915996995733) (lf 103915996995733)) (lf 1053962173398221003) (lf 61029942616135)) (node (node (lf 123708011454621) (lf 3195173) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399583387) (lf 128655343566906) (lf 103916399583387) (lf 103916399583387)) (lf 14698569923) (lf 62129722712165))) (node (node (node (lf 1417361) (lf 132507192107217) (lf 1417361) (lf 1417361)) (node (lf 58827831877675) (lf 3359079) (lf 58827831877675) (lf 58827831877675)) (lf 9371810785588483047582) (lf 15101305037)) (node (node (lf 6641530511650192507012) (lf 7919566904) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 15301640197) (lf 1450033) (lf 1450033)) (lf 13893165251) (lf 9445746396616225063072)) (node (node (lf 6241394717) (lf 141304224555201) (lf 6241394717) (lf 6241394717)) (node (lf 93696104730989123407757334) (lf 16107044881) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14832771277) (lf 135805726941351)) (node (node (lf 12013838499) (lf 3375413) (lf 12013838499) (lf 12013838499)) (node (lf 68723570860061) (lf 15435874390) (lf 68723570860061) (lf 68723570860061)) (lf 1098999269854691524) (lf 139104127639781))) (node (node (node (lf 1302673) (lf 9445818464106941382832) (lf 1302673) (lf 1302673)) (node (lf 1053937981860438178) (lf 3441009) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691421857) (lf 69825364451407)) (node (node (lf 48929945346069) (lf 1711436586065690684) (lf 48929945346069) (lf 48929945346069)) (node (lf 3691421747) (lf 12080021511) (lf 3691421747) (lf 3691421747)) (lf 15638077637) (lf 15504007363)) (node (node (lf 2214846487) (lf 3416479) (lf 2214846487) (lf 2214846487)) (node (lf 31339772813337) (lf 131951596797976) (lf 31339772813337) (lf 31339772813337)) (lf 16040730831) (lf 15638257893)) (node (node (lf 99517413499043) (lf 3309887) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557138605) (lf 138553498501216) (lf 106115557138605) (lf 106115557138605)) (lf 103367511432038389123694614) (lf 9298226494919463764140)))) (node (node (node (node (lf 1597575) (lf 140203907735783) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 3178833) (lf 127005875298467) (lf 127005875298467)) (lf 69823350956063) (lf 122610379350171)) (node (node (lf 5570207763) (lf 1859763) (lf 5570207763) (lf 5570207763)) (node (lf 12685025453) (lf 3359103) (lf 12685025453) (lf 12685025453)) (lf 5033746499) (lf 53332690018385)) (node (node (lf 7969822186296669536392) (lf 14093884496544902529118) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538930286643) (lf 16107044871) (lf 33538930286643) (lf 33538930286643)) (lf 113813212455107) (lf 130307766132933)) (node (node (lf 1318945) (lf 3227927) (lf 1318945) (lf 1318945)) (node (lf 1531963) (lf 125356540198966) (lf 1531963) (lf 1531963)) (lf 132506252353741) (lf 130307900334251))) (node (node (node (lf 1122439) (lf 9372026984762097385646) (lf 1122439) (lf 1122439)) (node (lf 12416491657) (lf 3342687) (lf 12416491657) (lf 12416491657)) (lf 140200686117023) (lf 68725987057741)) (node (node (lf 29139004497941) (lf 8523800631) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 12080685108) (lf 7449600047) (lf 7449600047)) (lf 13758931139) (lf 123710025113761)) (node (node (lf 120409073901723) (lf 1153061708850118846) (lf 120409073901723) (lf 120409073901723)) (node (lf 6936804533563976614036) (lf 704529) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6241755211) (lf 108203214782563847118798886)) (node (node (lf 8265006124671624773776) (lf 3211559) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7010609527555859234970) (lf 12885606464) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 14832787605) (lf 68726792478797))) (node (node (node (lf 1679493) (lf 141303419363537) (lf 1679493) (lf 1679493)) (node (lf 10994736874783114616866) (lf 3506535) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738356260913) (lf 139103322218653)) (node (node (lf 47832447049751) (lf 8389615723) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702701) (lf 15704342533) (lf 11879702701) (lf 11879702701)) (lf 1035941177349128326) (lf 6778806339)) (node (node (lf 10537361557) (lf 1157564759124213952) (lf 10537361557) (lf 10537361557)) (node (lf 105015642841239) (lf 17046683665) (lf 105015642841239) (lf 105015642841239)) (lf 15906611405) (lf 9076870068535266394278)) (node (node (lf 15235080355) (lf 3522869) (lf 15235080355) (lf 15235080355)) (node (lf 68723839311901) (lf 17046683734) (lf 68723839311901) (lf 68723839311901)) (lf 1098999269451923604) (lf 139104127639725))) (node (node (node (lf 1433735) (lf 974899) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 3391859) (lf 1417261) (lf 1417261)) (lf 141300197744817) (lf 105784551419033653416149022)) (node (node (lf 84628054252200188107210772) (lf 141304224719085) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3959873587) (lf 12482723847) (lf 3959873587) (lf 3959873587)) (lf 15637979273) (lf 8634112179769926238370)) (node (node (lf 4228112411) (lf 3383707) (lf 4228112411) (lf 4228112411)) (node (lf 3825655833) (lf 102266661453876) (lf 3825655833) (lf 3825655833)) (lf 14966972615) (lf 1908967)) (node (node (lf 15369347237) (lf 3440961) (lf 15369347237) (lf 15369347237)) (node (lf 139101174472861) (lf 131956697071716) (lf 139101174472861) (lf 139101174472861)) (lf 5973401625) (lf 69826572574827))))) (node (node (node (node (node (lf 155655) (lf 69826438324327) (lf 155655) (lf 155655)) (node (lf 56628540137507) (lf 3227973) (lf 56628540137507) (lf 56628540137507)) (node (lf 9298023808194401697948) (lf 138553901154406) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1777817)) (node (node (lf 927837191354318982) (lf 811059) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703013) (lf 3252619) (lf 3288703013) (lf 3288703013)) (lf 141300197695649) (lf 140202833862815)) (node (node (lf 101715631349911) (lf 141304224522429) (lf 101715631349911) (lf 101715631349911)) (node (lf 12282405043) (lf 1106006) (lf 12282405043) (lf 12282405043)) (lf 972891882010476680) (lf 59930430971941)) (node (node (lf 10805829787) (lf 3293453) (lf 10805829787) (lf 10805829787)) (node (lf 106115288719541) (lf 125356405981236) (lf 106115288719541) (lf 106115288719541)) (lf 62128917192783) (lf 1925227))) (node (node (node (lf 1089541) (lf 140203773485287) (lf 1089541) (lf 1089541)) (node (lf 11208532105) (lf 3424599) (lf 11208532105) (lf 11208532105)) (lf 69823216705567) (lf 120410684874907)) (node (node (lf 10403094675) (lf 16980549813) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 3506559) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13624729795) (lf 12986944728738600517664)) (node (node (lf 50031738740763) (lf 141304358953199) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608782356) (lf 17046757502) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314784459) (lf 9003074085041039229124)) (node (node (lf 88521357631641) (lf 3244315) (lf 88521357631641) (lf 88521357631641)) (node (lf 94905178124558541550665754) (lf 139650191573046) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 5839151171) (lf 129207851638955))) (node (node (node (lf 237585) (lf 62129722695729) (lf 237585) (lf 237585)) (node (lf 828759099600830600) (lf 3490145) (lf 828759099600830600) (lf 828759099600830600)) (lf 140200551866527) (lf 139103322218715)) (node (node (lf 99516339626131) (lf 17114783927) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 12885991488) (lf 11745452199) (lf 11745452199)) (lf 1876165) (lf 141302345441489)) (node (node (lf 981886983952621714) (lf 141304359002337) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9002857885867424645268) (lf 15033573472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6241755205) (lf 128108608643239)) (node (node (lf 2885984291) (lf 3244331) (lf 2885984291) (lf 2885984291)) (node (lf 855786745484361882) (lf 128655746220096) (lf 855786745484361882) (lf 855786745484361882)) (lf 16443449541) (lf 68726792429645))) (node (node (node (lf 253969) (lf 141303419347121) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 3457387) (lf 129204227498147) (lf 129204227498147)) (lf 96716463925156082222497824) (lf 53332690034775)) (node (node (lf 100615985504407) (lf 8523833403) (lf 100615985504407) (lf 100615985504407)) (node (lf 132504104607919) (lf 16912523388) (lf 132504104607919) (lf 132504104607919)) (lf 14564335815) (lf 7181459523)) (node (node (lf 14832378013) (lf 3195139) (lf 14832378013) (lf 14832378013)) (node (lf 9076653869361651925158) (lf 105563317338136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6376005711) (lf 1908841)) (node (node (lf 55528894275619) (lf 3506487) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557187741) (lf 131956025983066) (lf 106115557187741) (lf 106115557187741)) (lf 52232775720983) (lf 139104396091565)))) (node (node (node (node (lf 548899) (lf 69826438291535) (lf 548899) (lf 548899)) (node (lf 12282290339) (lf 3211591) (lf 12282290339) (lf 12282290339)) (node (lf 1564735) (lf 139653681234026) (lf 1564735) (lf 1564735)) (lf 51133398278171)) (node (node (lf 1187977) (lf 2007267) (lf 1187977) (lf 1187977)) (node (lf 7315234853) (lf 3375485) (lf 7315234853) (lf 7315234853)) (lf 9445602264933595545760) (lf 1008928926708908190)) (node (node (lf 101715631349909) (lf 1153060609204256988) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550856883) (lf 15033491552) (lf 12550856883) (lf 12550856883)) (lf 1044953874766004360) (lf 13134568224772871192612)) (node (node (lf 10671579287) (lf 3244303) (lf 10671579287) (lf 10671579287)) (node (lf 106115288719513) (lf 138550545711156) (lf 106115288719513) (lf 106115288719513)) (lf 14027448525) (lf 109411845445267746617638954))) (node (node (node (lf 1122437) (lf 140203773485231) (lf 1122437) (lf 1122437)) (node (lf 15637815463) (lf 3359067) (lf 15637815463) (lf 15637815463)) (lf 106115691405487) (lf 990912328639266970)) (node (node (lf 12013723795) (lf 2023543) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 1106053) (lf 4228259887) (lf 4228259887)) (lf 8338874188302428700867) (lf 123710025212121)) (node (node (lf 102815008792731) (lf 141304358887615) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447603) (lf 12080783412) (lf 103916265447603) (lf 103916265447603)) (lf 129207314768067) (lf 9003074083391570215076)) (node (node (lf 123708011454623) (lf 3211553) (lf 123708011454623) (lf 123708011454623)) (node (lf 105016045559963) (lf 123157785346106) (lf 105016045559963) (lf 105016045559963)) (lf 1794259) (lf 1062978719843958954))) (node (node (node (lf 630813) (lf 13577312604388730732592) (lf 630813) (lf 630813)) (node (lf 1044936280432230536) (lf 3424613) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 9371810785588751548590) (lf 14832853149)) (node (node (lf 10537345173) (lf 7047159865) (lf 10537345173) (lf 10537345173)) (node (lf 16040452263) (lf 14630821978) (lf 16040452263) (lf 16040452263)) (lf 56630687948871) (lf 9445746397716005191840)) (node (node (lf 6241361947) (lf 141304358772929) (lf 6241361947) (lf 6241361947)) (node (lf 93696104730989123407855654) (lf 15436226662) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 14832738507) (lf 131407143526599)) (node (node (lf 6644097059) (lf 3244337) (lf 6644097059) (lf 6644097059)) (node (lf 33539064504349) (lf 14630469718) (lf 33539064504349) (lf 33539064504349)) (lf 14832672917) (lf 139104396091627))) (node (node (node (lf 385031) (lf 9445818464107210014896) (lf 385031) (lf 385031)) (node (lf 129205167055019) (lf 3342703) (lf 129205167055019) (lf 129205167055019)) (lf 11806208975238511067168) (lf 52232909938767)) (node (node (lf 819742003801809030) (lf 2072701) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16174817457) (lf 1187975) (lf 16174817457) (lf 16174817457)) (lf 14564253833) (lf 15369789635)) (node (node (lf 8117414157133615939732) (lf 3293443) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9076653868811560468630) (lf 125354526933016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14027448523) (lf 7584161893)) (node (node (lf 11611185315) (lf 3440955) (lf 11611185315) (lf 11611185315)) (node (lf 139100906021045) (lf 126458870415456) (lf 139100906021045) (lf 139100906021045)) (lf 103367511432038939215151126) (lf 9298240007368016167084)))) (node (node (node (node (lf 1597573) (lf 140203907735787) (lf 1597573) (lf 1597573)) (node (lf 15503646887) (lf 3244363) (lf 15503646887) (lf 15503646887)) (lf 35738356211743) (lf 104576584825607806998102042)) (node (node (lf 1204243) (lf 2023635) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 3473789) (lf 12684992683) (lf 12684992683)) (lf 1597507) (lf 1843297)) (node (node (lf 6789122479188201341064) (lf 1139544861982818492) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824083) (lf 15436144742) (lf 12550824083) (lf 12550824083)) (lf 58829979639883) (lf 130307497681093)) (node (node (lf 14966579351) (lf 3178773) (lf 14966579351) (lf 14966579351)) (node (lf 12416622745) (lf 12214517814) (lf 12416622745) (lf 12416622745)) (lf 132506252353743) (lf 131407546245323))) (node (node (node (lf 188423) (lf 9372026984762366017710) (lf 188423) (lf 188423)) (node (lf 12416589989) (lf 3277149) (lf 12416589989) (lf 12416589989)) (lf 106115691372703) (lf 53332555816989)) (node (node (lf 7748434236364146507923) (lf 974903) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468971) (lf 10200743941) (lf 7449468971) (lf 7449468971)) (lf 13758931139) (lf 141302345490649)) (node (node (lf 120409073885339) (lf 140204310257855) (lf 120409073885339) (lf 120409073885339)) (node (lf 99517816152213) (lf 12483436602) (lf 99517816152213) (lf 99517816152213)) (lf 1053962173398212802) (lf 61029942616103)) (node (node (lf 123708011454617) (lf 3227941) (lf 123708011454617) (lf 123708011454617)) (node (lf 105015911276715) (lf 131953878499386) (lf 105015911276715) (lf 105015911276715)) (lf 14698569875) (lf 68727060930667))) (node (node (node (lf 1679505) (lf 132507192107185) (lf 1679505) (lf 1679505)) (node (lf 58827831894059) (lf 3408231) (lf 58827831894059) (lf 58827831894059)) (lf 9371806279240076607646) (lf 16980386013)) (node (node (lf 1237015) (lf 64878166081592) (lf 1237015) (lf 1237015)) (node (lf 11215908654132681342992) (lf 15301910628) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15503777987) (lf 1859683)) (node (node (lf 6241361941) (lf 141303419248833) (lf 6241361941) (lf 6241361941)) (node (lf 93696104730988573316399126) (lf 16107315312) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 15906513101) (lf 131407143297191)) (node (node (lf 15235063971) (lf 3391797) (lf 15235063971) (lf 15235063971)) (node (lf 35738221977645) (lf 15704342614) (lf 35738221977645) (lf 35738221977645)) (lf 990910679371776148) (lf 130307900350669))) (node (node (node (lf 1433745) (lf 9445818463007429755056) (lf 1433745) (lf 1433745)) (node (lf 1053944579064430763) (lf 3457393) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197744829) (lf 69825364451359)) (node (node (lf 31338296188951) (lf 1711436586065559612) (lf 31338296188951) (lf 31338296188951)) (node (lf 3959857203) (lf 12080701492) (lf 3959857203) (lf 3959857203)) (lf 14027366537) (lf 15504007331)) (node (node (lf 4228128799) (lf 3449251) (lf 4228128799) (lf 4228128799)) (node (lf 3825655861) (lf 138548666662936) (lf 3825655861) (lf 3825655861)) (lf 13893198023) (lf 15638257893)) (node (node (lf 125905692565667) (lf 3350935) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557138589) (lf 139653010145376) (lf 106115557138589) (lf 106115557138589)) (lf 1777753) (lf 9298240007367613317292)))) (node (node (node (node (lf 1335443) (lf 132507192058063) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 3211601) (lf 127005875364007) (lf 127005875364007)) (lf 34638576148527) (lf 121510733439131)) (node (node (lf 3422740499) (lf 1728691) (lf 3422740499) (lf 3422740499)) (node (lf 15906250925) (lf 3383707) (lf 15906250925) (lf 15906250925)) (lf 5570650179) (lf 53332690018337)) (node (node (lf 7969822190145161576584) (lf 14093884496544902529086) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339638579237) (lf 16107233392) (lf 31339638579237) (lf 31339638579237)) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 35736342749209) (lf 3293463) (lf 35736342749209) (lf 35736342749209)) (node (lf 33539064487963) (lf 126456051843126) (lf 33539064487963) (lf 33539064487963)) (lf 16175079633) (lf 130307900137643))) (node (node (node (lf 1237127) (lf 9372022478413690945710) (lf 1237127) (lf 1237127)) (node (lf 15637880997) (lf 3375457) (lf 15637880997) (lf 15637880997)) (lf 105015911309487) (lf 68725987057693)) (node (node (lf 10182728842672787832836) (lf 7986798679) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879702699) (lf 12214902838) (lf 11879702699) (lf 11879702699)) (lf 125907840311491) (lf 141302345490593)) (node (node (lf 120409073868947) (lf 1153061708849987774) (lf 120409073868947) (lf 120409073868947)) (node (lf 9002857885867424759972) (lf 1187926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7315497035) (lf 108203214755541699262988326)) (node (node (lf 8265006124671624741008) (lf 3227943) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 855787295844221098) (lf 119859653066816) (lf 855787295844221098) (lf 855787295844221098)) (lf 14161584277) (lf 68726792478765))) (node (node (node (lf 1417373) (lf 141303419363505) (lf 1417373) (lf 1417373)) (node (lf 96218878664867) (lf 3211625) (lf 96218878664867) (lf 96218878664867)) (lf 35738356228145) (lf 16980353229)) (node (node (lf 84022336846697872777953286) (lf 8389615707) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106114751783085) (lf 15704563818) (lf 106114751783085) (lf 106114751783085)) (lf 14027382981) (lf 6778806307)) (node (node (lf 12684861595) (lf 1157564758318907584) (lf 12684861595) (lf 12684861595)) (node (lf 105015642742935) (lf 17046839422) (lf 105015642742935) (lf 105015642742935)) (lf 8707854109071898132676) (lf 8781695141208057757862)) (node (node (lf 12013887651) (lf 3359031) (lf 12013887651) (lf 12013887651)) (node (lf 68723570810925) (lf 123159932829786) (lf 68723570810925) (lf 68723570810925)) (lf 1098999269854576788) (lf 139104396091621))) (node (node (node (lf 1695879) (lf 1007715) (lf 1695879) (lf 1695879)) (node (lf 3288703019) (lf 3424627) (lf 3288703019) (lf 3288703019)) (lf 141300197744801) (lf 123710025195727)) (node (node (lf 88520954929301) (lf 141304224719069) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691405347) (lf 12483354682) (lf 3691405347) (lf 3691405347)) (lf 15638143185) (lf 1876069)) (node (node (lf 6375596059) (lf 3178765) (lf 6375596059) (lf 6375596059)) (node (lf 35737953542169) (lf 105565196386356) (lf 35737953542169) (lf 35737953542169)) (lf 16040714439) (lf 16175145189)) (node (node (lf 15369412773) (lf 3522881) (lf 15369412773) (lf 15369412773)) (node (lf 139100905971885) (lf 138553766936676) (lf 139100905971885) (lf 139100905971885)) (lf 6510288921) (lf 69826572574823))))) (node (node (node (node (node (lf 286727) (lf 61030076833839) (lf 286727) (lf 286727)) (node (lf 10846928735012479320070) (lf 3293509) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9298023808194401632412) (lf 139653412798566) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 15101272217)) (node (node (lf 270353) (lf 679987) (lf 270353) (lf 270353)) (node (lf 4094042157) (lf 3449251) (lf 4094042157) (lf 4094042157)) (lf 141300197630113) (lf 140202699612367)) (node (node (lf 119307280507017) (lf 139104664527069) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550840499) (lf 14630469639) (lf 12550840499) (lf 12550840499)) (lf 1044949476048404616) (lf 13134568226422340206660)) (node (node (lf 10805829783) (lf 3326221) (lf 10805829783) (lf 10805829783)) (node (lf 12416639157) (lf 126455917625396) (lf 12416639157) (lf 12416639157)) (lf 62128917192781) (lf 59930565173291))) (node (node (node (lf 172037) (lf 131407411994831) (lf 172037) (lf 172037)) (node (lf 15637733541) (lf 3473751) (lf 15637733541) (lf 15637733541)) (lf 69823216672815) (lf 999920078253867210)) (node (node (lf 12013707411) (lf 2007269) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 3539327) (lf 1433647) (lf 1433647)) (lf 14161600707) (lf 12986944728738600452128)) (node (node (lf 50031738707987) (lf 141304358953183) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363446580124630417428) (lf 10200743953) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 120410416439491) (lf 9003074085041039229092)) (node (node (lf 123705863954589) (lf 3277083) (lf 123705863954589) (lf 123705863954589)) (node (lf 94905178115550791936065562) (lf 105565599039546) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 5839151123) (lf 1071986469458690250))) (node (node (node (lf 368657) (lf 13577312605488510992464) (lf 368657) (lf 368657)) (node (lf 1044936280432230564) (lf 3514795) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 140200551833775) (lf 123709890977949)) (node (node (lf 10537312403) (lf 16577781943) (lf 10537312403) (lf 10537312403)) (node (lf 12819226795) (lf 704517) (lf 12819226795) (lf 12819226795)) (lf 15369609413) (lf 141302345441441)) (node (node (lf 1286173) (lf 141304359002305) (lf 1286173) (lf 1286173)) (node (lf 1499191) (lf 15301640209) (lf 1499191) (lf 1499191)) (lf 7315628109) (lf 135805726957799)) (node (node (lf 6644080675) (lf 3309867) (lf 6644080675) (lf 6644080675)) (node (lf 1548349) (lf 131954281152576) (lf 1548349) (lf 1548349)) (lf 14564237461) (lf 68726792429613))) (node (node (node (lf 385041) (lf 132507057660081) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 3342701) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238779568176) (lf 69825498701915)) (node (node (lf 100615985488019) (lf 8255266907) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953460909) (lf 17046683653) (lf 12953460909) (lf 12953460909)) (lf 15638077639) (lf 7181459491)) (node (node (lf 12684861589) (lf 3219847) (lf 12684861589) (lf 12684861589)) (node (lf 9076653869361651925142) (lf 10201251864) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 5302214727) (lf 62129454243941)) (node (node (lf 55528894341157) (lf 3522871) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472891) (lf 138553095848026) (lf 139101174472891) (lf 139101174472891)) (lf 48934106488855) (lf 139104127590605)))) (node (node (node (node (lf 9518817198302440767492) (lf 69826438291503) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503515811) (lf 3227975) (lf 15503515811) (lf 15503515811)) (node (lf 35738356244535) (lf 138554572243056) (lf 35738356244535) (lf 35738356244535)) (lf 52232909905947)) (node (node (lf 1319057) (lf 2007251) (lf 1319057) (lf 1319057)) (node (lf 7315365933) (lf 3391869) (lf 7315365933) (lf 7315365933)) (lf 9445602264933595480224) (lf 1144037465621479582)) (node (node (lf 101715094446217) (lf 1153060609204256956) (lf 101715094446217) (lf 101715094446217)) (node (lf 12282388643) (lf 15301640199) (lf 12282388643) (lf 12282388643)) (lf 1663051) (lf 13134568226422339960868)) (node (node (lf 12819095707) (lf 3260687) (lf 12819095707) (lf 12819095707)) (node (lf 12416639129) (lf 139650057355316) (lf 12416639129) (lf 12416639129)) (lf 132505178595533) (lf 109412288176133265261412394))) (node (node (node (lf 1220741) (lf 140203773452495) (lf 1220741) (lf 1220741)) (node (lf 12416508041) (lf 3391835) (lf 12416508041) (lf 12416508041)) (lf 106115691405471) (lf 999919527894007962)) (node (node (lf 14161207443) (lf 1040503) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 139269) (lf 7449485359) (lf 7449485359)) (lf 1613893) (lf 123710025212113)) (node (node (lf 120407194837147) (lf 141304358756543) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973740181) (lf 12214255633) (lf 101716973740181) (lf 101716973740181)) (lf 981897982156300482) (lf 9003074085041038983332)) (node (node (lf 106113677893785) (lf 3277089) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399648939) (lf 125356808634426) (lf 103916399648939) (lf 103916399648939)) (lf 1728707) (lf 1071985919098699946))) (node (node (node (lf 9887797121271134814212) (lf 132507192107241) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1044936280432214152) (lf 3457381) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 9371810785588751548574) (lf 139103053766861)) (node (node (lf 12147957909) (lf 7919698008) (lf 12147957909) (lf 12147957909)) (node (lf 16040583343) (lf 15033171973) (lf 16040583343) (lf 16040583343)) (lf 12027664488512300269574) (lf 9445746397716005126304)) (node (node (lf 2214830101) (lf 141304224686305) (lf 2214830101) (lf 2214830101)) (node (lf 93696104730989123407855638) (lf 15704342545) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906480331) (lf 131407143526567)) (node (node (lf 11208532131) (lf 3309873) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860085) (lf 15033172054) (lf 68723570860085) (lf 68723570860085)) (lf 16443482261) (lf 132507057873101))) (node (node (node (lf 385055) (lf 8892402629997261095088) (lf 385055) (lf 385055)) (node (lf 129205167022243) (lf 3375473) (lf 129205167022243) (lf 129205167022243)) (lf 11806208974138999439392) (lf 69825364451415)) (node (node (lf 819742003734659206) (lf 68726792364093) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8855301943827497320592) (lf 10200743943) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15637995657) (lf 15369789603)) (node (node (lf 1302559) (lf 3326211) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 126454038577176) (lf 1515577) (lf 1515577)) (lf 14027448519) (lf 1621357445551800420)) (node (node (lf 12148056227) (lf 3522875) (lf 12148056227) (lf 12148056227)) (node (lf 139100906021037) (lf 128657893703776) (lf 139100906021037) (lf 139100906021037)) (lf 103367511405016791359471638) (lf 8855504637150434525356)))) (node (node (node (node (lf 1204359) (lf 132507192090831) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 3293515) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956087) (lf 122610379350227)) (node (node (lf 1543675923) (lf 2023603) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 3506557) (lf 15906218155) (lf 15906218155)) (lf 4765294659) (lf 53332690051161)) (node (node (lf 7969714099905612644488) (lf 2089087) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 6863008549520194945170) (lf 15704342535) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 58829979607107) (lf 130307497681061)) (node (node (lf 14966841503) (lf 3227925) (lf 14966841503) (lf 14966841503)) (node (lf 12953526425) (lf 119858981978166) (lf 12953526425) (lf 12953526425)) (lf 15101206733) (lf 131407546245291))) (node (node (node (lf 319495) (lf 8855513644349823500462) (lf 319495) (lf 319495)) (node (lf 11879620745) (lf 3342685) (lf 11879620745) (lf 11879620745)) (lf 140200686117047) (lf 68725718605901)) (node (node (lf 1220629) (lf 8523800679) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 10201636888) (lf 4228243495) (lf 4228243495)) (lf 1614019) (lf 123710025179297)) (node (node (lf 102815008776339) (lf 140203773386943) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447573) (lf 12885426193) (lf 103916265447573) (lf 103916265447573)) (lf 1679437) (lf 57731273252903)) (node (node (lf 7084274890716363292816) (lf 3309861) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105015911211163) (lf 138550948364346) (lf 105015911211163) (lf 105015911211163)) (lf 14832836819) (lf 68726792478821))) (node (node (node (lf 1286277) (lf 141303419363561) (lf 1286277) (lf 1286277)) (node (lf 58827831861283) (lf 3424615) (lf 58827831861283) (lf 58827831861283)) (lf 1581121) (lf 15101304989)) (node (node (lf 47830836387863) (lf 6980042808) (lf 47830836387863) (lf 47830836387863)) (node (lf 11216124826914795126800) (lf 15435874309) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15503843527) (lf 6913040483)) (node (node (lf 6241624093) (lf 1157564759124345056) (lf 6241624093) (lf 6241624093)) (node (lf 105015777091763) (lf 16912449553) (lf 105015777091763) (lf 105015777091763)) (lf 14832738501) (lf 135805189808295)) (node (node (lf 11476983971) (lf 3424565) (lf 11476983971) (lf 11476983971)) (node (lf 68723839311925) (lf 16107044950) (lf 68723839311925) (lf 68723839311925)) (lf 1098999269854691476) (lf 130307900350637))) (node (node (node (lf 1695889) (lf 1007735) (lf 1695889) (lf 1695889)) (node (lf 1053944578930204834) (lf 3482023) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115691389089) (lf 69825364418639)) (node (node (lf 48930482233367) (lf 14020088513050138345532) (lf 48930482233367) (lf 48930482233367)) (node (lf 3557187619) (lf 12214255623) (lf 3557187619) (lf 3557187619)) (lf 15638143173) (lf 15772442819)) (node (node (lf 6375612447) (lf 3482023) (lf 6375612447) (lf 6375612447)) (node (lf 35737953558553) (lf 139648178307096) (lf 35737953558553) (lf 35737953558553)) (lf 14966972619) (lf 16175145191)) (node (node (lf 125906229436579) (lf 3375425) (lf 125906229436579) (lf 125906229436579)) (node (lf 139101174472885) (lf 126459138850916) (lf 139101174472885) (lf 139101174472885)) (lf 6510288983) (lf 1957999)))) (node (node (node (node (lf 1597587) (lf 132507192058031) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 3342673) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 34638576148511) (lf 121510733373595)) (node (node (lf 5570224147) (lf 1108019663920054450) (lf 5570224147) (lf 5570224147)) (node (lf 12684992677) (lf 3408255) (lf 12684992677) (lf 12684992677)) (lf 13356277955) (lf 53332555800657)) (node (node (lf 7969822190145161560200) (lf 14093884496544902398014) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661834789) (lf 16912449543) (lf 33538661834789) (lf 33538661834789)) (lf 129206509478091) (lf 134706081079493)) (node (node (lf 35736342732825) (lf 3375385) (lf 35736342732825) (lf 35736342732825)) (node (lf 34638576115739) (lf 128655075131446) (lf 34638576115739) (lf 34638576115739)) (lf 8855446076609906966672) (lf 131407411962059))) (node (node (node (lf 1368199) (lf 1974385) (lf 1368199) (lf 1368199)) (node (lf 15637717129) (lf 3408225) (lf 15637717129) (lf 15637717129)) (lf 105015911309471) (lf 12839366271999406604316)) (node (node (lf 86321931657363) (lf 7986798647) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 12482723845) (lf 11879702695) (lf 11879702695)) (lf 15369543875) (lf 141302345474265)) (node (node (lf 837756402579759250) (lf 1153061708313116862) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9002857885867424759956) (lf 14630469649) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 5436448837) (lf 108203214782563847118569510)) (node (node (lf 8265006124671490523280) (lf 3309863) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 855787295844221082) (lf 123158187999296) (lf 855787295844221082) (lf 855787295844221082)) (lf 14832836805) (lf 68727060930661))) (node (node (node (lf 1679517) (lf 132507191877809) (lf 1679517) (lf 1679517)) (node (lf 102816082665643) (lf 3359083) (lf 102816082665643) (lf 102816082665643)) (lf 35738356228129) (lf 16980353181)) (node (node (lf 84023517438318590189256710) (lf 8389615675) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030849709) (lf 16107044869) (lf 132503030849709) (lf 132503030849709)) (lf 14564253893) (lf 7181492323)) (node (node (lf 14832345243) (lf 1157563658807279808) (lf 14832345243) (lf 14832345243)) (node (lf 135802505322647) (lf 98966247473176) (lf 135802505322647) (lf 135802505322647)) (lf 1695823) (lf 9076843046387410583718)) (node (node (lf 15235113123) (lf 3408183) (lf 15235113123) (lf 15235113123)) (node (lf 68723570810909) (lf 125358956118106) (lf 68723570810909) (lf 68723570810909)) (lf 52232775721043) (lf 132507057823949))) (node (node (node (lf 1433759) (lf 1007699) (lf 1433759) (lf 1433759)) (node (lf 3020251173) (lf 3473779) (lf 3020251173) (lf 3020251173)) (lf 141300197728441) (lf 140202833862875)) (node (node (lf 101715094462613) (lf 141304224719037) (lf 101715094462613) (lf 101715094462613)) (node (lf 3691405331) (lf 12885426183) (lf 3691405331) (lf 3691405331)) (lf 14564335753) (lf 59930430972003)) (node (node (lf 6375596055) (lf 3195149) (lf 6375596055) (lf 6375596055)) (node (lf 4362543157) (lf 12080300084) (lf 4362543157) (lf 4362543157)) (lf 16040845519) (lf 16175145189)) (node (node (lf 125906229502117) (lf 3547567) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100905971869) (lf 139653278580836) (lf 139100905971869) (lf 139100905971869)) (lf 1549291054346977304) (lf 62129856897071))))) (node (node (node (node (node (lf 286739) (lf 69826438324303) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 3342661) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9298010295745849426076) (lf 131957099724906) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1794139)) (node (node (lf 401425) (lf 13651140118577370775602) (lf 401425) (lf 401425)) (node (lf 7315267629) (lf 3187075) (lf 7315267629) (lf 7315267629)) (lf 7121298999747529801888) (lf 140202699612319)) (node (node (lf 119309428007063) (lf 139104664527037) (lf 119309428007063) (lf 119309428007063)) (node (lf 12148170915) (lf 14630838362) (lf 12148170915) (lf 12148170915)) (lf 1044953874094915720) (lf 13134568226422340206628)) (node (node (lf 12819112095) (lf 3162383) (lf 12819112095) (lf 12819112095)) (node (lf 101717107974297) (lf 128654940913716) (lf 101717107974297) (lf 101717107974297)) (lf 12396644407632502292496) (lf 109412288176133265261609034))) (node (node (node (lf 303109) (lf 131407411994799) (lf 303109) (lf 303109)) (node (lf 12416589991) (lf 3490135) (lf 12416589991) (lf 12416589991)) (lf 96111964126363120197550110) (lf 999920078253867162)) (node (node (lf 14161191059) (lf 16443547829) (lf 14161191059) (lf 14161191059)) (node (lf 3288719403) (lf 57349) (lf 3288719403) (lf 3288719403)) (lf 15235342531) (lf 12986944728738332016672)) (node (node (lf 10404368998033204142098) (lf 141304358953151) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464594523139899412) (lf 10201735192) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129206509461699) (lf 8707908163813707907236)) (node (node (lf 106113677910169) (lf 3522847) (lf 106113677910169) (lf 106113677910169)) (node (lf 94905178124557991190806554) (lf 12482953274) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 6107586627) (lf 1071986469458690218))) (node (node (node (lf 630801) (lf 13577312605488510992432) (lf 630801) (lf 630801)) (node (lf 1044931881714614408) (lf 3375461) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 140200551833759) (lf 14832853197)) (node (node (lf 12147925139) (lf 139654554501302) (lf 12147925139) (lf 12147925139)) (node (lf 16040452267) (lf 1089622) (lf 16040452267) (lf 16040452267)) (lf 1630279) (lf 9445746397716005191888)) (node (node (lf 2214830107) (lf 141304358904033) (lf 2214830107) (lf 2214830107)) (node (lf 34638441930791) (lf 15302008932) (lf 34638441930791) (lf 34638441930791)) (lf 14027432139) (lf 131407277777095)) (node (node (lf 2886000675) (lf 3178801) (lf 2886000675) (lf 2886000675)) (node (lf 35738222026805) (lf 138551351017536) (lf 35738222026805) (lf 35738222026805)) (lf 16443449493) (lf 110016382146554406048989228))) (node (node (node (lf 647185) (lf 141303419117745) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 3285391) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238779568160) (lf 53332690034719)) (node (node (lf 711652314142883974) (lf 8255266875) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16174686381) (lf 17046741118) (lf 16174686381) (lf 16174686381)) (lf 14027382921) (lf 15504023779)) (node (node (lf 14832345237) (lf 3227907) (lf 14832345237) (lf 14832345237)) (node (lf 9076626847213796245654) (lf 119856968712216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6375989319) (lf 7047274597)) (node (node (lf 10773132750418740527108) (lf 3359035) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 103916399665325) (lf 139652607492186) (lf 103916399665325) (lf 103916399665325)) (lf 47834326425623) (lf 139104127590573)))) (node (node (node (node (lf 1204357) (lf 110620845065368920025317422) (lf 1204357) (lf 1204357)) (node (lf 12282355879) (lf 3342663) (lf 12282355879) (lf 12282355879)) (node (lf 35738356244511) (lf 139654083887216) (lf 35738356244511) (lf 35738356244511)) (lf 104576584825608357357961290)) (node (node (lf 1450129) (lf 2007219) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 3416479) (lf 11879686315) (lf 11879686315)) (lf 9445602264933327044768) (lf 1144037465621381278)) (node (node (lf 119309428007061) (lf 1153060609204125884) (lf 119309428007061) (lf 119309428007061)) (node (lf 12282388627) (lf 15301927012) (lf 12282388627) (lf 12282388627)) (lf 50033081294923) (lf 130307766132963)) (node (node (lf 14966579355) (lf 3293455) (lf 14966579355) (lf 14966579355)) (node (lf 12953526453) (lf 102266795671606) (lf 12953526453) (lf 12953526453)) (lf 15101206735) (lf 109412288167125515646877738))) (node (node (node (lf 1351813) (lf 140203773452463) (lf 1351813) (lf 1351813)) (node (lf 15637880999) (lf 3440987) (lf 15637880999) (lf 15637880999)) (lf 140200686117051) (lf 1810525)) (node (node (lf 12013756563) (lf 974951) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 1089553) (lf 3154468903) (lf 3154468903)) (lf 55530505150531) (lf 141302345490653)) (node (node (lf 102814874558611) (lf 140204310388959) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996995749) (lf 12215001142) (lf 103915996995749) (lf 103915996995749)) (lf 1053955576194228418) (lf 1892455)) (node (node (lf 123705863938201) (lf 3178789) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399648923) (lf 126456320278586) (lf 103916399648923) (lf 103916399648923)) (lf 1728659) (lf 1941613))) (node (node (node (lf 1286289) (lf 141303419363565) (lf 1286289) (lf 1286289)) (node (lf 1400875) (lf 3539301) (lf 1400875) (lf 1400875)) (lf 9371810785588751483038) (lf 139103053766813)) (node (node (lf 12147990677) (lf 7919697976) (lf 12147990677) (lf 12147990677)) (node (lf 8781505959783715651750) (lf 15033475168) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12027736546106338197510) (lf 9445746397715736690848)) (node (node (lf 4093911069) (lf 141304224686273) (lf 4093911069) (lf 4093911069)) (node (lf 93696104703966975552176150) (lf 15704662122) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 14027432133) (lf 135805726941383)) (node (node (lf 11476967587) (lf 3326257) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860077) (lf 15301640278) (lf 68723570860077) (lf 68723570860077)) (lf 16443285653) (lf 132507057873069))) (node (node (node (lf 9961593105864873607174) (lf 9445818464107209818288) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 837765199746654370) (lf 3408241) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421881) (lf 52232909938719)) (node (node (lf 1253401) (lf 1711436586065690716) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 10201653272) (lf 1466419) (lf 1466419)) (lf 14564335813) (lf 15772475619)) (node (node (lf 2214846491) (lf 3350935) (lf 2214846491) (lf 2214846491)) (node (lf 35737953558581) (lf 128653061865496) (lf 35737953558581) (lf 35737953558581)) (lf 14966989007) (lf 132506789404901)) (node (node (lf 15369281699) (lf 3277119) (lf 15369281699) (lf 15369281699)) (node (lf 139100906021021) (lf 131956428636256) (lf 139100906021021) (lf 139100906021021)) (lf 103367511432038939215052822) (lf 9298240007368015970476)))) (node (node (node (node (lf 1335431) (lf 132507192090799) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 3342667) (lf 127005338427555) (lf 127005338427555)) (lf 69823350956079) (lf 122610379350219)) (node (node (lf 1812111379) (lf 1859795) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 3539325) (lf 11879686309) (lf 11879686309)) (lf 5033730115) (lf 53332690051153)) (node (node (lf 7969822190145161576596) (lf 69826438225983) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1482805) (lf 15704580202) (lf 1482805) (lf 1482805)) (lf 12175256455500821782594) (lf 125909316706469)) (node (node (lf 8191210140627843104918) (lf 3277077) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864792845495992472) (lf 123157516910646) (lf 864792845495992472) (lf 864792845495992472)) (lf 16174948557) (lf 130307900334283))) (node (node (node (lf 581639) (lf 9372026984762365821102) (lf 581639) (lf 581639)) (node (lf 15637815461) (lf 3318163) (lf 15637815461) (lf 15637815461)) (lf 140200686117039) (lf 68725718605853)) (node (node (lf 29138736029715) (lf 8523800663) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468967) (lf 12080021509) (lf 7449468967) (lf 7449468967)) (lf 15369543875) (lf 141302345490641)) (node (node (lf 120407194820755) (lf 1153061708850118878) (lf 120407194820755) (lf 120407194820755)) (node (lf 103915996881045) (lf 12886089792) (lf 103915996881045) (lf 103915996881045)) (lf 5167996997) (lf 108203214782563847118798918)) (node (node (lf 8264866511433774596240) (lf 3162407) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 102816351084699) (lf 139650460008506) (lf 102816351084699) (lf 102816351084699)) (lf 14832787653) (lf 59930565189677))) (node (node (node (lf 1417349) (lf 132507192074449) (lf 1417349) (lf 1417349)) (node (lf 10994520702001000833058) (lf 3457383) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738356260921) (lf 139103322218701)) (node (node (lf 47832447000599) (lf 8523849851) (lf 47832447000599) (lf 47832447000599)) (node (lf 11216124835161333661712) (lf 15436128358) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 127007486173379) (lf 7181475939)) (node (node (lf 10805813403) (lf 1157564759124345024) (lf 10805813403) (lf 10805813403)) (node (lf 105015777091735) (lf 16912621692) (lf 105015777091735) (lf 105015777091735)) (lf 15906480325) (lf 9076870068535266394310)) (node (node (lf 12013854883) (lf 3473717) (lf 12013854883) (lf 12013854883)) (node (lf 68723839311917) (lf 16912449622) (lf 68723839311917) (lf 68723839311917)) (lf 1098997070428668052) (lf 139104127639757))) (node (node (node (lf 1302663) (lf 974947) (lf 1302663) (lf 1302663)) (node (lf 1053944579064422562) (lf 3359091) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197744825) (lf 69825364418591)) (node (node (lf 48930482233365) (lf 1711436585126035516) (lf 48930482233365) (lf 48930482233365)) (node (lf 3557187603) (lf 12214919222) (lf 3557187603) (lf 3557187603)) (lf 14564237449) (lf 15772442787)) (node (node (lf 2080595991) (lf 3547567) (lf 2080595991) (lf 2080595991)) (node (lf 4362543159) (lf 100067638165556) (lf 4362543159) (lf 4362543159)) (lf 16040714443) (lf 16175145191)) (node (node (lf 12148121765) (lf 3408193) (lf 12148121765) (lf 12148121765)) (node (lf 139101174472877) (lf 128658162139236) (lf 139101174472877) (lf 139101174472877)) (lf 53332287348761) (lf 62129856929895)))) (node (node (node (node (lf 1597603) (lf 140203907735759) (lf 1597603) (lf 1597603)) (node (lf 11879637157) (lf 3359063) (lf 11879637157) (lf 11879637157)) (lf 69823216705591) (lf 122610245066955)) (node (node (lf 5570256915) (lf 16980549861) (lf 5570256915) (lf 5570256915)) (node (lf 15906218149) (lf 3441023) (lf 15906218149) (lf 15906218149)) (lf 13624713411) (lf 53332555800609)) (node (node (lf 1269787) (lf 14093884496544365527102) (lf 1269787) (lf 1269787)) (node (lf 33538930286629) (lf 16912539772) (lf 33538930286629) (lf 33538930286629)) (lf 120410282221763) (lf 130307497435301)) (node (node (lf 53330676293657) (lf 3162395) (lf 53330676293657) (lf 53330676293657)) (node (lf 32439015923739) (lf 131953610063926) (lf 32439015923739) (lf 32439015923739)) (lf 1728595) (lf 131407411962027))) (node (node (node (lf 1630343) (lf 62129856946281) (lf 1630343) (lf 1630343)) (node (lf 12416589961) (lf 3440993) (lf 12416589961) (lf 12416589961)) (lf 140200551866551) (lf 15101305051)) (node (node (lf 99516071190675) (lf 7986667575) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 12483338298) (lf 12819243183) (lf 12819243183)) (lf 1679557) (lf 141302345474257)) (node (node (lf 981871590655615122) (lf 1148553160883421374) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9002839869819446395028) (lf 14630920282) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6241787981) (lf 108203214782563297027211302)) (node (node (lf 1335331) (lf 3162411) (lf 1335331) (lf 1335331)) (node (lf 855787295844155546) (lf 125357211287616) (lf 855787295844155546) (lf 855787295844155546)) (lf 16443482329) (lf 62129722662989))) (node (node (node (lf 1679533) (lf 141303419347177) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 3391851) (lf 129204361732267) (lf 129204361732267)) (lf 35738222010417) (lf 9298167940976811278492)) (node (node (lf 87421443301523) (lf 8523833451) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953460911) (lf 16107217008) (lf 12953460911) (lf 12953460911)) (lf 15637995717) (lf 6913024067)) (node (node (lf 10805813397) (lf 3162371) (lf 10805813397) (lf 10805813397)) (node (lf 135801968320663) (lf 100065759117336) (lf 135801968320663) (lf 135801968320663)) (lf 5436465227) (lf 9076870068535266164902)) (node (node (lf 8338730055520019054755) (lf 3424567) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115557187765) (lf 126458467762266) (lf 106115557187765) (lf 106115557187765)) (lf 48934106587207) (lf 132507057823917))) (node (node (node (lf 1695903) (lf 1007667) (lf 1695903) (lf 1695903)) (node (lf 4094009387) (lf 3506547) (lf 4094009387) (lf 4094009387)) (lf 141300197728433) (lf 123710025195679)) (node (node (lf 119307280507029) (lf 141304224653533) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959840803) (lf 12886007872) (lf 3959840803) (lf 3959840803)) (lf 15638143113) (lf 57731139264549)) (node (node (lf 6375858207) (lf 3244301) (lf 6375858207) (lf 6375858207)) (node (lf 3825639449) (lf 119858847760436) (lf 3825639449) (lf 3825639449)) (lf 8781650092566125297862) (lf 1908965)) (node (node (lf 8412526040113556504708) (lf 3178821) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7084401006900703232156) (lf 128658296356966) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1843417) (lf 69826572574799))))))
set_option maxRecDepth 524288 in
private def p2438093 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2c5f48bef196624b421f842f121e2e5c5de88a319622e02659cc7704ca09b41358c9117b6236c5f88c9911c22fcc6548caf0f4a1f2c5f787d117d221d41de8c9d06160c144a28b9717022ef4658c36f187132be3ca893512520ef4447890c9953222c44c8799121a24b41de49058f4a23fc4828c9d076624cc44e4c9d877a225449c4c9196862c2c567862b194a2fcc46b8bf11922193c0304c9998ee09ac1368b4316162b3c1d88c9d17e632645f888db17b632243168ca58d0e1a140414c99993a2fcc63b83a9075a099443a8b43159e0fbc1f283eb193601845de8b81194a32a45f78c99113e32145f44cad86fa233a64ccca917de3264655c8c10dde2272654c941102624e4653c8910f49329644688970f4a204c5f78c311947196c4854c31979a224c6184c9d98ee0ec4136826516862c2c56788d711c22fc45ed83ef00c23246326862b191316cc2d8802098ef2d0c5678c771912225c44c83c1192232745f988d711c22fc45ed83ef07da18ac64fc64d00c132766488c77191222641e083c3112e2d0c5858acf088611044c480830f52326c5f888db17b61a143164c9198ee322444c83c107862d0c5858acf191a2fcc2218441010614742948c90991331dc5a18b0b159e32245f98c9d13121eb465183c1077e0c441898c9f0041328e5858b4319122fcc64e89890f5a1e9c63b8acf193632545f888db17b614a40418441191e0f0a64ecc8917e631dc5a18b0b159e110c1df83c311360c441898021192a1eac64d8bf111b62f6c343862c99370fbc6374c9596862b3c295852119232f6c46d8bf107de0fb40304c8998ee2d0c5858acf11ae23845f88bdb191214ac64683c1191f0c441898020991b235c5f883ef191d32263d58c6f07de193c1e0889b0c5531de5a18b0b159e31dc0ad8c89027204ec6408c8b13122fcc46b8c8f17e231bc6464c8b8f4e1eb4150854d00c1322663b815b16862b3c5ed8c9111b6322263bcb43159e322c09d8313025e2f6c1dd88e111b6326c5f98bf1085e31bc5de87a7111622444868bcd128231da645cb4316162b3c6408c95027204cc645802106220eec64d87a70f5a31bc2948bf10106235c64e4c95959e2c2c640887517b6238446d8bf317e2325401083110776326c21f842f0f4e2e5c5de87cb0fa20ddc6514c95992a04fc0ae8bdb11b62fc45678b0b190232941dd8c9b193e1eb2652c875111e0c2c1828913172e2e043e587d106e6328e5f78c3917d132565ed88db17e223845f98acf1616320443a8b430256110c63783bb0f4e0c2c182881310462e5c5c08bef17d60dcc64a4c8b96862c2c56781390266320c2958c6f0f5a2fc446b8c8a99430b240ef4c9f96862c2c295852717b6020c4708c9d88822fca64dc18d16862c2c56782cd010620a42bb8bf3191a235c4708bf117b604cc6374c9197b6236c5f888e117e632345a18b0b159e056c1f283ed07d62ef40308b810a42152c28e8c91026a008437b87a71026208c5f78c9997d6325e43a837d192b1da44674c9383c2077a648cbdb11b62fc44708bf310ea2d0c585808310561e9c44586e912162fa44a08c8517dd323e5a18acf11ae23845f88bdb07da148c0304c8d96862c2c56787ab0f521bd437b8021027604d45ed88e119172fcc4c4c82b1052020a4bec98912cb01344b2897c991331bc5f84c878fee1ce2642c37d1871257e4af800c99071bd429587aa99031bd437b802098ff0034026895f150e25ea63eca9b13b531ee3b5870698f30ddc61c4c7798622fba63ac76b1199310e46f8bf310ea1e0c2d58c571142243c4a28941177a2fbc63a8625124a310a63ac8a1121e25045f78b430b5604cc567854d00c214bc3f3849f17d21744639c76b18e317cc4664c578b5621d45a18b0b159e31c429485750a4a146c5f6862711b2237c4738bf117e62eac450813b02660084030831104c20fb41dd890f122610fc4a087e7053e2e5c5f78be918ae30e2638c5ab16862b3c31586250d0a15f45f988e311be235c5d58bed17e204cc6378c6b07621ea2637c7d90fae0182636c5290d0a1892635c8a1122531a618283df0779319e44c8895187d319645c841f1235318e3de8c6187aa23c2623c889188d317e45d873698bb22344458c5b89a2316629284aa98af0db41b9833b17013156006806f12c62a244c44c53931201ba628c377119d313e4b98a90989b128424f87a4989722cc46688d10ed20ddc5e24c49871a046a623c94312822fbc622c945177a310e6188bcc98831da445788ce987f084c3ae4c398ed6233a618cb0b159e22c4618888d112e30e42d685af0042233c3b58be903de30f63b18c3b89861ca261ccb0b159e0db41c0837d16d22e0444d888d0b5a16bc0668021186f07b419f4c31916230dc1b6837707020df45cb8b6917020c0c451889d1862233445185f3019a1754481833c986f22c44508c350ec61dac6188be911a2308426188ff0e4530d645888ce986703342eb4c318ed21dac5f586e717d130b66168bc118562f12616cc2d173e30be1bb88d0985b23441bb8b9b18571da44664c2983f61ca2613cb850ed22e22611cc23183530961be8b90984707ec60e4c218be6307e26185d0983b0db419d8c1b98322e441be8b7698330dcc1bb8b7a982f305c5fa876917f1305e3b3876b180130565e785f517d1304e09e800f00c1) (ReplayFast.packedGroup 6 0x2462690c2eb091d347e1f583bc9a3b0c2c1b24d1b866e1caa68cc4c500c1345e1e488f29a2b20644354d138a5218b2688c4b90ba1343e3f380609a1b206449c4a8d951e2a324b8c971151a23ca685cce513a134262178c689a0f199448e4d0586060e0c1b24d038b361b3a680c1fb114e0cea67fc76711a533f645988d099f70bac2484cf990ea234267bc5ab19e533d6295862c99e718fc31349d992ee2762678c2eb049533be1fb806099db22bc4694ceb86060e141b34ce992ea275a673c6530ba1339654d8a9899c718c44794ce18daa1c2266fc8b111a126ee54189ba93cf25e44f34cdd928a242a66dc4c30a1533663e8890c99af288c5428a9e941b2a0c5064cd58dce1dc43ae4cd3903221c2668c8a3128a0fd44864ccf85e60f341904ccd95362942665c55500c1332636a8706998f031c2ea4cc5898a17141a083f319870fc40304cbf8a9632fa660c2a704ad32de5088a8713fd32be39487250aae1f7c0304c438af6310a652c82f0af6020a64cc26d0f59325e36b87b10f11325640887ac98af22b448d4c478dae1ed43c34c459516297654d8a5c98870b340414c318de6008247ec54d052a01821dbc3b717da239446c88df17b62fc45f98c9518ae23f46228c911862310c6574c31876e2fb446c8bf111be2fcc47e8c57192a3114648894117de25145de88e517b630c43134c4591fa315c64a83b717da237c5f988d917e223945ed8b4316162b3c1f783ed00c2311431386291126146c64c893e988b0edc5f688d917e20f945de88fd18ae237c5f983ab127e24f44608941192d23f61db8bed11ca2f6c47e813311be2fcc5858b43194a110462b8c9511b22fc45678c47196e0fb40308c4507ca24e44858bbd11821f8464bcbeb192e2fba622c3b717da23645f888df188a2fca65bc3b717da23945ed88fd192a23645f88c431225311e1db8bed11ca2f6c46f8bf316162d0c652844118ae23645f88889188e24e247ec3b717da237c5f98b0b168623945ed8ca50882315c46c8bf1196e2224447893911fa0ef265bc3b717da23645f888df17e62b3c5a188e517b6325462b8b0b194a110465b8c4592822fbc4928c4499731fdc5f54cb7993a24e448583ef07da224c0308cb58a9a18aa62bc3b717da23645f88c9511be2fcc62b8929126a2c2c5a188e517b632941638cb507ca2ef44108bef105e325c5f54cb5921e223c1dd4c57992a0edc5f688df17e623645f888e517b62d0c5858c57125632642bb86250c5222341d5890e98af32541db8bed11ca2f6c62b8cb4992f0edc5f688d917e20fac64b8b80996b32541db8bed11be2fcc46c8bf111ca2f6c5a18acf197232d41f78061196e222444989230c4a32fe2a6890a997b226c1d78626996f0edc5f688df17e623645f8893b128a2ef465a894117de32544728bdb196e32ee2d58626996f0edc5f688d917e20fac5c0837d11be2fcc4728bdb16862c2c09c8083105e31045f54cb5876e2fb44728bdb16862c2c65a83bb077a0b1c65b4cb9876e2fb446c8bf111ca2f6c5a18b0b07da32d41dd83bd04ba32de09c8082996b32541db8bed11b22fc44728bdb111e226c4898c430c4d32ce12e83be9933110c2208082992b0edc5f688d917e223943248bda991b207c644c941126d295e53a8a5698ef078439543b799322fc41db8c7704ca2d0c5678c890a9619740304c8999322fc44508c8917e631dc1db87a30f3609ac136826516862c2c5678c6b121632541d683b107520f941f7802100c216bc28e8549113a020c2ec8925014203040de8196991332645f883b718ee09ac136826516862c2c56788e1191a2f6c29585290a463224010808300c204ec189864f195132be623891299330edc63b826b04da09945a18b0b159e235c46d8bf317b614ac2948523191200840418061193204ec189844302d20ef2654c3bd032a189a64cc3b718ee09ac1368b4316162b3c46b88db17e62f6c2958ca50042293609d8626931310b41de43b798ee09b45858acf076e16b42d7802092eb25d452648fb81ae0d321dbcc7704d609945a18b0b159e23ec1db8bf311ae23845f88bdb027204ec0998083190231bc03087a50c9a15f431243b791f631dc135826516862c2c56783b717e2236c5ed8139027604cc65289891902018431288f98ab21e921dbcc7711f60ed41db8c99195232bc47c8913121e32ac3cc87cb128a2fac44e8bef177a230c65948f9911223e449c4caf995231dc47d83b719321e7c3ca8caf188e2442654cca911f532be4868923113932a663b826516862b3c0ae89058cb6018247dcc9918ee2d0c58589050c5a2f6c47088db17e62fc46548caf196a222447d8936996b32bc5858b4318ee3264482862d17b623845f988db17e232a465a87d111fe1f2c49e8937087e10bc4608b97177a305c5e68377186932d66578c99120a18b45ed88e117e6236c5f887a5121a22443778945128224fc5f58bbd17de10fc659cb9719630ddc6204caf96162d0c63b8c99120a18b45ed88e117e6236c5f887951312204c411844317de2fac1de888f06160c144868b97170225145de836f188132a665483bd111e22544898795127d32a61d984431312324449388f912261e6444e48f9911623e43d24c91921e222449b4905993231dc135826d04ca21d46488bdb11c2236c5f98bf1195232bc48287a50fa2)) (q (ReplayFast.packedGroup 6 0x23c7454e9d8122022c4678e9b8ec6336a74ccccd15153a5e4228a9995323a5654d8a6c9d2720e43d24e9189862d1a747c0cd02393a366c988f29d1721cc43887af0fea23bc744cd9312313a1e2fd8b269d0b02440458e509d0731045a54e818d4623cc73fca8d147939f63fb86dd0e6d39ee2618c39168d39e617883209cef102c49c4e75818e0d02739cb4b0eea334a6ffc5fb1bfd39c625685d69cdf396c44e4e6d895a140a735c79f078539a6048808f10e223fc4364e2591be3892733c7af0e0939961a58e63953e277e54289de9cc32a7c52aca8514a9397e37787a49cbb289c52289e29cb7006c00e86f89cb328845478a7898632bac55886f11861395e046808b06da0e0408d8b269cab21c443988190fb62d2c3b38b469ca7131c2814e518ec6142a727c08d011601c457580e701da0e1c08e4e4d867a2caa725c071009e02c409f4e499162035c2f54e258ff22462711c5b3027903be0778603164d03be2f980ef1c4a388c5ad4e03811e022c1b683791c05389637d8e490ec61dac3b38e249c93023c04688cd11aa22cc1b68381165e2cdc21a84869c8f1dac46a4e4584321d82721c2190eb93906321890e9c531d8c2824e23811e022c4568e3311a223345a5838106f21d8c59b8de9165d387e297862c9c0f250448640ef969e17cc70387b516ae03bc19b83351c7e388a6fdc941121503be70380ef0df617cc028804f15622cac068837f003607fc46a8b4f0f622d4c3b187671c3e2d2c6fd8b369c0f38bc2f98e2916560dfc7034e29878a2d3c36b8337066a38fc3838a4b12e62a447148e2387ea2cdc1c08e2311a538fe047808b0ec609326fdce231bf538f637c889c9c772a944fdc46712ef25dc4fd4e3990061cda71bc669123138d617c834c989f313c5254e33915e38ca717c5f31c5d38ce3b388cc9bf737ec469836d06ee38cc5974dfb811e022c3b18dfa9c471bec45688af16b62d2c71a88d50ec61dac7114e3591662cbc4578b4b06da38ce047808b0426090a718c8030e7138be0f08b3b011e022c45888cd0ec638141264e2d8b46257a715c08d011601c457580cd067e044c184830301d938a65a78b571c4f23643da88f093b70c1c1848020933b276c54d899c9c4b2d2c711ce1b16a5388647382f9110d387e048808f0f5e1ed4439894f16ad387636b87b10ed61c124b1ca8912c525f64be806e9c370244047805300a2206466987f110d91e46178834c8a771e443c4853b0a2d386646f8803082a315a70bc7671c2d37de047808d06fa0dcc6fb8b369c2f17cc70ac8af1199384e1e3846699ff22bc67f4e1186fa0bcc1e383209c1f1ebc6644cd38122023c4a08cd29c1b1de43ab497b92f601326fac091011e1d8c3b58df49c170dcc67e4e0990da2d4a703ccdf167538161b68cde9c07092c1098b2e9c030df44684dff870223426fec40b077537ee126896186da23424afc96112bd37e66ad8b3a9bef37c45974df590e62d4a6f9c76b16a537c621a848e9bdf0f544794ce98e0a292c4b98a9111dd29a6037880f131e28dc534425184a20954308860f0242049428a851118fd2846674870688072a1c50844018806016c2004ca39142253c6f68cef0fc2328a6f6c8a1121e243432e8d569bd7235c4798a8b12f22a646324d598b3235626f4c3891bcf084c1254cef87f233ba6f2c2170eb9378e40e8de1842e1d626efc38906c537666ec8ddd8cae1f944854dd99a1e37626edc1b10cb21b2a6ecc90b121a19646774dd7997e14b26eac55900c219643f84dd3903a21c26e6c05100a602443f888729b97372c3f287e71b99374656b8ad31b9f1b9c3944dcd993e01841fc890e9b97242c48683f7193f193c64f4dc9903e16444384dc7886a24ea6e2c3951b8706cc08d4dc18c0a1b3a6dfc3f5067936f626a87569b7722cc4694db98eea1d626dbc8e1123934de0b185591a6d36d617584889b6712dc3944db186fa337a6d7c8e11b1d36b63b188cc9b571d8c4674da99166233a6d3c8190eb1369656c87b515a1368e4578da18ece233a6cfc29d00c136762f988d09b371b4c10087589b331bbc3ab4d9784020d9a6cac8ef1b2733945454d918cd2363e45c84151239363666b85e89b172a145114a1f9536287a6c4cccd148d27be0378427131a299c4f74d87819e07f403087e50cb6244a6c2c891111207ec6c1c77d0e4936062cd8cda9aff1ba444e4d7d86fe23426bdc8ad119935e645381fb0efa1ba43e487249aef0e3c6904cfb871e33ea6bac30507be0cea6b9c38f05d6121a51cc37919f9264651c896f80de25bc4c84d71879a0e8a6b7c8990f4d35b645a880b123135ae09d83c29ad31f740304d6787ea243a6b2c7671ac722b44674d6199ca291a6afcd5111e53386014802719c1357626187229ab722c44664d598fba21ca6abc7e11a6d355646184351a09354e1c08cde9aa3313c4ea4d4f8ff6353636a87369a971b5439d4d1d885234726a4c2130eb1351e185843f0779351633488b71239350e4fb846c9a8320b449b4d3f915a234269ecce5147534ee16480829a7327dc4e9ca8f13a529265478a489a6f1f8c0304d3590061cfa699c6511a6312fc2e84d2f93b62a6c4fa4d2d938e267e543899e9a5724742b4891a9a5322e44684d27860a0ef24d0ca891341349618583e50779348e18588c306ca11f41de47ff8ffe) (ReplayFast.packedGroup 6 0x17a42f885f901a604545934ecd8122023c3d787b510da20445a74c35986a2cea765c20d0eb13b261b688ce9d8f102c1b14e4f86fa393a762c76319b53b0e420877f19b53b064588b3a9d7f07ec5954cdb8122022c66d4a7394ea29ca727ce4f16553af63298ebb96863ae63a388cc9d6f25343674eb58dce07ec3b987289d37104448d4e9181ae0dd472484151d0f39741a64e838dae1c1a4c5c98b00dd21062ff8b3f009e014c32f86031081395646089369c97024404787631ca921064208b5b164e16f45a185f3011e02343178b3b0b42198c4588e4b1afa2a145958a3f0d46067c59b894507ea395e1c78490908316f431788ad1686199459385f3167616847258a85147e2a7c4204e4b8122022c51185e9098e323e6d685049083238433286a3033e2cdc3508d45081622b448c808f011a35f46478b2b165e0fd41bc848d11aa253c4208b52991f22dc047808d1a8a1a8c6be840b033e2cac59b83f50706121a640c9451b8d290e7198b4a92e7291452143af875e10fc597842f166e014c02789730cbe251c5a983771d362cea4b9c63f12e5308e46c87b311dd25ce5a183af087e2cbc2178e9092070ddc46887478bea2cea30dc01d0276387a1d7c3af1c0a014c027861b128225244a38b57166e2d0c32f85ab1206204c3a3893e92072cdc702862f169e236448183bb05de22541858305127e2cbc5958c191bde0f545488e5712e602d44ea8322920701cc028827103ba076c44e874791863a1c597461b875e18bc5a9861b1122225445588c3124623041dd83bd1696093c3b4874712062d3c3fb86dd184619245ab4c2391b21ecc4778979988a1e22481c61b11860ebc44a83bd112222ac49183bb16a623045a587690e8e1874047808d00a601443d288ff0fe6233c1b6848718451e7e0fd83408e8f01d4039807100a60144027813f00360074138852d0f4a23fc32f87f31296308c467461b875e3814039807100a2013c49f874707760ef430d813f1c96006c3cf889c8c37186c09d8c8111391d1e702893f16a60ebc03a807315d6014c0288ab11132226c1858c8f06220c141898b2f165622cc1b9890312863a0c3a3830516560c2c597837312f13a0e039807100a2013c7414903860a2cac1858b2f06e60c4c1888e05127e2d4c1d7807300e2014402789030c923a0e09f83bf12f209c2481c30516560c2c597837316a6014c027865f120625e64118e8292070c14595830b165e0dcc459831115d62ac4647889b11322d4c03a807300a601443a3c8350fde09c41df8c390c3a2d1c25e87230e8e12aa1d7ce0500ea01cc575805300a2013c558890312f2225444c889b0616323c18283af127e2cbc59584091292252c5a9865f11660dcc316852b093e20d43f78c39168e3a863b9872292f3240c702807500a601440278979165610244a4894b16a6197c2d58ea1118623045978b4b1d630dcc620497987be2cdc4bc86bd128e2d4c59d8e4f1d353a8e3de87049d4324fc44e8c81003a04ec31683c30f4214ba640c07500e62bac5588c31190220d24bcc979165e2d0c1ef8e91966e3a1e1bb8b3b0bea33f272bc8b310322d2c67e88cf0be61d9c74885d692f3013c02989030cbe16ac5a183df16ae0f14702862f118624fc44e87f512ba215440c881316962d3c45788d911e62a2c4bc8a511cae0db41c38e8711a1395e5a588af0da6023c045836304021ce43b3824d03f62d1a3cfc79f04e138167028b531676395c59b8ea11d623ad459388b1011e022c74d88cd06f21d8c3b48ea3165d3ad67508e57166e023404580cd07223ace301811c9d63023404585f30bf23abe59380cd07220472750cea116553aae46e83cd11e53a8672b8b37167622c47028b531d42023c0458e9b06da0dcc6fb8b2f0d5e2d0c2fa88cd0ec61da4751cde916953a6e45880910116337c61c88cf0be63a6c5a34e57967622c47028b531d462cac1be8e569d472cec4588ea11d4619f45a185f51bfe337c59386031c9d3a8e7518b3b116238145a98053009e197c3558e4f1caf30e44678b470ec63aba727c3770702395c5978b2701c203347274ea58b56185c44e892f0f4938167508b3b1d4a1abc4a48b43166e17d47028b2f1c570ddc67e4d1791ba345a702cea31d423a944a48b370d5e2d0c59d88b11bfe2c9c03880750d1616ac2fa8929125a2494046808b1c0a38ac2df85cd023938ae59b8b3b116237fc5938b3b0bea02440478aeb00a6014455887811b6221b459583031c560d9444e81fb01c232043f84ea59d463a8459d862f1d4a2cdc0478eab10261e046e68eaf8122022c261850b0be6180c756ccdf07022c9a755c091011e3aaa754c43f12713a96048808f011a3a94754848f126a3aae3c088709d530db41c88ea89d4b3aac5978b570122023c0468051009e2cac7568935085e21bc59984070f5e23741e684911d4a23d2756ceab165e2d5c047808d091e12341e28ea50122023c47988f711b21ebc5a7881310dd3a961b68661151625e47528b3f19be19f42fa8b429d57023c0468435091e0db41c58ea9964e3a9e2fc8cde9d4b236c2d088b11d4a28ac53b8611110e047c17882f9165634245994ea59d4a20644098b4b0dba2d3a752c091011e21c43ba877b16961b545a34ea380ea01c432486530d153a8603a80710d1e18fc3484e9f8ff62462745c8d70122))) (q (q (ReplayFast.packedGroup 6 0x347e1828d1e9cd323147344e4b9282392a6f1c6f31bc537963798de49bb725446ed4df786da37da6d8c5f51b61329601f8ca481bb00cc06e4c958dde325216ac08705a90b5e04382d6834302140d040bb804a02ea632c8e318c90b4e04382d283cf009c0f341e9804e07a206dc03301b5081e01a8206840b00d410244cd806e1332267c037099d12c601484b08b0f02242c34589811216227e6c8d718c13f2e46b8c56988f23646234f6d85223db27e3c08f1f8d3d661c78f589d6b229c75a4c819186320226cc03f09b11676048859c81a300b406841b5811a06d20ddc08d037506f604681bc998309ec66041b7811a06da621c03f1885039e01d80e681d700ec07540e9807603a2076c03b01d90bb604782ec837302340dc421d807a08720ffc02f03fd3d460468f509e0f15247834fa991663ea27e4c5f91c913f1e14782ec9f8b0c2c79c437b833e0dec2334fc380be10227e0c04102353efe29486249f7b14a43d54fbb83661b427dcc1f700c13ede29487a49f6b15f42b788709f6721ac2b888729f6314a437788250f493ebe02085089a7b14a42bf4a759a7a1a9a531ca7514c5336644f8cd89f5b088c2824fab808204727d4c5f911a13e9e3cd862a9f4b0c844eaca8513a935f62fd8d7c94bf2a3c52f4fa382ae122a7d0c8c112713e7e1b988d09f3b17ec4684f9b89821c9a7ccc18f077934de4868d37121d3e5e3e687cf00c13e5613283ba9f27228c4864987930e01ba7c8c29504e13e3e31d8f8d87ba23ca15cc2b9056e0d2a7c5c0b907ba0c8a7c4c1530645260e0268a3713053e1e3368f858b4217a27c1c8d91f031ecc4784f7f90d6154c4384f7d951a28827a0cf4110893dee46b88f092c7258c0064a05946e28126b7cd6f0775280e5418a029ef309ac1dd4dd9913e37627bbc8851c9128065448a009eeb0f944864f7386e6234a7b8c37911a53dbe26385ee9edb073c0ff4f6b8082044a7b4c1d703aa0eea54cca99108d3d9e46d863111dd3d96020850a9ec70a441dd472d86e636a235dc6bb090d1c9e393888b0e593d862ca86c89ebf15343f74f5d900624627adc26d07753d660fd88a71ae93d5e100824a9eab0dcc61c4f5386e6233a7a8c18302ae06da7a7c5f91af93d362fc88cc9e9712b47a4c5810a053a56168824294a33a545284f4792a63d162cd88709e87211c7a0c8f11e7f2a345374f3d89821c8a6b4c3c30776056c64547eb8fbe35a23f4c7e900be1faa737c0b11cdd28265438a089e771b5445a87fb0e713ce610983629e6f319448d8f3588222e42799cf33117222fc5ec4f33972622dc5d14f31916222cc5c94f2f980a22dc5e84f2d84320daa795c05d00b61fb2226c6250542056c65f8060889713543ae4369889a01f4225436186d222541b04d49918a3522794c67712393a5e74b8c649c871bcc4628e429dc721fc4418ee312353c9e21e8c42920b19744824f258cae19640304f23915a37fa790c47d08e60d8a78fc05d00be0ffa78ec195089d3c6e21980e306c93c665d883c917853c5e01887289e2b0be4206834a94f329e44434f1383de1c9269dc03d1a753c46410844112713c3e170882110e13c3601680310bad3c2e14c83fe9e130bcc1788b8e9cb31b5436b8bfe9c4322fc7108e591c91261e54389869e0f127c2974d898e6e36243824f05805a05946ab4efd910e39642f44e8b805a00c42ec43af875e210459d863f116237a2742c93f126e10bc4ae4de999a62d0a1d7cb4b1bd22d6c4608f03168e3814048808f00e601c43b1876b16a6206470d8871127e1bbc4a48759042611241d785c90b7e3a126f4c8411dd23c0c5a58b47167622c431786930bea19a44668b57122a023c046808b00e22bac3b1876b16a63a2c4ac8de9165e23441b68379164e180c77e4f038c922102780c2f306413bfe21f836a9dfb046c08e80a101d93bee54888f49df30bc447d4ef791b21ed44774e3791ae38da77ac8d711dd3bce3b2870493b72ac457589da9de3208c49b4a4b950a292a771cee315413bbe20a8eed85e237bc1b78ee69dd7235c3de8d4f1d3223ba774c63f16853b9e54889df06993b96063833c93cb27f44f24ee394ae1cda770c01d0152387a76fc40b09193b7646f891a9db71e8c1e14ed983f6090a761c0af02793af63fb87369cd31b9c18188a7113930d61ca848690833b0c5a38c350ca62d0c4208b530ed62cec72ac8b119a717d44664841967630d43298b43116217d46d688409447250440c8e54908330d43298b430bea2cfc33188b10b423af44208091011639a466987f516b6238448c8a9f150a288c2f484c70a113b5e048808b15d601d4284850b096a136270ac5f51c293af675e8b4a9dab0c5444e4ebd915e3b0c5a387671d7a30d2769c8af1d713b467308918986b30d459d4ecf8ef237a261acec3168e210402780530cbe3814048808d0d9e30d47278b530ed62d5c3178b3f11b61ef44778a91150a288c1b6808b0b4222c446685f9164e046c08e80d30b9603342818b2b098e0df42f88b370cda252c5ad4e4f92a6393c59b4c359c0a0244420808d009e014c32f86cf1d862d1c61a876b1d9e2d4c456894716b53b3e61a87631c0a0244420808d009e014c32f86cf167e2d5c46d8ec3168e022c3178e8518721d9c2e58b53169614244a384c716b62cec33685a11d9a23bc5488a851446) (ReplayFast.packedGroup 6 0x42f626185d6a1771a5446840db952a25cc351409d8bde17a404e80daa173313c47850b78bea2ce285ac4c30e4d42ce2f98c1f914a307a858c4bd0ba142be52b89849b1b19d46c68d6ca0ff2284324890b121e16ac83f844ca15b1b5c5c350ab97121fec5c250a9970e1fe45c450a7921e24343f38c9e8db31b6c36c8962a14b200c5f650a397de1fe45f650a18dd21c9284fc1d504dd42765e4840d1745426e36b898d148e1c1a84cc9750e0d2666186830f14fd1a6e233869b11a103761a682b91332037284bc7fb1781425669c8322a1271bdc13187a6a1230624246508f8032005401e508d85a2212a845c6e90faa1caa844c6e70ede1c92843c5f517ad42163df8585108941fe1fc8cef197e155c315907f0bb11136487890b089a189a841cc6f121942062ba8f06a0ff028c800507d90221d5a83dc7f918c941e62d48966a0af228482b507796922c444be50758dc641ce2d38a2ca0e31f6c434506f8be636b2836c8a50fa241b4482890aa0db1f9c45286e9121a0a74149872b0f4e1eac25e85771bad41ae201897aa0d300940138324a0cf27ac517906584a20e82831c9771549418620f834ca0bf1b74401905d945a416e54e8918a0b317d466f4c7f824a31fa82bd04d0cba196c6378cef121941565f48bcf0cc62f7259fcb3f0032005400b8a36a0a70bcc516505193fa29741288788a09f238c4748be6a09b242c48783f918dd26664cc898aa09728b454e504996fe198c5be504797a6208c5e850458b4217aa79acf352087238c4708ba8a083238c79a503fa07e41045ed866d179941063328669179540fe5f98bd90cc62f9a7fcc2f906953cd679a8ff8a07b097c3d4503b8ade15e42845039881a0f24232503784da35a281ac4ef09ea21b2819ca871c562a12818c8a9019e0fcc19e502f973a1ed45cc502d9e662332815c18f027d40a65f9863117cd409e0c481b6a04b13143955023858e0b2c0ef5021842e1d8280fc26d1f2e1e9a80ecf970f49406e040857520331eb457d826ea02f1dd43ab501591ba23645d850139e622332808c5790aea12aa807c19301d540362bc84d8a017236c46c8be09c631b7445a8e30a0132fb43188be0a00f104420f8b909e6b24747fa8f349fff3ffc802cc0b0f6a2ff2801c7f70f0d40060c7813c9fff302c7fb8bfc9ffb03bc5a34ffb9cb21ed43824ff9974a363c5c74ff78dae1c127eccfd9180e1ed45fc4f17805e3c5a7fac8b9083e24727f9c57d107201f43474ff1805e00b419f4fef8dee1a36183889c8d131a3403f86889fdb01ec03b868e9fd7237446b8bb69fd316b437a889c9fcf064c0734fe590fa21fc2f58e5d069d3f8e25f85029fc312d42814fdf832603b27eec6f10ead32e665c8bec9fb70c1c44e81d306753f663d987bd17ed050e06585d502d616bc0a14fd7801e004418a4fd597d217ec5b54fd397d218c45ee4fc796ce035c5ca4f6d9a4a2f342fc8b689e5b1bd437b80209bb3175c0b385d09a9f0c242d7889c960738143238b029a6b236c46e8ba89a4b17d42fd8b64998b2a042fa8a88964728dc3188a80963f237475588ef0f7a2e0a58dc75909d21d8258bcb810bea2df2589c315007600f41b04b0f805e00b41a14b0b807e00f43b045e78bce0d3a583c7a515f61fca581c6170c962bec0304aff8a5612aa57dc7a5052a1eb257bc8a919892bce4a88dd895df1da446a4ae38eca353a565c8b51a69008656f802095132b1c5444a8795862a1a542cabb15092a0e5718a8295032b3c5404a7f95ce29fa53ecadb14f929ee55c8a7a94f32ad453c4a7795ae29da533cad314cd291655f8a44946f2b2c51b4aeb918a3cb2555c4291a49020e558808293e72ac44f94039805600e254dc02f1ed92a3e15d8fc681072aac04140198032020a00bc0170105005600a808280432c6c0104a8996060082543caff00412a1657b802095072c7c0104a819616008253fcb23004129f658b802094f72bcc0104a7995de008253bcb130041299e5878020948b2bec0104a37960e00824f9caeb004101e603c802080ef01dc010403f807e008201ec03d004100e601c802080f701ec010403b80760082026c9f3009900364f9800c939f27cc4e7406f946e01ba4b5ca3712d5285651b8a14933728dc4cd498194ce26024b6ca6712d925a6533896892cf2a0c4b349b3950626ca4ccca8313312656541899493832a244e049b1951226c24dfca87137d26de54389b6931f2a144c74a2d951e29e2515ca8f145927a654789e8931b2a6c4c649fd953628aa0c0c9fd030127b64fe89ec946329145184a27948a289a443ca81110d269e53f8886931f29ec443498d94ee221a4c2ca7d110d06064d3818080df263c0374981931a01ba026c985009925fe4bf804c92db2604026400d92da00324b5c96b001925a64b4800c92cf259c0064fd18ed22d4c56f8763115207ec2618729112e1bac58d86ed0042031c2ec8899068205a439382a10ab2018264cc6f719313ea61bc8fa884a3239c1284fcf916e2332775c7651dd533160188cc49d2322fc7484d898daa362269bc08d1a6d3b8e43c8ee29cdf02bc7374ee18b663b8230dc5b30c3538de45b8e369a9f22d46a74dcd811e3732691c43f1a4534d636e8d349e771d9479d4d679146359a793c03f1e4d3cb61868f2c9f8b23147e24f39918a3ce278dc38b1e35)) (q (ReplayFast.packedGroup 6 0x1aac5678db1158d3886447802d1136003c00980111e1a17cc2f68a7b112a00ac49c893b1c422064410881f159e29dc04188af0312064c0898a7906fe37fc8d68a869faf10bc21a8fd6a35b410446951ab8366123a74ac02b005e3a52820c02b005e41028d4c59b0a15469e0ca91a5831e0efa8d1c0831e2211147eb51a18d023232710c895127224ec410881f0d06020a587c443088e3f5a35accdf158d17b6447805700aa0c141818b0f078a38842f68ae72342101435a889b111e00c401680130022003c2ec86490ca628dc3328acea34317b4181888f113600ac0178f0d0be640b4820c7631d2b0bac12646b5957622cc55f802b005e2b0c1bb9041153e2a944ef89771ff211941008e948bdb38840098011001e0c0c55d88b3111e2c3c1e28305157e2254177889b155e2aa4016802b0046016456386b5127624dc40c8821103e204c53b808315b614bc0b68439030e06440c688e70c5a2b0c0898a3706ee29e42d080d70bf20d344ee89e313d2289c1d083a30bda0954129812523111ad65638e2106062aec4478b0f112a0154016802b001e3f7c8d08fa9156a046408986b5231e11c449c8821103e020a8d0c661158e004c008800f11660bbc016802b0d061a1c0c48cc5146e044c2d08a791c92035c1bc8e869c430c0c55d8305157e004c008800f112a00b4015840b083e2b9c49c893b1032208440f88130cc229dc0418adb0d061a1c0c481930dba2b1c6628a37022616847108a7898bf1b7462f519f917e23ea8cec11d023206140dc50fd8a0e43f4285519b950a0c0c55c51998f7a00828cbc98d151546562ba862aa32706342245191837a06d435a81871275463e0c481b898bf1fdc62f4e8383ca3a0a8c6c7d50fa601828c5c05d00b61fc2252c4a50ada13628c4c4c9099631528c3c3fb07fa0182665c90d12160fec1fe8cca9b3f2434485872502d2367a8c1c3ed07de460a8c2c9e5110d460e48280610aae242a8c0c49d09b145fe14a83c0a2fb22541de917b87860a4c2045179877a0a4c1e1517783061b228bac2af038e095a8b9cd2707820b147c85171914e07ec39251598da6225c8ac87049dcf10541788ee71f9945be52589d50e0e45b64418320a2d706240da5135870e3db283ec43f07753bae29b84b099c30edc4748baa94a344d43824a0f83f61f543e9833b067e05940304a0b91ba0edc5d54a019686005c00a8a808d2f2234313862d02d2152c030453d8dde41f224ac3db0f8a23c222cc8d70f7a1b543b288b50ff6338448d8a51092a1cdc6c48eeb14a62954014854314922a345388cc911e244cc42381550512260c22c89cd05a512563fd88b511ae338448c87650daa1ef42b3853d14e229bc5258a8d0e0a23bc24a8697141613342f088cc8d2f150c50084b08a7b235c3fd88b519c224642b38037123629440bf87650daa1ef48998845130e25bc50c8a0f0a7a1c144ba8a9311de14fc34b85868a7b159c24a853d099a19a42c34ce18ff61d9436a88d70f7a2a7c54e8aa1149629545468a7319921c146708f3b11de23c48998847051207042a182a902aa25944c189c9136a0b4c7e681e694a31fec3b287bd056a0aac79d8a51108d45a61a682b5069d02de05b82f7064534662ea85d702d23462661d0311985459e3bf91658082141a643c6dd190d406644c9018a2c7005c00c803aa2c306cc08e515f90221d628aec5f9179d456e01680310bb5456625685d08ce319c448c51578b361b428aac5990da1454e174848ca2a30ba4437514f9142194c487514d8366122a8a5c94d121d437e45090dea293194c31f8be4a28f070c13e8258a28b07140f45143914a26428a0ca8b13fa183a89fc9ed152d44f60d986caa2770a841ff49918b5618fc2ea4679932219e289cc659121d44be8268659225d44de70e8d611c4944d64ba8984a26702240438848a25b238c21088019002246a687c7e51a1d3816702912ca26300b401886530bb5381604680911c0a1b42897d04d21060fdc792512d811a0244367512b806e00cc2f651298dba28b2893c7b10e0944962fc8bd4a24717fc890c63f0b56307a1e8c63b07a223ca871c30d21c50f3e1e7911f8f8223c288ec28b11e1446e2619119914a1c8a86bc43321ad433658b88d09cff10448664d5d8ee23572352ce7f0d49445e06d8eaaa22b1b546025113914216ac32485d4a22316ac3248c1e930326040d0510f93aa0c8a886ca8d13b9442e6a88eaaa213354419151078b5640fa882c7c30961440e1008f3aa2030c3c1868a86a1ff104448e50fd8ada167287dc3c5064543a68748624a1f32294261877b21ef1f2439150f5932a02ea876c5b3061e2272319c63321d90dee1e3837aa1e70c34878c6f7113943be12783a0a1db048430844cf899e17c2875d0e10c5543a60c7862a930326044d650e78d4e14fc35150e584361d82871c21506c536665c98bd317a223146cc50e182b2028c06850df914a2fea1e5c2f307953e2644f87d112250f2e1e58f88a1bb15144b250db879e23c414083a0a1b3108c2108c52a0c30be483050d78862432a86ac0c502d5434e261872aa1a32c5c46650cf879243360cf8466a1972cac00a8019002e29ea864c5f517b1431e5468eaaa18b364c7554d5d8dce3572861c4c31b9d43060b1811ca17b229485e50bf8c6219947558d93123928ce31e896d1465) (ReplayFast.packedGroup 6 0x1a047438b23157211be19f846f06812c8e007801300221a1451b8ac70b4222fc3408b230aea15e455f88dd05f219841b983cd20ce29f480d87a90da61ebc4c78efaa0cf0be45578aa90046419c4ef898f06961b4c36e82010ec22b5a743cac7117e003c0088013198a3a1a714c00f0022004c02a8abb1c52222449c8949004222cc0098011001e22a44528a7b1eaa2b4a7f8c4970a2d3a1e0098011001e22a47cf8a7a9c53003c0088013157622cc7f88e29129246b40104e29957601547f888b31272224c8dd473595761cd47f880130022003c451837314f51cd64508abb00aa36ec56388bf001e3f7c4a28661002600448df8a7b05e21cd42cf88931272102c21b843901061a046628e2914f2035c7438e489c5300b40158e29121e16d408c8475022938a6016802b08e211bc0894735957622cc4a28dbb00aa1cd420591bb12711cd6008800f002646fc53d88b305e225143308355237a227449c86d3085e10dc21c8abf010615e43428681158e28dc66288e90b42221c77e89e50696234c10087630e6a1d7c56b4dbb80aa2aec008800f002636ec53d83732382471471491c7237b22ac8ddd1bb2379471e8e08936a38b224c49b51c19c5200440078013129200844598ff1235b37444674e298022003c0098dbb14f6222449b8949004222cc1b988a518722b4a6ddc355005a00bc6dd8889127e24dc2398477067136ee1aa802d005e0cfc1a08e2908de24f202acabb002600440078055087236ec8e0894b0d0624ec4448893118246ec7f891ad19da29da8e0cab9002600440078cc5115222cc7f888d09c530d54016802f067e11f41a04dbb80222aec02a807d005600bc71491c11b761d8c6e88adf1032087417582469ba31d8c018802f0ed61da46e851bb802600440078891118246ec53b4dbb8022004c0078cc506e636ea8e1c6870c49470655d80551c52004c008800f06e622cc21c894b0d0624ec4488893118229dc8dd91bda35a234a8ddc031005e1d8c3b38f758e522b4a714c889002600440078373116610e47ba893b0d0638a27bac3731166004c008800f129638a666288d095b735f4567470f8c0a1b2a02acabb00aa2084415882f05820b2c56d802b005e38a44458f750e1e091a7bac013001e004453b8031005e1c9c3b188bd1fe2233a714c013001e004453b802100ae00c402c802f1c521fbc39588a71d6229ea714c031005e227c8e24adb80aa208441782c105962aec0098011001e008453b8ad3117a00ac0178ab184860db461c40559576015c0088083103e15f42bd85770ae220b44148271156201540098011001e29dc7148adb06aa015c02c8f75237a46ec3f7889f23822afc47391c29c5300c40158e28a387004c007801114ee1b74018802f238624ec44891c58efe1ca28e1c8bd0fea004c008800f08163fc44438a2d13ca294c1a6873711a6179454451c1885e0f941dd51bf86aa00b401783f506813fc61aa836d06e63fc455c51bb806200bc8dd8726a37b004c008800f05f246f42178a44a3771d8c45e8031005646e663885029eeb015c0188059005e3dd202ac0570062016401780551eeb25143f78c138efe1c9a02ac35500ae01540188059001e00bc8dd813d085e24ec1dd889111120f943f7872a9563020c4148adb00260044007881f00422b4c4168a7700b2015c3f68abb117a09c410e85770afa1fd45588c13237e2aec0098011001e24ec44491bd237223644738a831eea29128dec3550026004400791bca37f1fd41aa80130022003c4a28a8311b246e48dec2f905e2291455c83df0775304e2cf835500aa004c008800f158e168451b862d027a30e41dd837307be2ae2558c0831052207c02c8057105a004c0088ad315b608740078a77004215dc2be87f515762ac402a842f157e304c17c88e7237246ee2cf80130022003c3168a370b422a228dcc7b10eca22f436e802b005e263c5388847188246de16891b586da090a8d7c46b029e11928d1c943126d466e1d6826ea0830b7c1674f17912a10bc4a5867d12750d561aa91af1e2e2332587c951121d1aae107843106c10d560098011001e0d54010888f11321d8c3b586aa86ab004c008800f06aa3c5c5878a83129e2b0c8d7919b11a12c3e1aa9041159e254c561919b161e2b9c78b88d11ac61d8c2cd91a2a337004c008800f06fa0ddc8cd504191d62c3c78b83550d2625648d788d1119a0db48204425884a0ae462b51af9136223c8d6c031005a46b2587c35512922b0c5878abb06ee3c5c8d751b184d61e9a587c35512922b0c007801100263c5c44d888f06062c3c53d4f178026004400785ed91622a221aac0130022003c44a85ed1e2e46c445688b315ce2a141aa8938a36710541a551b18bda0db48d7c89b111e00c401691ae9e2f17b41b6889b111e00c40168f1715ce22b48d7c8d1235b17cc2eb4e9b91c63a6a78bc5ed06da004c008800f111e2264018802f103229dc4578f170e5636845694f178026003c008881914ee22bc4478899109a214478b8ad30ece234c8d1c031005638862f9850a8d573c5c56945ed8022004c00785ed14f61aac5738e21150e4104456888f113631c47864fd791ae37ba710c8ad111e226c587cf0d0be63802355c5ed112a388458791a30bda38847eb8ac3111e00c4016889b001e004c00885d91e1a29ec44a881f126e)))) (q (q (q (ReplayFast.packedGroup 6 0xf43ed885f129e213c5338759150e29dc1bb8da0a25f156432e8f23801e00f401c89f31a1e355c0308a6700420a7c14d876b236a358a6fec00f114627cc3e887cb0fb231bc01083fd239a44bc53f8dfd23ae2a1c792816715020cf4791839314f144be00791cd0fa2299c4f98c6f07fa1f2c01088a3007a00fc897890f23a22a1c8e98c39188222ac53b86ef10461d828ebc00f114627cc63783fd239a1f443e58021121e474454391d314ce29fc8eac8ad1871474e1b68381067a032453c51d1928a37f28e7c6ef11821d828e6c00f13e631bc1fe87cb00421f4453388a306062a14459912f121e473c6fe91cca39f0c0c54288b3128a473663c8a86a25f003c4f9865d18dd37f653f89f3114600c4533876b115a2b6e66288cc8063003c0184ad3801e01e453e8f911bfa3b7255cc6690d411cd64a1890a81f30f5447b40598dde20443ad403192a244ba016c38908523f12015c00f007a00ec17782f105e62a1452288c31dfd008e0f182f50649004e1c483608023035c07c400f8046004c008800f005600c455c802d070e2b6a016c031005a2ae2018c02b0062004c008800f06fa01645434031801e0044009802b00622b4c39a85ed804217b461c4735a39a17cc39a51cd802600440078cc4a217442c66751b18dde209c8d851cb904624e28e4c9411271471e0c580e6a383062c09f51bf8cda38928dec8510d9946ee3bb8d48a35b228444e43d387a607941944d6d8cea35b28d4c459004145860d5848e95cf168433685ea95af164c43446b583323daa1aac8e10cda2472015c02b0d69015e4a0893a805f168433185ea805b0d54016802f11520cfa015c36d00622b4c0118057005600bc7198ad722c2084c1218249057e1d8c3bb82ed15ce23328b0c02300622b4c7198ad706da0d5479c515b8bda2332573c02306aa22bc4568ad715ce44c621a8f38a23f3c3412150678c4a15f43d24f7590521a1449f417582e605d448e4f0d857e0bb274ac93f10aa24ea018c8a5006137464788ac7951a27da55ac38b0366121a557c8dd11e105f64a48aae8063004c008800f02fa29dc4578031150e016455a80211ba2233255ac02307121df474a4aaf886a24e202cc5f3002600440078ac7198a17e402c8ab48063004400780131e1a29ec0be8a77115e008c1be88d100620e3456d40318022003c0098f0d14f605f453b88af06fa23442f98031005600bc7ba8aaf0efa0934432850a9eeb004400780131e1a29ec0be8a771d0f0df47434f0d80460d54016802f070a0cfa4dcc9b904092aee15a8aba839307240e0832095770aa4232417d806200bc0be4023957622cc0114ac387d60d0215cc8d92251008e15c802315860ddc55d42b986aa00b401782b9157222a419f80130022003c468839315b72b6c53c4efb88820eea567c3d306420a0c23242b985722b3c56380231b622b0a745c26b07853a1e62080209c5326cc0f44e138be638aa6ddc2cd08a10ae6007801300220ae45444db584d611041e14d2987aa119206cc8bf05e20dbc20980d906992b7e1b7840d1c252aa63fc8edc8e6b00c4015878123510ae655d88bf15522ad4178802315860dbc0098011001e180415c8a8307aa1cd4317863f146e236c2d08adf1e1a22945698def152227544c7832116471bfc4674adf8e6a18bc0118ac3157622fc178836f111a225c1ea8031005e37bc54889d5131e0c8446787630dfe3dd239ac031005a1cd233cc91d1a5619e2554caa9001e004c0088adb8bf22a22554c023158638ac55d4055a21223c2011c02306aa00b4017805515720f7c1c7833882ef201c4c3408387b6447a02cc395010501560bb805515ce2aec018802b002200bc02c82eb15522b3c3c0859b048e3d1c28282cb0ea60872554c05915b617ec55a878115512b6e1b98d2880b30dcc45c80130022003c0108c3915a623ac02b803100b200bc3bf87270fde1ba44528728955f00c4017877d0e4d05de55d802300aa2b9c45c80130022003c54183e502ee29e45578adf129e2284487865315b52abe007801100262a0c1b988b9155e233a55fc5ab0bb12abe6e8876b113e2b4a0bbcabb06e6015457388b900260044007839502ee008461c8d6315a6227c6e8417780460f940158011005e0bac74a80dd04861ddc215821c81bb253c6da40239576015455f802301ba2ad40098011001e05dc5414aa9872a3a520bbc011001e004c0bb8a7b06e62b9c20f82f9117200b401588a105720e54554834d01a6367408c4aa995ce238c45c89df153e23447fa85f3220e3c3215cc8a10c0244c206ec0130022003c5418ae7083e0be445c83791142037456786531d162b1c2cf85ab01ae28dc1a6866d13c6289c7e4417d8ee6373a0bbc8a3237d037657388b90026004400788a1237e35f453d4023957e2aec02a802315720d54016802f115202561c7833e80472b9c471841f05f222e45578aa900460f341b98cfd012a0c8c4e889d519ca31f44f38a911f963fd4695834d05720e8c86d8eab11e205f44c38545029625ea04ac3cd11c6107c17c88b9155e2aa45918eab1bd62a4454589df19ca279c1a68ff51a560e8c04a80f102ee178c06e4b238be600c4016862f0e6b456c44685d2810700b4015916080ab2aec1aa8057005a004c008800f005e01546dd8735150638a4205842f086e10e4499826f0106) (ReplayFast.packedGroup 6 0x47e618291d8a3ef47d432c8dd5195e0fb448651f5921e242c1f78caea3e72b4c1fe890ea3e3166c2ff86c6a3df1ddc8f6c2110eb147ae269875ca3d310e449d51e7928a20bc8f2c437127141464729050a3c72cbc00b801500322a128f0c7691d6a2e6a8efc94f21770bac439469b8d3642ec479469b952e25dc34d51dd923634ac0ba82ad18a5476e18486ef112a0c1c58583052032153424f84a30eae3ad41a1c7770fe50ce61a1888f0671476606688a90679475e2cd89530da1474e01480270e19474646287590eae134c10c803ea36f013453287c6a36b1c048b651958b56465465d519b815a3f9a8c6cb27002e006400a8a78a30f0bc41b7834aa307226c449836306ce064407344a58a161294283517382ca03428b1c7f7170d456e49d8fe706d537ce7258df299970f14236400f801e332a897c00f2305330e0078cc28d2f003c34b50a7801e461a847c00f22c5343e0078d0ea107003c8c6507f801e420a82bc00f20ad283e0078a0e9b3f003c6cf4d19801e3462226c00f089941b600790a6a09b003c8475037801e41fa80fc00f20994076007906c9fdb003c80f4f97801e40da03cc00f00f13c960078fec9bdb003c80e4b03801e2c0a03bc00f00ed00ee007803a80f7003c03d403d801e00f201fc00f007d2c2e0078b0a920b003c48247eb801e1faa6eac00f1e4935a60078d689b97003c7cb4d57801e37b2677c00f1ba932be0078d569947003c6514c9f801e372a579c00f15e5326e0078cee9917003c64f48fd801e23f2637c00f195d018600780609627003c6454ad3801e31ba540c00f193524260b4815d077d0cae0079173007a00fc44a889912121d7453b832b0be638cc53349098ec644bc195c00f22e6299c484832b111e00fc01c89f31512456c6ab8c6f1502243c58985090ec622c45698a7f12862b6a8adc00f1136223c4848a890baa00fc01c80cb02ca29e44878b130a121d8c2fc915a962745cc533832b10c22c4c010517392120cac3ed8021185e226c60f912f8be6456a7a7c8e10cda24626bac54d0a5d2c4e617883d06562c4c6ba8ad314fe250c7e44e578c0603426bac00f11362a2445889090656223c4f98dfd18de29ec72b85d501963d3c53c4b13801e1bec41e89090656226c447803d00f200e44f9890f05422a046fe905718de07fc5438d7502ca2c4c2ec84f5048d2a06150889b111e1fb479584bf0ba21764301833101a12426007832b13e623fc48486531bda44bc010432b865600845408653225f30bc7e4ccc522b53ee630181149503223c489890b15022a1c19580211626395e2f98c2f22b538062a4852c9b430a4c8cd4d7585320bb2617c00f112a226401e803f0ec61da48da4b13801e225444d888f113200f401f85d515120cc44588a7b06fa31048db88ce9503003c1fa847308fa0f94589432b911e35d4617832b12250cbe0ad813c8657003c4f98ca3150e3314540803d00722a246d8915b14f61d8c197832b049130be617800f0cb627cc8c38a7b1aea328c5438a811b622a22617c00f185e29ec6ba89f319462a1c4478e0714fe22b46628e009a6f1fd43b04c2f801e27cc6ba8a8119462a1c44783031a6e2a1453f88b9151217d46174d8784ee0a8a6bac88f0ca625344854d37801e381c6fd83fb12092bbe3de8cc8946f1dac8974349801e00f401d89f307ea228c72b8951071e0d24181836706760cf44628a77198a38cc6c38a668693003c1c78e57128a29fc4a88a811a6e008445183f500f201ec5428d75148a36844899173239a3ee453e88370ff2319454f8d8b14aa192451b86650692226419e8a890b423f240668a788693003c5428a7f007a00fc1a4833d15de231c3bc875a95df16e444e4349801e22b4540803d007e22543b08a89198a29dc0178aef0ed20d227dcc00f1146244c03d8fb90f56152c324852c9f73003c03c807b13e62264377833d1072059c3d4854b1f714736148826ea2e7228c1fa8da112260e3c8b951b78ec646d63ae8a76a2e7003c01e803913e6241417282429b430e3c72b894514fe228c1fa8da122e60cea1a4c3491c6145ce72b894514fe34dc6fe8ad3225f07ec5334d75801e0e3c72b894514fe34dc45183f513e60c146ba833d236a244c6fe917302b2343c89751b5801e0c1403b89f302ce192409f83c10522241272bc38f001e395c69b88a307ea27cc6b3890d1bfa0a6c2ac80610fda059c0fd8342a25f2b4c5334e5791460fd4487800f07ea44bc45189f31cae420c69b803d0072243468785590fda0a7c121512f801e228c1fa89f31cae34dc010836d07062a144868d0f14ce22cc61c4e5787ea395c45183f502c6243a7a4c15f091934de1c78d369e47058c0db4d3785d6003c4a788a307ea34dc2484ed9871e3b62569c02114fa1fe445687af0df61b5c3b587e91e46358c0078a7d11be1fe462b840b115a00f401d836d06c22a1420f841506e629145438a7b060a0f945694f23801e1dac01f8039153e2a845258a730e0a233442284ad0be63d226d0c00f1bfa245401f8079007201ec4f98899112a36846878d571e46299c41b8553161629dc71985f31fc5368600788a3225e0ff44878305148a0c0c542841f112a226445689151bfa29f43d7803d00f200e403d8da1004220dc79587f916163b7453b8aa10ed229cc620884703f646da6d0c00f115a)) (q (ReplayFast.packedGroup 6 0x128625384d8875f0a1c23240ef9286243a029c053168e0ebc5ab8f03112e222c039807100ea03bc25086bd0baa3b0438986ef0dee2d2c4f987670182031c59390cb14870dfc467484186d608bc1b247138e262cea3a0c7b11b111c4e35e80ef0942014c5a383af16ae356c5ad8df30e261be40e981d90e82490c6f4474180a62d1c047808b15622d4a389c053168e0ebc5ab86bd1ab62d6c6f98ece8d7b014c0778b470be613d43018b3b164e22c446687671696380c66f40ef91160ebc5ab80531e06225c2ec8b470ba203bc2f98a4280a72cec1d78b570dce1ba44208c8f16a61d043898a9f169622bc7048b4300a631c470240538dce2d2c457805300ea1ba4375852f169e0ebc5ab889700e601c44a18b5b1c4a356c330866d0d7a48e2704c6e710821d0470a8b4a991f0244047807300ea1f6c4368873128220ea420c7630dce2d2c45788cd0e22225c44585f310821742389c6e7169622bc3748b4f0da602440458a550e261d8c38888cd0be61dec2818b53098e3af2389ca550dce2d2c45786e9169e1b4c048808f01161d0446685f30a16142438984c70e6e1fd43fb8e088e831b9c5a586e9075e2d5c048808f00e601d43b48b531c961f6c91e43af8e82323c39786e7075d323e3a08b3b00ea2d2c7268b470dd6136442088b10122022c2618c8e9c9b1d044208e32966704ec1e0484190822cec2fa8ee88e830244046874116661b245a18747166623ac7268b471bf21d9c3b58b4b16a6393c89b4e4d8dce2d2c4578e2f9d8a23326fac7b50e0d2cce2f98b330dce1bac3768b4b13e622bc6fa8b270182234470dc08f011a022c039836d02260384597821d06ee0dcc59b8ed9165537d6599808f011637d459986e7169622bc6ce4df586da0dfc59581fb0efe0932599c5f3168e2ccc521c6ef14852cce4758df5168e17cc44c888b0da62d3c7fe8e2f0f6a233438388af12ea2d2c54988d51c4e0db41e28b331c9937d65a38091011e022c02887630ed61d9c5a98b4b0dde1bcc70d8e4f1b9a21b43a6824b048e07fc1c785ff12b11d06475807100ea1d045ad88ad248a17cc9208b472492393c4668df50d661a3a924c741248a17cc9208a43168d491e44c889107120d92920cb5b115a0244047807300ea1b9c3748b4b107623343b1876916a6490443652458e8248fe5ad8d5b167544de048808f01161d8c3b3886d0a121d2c5a54e17915a44da3a0c8eb00a2014c3a08e4f247e49043f886f70dea1e5c4f98e172486225c445807100ea1a2c31580a30ba9385e3a088eb1c9e48fc5a592411c2e2d1a920c09101161bac3bd8713201a141291fc05100a61fbc37487f29c9f014402986ef0dce1fc270dc6ef0dce386a639c3d506451d06727874116a61e0491f47418122022c639850b0a06129c3a0900c98e717cc59d88b118e62d1c3738c2b169531ce59d88b118e533a63de8ce89c9f2cec9208b471c9e2d4c91f877509ea2d2c9218b430bea38ca921c9471c09393e59d88b10942226444b889111161dac46688cf0be617e42fa836d0baa2c9c5a18e4f018238144f9892d03b20d8a920cb3b11621284048808b0dce1c445a5900d247e2d4c3b48c710a1148fe048808f10da24a4439523d907621b291dcac708cd48e63128b3ea46f04ec3155231843a091a915ca2d13ba23ea618c48f085e101a599c0510de61b9c18b81ff0dde01cc138872f075e2d3c618889911160f14047808b00e2014c9158b57121e244c3f6894f1282217c59b83c716660eec123821308a148ae44c86d3078a01cc038807511b20f541e68b3716660eec1e0813b081610bc2148b3f16b62cbc45c82f116763b9e2d0904b06a93b3605680ab1139393e046808b00e248b26adc8b1012202340388075122a356c5a58e4f0bf217d45938b431c0a336c5a383af24561b243b1876b11961a445a991d7129a2cdc5ab88d71d9a48c40699235165e3f7c77380a1165622a44c85235811e022c919c213071a092a918c08d011601cc0388075023604541c9838d016a432c59782f107aa015266dc77119b548be1ca811aa45b047408d80a101d91d7e448875ea243231444e4e4f9ab62d2c4588e4f0ec63b3a727cd5b169622c4048808b0a12142c24e88d1011e0234045807106da380c593811b023a028407689f30432092a6adc9150122023403880751ab617d45a18e4f168e448434888410d91356e6ad872f0122022c03a8763244948ae4568ecea45322a406685d4a44f08341234ecf811e0234045807300e201d446788cd06da17e4593811d0236033406090cb01da0df47678b36a44b14248c0850aa44726f41024e4f8ece22b4046808b00e601c403a88cf119a0db42fa8b431c0a393c5a984590bf22d5c5938951023a2cdc066837d219548863e984bb0f4a15ec255521f85d621aa1a1c773068548761fc8ad2a4370fac18283baa39723048e552198f621e1a2f3c8bf110a179a90bc8b51db9485613687aaa4170cfc19d81652415484e182833b24230f9c1f48060a41f229c18386ed241b0cfc19d87250e5205942ab920b85420182904c76b2059328637b8793053e32846b4520786220c4c5425205888209ac415893f240722443d3480185562002900c895077a0f0c0b4829300c140ae1e1815b205547fe376872aa3fb209c4158b9b08b22e8a8fdc55902d2018283cc5a720f1) (ReplayFast.packedGroup 6 0x37c03b5263904e20ac40b8b85171a498622c8b88a4bf223c4448193032a0d9292ec04f0d7206c46e5886ea4b711645c252599d36364c5a75257841a092292ac21b0eb13a2646c8e891ded494e36386cb0b1e061c8655251832a222444587590eae493e2bc8b4aa49b35245bb5041839a4102650c04f0a56148c099813b00c2328403c524b9b263d4a924c88f1116491610b81dea4873bd477b87bd170e20445c4524196f20be45bb523f8a9614ba91ed19711dd48e60c88448a46b2234910c62d0c4a057409e52198a02128c26c521797661ef45d65215815204f28f7c04f127641dc49b51cf96f62ddc5ae8b7906ea103486751cd809e00548474ef38daa3bca8b1cb8922c62e128e3c4e109ce156a8d9c56b0a8e1672857c8e5215e39f28c4c20f06c544de0b28408a1ff111485f50db905224da85fc82b1271427e16688349507013c00b8019002a2a0a83ec2bf049541de0c88c42a09b010412650218082092a7fec2cb168f013c5a34ffb916a413277cc6f5204123ee1ba88fa9d071e0c7fd4e398bf63ff21b8c3711df12bbe3b28aee8f6f1edc7414833916a38e23afc04f02b201823adc75f0eb520c64188081106541d601b9188a0df237486d505f91ba42fa826c8df20bd408628c922091f722dc47d4fe5917e3f9280dcad520ed3cde4718f369ffb0e0446a408d916e02327fac8ad12313e7636b921881ab22dc06a4f5391c643fa781c8b923653be645f8ef887a323741e843cf91ba0f3a319c8e90c653bae47290749dd315f480d4e398dba38e26d4c8dd1b513b6640192169daf20748f74355916e0d52573c8b715cd3b1637990209d83238c7fa4d4f9152353a75fc6f724293a7641191ce8d570e243554d5d914a357273cc4971dd539ce185907c9c9f0b0c84f4da183b63682717c1cf2399386e283856d0a15380e0278017002a006453b4df9809e005c00a8019150d37de6de8dc69be702a48e34dc7809e005400c8017161536b60c9836a9a7703040594b4b809e34ea5a3c01720992d0e461889c96770f944874b37914a2cbe26185d896570dbc73c4b278efa45c24f9c3111139276e6d890ca811f199431886a0811b19a4712408b91860c2c21f836280eb17bc66b8d4480e714c4255407180360342029c89f1215014646e83cd00a9013e59d8b4b16562d0c039807100ea22bc02990cb009e35f4593404f80a2013c5a38dc7011e07bc4f98b3b0182386c5a588af011a022c6ce811c811f01d4039807100a6432c6e38b3b169622bc047808b13b603044f98b37049a090c3b1820b1ea62cba59bc8af009e2d1c1b6810f1d39276e4ed8051872a2cdc03a807300e2014c02890ca93b72cec5a588af011e0234045811d20de0932029cdc7009e2d1c45281fb13b6014c4b0c0cd07260cfa029c04f168e2cec5a588af16562d0c59385fb1c5e2cac5a18b270bf6371c4ed804f168e07ec59d8b4b115e229402985c512c20cfa029cb2b16862c9c2fd804f168e07ec59d8b4b115e22940298dad0e51371e0278b47097a2cec5a588af114a014c3bf87291dae180c5938ebf165635f45a14da9879a23c266dc38f06752cee0278b4716562d0c039807100ea336c26186031d6a2cec59390cb116235f2618c8c111392d6e251901896a7228c1f58912920722cc7aa47478c061752048c26d0f4d013e7608e4f009e371c5938e0316b61d8c3b3876b16962d4c91a8949165e2cdc4598902809f380c5ad804f0ec61dac6f98090809f1d1c6fc807300e201d4865804f166e01465958b431b622cea027ce0316b601d40398071219637dc6e38b27009e0e2c6d4404f811e0234028804f186212423a3c07500e601c46fc90cb16562d0c7398b530e8e3b12769c20b06c536a66d48b2e9bf3371c5938ed31bf138d62068e349d9f0e4c3018ece9da70e4c04685f31d9f03347d54ec59c062d6c6fb8e469ce7380c5ad8e7316563b4c5a1409181222d4a155c46708da0aac16a4eb988ce11b44b282ab13920b52759c813129210bc49c4dc79b8e2d2c5958b431b9b17ec71940919c062d6c37d8091011e21c44098dcc9d5f25146b34dc79d5e084c6e34eaf965e0de44598b2b1f3a2d0a725c2f1069d38fe21a8dde9b8f371c0298e0316b638245a98b2b168617ec7234e09918236e640c8db8856b22b44068fcb056a39ea701c07500e601c470190cb115a2cac5a18d7d164e3ae47018e09166e1bec0288763072a392c71f4e03915a382459b808d01163abc46688d11c661d8c1b68b4b1c062c9c0668eb29d5f2cac5a1808d011617cc2fd8eae9d7b28144e64ebb803a0342756ce8d12353a3e14282d49c1338245958b431d1e1d8c59d87670bea2d2c91a8eac9c97392c0ff4e8f915a393a73dc6d50e71393e5958eba9c9b18c46d78d931de9392e047808b049a07341254e15849a092c0e681fe9b5f19946d74e09965e22e4481cb2b12062d0a702c7cb12152cae2ff8b2b247d371e3bc8e0296573b0404885ff1b8e022c4a58b37165638146d5850a9c0b371c4a58b371656251c5a98ec11cf52cae046808b06da0e041be8b27165618047474de990721e9a6e3c5ff1c09356e1bb8350991f14343d787a4987f230c6e340d581aa19dc2f54b5787123ce2526c5b314992d3e46e83c911e1158e2b1856910892ac63fc8e9a91f7105447d47138a56189235ec773187d))) (q (q (ReplayFast.packedGroup 6 0x226c2d685af067e07b401d52cb819a22a40b0816323b2226c2ea52c98bf22352963c37d18814b161c392c3819a4aca6fac6d71be94b0614e81fea57f0a7c1a052bd92723ff41b552bb809e24143f752b98aae15642ec520d809e07ec453920ca56f303c20a8bc4a56b2244449928ca423013c90852b3809e476419f8cc325630a740b48404a55f0a8414f8338958f2b1c5a752ad809e2b4c3d351bd909e46f283bc04f118a0d9c3ae90770eb14aae2f98c2b17822f4466f83810c062db279fcf3f10894aa60ae9214985722bc61552a788820eec163893e9f3306547cc52a58bfe1752951c04f0ca2195403052a18c8e18aa748c415124121f643f887d0cd23a4294fd29f1822236c5f3529f91ae23845f2529d981a235c607529b982e233294cc7ab0f4a0b1c1374a45809e005c00a801914894a4e02791f325260fec48252958f4a4a543d45297912224c43d252958dee0b141375293809e47cc32e907ea523013c326864f214e41fa8f9c04f23e6242a947c04f0fb63cf46cf528d809e130c60f87230e5237642ac829f00c14a2e2b984a30a594a2600f852704e14a1e027852300c219140968626a50b0c4c1888a7aa5070074073527d905e24fa90ac18b242949ee0af81b4a4cf1ecc5c34cf3911a33ca929c7710eb14936447839b82660f02047c08f073633f692d8b5c8e3b1d9c5c2439b99fa1c745c688ad011e0e6c46787630be622244458b17114a2e0c61c876717122e142cd80411dae142c86585cf0322061c08a4cfd8e3a2e34456808f0736233c3b185f3162e163c4528b830ece2e1402084d50a110e6e0278cfd00fe020438e839b08a2496c5ae836d0be62e340208b170b1e22944508b831716493492984d5170a11645c487810a16173c25f811d023206bc1ad806105ce092a929c8a10e3a142428187810b92255c929524d914a2e0c450888b0cc215f42bc85752076140c7f18781095a2c1c5c490d79c2e2e1a1cdccfd24b62d7403f836d21ae10a45bc8cfd24b62d741b685f30e3a2e342058b7d162e06cc2c788a511422e0c5c5924d0af20e6c1ad9266a49b1b3c36489530c5e18fc5c4924d163d0e6e38e8b8d11c622b420588891116198433d857d123a2dfc3b08a9d0b422e145468a2b0daa11647738b8923ae18bc479839b0c21499e0d98fc0a4b717e45be4cfd99fa0db42f9925b0322061c7e0525b86da1c745c690cb16960afc0209021114a22841258b8917062e2c3bc925aa487200c5c350218f02408286bc5f3162e06cc6dec0412459023e0478b7c99fb2d741c0837916f6435c5bb472186f22dda047c71d171a22b4466808f24ce33f438e8b8d08161fd45c28721170222845c58fcb153a2a341668b891036432c0ca818724fa2e2c921862f0bfe166c3644721a5061c745c688ad08161fd43348921153a2a34166888d114a2e0c3b59243171218bc318881b16fe432c0ca818d0c4d023e38e8b8d115a23444668dbd011e2e0493d876311161c841758f46a49b2dfc5458ce506a91c8660c924c811f023c3d7871d171a22b446687631112222c9338b8524a21d643ab8721250722845c547218e3a2e3420588d71a8a2a745468ef51ece18bc5bf8cbb09aa06345a5408f8e3a2e3445688cd11a236f43b187210b362e04047927b970a499e719927c811f1604444888b24a21d643ab82c90ada432c6a4818d0e3a2e34334888d16ee306490f842d129e2de45c58ec1154625cc55c808f0c5e499a939c953243d1c86027871d171a22b4468836d119a1d8c445886910da11e45bd8c1907022ddc1738b5d1a922e147198b83113e01044ac86050a1613043908061049206bc1ad811a9b7b2e2467ec76b24f91c7667e8935125a36f4340856f16fa2c5c458871d119a1d8c9288869184d1c7693d8b77086a2dec67e8dbd16fa22c43408b170ade15e449a88cd11a21d8c939838117062d7438e80410a0949ee67e8dbd16fa22c43408b17125a24d493d88cd0ec64944613928185d63ed293dccfd1b7a2df43408b171832337a88fc041048536f66de8b77116649bc60c88cf19fa24d4939927c935f26dc4d750d1916631426dec447088a432a67ec8a11b7a111c22290cb19fa20b444590cd8ef2352267ecdbd086a2dec2228447219610fc5bc8cfd17122e2c4458b85184e22bc8668a5318824344466836d070217cc5ae8b7d0b1e01044528b830daa1ef45a78a9114962bbc38281e1095a140c263857b0ae6317c39d8b8704022bec88f50cd97122a345a787bd24f936f65bb888924f624dc4598cfd17124a045c290cd111224dc445894b087210dc8658b17119a1d8c6de528191661da462088cd1832252c58b527b916633f45c482cd125649ec21c90cb0ae220b45c28c27119a2c5c4598c41119a0de42f98b5d24ff06cc367527b916633f45c490cd983230e493e4cfda19a0b3440f892b219610e40c3844716f62ddc60c8cfd170238ac2f98d0299fb1a4c58b8cfca19b222449b894712922c5c866844716ee49de60c8cfca19b222449b89471292433493b90caa19b11145bb88b31832433293bd27924ee49ec5c2876724fb22945c1527b8ec622244458dbca4f322c45be5277911224dc4a390d0a4eb1a0440f8936a4e71d8c3b39251170949c60208502a4df10e421b90caa4db1e04439526b832202ca934c1a90d9d499e3138b7ea4cb) (ReplayFast.packedGroup 6 0x11cc48590570f5e426c5e952f7886a2f64456840b1226243c3d78951179a341c54f8a4b19922f443bc9076a5df16bc2d681ed151147568ea8bd49b07226c446890f12863db489a91d8942316bc2d68a891b061f846578a1116fa429c591c1ed25dd28465178bcf1b061f2c5e986d70fc61ebc6518bb90b562f2c61d8ba711d216bc2d68a890b3e225c1798a1125d247045e88b231c1229b45ec89d1115a2632508cba706fa2f4c36b92ff164607845088e1096472e9c1e382f31136167c44b81df049e09cc81182c525ee2f644568411164627ac1d052f7912647226c1cca3177228bc5e785ab179630ec5d385af0b5a2a2444d859f111a225c6c189050ca616e45e690d316fa0df497b8bd91c0e0a4c14e81df23824bfe46788af1e6208645e852f791d222b42088d0716462a7a869c89b111a07c41fd83409b07328c5dc8a2f179e16ac5e58c3b174e23a42d785ad1512226c2cf888d1bf6244c4858bd9078a25344568411179a341c54f8aa513aa25dc5368b2316fa360c73fc36d07020cfc0668b649b072f342088e7f08ce2d940cc8ece96472754179837d1c222c8c4c74a6d83c207b47088b7c945f16bc2d68a8903de16ac5e58c3b174e23a459c8b01158a167c446902516fa0bcc6c192f70f5e1f6c3f287e717aa30f43e892bb17a6434c4878bd1115e1fdc36e92c7131a263c5dc8a6d145e29844a88945108a30ac3c48bcd207e1a7412850d39b064bdc3f38c3b0b5e16b4544889b1126225c86992fb841a077a869c1d521a609ca97bc88d112e244c2db872aa1a7408c9294d83987640945be85af0b5a2a2444d888d112e4bdc02d83f917720df46c18bd5187a434c3e88901258e2f4410681df04e60b1497d92fd9ac62f6297dc89325f320bc49c50d3912e22348694d838fb6360a97bc88d112e343c86952f586fa358a812d2f507f60ff481252f5913622341a092ef0b72343c48952f38782063409f52ef913622340678340a5d70f8c1f08060a5cf244c8fcc3ef23ef0fb40304c3d911a225c61e5025911a225c0308d0f204947d61f68904a05725048fa4f27929a47da61dd1f90b5e16b454485ab1796226c449859f112e40ac3b192e917a23c9c5c98f3111a217cc8e087590eba30ec2bd92e7179e30e45ea8ed71032204400b8bd917a614cc47086d725de077c127826125e60ef47cc812b0306018425f85970a1601049758f6ca5e71fd444683c525e22f5c1f78caf120a242c03091c710b212fc28552f18dae389c3da8978a5df07840e781ed07762df41e282f1131a274419052e7a0561d8c44b85ad0b5e2a2444692e6a5db07bc39451c1a5d22f442d785ad041a2a2261dc40b1e4e3cc45c9902b25d22f443b185af0b5a2a242d58bcb1136224c44688970eb21d743fa8c43085a110c0c68bb917b2238448d8a9f153a275452f91c103be093c136826117a64bb461d8bcea5db167c36b898f0f120bc43d787b516fa2f5c972c90516a547060f081cf07820f1459581ed16f93c9e81592e917a21d8c2d785ad1512224c44b82191c861d64793902b0ec616bc2d68a8925d22f4472188970432224c3ac857b23f216ac44d8aeb25ca2f6445688d125da073c1dd83c302b64702976c5f31136225c0ef902304da09848e68837032606140718f6d0b364bae95186c8a5d31d8c2d785ad1512223444b8767179e4b9e0f78c3aa5cb1d8c2d785ad1512226c449888d112e2bac10c8e430eb220646528bd503161dac1e18bcf039e30ea815d1f90b5e16b454485ab1136224c46788d510ea21dc45688af1e6217cc5ec8bd1087e2bac10c902b25ce47340c9818b030a038c6a383c31eda4b941498b7d25463d8490852e79126225c416893f0af21d82815c43f04ce49f48158e72a5cb10fc04592e117723db48ad8fe701ce250c4a3893f03162f5c5ea87f5208e0f0c1ea87b3049e25e447852e187163db44a5915aa3f34b845c9837323f22df2970c36d0b5e16b4544889b11264b845be837d1772082c971c42906c54b861b685af0b5a2a2444d889304160d9c8c180cd259947e61b6837706f22ee45b283df23f129a64568c571a5629a21d7cb851d9e2db2146c28d075d4b7e764811a99c7181c69a8ce2a43b03043a3404f809e48728fdc04f23f548060279200a417013c9055213809e484a8fbc04f23ed47d602791f4a41f013c9074031809e00c2007c04f001d44be027912e9987013c6614697809e1a5a853c04f214d423e027908e9a1f013c6875083809e420a83fc04f20fd415e0279056941f013c5074d9f809e367a68cc04f1a311136027844ca0db013c8365037809e40da80fc04f203d4076027901c9fdb013c7f64f97809e3e5a6f6c04f1bd9005e0278016802b013c00a4019809e0062482c04f12091fae02787ea9e4f013c7934dd5809e37526b4c04f1ad1372e0278dca9e0b013c7824d57809e355a677c04f19dd32be0278cae9947013c6514c9f809e327a579c04f15e5326e0278c9a9917013c6454af7809e2bda652c04f194923f602788fc98df013c6374c43809e310a030c04f00c12c4e0278b1295a7013c5694a81809e2a0296ec04f111e0eec1de82650266018296dc77510364b6626a875aa5af013c5a380150032005c01f875aa5ab20644608e090eae13545a552d38daa1d9c38252d18f961ea2967c04f0c96191c03052cd9152)) (q (ReplayFast.packedGroup 6 0x2f6461e8d6318aa2ee40918bd9115a04145eb85ab179630ec5d388e90b5e16b45448b3916022b1444d8893112e0db45088b9304a20d8c8c1840b086610c400b855d186e2df41e682f320be2f340d986011a6e0e8412781df03c207bc11e8bcf023a1ef405a88f11aa20c9a69bc8e913d227b454e8a97225a24741e788f30ce618d431b897c847b07bc11e8bcf20ee11645e84c379126226c1b1840b0b5e460c0918bd9020a2f5c2d58bcb18762e9c47485ad1512223444b91d9019a0f1419f81f5179e11643de8bd111e22a2c67284d51a6e315a128ca11172616bc2d6820b1511048e2d785ad1512226c449812304a22f5461e8c3706da28445c984351da530de46788d518823cc45e88435043228be970836284a316bc2d68a89112e369c1288123129216bc2d68a891136224c1b68a11172610d461f836306ca24e410a8193103e005a508c36d0b5e16b4544889b111a0dcc1bc8b7d16ca033461b45b598822f42091cbb918aa048c2da894717aa31045dc81230b6a251c5ea8c3d18aa233c09185b5128e2f5461e8a2f152227545084c3d8b5e16b4544876b179e07bc61e4a2f97a2048c2da894717aa04145eb8bb918762e9c1e485ab179623a447887af0f7a35745e74a11820a2f5c5dc8c5511aa17cc2d785ad15122f4479881230b6a251c5ea8c3b174e16ac5e588e91136225c5498a631af616bc2d68a890432048c2da8bb918762e9c44d8893112e28445178aea9af72f44798821910ee1fd482387b30f12093c6c14a2f9126226c1b185af111a225c8e88761127e137c3578fe701fa176a508c2191256111c3b084d51c2516d60918bb918aa04142d785ad1512225c4ae8da704a3233c4578f3114222f42091cbb918aa04145eb8c3b0b5e16b454485ab1126167c44b812304a22f4445792e9119d09465e58bb9174e0f245e68ce3151627f44f3863111d22ce45808ac50e5e094449d893708160b34823882d002e111c5c98f3105f21a6c832425197722e9c5e582510d160204416857912721d8410c844884a3198439788e916722c045628193032a24e457590471726094417c840d0741048e5dc8c55020a2f5c61d8ba7079216ac5e588e90b5e16b4544889b1126225c09187af11e22a444ea85b5145e2f5484d8d7b18822f4c3408bd123961a0c7094a2f98aa16bc2d68a891b4e233c4578f31145e2f426d3c893112e1d8c97491c11b4e2f4262ac5af0b5a2a241be8b7d03da39fa517c8971423086470445b58b5e16b4544889b111a225c95185b9053e0a5415081df068247045be837d25fd048e0828bd7177230ec5d383c90b562f2c47485af0b5a2a240df8b3916022b142cf8a1117a628bc31788f3151627f42da86610d021a0c308860f002e048c09285130a2a0a9462a45b5912e22342cf8c3b174e16ac5e588e9020a2f5c5dc85af0b5a2a245088bd3145e16dc1e4862f11e62a2c89a85b50caa194444d8893127624dc1668447002e207c416857117aa2f4436792c7036a4b145be513597263cc41bb82f9119e26343b186d70e462f3a517cbb914222f4c449909b17aa44d449d8937059a207c5178016a26b1a043418017104224e415f844510d62e4c798876318a1426e5dc83c91136224c44b8f81152227546bd86810d06005c709893914da408a709c01716960b146c1ca6d03bd35ee5dc893b126e0b345178017105a15c495586c6945f111c0c38b931c261b2a508c8930f06284441588131052411c00b8bd50ed21a0c49d844721a22e4a508c897238a1e9c340868304d309a400b41438ca61cd2082c89b111a28bc5e78a1117aa1dac84d8d83177204141fa8341019a16e44878eaf12a22f647b68d7a820b360c5dc909b14222f545178bcf0b562f2c61d8ba711d216bc2d68a891136224c2cf888d112e2df4179913506da0dfc1b98b6517263c6c1058ddf06ce077c21a824f17b222b48ea8bd320ae098c790847908f624141218913020a050c56951d58dae1fe44c28a63192d44d661d8d831772426c5088bd5145e2f3c2d785ad1512226c449889723aa2f644a2905718822f448f392fb111a09cc1fb82951219360e5178bcf14222f543b58d8317b244d497a8b7ca5df093c0ef51359b062f6484d8a2f179e28445ea876b1cfe358a6c1d09b145e2f3c5088bd50ed616ac5e58c3b174e23a42d785ad15124bbc5be8e7f25ee22bc7988bd10432235489a80cd0b72460c19a8d82a26b17cc44d888d21a60d0419f8905214e44d42ed85570e6939fe44d888d1cfd4bde5178bcf142230e45ea52ef8ed62a2444d889706fa4bfc0ef88cf049e0df43b583c725fe0bcc44d8893115e3cc497b8323016a4bf44fa88d50be64bbc2058467033203dc5b29301871a3eaa97ecbd114ba279c1d0840b06c62bac1c68fe7127e1fd464b9046a5ef3cc44e889e70742235420592ef86c60e348ad89431ed9426e5178bcf14222f543b58c3b174e16bc2d68a89112e07840e792ef16fa426c5dc837d1c22275c4ba8c391882358c43b8bd90e0e1ebc3d88bd3208e1e9a84dc5af0b5a2a2484d81eb1209426e97785af0b5a2a240e68a2f14222f5444d889321362df45e7876b0e5a2e4c6ef843525f9426e61d8ba725de2df417985af0b5a2a240e681e1145e2f3c5088bd50ed616ac5e588e91136224c2cf888d112e0db41b98b931bbe10d45ec88ad25ee) (q (ReplayFast.packedGroup 6 0x23261c6932a915b1abc2e840b9916222ac8c188ad042629b471f8bb91926222c37786f10dce2f4c5448bcf265a02e4222930510f31de496c48778d02468a05cc8ab23064cb41be88b106d60384050928716ca24fc49c866101722f5c4a189411eda391a05cc37d11622ce4562887910ea0f5471387b515222a5454b8055149627544b9897701720c840f2887711921dac5ea8947179a067c8738eb890ef22c4082887711aa1c142f98e70992722ac8c1821314da1de43ae8d49194a4cb4269807694db22c4455918304261bcc93c8a6d06d6111c982882d25f929b64559183115a22c408286f3235a2f5c1098db917aa21e443a8c93081610fc21a8357174e2ee483b83c70ee62f3c6318a91151627544f38a6d25de0e82649c8ab230622b445881050de646b45eb82131b722f5443a8b571e722ee41b690471c861af474e87610ec62f3c5e987f51925411e00d88ab230622b479c838d1fce0db44588b571772041437991ad042636e45ea88af0ef235243fa904722b625748f7515b803622c40829183115621d42ff82af179e1dac6498bd71286456a649c7b107aa318c9788a91049e324c8b75279803622ac03e844525d22bac1c680e6915b22b493c4e479c8e2f52996c44701ca0daa96cc82d25b14cae223932981c60d82993c3d508cd4c5e9899316a64b3ff43ae46bd8dce1af2991c3891f294c8621483bca63f084c1c48777263b41dc5ab4c3d857e21ba456c8ad116230f45ec531b82be06da98cc50d09554c5e0ca857d059a4c5600a801914fd4c4e2be8195059a005a988c43316960c0c1c18431239a0d9a987c81b103a4732986c9b312fd30f661e8447115e22c49848bd0a61720644a4893ca6130c0c1c28f38a60f05840da4c3d915e22c45e88c3d26054c1600c8015002e2a22981c303070a3e521f9c3f3036d4bfe4ae893aa19f0f2486789f7151a338a176c24b04920a5c17652c5905224fa92dc303070a46228e8c061098a174271cc6f30de200ea61ec8af116222ac5e89287187a1d8c71c8bcf0dce1d6410d8df69c730c0c3b58bd5070a084c96d92e9239930f68e888b116ca496c5dc8c3d115e2f44455838506064ba48e686811c722f3292dc8b1115e2f4418191d5886a2d5a61ecc3d115622c44578bd1250e24fc1ad87790eb530f645588b1115e2f4426a8c3d2399474618188ab070e460c8e891d524b6038c94392e9211e4b1403d82190de64bf626a8760a5ef180495185d4a58b496c07191d111560c0c1c3918323aa4ba484784d725894ba610d92e1888a0d8a962d1d50de2460c92d80e3250e22ac1098760a50f20b441791cc9b7f228c6df525ba3aa0e1c1818f94a3bb257449b51d5915e22c45e851d1915e22c45e888ab070e0c0c070821306cd470608c811302ae06e43628936a30722b44588bd8a2d730145c68eb517f944d621f893ea20f19fc94350dd902e26be170886c855f229494641c183820abc13e89aea137075c0e88246a0cb0c241838a7e9ee71d9c7b94177901205da82fc43912713eee7888939103e47327cac213118a0d9a768c3f307e2018251ac0cb00c122ce2d5863d99761894099852300c103c617883d506de27e44ea8323064227dc54689df12ee2c345688b4518c237bc145854502a625fc0268995146a22cc4438099017638ac6be80f10c7a0d3c0e4907895770f5455d8321159e26be10389af03d10a1e1ea88d713f22a4454f8d2908ce3f346f7828723ba054486e4e7f95f6393a69cc4651a720c82709c3ed1f2903be32988a101dd369e45788b31735360e1c28303241535ee6bd8b6306ee2d7a6bdc38106f22e426a8c6d122d61b1a69bc8e711ca2ea2091cd571142048c661c90d1216196c8534273852609ca62ac8c5187b111493e4c3b8352111c0718196986f200c7688e30942319546e5425183da0cea11ec90f1216048e3f090a6820b08f45ea812317b222b42d58bcb18762e9c47485af0b5a2a24449889704a2358c468876325d247042f98bd10eb2378c3fa881b002e04145458ce51d3624645dc8661220e254c2cd81ab0d9d04160918bd9020a2f5c1288d63186e2e4c44985af0b5a2a2411e8bd50ec64ba45e88de3112e47043ac881b002e20445e98c3b174e226c5088bcf0f6a2d3c5dc84331bbd28469748bd1112e1d8c2d6810517ae30ec5d385af151222345084c37847a2f549748bd1112e470444987630eb220445e985ad0fea048c5ec88ad020a2f5c2d58bcb18762e9c47485af1512167c44682f918ca2a7c54e898f151a1b5c5e78a119aba130c3d787291b5207d45be425182462f64456889b112e0db45088b93186e0944466876325d2470483b8bd084a328445c98c55177230dc21885af0b5a2a24219801708160db411e8bd502462f6445685ab179630ec5d388e9113622342f9825115163394683891d179a19844a985930d8e1b3c2dc81b308e22d9419e837f24b509465088b9318aa2ee461b84310b5e16b45448433002e102c11e8bd502462f64456810517ae30ec5d385ab179609445be837f20be3aac5b28bcd0c5e254c2c98fba84a328445c98c55177230dc21885af0b5a2a24219801706da08f45ea810517ae16ac5e58c3b174e23a444d889304a2460c8ec83c51e4211c466188f319c6163431786d1179930de5088b9306da16bc2d68a891136224c769423d8246) (ReplayFast.packedGroup 6 0xe348e053db802a0082612d3150032005453e8a671c2e008260ccc1918494f661818dbea7af1a1431293d58b6216cc03d53d3a7a6238c46f8bb0a7a72edc4738c0aa7a33d545c6447588ee11d29cec0a327394f3e80a8bb511ce30229e6c0a901ce4e7408e53cb8b6216cc03c447588ea1b42893cbfb1812449c60653c99fb223c29e3cec904854ee67ff8c10a753017402f840481e303c49db801727724ea2631cfd918c6247454f8a9d14962a3438288f1278b2efc1ea8b8298c72ff45c68c0f17923ffc6278c62917b4e945d188bd18094ea69d4933b075603c409993b7002e0afc16284bf00c207ac15153c381724eba9d4c0f1276e005c16282cd16964ea4376871b0f4e4f0c9e0c5f3277f1d8c9a153b7832a063465d53a9a77201f416482c509ea4f0c0e881e1003603c478393c1276e16ac20584ad0ec64cec09e939d02ae175488988891152023c3c0823b1f564ea433080b901ce0d9c9df8f5581722ff46078f5517454f0e2d5801b26764e742ea888b111e077a9e0c5ab0c5248d49ce85d4a7633f649d88bfaa77f247454f8a9d14962a349de8bfb1812385c60653bd9fb21c344788bad079a2e0a9ddcba30e5a2e329dbd3b727731bdc9d553b781e24e6403e85ab00361d8c783933b0c4a04f49ce81570cfa03b427a84f9022a4dea9dac26703bd4ece2208443002d4ec660487b118194ebe6bd88ce98f302e45fe8bc9181e31e45d153a7a6ba4e9a9d6cfeb11c62ed29b9c91d12364dc43fd9372a7570b3416287a6a7533fac9d3d38718214e9645a88b917354e8e4a9886ea74306540c68628a733111c222801681e303c49cc84f500fe0204229844f0b56006c8ca813d273a055c2ea8889061a006c10583891f56039c1b3539f974e17d45d5539d82b204f29cdd35f0ba94e662d580f100fe006c3b186850c4a46542bb856b027a05640ad815718d613d42ea86c9111224dc3c0938d12ba11dc7d5937aa72f0bcc6b8537d81da4df29cac8c10ec2075c44e53938d8e11ec36453918dba1ce29c7cbeb175e2f045c2837b16d94e36461843523b94e2e64d8912a7133b44973c38306753cbe9738f2f17b103c63c080f0a70f235c46f8c08a70b22a419d5383872247629c0d0c926854dfe5fb880317e94df67dc937b9eda404a9bccbd717e22e2c9bbcdb1178d4dd66088bd70cd22fc29b3d367179d4dce5f5866917a14dc66078bd50cd22fba797c8b51e5d396672c8bf70dba2fd29aec8d711b2302a078c4c301e14b9e45d8f2e81e303c48ca93730c4215ac27a935d0d8e1b2423d92e6a6bb03c48ca83b507564dcc28d813300c214a4635840b095a1d8c3bc935d03d60a8c1729371190a2e2a9b8c0b91fb24dc46078bd517de19a49b75373a32a0eac6358133076a16ac07884ad1d7e1894330867b097e01849b0840b062219843b18fd926de1de40f582a304820b9411581df1116484c05c9371919a233c58b90c9182a0df422c8bc0a19343245f9536f981e301c5fc929d17aa22dc36b936d923a35866b08704a6d7244c48583e512b54da610581dea6cf19a45f45365918e22729b0cc0d1822302470b8bfa81e31a1407893610a364d8e8fc8c6aa6c31894314888d0756244a078c77f01e14d7e2f9934281e303c41d5919481e303c43428311232a16ac25f83b502661894030857703d624dc15188910456077a9aec1ed232a12fc45483b50266484c0308241054535064608d4081e31a14217843f00fe006c3b1895d22b2146c2b580f1232a17fc2e784f9076a04cc36480ed00c206d408c824104760a8a8acc5ab0c4903c6493842f12ba1a1421f831100fe102c28d85290ad646542d585ff13220ed444e86c924f61d7c06686f303a6066415182d126b603c4642c0b9181a2f1c6428bfa81e33f6407888d917862ffc9638c0681e31b4c9ae897522b22efc5cc80f106fa11aa9aec0b91526233c630837317214d6e05c8b7717122e0c60c8c38a5cf146c9738627075631ac4ab52e7911a4b9c4ab535987de01829abc36d06e60d9c8f14285850a28ca9aacef5108a14fc5195353826605941e051a9a352299a9a8c0610a4637b21cdc3050f4e1f346e5921107354d3e0c8818b07854d360c580a901d94d2e02e805f080d4d264a9927ea68f1dec88d534586da1c4e05c88ce883b16c4389441b88361074629513983f60e3c19c4af392a244e45795315802e4c528aac95322a94d0e05c88cca6830b7c218848ea67f0bac3bb824aa67b0fec3f18f929587228c1828ac2a67716ac8ca8f070c55367605c8d9d0ba14ce632485ab114a41b402987d11a1e056c0b291950c563c1c2ec53378efa21a299ac4b30a0a151c255533383da495a6e0c59b1b814cc65af85f917254cbe2cd86cca65b168433185f50bd14bf62ff913ea5df17d45c951e1a3c22dda974c823127d4a364458899067d49e637387730ead494e6bd88d49e6307dc19c4c7f8dce494a090c12118fd02e605c8f30a3931dd43ad41239282048a8c1c8a9198d45be4a48938a2b7111c341893ea27f229437387712519439e0c7830b07863e641498270a08f0f346d48eb9a27e0e8a458c30d00ed22be41091c8817322bc45880b917a139c6107836a9c8f111422380189b73175c6ec80d09927083c1b040b9916202e4187830d14da2a2207fc5d901fe1742456c6b3115929b63bc84d318cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16ac3b18855252d507e9d5940500f203ac44c861d01654a5e96786490c7e16ac4ae9297059a112491c8187022a5032a0ec3cd07922dea94bd093126e224444a92972756187422492391aa702cc03b4855888a111c9c68d5310521e7442a541b975a345c5df53f59da20cf261ec2cd1879454601591510c924f3c31f840b095a1d8c3c093f4a8273ee4a0553b98102114a8a8c02b0c924f3c31f862f095a1d8c8a88195126a24cc34284df169613c49dc8685126a24b40ca94132833006405c9417802e505600a8adaa8270afc43793e1817250429dcc6d30ec239628a8c5ab220200ac96786490b7a172c325863f095a13e427893b922a24f82a07c30d061e01ea8a8d3cf0c5e1d8ca0780b922a250443bc8e58a8234ec44668c150e0a25d454988ef210f421c5f851519292207c8a8540f889206e49b68763281b02e4a05cf6d11994f868808f0710ab005442a510180fe0634783862c9aa7111c21a88c3037222749b6830d061e440453c8f6d1aa62a229dcc02b0b7a13e432485cb0c9618fc2e485ab010201f41668445086e3c1c0dc862d027a02a408a93b9126e39bc3ba895ca7731d8c45593ae98a339644778a911516292c67293b90e0a4dfc48d48558c5a1d160ae818d027900ae261802a88eb1d1441c40f1a4220d02015c02b276e11d442a8c51246e03c43b184f509f212d403d8a890d1e369e53f88b7007601ec2d588cd1ac617e41b68a792452046c86581b306fa37e2015d3b708ea21546289237005603c421f89350d0a19f48f18c4d151222fca054c518b5611d401580f10856110421d93ab23624f84445921d117a1d8c9d74855a76e11d401580f1083a29344598cbb00f2299c03d8265075631ac27a84f11506314453f88550f4e1bbc70184590f02008242aca8914fe22dc3b18adb0d921b1c23d885512ad3146078802b08ea293420e807900f64edc01f803d0ec610fc2178e9d23c6369c6288a86a7c30b34626807888eb130c23a537b953a3f2a6e1c5b31f7e0052676c18d00ee16cc3134475a6f603c401593b719da370c4458889111e4f8423a8ee900294f86229844f0b5618942948b4b239a0e241b34dc3a6f64edc2d5940908ea00549f0919488eb4dec07893b719da113c3b184f509f213c425a807b14fe00ec792930508ea22dc46685f91b8629e2676d37b01e200ac9db85ab0ec631b45a58019002a473401f8e9d260a380c45d940d1112223c45485c3011e4d5c676867d15b533b63b18627027a13c40ab86c9198a33b2a06c0f100564edc9bd85ab18da006400a8b4b007e3a7470193051176502433e8019002a502e3b18adaa81316ac31393e1a73a4f8a9bdc0f100564edc2d584ad01020b349d59405189a1b4c445889111321bbc291807909ea13e4278921d0baa4e7465d866126f61a3c79785ab0baa0284164876327c24e2c1b48ec906cd4ff66028c41181d4f8606382bf0592102c3b193e106d211d412181e128122a7c9fe93ad123950265258709119e501e5cc837916d54f8605082bf058a0b24218836704764f829bdc5ab243a1d8c222867d26f55016166903d2529500e2608060a803398476c53ff949a30943125237802a15d455dc5b3246d07260e48abaa7fb4fc446753fb9da239d61848e74a08f0bcc82353f7906e371a854d0a917194fbe5d787fb17654f967688340a7c3031c0628401054601829decba506fa1c4a9c9c2f3078e0e8a9b6c11506ae04728c1cc11116a300a86bcbc31db22f02631c081089100ae3bf80f108161d8c2d593b700564cec09d83ab18d6309431290d7085610a42178f33274e19842568c630cf64c5400c936d1505435e2d5802b01e24cec09d8c250c4a0eac63593b70ec6435c8c193e508a14dbe9ad8c19119d460e2d586250ec611049eb867d23c6006498288bf15b5435e330840b095a10ec21f93a718c619ec98a801927dd318e25a8f24984b3c1c24f807a80574edc015933b273a13d4889402ba76e16ac078840b0056318c3c08c2508a64f847998661276212b43b1936f09ea12d403c918327a24f3c9b0891d153a2a3454f8a4b119e4ef49e4831f21ae2e0a612d3b7095a10c49c9866127ee19ec61253f986060cfa9c9d3f709ea4564783856b27254fde9e7840b095a1d8c9fac779224f3cbc72c938126e62a7c5259127119a3f643828c14a7e72ec45d68ba717562ecc3348e16a487490c5c253f197460dcc5c653ef950602e49b6ca6714fa1b5c3da936ca7db432c9f5d18d27d30dfc468c0b911a1318e01593b701e2102c2278369059a0b249f086610f024fa426f93cf0b5612b43b180b926c24fac72c8c6309ea12d445485d5018e01e29f5c8c50ec2222c99d939d09ea26429f4c0810d1d4f9e5d9805117114f9625a8078a7c316ac0408f070c49470605480e69ae330244018c0280574f3c2d580f1081612b43b1933b023e06349ce91c10d0a24d449684f127c2006400a8a45150629f453387b50dae1c1452389e709ea1754454808f005635c29f0c18d273a102c15f8445086e21bc08f80b927c222a49f1c4f50ba94f869e7935b1e1230649ef8c851fb2411a9efcbad18722eca9eec3930679470699d818d273a16ac07887630c4a3c1c2bb849f0ad6020403d84f509f202a409885d5111224dc3c091c10892252c23b847b023a4dea8e0c18d273a10d49c686c9036a) (ReplayFast.packedGroup 6 0xdb460c81a71f5551465248a8d27f23aac3de92d3175d513e0fb833f27ca0e4c9d7540591ee23cc46e9216a7f32ecc7558b88a7c320ac12f87a69f3f34f449f882b1f3e1bdc3ce862d287e4db609b80769f3f24ec4ae893f105602e469e889d1f3e4f449b68077015602bc0cb81a728154f4617281db03d6075c151847d048522c618788b0a6db47347fe8017002650127cfd3f9284930b652e84df017213c469e84f900561d8c3138c2d1112223c2e788a9127e20ac7cf81830316504a917c7bd1b513e7e6e193f323c6432c00b8cc51f3d30b652e86270c4a1de43c084f5017212fc27c802b0baa5024a35875f0146060c0c587a10f3a01dc0f5922f112a230c49181df045e08ac08d848f1eda30b2917c18b03064fe449d90e1245e25726a9cd5325d323049744d538dde3ec48e5868712523a7446087a70586371a52ec5ab0f024ec49e7802b095a1d8c9f08889111e1724a488a5d0cc24d849b6867f0cf63c1c05c862b11521de472c93f327a250cc4678919153e292ca2787051aa54fce8e09454a6db12b4a488a5d0cc24d849d8876311521de472c80b9119a4e049f98c15162e1c146278da894bb52442e4888f11124ec49e784ad0ec6189431384f509f213c43bc80b90a1a3c1c72c807f010222a452e94530d92255c24281570906485409e836500364f4410e9433048607849b68a6115222a7c3c39451176236a45c34a5d8172233472c93b1279e4e0460a8b1727e650cc3828a4712ea297454987871b523022a48c5c9111e22243b1943b0b9e170c99d86870cfa510405c84f923824d344668f6d1f7204640ab8395231d4706107836306d60e348e0548f905e08443b0548d911e2224a2b543b927e520431253e18f024f3c256876327c213d4a1d548b83ee4e12a44cb9908b22e7aa43cbc1289a2f1ca42c4591789520e6d48b80a7c318bc31f87791cb24f82a1dd43b2676516c2ea54818aee3c1aa3fc293068151f65d28415171d51ee40989411bf651e64448938a8ef06ac8eb4da79b4e4c12a3ac3cd074951ce37b82690f4d51c637b82630f5551a6096813728d20182a37c06104de031403c546d8c4a516c315546b8c4e50243af80a328d3424c03b5467a73a0d02a32c40d174149067849240a8c7226c449836b06c60e1c8cd546186ca0d8c01d82152399517e324945909ea1924a2ed33b2226516e0c7939c8e87231444e874306d55166450943a8bcf333463e85e70e75515e10d836aa8ab00548478b4706d53dc605c8ba31ee22dd2a29c4f509e21b1aa28cbb5180630245d0880318c9513e5cc8b9d205e3fdaa26cbad08222efaa25c137002951265da8411178d511e5d88411178551166d18c02a8870b8c43754418d0a1a1ca0c543f802a04f2a1ecc15202550ee3129409287301fc78354379af6368aa1ac40d177d3c66a0d88f31dee3c628e7d1cf170150cea1987fb0ff22ffaa19cc011006301aa15ce5915222a4c5258a630e0a2fdc5fc8bf511b2400a015c4b500554db65258709119e449e5cc8d5386e62e0a628c30b2241114e13287aa8057130c015863f285619242aa878112aa4b3c2e585c909ea114c20584ad0ec613e43bc8c51085a10a41f082e5224e0994a0f82a3113208ec1e08491269a04647914c518c9218fc967864b0b5618bc205936d28663144a0f86f7113250d422881910272354aa1ac40b0c5e314405c807d059a40f403c81b90c3a02cc0758ec91f553a8e5fe8c0f1d463042628c0b9274e4ec49ad8c5119094db605c863f0c9610f49b65127a74e449a880c195220150ce182921101e20a440f883c1027204eca18c07908a150be9d39410a857130ca15542d97ae2e2c5d0837116e550ae0158453085e10fc96785cb0b9215543b1942b0f0207dca14542b81e250aa69ec685105234f2a15c42f087e1d8c3c0942981724dba078c30501e1507e9d582650f4e1eac2948838a81f185c3d2857d1071501618a8ec31a2600529fcc89d1fde0c2403b53b98c8a01829c4ceab1712308c5c352b382ce05a41a0527f80fe4ee28a8c38527f144e61838b0aa18b308c5d8502d9da244e2229c77f08a53ef61819388993f077c03c4c4d928a327a42ac94b24fd18569638b8a88eb0e1c9fc446f861211ba229c02b22a211d40ca8617280a114c626857d0031114e8a8802b08ea185ca028195259e3ef42e5863f0c321854256876309f21e0442a868f08a63c942be940f0f5202cc717828f06ae0d6c12148558c92065431789350d0a2c0c00a8a4515061b4c533802111ba33a223ad1510056155426f84ad09ea13e427885ab0b9218fc32585cb259e12d442a878108ea18fc3b190c50322061c08a8f6d205943161b4863f0c924b3c2d5862f08161d8c22982cd2756424c36988990dde507c1ca92b31e66508c7f590c5175a33a45d9542397e2334e6698bd6a18b3ccc7f5902d21922c5c862937288eb508c03f807d28520c3437b909308ea2272a11c0b90ec6508c166844f1f7a4a5c00a85290c5a0e2490a811928154a5e05c92969f7b098c00b86f71f79508e05c8763284610c49b6c1b926da502aa0fd41f08a550a60c8818d00ee509e18780b290ab00ac8a884b5259e172c31f85c909e213e427a84df0f02215421c8437284b02e4a1188292843005ca1054239a7a424ca10c015252f299c0108cc518e92156324864b0c7e)) (q (ReplayFast.packedGroup 6 0x227490988ab1d91536e7418c4f1c4d536600b8215276b4ed400b54d790264d427f9c7a5284a20e269ec6250c5643a47f990010d1e006c69e8e6ea9ab01e403d80772229534e22c8baca9a3086c1b154cf8b5651b499d8f07299b01fc9ce4e93a84a419c74954cb989e1c12886d10d1a2d53265e0840d1735492e9258d16a98f3fac47954c59fd623cca0e8bb716f23f5c5d254c391e650745bc8def1749513ea0e944f16f1530607191cca97f02e4a0b54bd91c63d4c84b8918a977528446754b986c603f41b554b78c0248a2a5acb47239a0d82a59c7b3108d308e768838f27090a163d98f8118461fe4423884502aa14fc14254b1815200ea933d2671711427684e8bb6a95f224c87454ad975e10445e054ab882a2e92a54c0cb0ba9419e2949066a94f097ca52c2db0545528e13481dea9432e341be8bc8a12f425c5e2549f86060e1419d549d8532101aa2ad49b0cfe5154313549b8a5219ec3124c9f8f4e3ff464f8838a933189c31586851e0d525e1d294958742521e0bc812684b30e941d182b104b151d60968060a8df2374a3a545f802a04c4a28d3e100c1513e1ea8ba4a6cb204c49e52df9bf243448f15253a0d22ada7d1c15b1f4547f61158486a2ef0df446844838efe120a643cbed190e2faa7a4c1651e913cb60d681149d8b122424683951ea1369e78394810d0a24f267ed30d03cd120e2d58482985b371c7628b0a8907120c3248781185a01fc8748f070a4631ac64d88a109ea13c44858cfd12b619fc8bb862699fb120c3248c2d21d213d4889807f1e0e148c63584f9214e1d8c34386270172060c0c592df21c130b624186490f0200ac3b18c2d19fa2284635890b281200c4359867b132202e4a3681650a46018485384f905320a7414987791e5a51cc9568d53112222644208da7243a4eba796cffd278d33f661684830c921e04015876319fa13d44508c6b097e444c48594092716429c9ce816512b60ffc8ca892512520a4ca3992ad1132354c4208da7243a3a967b692529b4f3cb45438a77258e29ea6a9c0a1007533f661684830c9200ac7d888a12812137c6a9868e985b517c2414adb9c3a2fb252ecb99173a385c5cf44838b562b6c31f84830cfe189c27a84f122ed120e3c08a5d15b630b431f802b0ec6120c33d80b91b4e445427a84f909e23a9444586f700f212fc2ea921d28da031c062879d0f46018416c82cf041e2334467940f19f93a9688a80b90c7e4d94444888f1152513c3d382cb119e0db41b18ea506e62e645d091fd173d513e16182bb15364f1a9b2d115284a148c05c85d5289e0b2c16088cf06da090ca28806103d601e405080a506c24d92a28c15f02ca1b442438956a89f509429194730f4e097ca3754258f4a0b1c3d54da794ba2b6c61684830cf6137c31f876309ea13e425f9425002a005c6d354258dde209ca3987a704be0b0ca37876111121752241c78114ba2b6c616863f00561d8ca2986250c4e13d427889570a52148c364940902ae06cc241888b1112223c4548061242a50fc1b280b904be1e9c4678ea5281f0dcc1bf8b5ea6fb2eb46328b98985b18fc33e8c6d0c4a189c27a84f10a461b240c18157281250fc030888b27c12b6e52e87810ec61de427a84f9185a2b6c05c942500fe01f40c98189031e20e49be8f25281e226469d940aa81f02e4a0794130182502aa09c5d5111e02ca9bec4bf01721bdc849940f00c24df42e79412a6fb02e49be85d4a84b1e0452e877909ea30b456d84ad0ec63fcc34780810a521e943d486d31116226437b8e2f04de3c9414994250b9651b2a12c0b928463fac33085d5068218bc30c88cd016643247b68c15162e0384674945117662e7c54e8ec0a82f306c46751a983d6090a88ac01523513a8e5fe91151d4546a65418e03002e46a498a541584be513c03c526384de1e9a752cb8b24c62e0a69ec7a9010209ba56dcc2d0f02297427884df09f200ac3b18d3d0d0e02e456d888b1112223c2e788a9282e4f84343882b28e61e943d3893900f207fc3108e4f0576257405982431bbe0e548074adb94ba137c05c8c2d0d0e13c469e87631d4a226456d92cf0c2e4f84a38941495b71d8c52e84f5185a137c2788d3d1d4a226425f80b90d0e1754a1280a500c24f8400b8ada9d4b29743b18c2d09be13c469e80b90d0e521c9678ea50c2e1bdca0a9493905640f2a43c76314ba13d426f84f11a7a30b434384bf01721754a128061119a3db490e8cc50dee09a40f58017289f08240ef5297802a4a5aa12c0b926fb032ca055373a8e601e294bca831c06005c53380210f7a4b4a616c78114ba1de427c84f500561d8c25f8c2d252e222444785c90b9e1894313852928aa4df490a93bf28d63db294bc78114ba1de461680b9097e13e427a802b095a1d8ca12862f0c96172c9679373289e0c1c1849296a6e702e4a118feb12aa23348648f6d182a2c5ca288a9d119e4dcc1b6837306fa04647d59487242a0614172862d091214a414e91cd0486083c977d2ef172d513e0fb9151289d52460f581dea8d73ee408c83950371515603e883928d14df6096813102ae4fcc9be54258c4a14a42ea940928d63e7e03e8838985b1e0452e84bf09e2137c27c84f500561d8c05c8c2d0b92192c2e592cf1f3e224444a88c327c25094a2794549ee717d47b95455817223347b68b17119e) (ReplayFast.packedGroup 6 0x52daa92d2eb2641548e5c5952186e62e82a8fc3e1052a0eeaa5dc0b929754c861859320aa3b4b3c65d551b826610227becf7d1bdd53ce2558078a46f48dc52653d7a9e64f5aa8cc9df230d545e40f886eaa2b0fb46455513887a10ec00b551186220f0c167950f8272005a599c313166554362d8852b09561e942bd8ff29b2b365448d550ba59e1762a84c5b10c4e1894099851f00c1541e09d94f514991a5e44791790d2d54162d592cf0bb2395c2e84c5b98b601eaa81c6c709021b2234bc88f0d2e0ef2a80c6cd09f61b2a62ecc5d00f5481e18592069ef34eac7bc53b98c824ee2a7fc529102a1e92a7dc63f0ba1519618288a50b56006c09d8a4d018e519432381fd01e153d68bc92cea7834f042e854f38a4a01eaa73c52500315196316854b242250a669383c1058a09c297fc29d0811454e9b38bfc9e4b16c400c81390c591d0e3bc802a8907401c84e43ada2a6018211bc1f7067d00ae11b863f0c924b3c2d58f250aaa00ac3b183ad09861e0425a84830e864bfca73813b1f920c4413083bb25d62574a1488c312754bfe31f92cf25fe226437b917902763f22a17d46517694bfe31f8649259e0994229861d2402538497f43ad846e18fc324862f005612b43b180b90f02130c25a8483075a3964a1754d5841252421d6c649259e0eb444c86f722f204eca6a43ad88a6099430e8529288245e41d683bea9db1ed45df54e78c5a51048bc83131849538697583be801f228c0074cb387da32caa6cc303113952961df92eb297d3c9625a82370056120c30c92cf0c7e51048bc83130ec63c92a20c31104c20f0a792c07928823c92a4cc57d106d523e33d867f0031519e182889c9e5f3cbca7e4f5ba5d63d6c03051fd871247f46ef48d38172234aa1ac2eb0712121a9b7c32f28cd4be646092f8a6c350d45d650e5918a43928fbc2df090e08bc16744b998d612e48fb52859182523a902c91d150e389495b4f5b84ba529211bc4b5046d3b6e5df8d8f17313a1e10782ce997b0b9c030456f8ade15f44374a879786363c5ce4a778b6243a4833942500311c4616f8ffe846f08dc3bc85ab09061d0c01587630e223d6c3c08e87150e3b2455d8a7714f52a1e65e85491eb62a1c33e871b1f913a1e0158483046e1c447ad87430ec63b6c3bc87810056120c11b87111eb616ac3b190671d0e2aeca708ff29d0f08dc2d590670ef21e0401584830e223d6c3a187630c420ef4743831329c13d6e75f8621193d3b6e44888991d922aec53d803d00760dac3968a849d9322643108eda9bd30c447ad4a87997a188464f9067075a0f0c132826b00c20594a7a8a87246d0eb618983ad00f237a2743c0b91fe618841de831329e64a1265ec62b07621eaa64fc3111d912a1e0c980b28e371a1c189813b1b6a48da388c2370ef216ac24187430056293431286270c7a539c29482650e221e0438d83bb06224a1453bca77004253ac620471b84ca04e45268cbd07c20a7438d8c9f0dee535238dc139240a005c70190cb29ee008460c8c408e231d0c11b84830b5618f41328a4d0ef200ac388871b0efa2a1c1dd82a306220c2c1728a770042306c6204a878c4a14a431381390c7a09943d38ffd149a32f41f0941529222a1c7018e87219508de3c082369fff082416742378ef21dfca4c848329da16ac3a1802b0ec653ec840862b02663ffc63587630056120c3a187790efe53b4a4c85ab29f64204874862b02663ffc418831107624d84448888926d619ec00b88c7041208dca6c5361890616ac01587430ef21dfca76949929f6420431581330ec643a47ff83e5076202e4188936126d6222c9b7820b06c608ec0ef53618ec619ec9f9936e9fff198405c8311095a4e9c9b08fff27920f141dd8261097e01827ffca911516292c6728fff29fb50cc48c54fb81720c443b194f104c20eec14c83e129f62244a7e54fb83d613e405c876329f6222ca7ed49104164dbaa7dc89d03b24f1aa4cc781293153e663e8e4aa88720844a49442a933120c2d594ed0efe1d0c015876309f25262a7bc8c327e55266a4c8139017253dc3428017041204cc25f806103d60b649e354f7862250eca7888c304c20eec1f0936ea9eb29ec05c94f3a9d6233aa78c6250c4e15240998060a9df2e7420a8bc2a9db120c2d593ff21022aec05c802b0e8629ec6d594eb807600f41b6837306c22a12a74c1390785539e2d584830c7a0fb463554e5970e1cb45ce512f914244ba54cce250ff22a62a71c5790afa1d8270bc4ad27fe198470b54e18cfa01e4a2054df86221bcc9da8217002d385e533802114fa385c53f53f784c2077a7c0c89506224fda4bcc8d90f6625e47c04237846e0b3a9fbc07900f601dc9fb52b7a56e2e7aa6ecbc1082a2e6a7b8ca5f0f113b2613683c28e87120c015830511521d0c2aa85cb259e48447b180f08e874f043a14a79977e1ed45e148ab898a03c23a1c483115216ac01587630baa033c0638743060a12fc90880610776349c130825d027201eca0c474389062d4c0158ec90eea00ac2418b531d9222a42d585d51156031c0679229060a12b43b184bf242201841dd826504c229f401d8a6727fe29e40108a890e86198433e85f91c2e3dc2764c8a90b5617543c088ab018e033c2d58305097e484403083bb04ca0984a6a867d27fd22ae45485ab060a1d8c388871b098a))) (q (q (ReplayFast.packedGroup 6 0x181c349828915a22d145fc8bf517f61fec46b8bcf19e63fd44678a9d15420db45468a73119a17cc2fc828516d616ac31f8bf72a4e06cc020949b224e047408d80cb01c6473416f8431041e121c12183c525820a7447884070f5e5582679c2890efe02e43c08cad17ea2fe43b18f4d17063a0c3308bcf17f6235c3fd8b4515a21a4c3b18607072a06cc3028041023a046c0508cf3153e2a745508a55151a29cc46688cf050a17848938bf70e7a1cdc07185ab0c7e572c065949b083a080436980610c4e473401d939d04ba0c44a484cf3872a010430281b3023619843b18fcb0816233c89380e30c7e1b24278858f1d1252d4444888f238233ca7a6c2890efe02e45e787632a4e3d345b54e8394862daa144c693195a1e043bf80b90ec6181c1448b4915aa300460187bd11ae3a0c5e89387170a233446785f30bf20db41b985ab0c7e2db45cd81b30082046c07195cd1fea2a745508a8d14e623bc7bd849502aa4d52ae6c7f52866526cae78e02a70f0a2405c8bd10ec623342fc85ab0c7e56ac5b64e838ec619845e888cd119e17cc2fc863f16da0db4a9381b300822e1408d86c906e613c42c78b9b1d12038c444888f19e64f3470193f307560b7c0d98041023a121c215939c851332b43c0877f01721d8c36a8289181a1fec74188cd119e17cc1b695b30bf216ac31f8b732b5606cc0208b8b023a046c1b98ba101c64e1c54f8a4b14aa399c5718f3b1d12131c1008889111e140c6ef858f086247329c3c0e30196030402081b30b5618fcad58ff512424e1c9d6840b29360c2c8e682df041e090c24394b9258207ac975908f911212fca824e838f020a2465680b90ec6198431f85ff119a233c1b68e8317160dfc1b98b73174206cc020811b0d92038c278858f1d124734444888f19e610c48e04e83aa4e2dcc2fc95b285131b5465687810efe02e43b1860708b2235c5a88add0b5618fc2ff95cd119a233c1b68e8312322a7c5258a551cce39ec39b8e890ba608041448889111e22a46038b8929360dfc1b98b71173e030478d83671bbe10c48474e8386da17fc31f85ab0fea50cc741949b0cfe56cc2fc8b712a4e06cc020811b245a4734ae7c431041e0b7c1678a9b0485573646b84590daa1d8c33088cd119e3a0cae595b30bc217742fc873716e2294ca938a8d145a2e2417782f306323b8c5d993c9081655f2ae5c5ff0c7e16ac25f85951d12174c36488a919e606cc8704e8386da17fc31f85ab0fea50cca4d841d19ee189429195b30bf22dc40d98041023a046c0ac875f031647346a99215269a0b941048e82ab930dcc3c855c784da077a656c7810efe02e43b18cad2b72571660a88ccab731d8cadc95c397d62334ae0c5f517a156e6ae095b917e1570622c8bef2b731d8c46685f52b6556de37b81de995b1e044ab877f01721d8cadf95b70ec656e45df8cad170556e63b195b88c2b18545e355bf8bfe18fc2d588a92a4e26442e880cf09e23542aded2c7170556e6adc8bc7171656ee1be8da2ab7311645e28cad171156de5c28cad178156d61be8b5ca22b1074a0a9114ab672f5422c8bd6ab633c1448555af813202eaad6cdcd16e956ae3019228ab5302e43b190c91199569e957802aab4b0dfc5ba55a38f9a541aad0c3811b454fde18893f6881f001c17f81c307420e942078126ab3f372cab9559d86220f02848c1952121566e447924d0266566616283bcab2f0bcc4c64e238c4a388c314559584ba0eeaac9c6491142355c702890b195e3c140ad933b157d56463f183f71221280600c8a00ab1f372c40b903cab1b0e3c0fb8242ab17396c189889cab0716acac14f5d91be3d72ac4c3c706fa1192ac3cba705e62df2ac2cbab05e62e02354c089010a1aa2ac1c8a10ba13b4e1868ed2ab032de47a98b7aaaff0c2c214957da5d6554aabdc2eb071e254c7688488989f1edc6278494aacf1f3cab3557991520f9c0fb8305067555de03d852eaaeb31c42e955738dee53fc00b881728e555c64a98cfa9d572eac7558b80aadf07ac13182a2aadb0e540d98490aad71bd42958afaaa0f148c75f526b8626541c9358014aad3306c6d1556787ce0b9c132956583ee0a8aab1c13922f254727cbc6f706223e5aab0cebf1bd2148c975555f8626541aaaec80b09961cda459d2cf11654f8e96785ab1152542c06793e2aab70c149089552aab31f342918597097e191c2ad5557810a021c2355359aaa6384c9ac55559146429c489525d902e0b8c215925d0919554e1de83bb0266553a1ebc7c507ae3dea57fc6f515fd55462a28704aa9f099403054fb951a29243e192d30a863bd2835c5230ab53a262d585ff29f5399e3b184ad1cce00aa741c26108765442144c8df12322a7452f8a8d153e292c7448df51d06389c6238543051205542b2906b1fe154b6454952caa9b254c0d98dc0aa97253448855498306055c0da5547957e180c8705545940e12c2aa1c63f23e1550621483baaa7f30cc466553d980238c4603553b8a3e01e2a9ccd832752527aa9bcbaf10062ec2a9ac0c7157d36ae05c8daaaa674b1c5c6553194c62a82a97c7db0c862534029552d8c06159a507c1fb114e1ba4507872aaa57038401d4c338be63db42b3c5ab1865158e2b1856714e229544194c7793a62a346d48ccf0f5e31daa85c5ab019e542aa94c3cd05e60e82a93c5ab0c7e) (ReplayFast.packedGroup 6 0x290e2d586032bba17442ab94cf1eaa1fb418584292a3d193e27d8a4317e60a1405c95bf171a3a4c569864f11423a8c96ec0cb2bb91ff652b8a730ffa39ec15488469d2756fc97a8a43050a1dfc3c087430b56192445085d91d264b7269ec2651a7a320c53f52f589f6290c6028781181e0a145e4895b2a66359e451936a948713ec14280b90ec6190cadc92f512a2359c5ba8a43171956e63bf84fb180a1e046078285179254cc5e48643181e2ff405c85ab2b562dd41c08c38aa1b05c40d0538791422cec81b536b8c9216ac487890b07d6429c2ab854d1fe751b455f4e93a6d6222c446950d1fe63a4a27dc4fb0efe02e43c08285270e1d8cae2538797ea2fe43b195bd16d64e1c5218b82a70f228c9c383f52b714e1e9c38bbeab7b4bd45df95272b79285650a89cc9c7738ec76c4fa795a6193c5408fa7121d4b769c5852328d93fce2918ff289f713eca5a80b90ec64b7414294b509f61924ae985ab114238cc2f985d52b06438499d55d389f6574c7b68e32aba702e43c08285296a13ecae987632bb6233c963837f16c6577e4a89056abb71d8caed55d38ec62d74ae98763114200c49c38b7aabb7290c5b855d3ab1a2332a0fc37f18714b765c28a4316d93fce9c5888d1116419c64d92dd085a326c488938b111e222c96e8f7908ee2d2ca0f8017246e00e47f955cfa36616742b887a4ab1b2e042fd8b5ca2072de41bf8b609a7b09945994c718586075410e490791c6414c82d44fb850a241c97a80b90ec6570c05c876318e21dfc3c08285120e13ec69e92630daa0e5402095cf2b0612fc73387ed148e0b9414f8ccd2206090a931c0b90ec631c414287432b9e560a69ec0b90ec631c469e4ff383fe090c16f847910724d649314d3d8efe1e04142890725ea56341f28c9b07ee0fe4027864d0a461d0c2ad858b1fe6222c44888971a7956361428907072a0104ac695cf0f020a1448392f500821d0c489888b111a54347499067236613642814e17827601ea27dc0b90ec631c43c080b90efe0a1448384fb180e1b542d58649114248742ea85d1019612fc25a94cf1cce385c523831119ca3b6401580610816547a27dc3952ba60f9464d804f0c9a148c3a1855b09f6162c7f9888b112e242ca3684811f55574e3b18c712ba5414e4719052aba70e54020864918d6563656981ad2ba54bd61ca80410c8625440d986051b8a540433d867f245a4d048e649078f024bd43bf8907050a56341508f2b00c2155caef558d8f025634aed55df8c9216ac45095cb8c061742ac6c2852b1a572a97ac781050a4bd44ad864924994bd697a958d8efe1e0430282850c861d8c05c94b5120e01042d588a113224874ac688cf097e12d4a67836d18361fb470b829f053657561058242a5eb0a143218c6a920f0a14ae792f52baa241c56981652bbb16ac3a355d58f025754aedc95b2b9e0a14aecc8a11215575e14e82990485575697a82850c0a5754483945515a5575614295cb8e8656364508e88a5eb573c142878125ea256c926c8a1121d3e9e44681331f4e493297ad5cf296a0a143c086052b1a4bd445094558196264297ac76315a61d0c489888b111a5434a4d8e930a460184a2a95cb0546097c86592f51bf156363bf8781050a52d4ae7860500821d8c54d8225047656340d795d381960472ac6c0b915a6244c4458889111a223c833958d255957465e0837d1709573e3248284ab971f6454782d9255a1eac2bb8838ab1b20e49d58363282d52d614288a30efe1e0405c8763296a0fd4adc95bf2816228c1fa95b9071e02e4020958d12263cacae595cd819a0ce2ae5c1f7119a01842ab8c32ab1b0e3c1fa88a30c9a322c0fb82e52b1a3ef419d8307043a0b24161848911fe0a8aadfc285114652d41fa864912262b4c3ec93e2ab73254472054b5850a1e043b194b512b6228c05c86491216243c85385572a7d52d614288a30efe1e0405c87630bfe549cadf89911d12033c01584bf2b722404a5a87ecab73190c4518ad30e8656e448955c18c0a0e4c06481af1f5556e6451864323e6429c480859520d556a6451891327ba032456954b583ee527c9d753878702233a948c59d0a054456451929123e5423e0fb80609d4735f45ba49b995f622ca29ac0b9219231d2142c2852b520a146088781181e1dfc5fe8c0501721d8c3038693119a233c2f9836d296a56e45c693bb06fe0dcc5ba81b30082047408d8bd90142038c2d5863f01963a8c5298535274e3faca4d842906164c5416f820f090e52e497583e1211d14d61b687bd0daa2c8457285351522292c57781e30636263c2ef85a50b46352c39b89630ffa26e229acae516b236a424a88f111de2edc1e283dd146610a418593210a6a0eec243828f0ebd3a8e5c68693181e2ff460887bd180a1b545728b590ec6181c5248a8d1d462bbc7338da903c207945db9115270d56e605c82850ec62334a9395a796ea55862fc8bd8a96b1d8c46789572b7e528288ad3a7072a06cc3028041023a046c05085ab0c7e3a24a4d888b1112223c88a867f1fbe4c542149188a22b16ac31388b3027244529c3ca8d11e223bc1ee854314650a163bf80b90ec60a14ae282850f0202e4adc5355ab822faa7a6c5ab2b560334a9695a7259d3a0e5f885fb16e533ce6018b8b174232b61b98da2851311645f74285995a1e043bf80b90ec6)) (q (ReplayFast.packedGroup 6 0x250c8d191c5111211329fac02b050a4fd481bc945206d4fd62d593f5114200aa9fac28527ea00ac05c8763280a1134313841d0c4a248c3ce85230f2622744899555015e0cbc4589416a823551cac143a7849e0e9aa05c40d233d5016324802a8a87150caa853f997061b545c253f5805616ac45086490c4e502420e8625025a148c5699468a78f15ec2bb84ab00f54ebe03f807d10694e364a58c3ea3d3252c8f44fb790523eda9c4d3b9220e1892977c1af0d913b860548ee10c5a152c31350c5abae121a801c7a103bd00ae3bf802a874f047c1d34f73a8e6517c03c4a0f871e283a7a6c6dd20053af6452864b259e420c84582910f4d3aae9c490c527f124c62948afa8457230c9c6893e805708ac498802a9d333a6473d49318c7e33dca29950103065792015c2851d7a230c4448781278e0a1475e93af12621e04448888911864bbc11580b90ec620ac75588cd119e3dcc7a68f6d06da00ac2ab81a709160a843f953af850a1e0475e88911112230c977822b127a4fd47a6c0b90ec6233c9d7836d1e9a306a9fac43708723aaa977c07f2812191c9e3882925dd4f1e3b187e90e863dca977c529160d3af61428781045624ec49b82cd01721d8c2d58ebd213e3aac21c818d088e18b43c98743119e3dcc4548c1a9d7b16ac05c8763105215c42bd85770fd218b431287430e8a3af4737521796260a4c20251c3977e43445cc51b9a332046c9168445239946660c381910235299e5228df914ce2d3a729d41b11de23cc90b87bd07922f1250aca1505a5299e00a80172332299a669c38f03da0ce2530c38f27e923e629188f8845729843c0828504561fa43a18cd319ee5794744807d031a222441a893e99a7394c5f880b90ec6334a729c78104561fa43a185ab14c202e43b191b90fea20d403e8e5319764e74aba4e538fd21d0c9d893cf1cb202e43b1862f0c8e23bc2ce8a9114aa23342f993551eda394c39b51b98f02257411587e90e860a143b191b9087224fc44488c31ee702e44668f73119d46e63c0895d04561fa43a18a61050a1d8c8dc94091112502c49f51b98b5602e432586471c3e10dc49f88cd119e22244618f7398662c7e58b823186e64bba115c5ab14c21e041428231129618fc3128523163e16ac31f8625083a33dc3c987a10f3a1d0caf28e89220e04dc44788a900ee10040f581df045655ba58fc5ff19ee18fc58f818d030624fc364888909e23a2258fc63f01721d8ca0495e5111200ac27c893f0fe62d2c14d829f278d08c605c876328460a143c08a6112ba02e43b1940b0462570a27fc2e5090d08c62d580b90ec62c7c4158eab1ee6107465d91c309b204dc09691b30a461e4c3d0879d00ee01843a181eb05ca0a8c23e84ff046246e227fd5d7292213fc44785d09ee72c7c4158eab259e191c172859d277e17cc7b683950082069c08e84870b960a84149850319061362755c0b90032508258fc93f1122222444a88c328222c7c20e8cbb295e060c09b812d0a4601dc030946904c6524417282a1045e121a58fc0b90ec618bc967864715f6167429584d9163e2a4452588cd0be630547b686d50082399c2814b1f81722c7c3d7829f11de308c46e8f7314152c7ea0283c505ca01f405c956f0f4e01dc71793fb1d564fe458f8f72a82324fc461889511122244a089409a81254caa08c0b90ec618bc967864715f614ac26c9411095a00ac2e587af053e4f94af18a9114964b4cae255e380561ebc05c88ef1d5623747b9cbad174e2e3c7b98b78a823191c2ce80b90ec623342f992711ed9502e4ae84392bd1394e0208e5294c31e04af187e90e8601fc05c82850ec616acaf2895d2bce57ac530893f0ae215ec2bb86250c5a192c761889d1d7b16fc2818a718082502a530c7e900fe57944ae95e71cb202e444488c32a6629846008bf526aa31d2530c95d08aa4ec43f493cf017218bc967941104f257b45308a71152223bc6068bfb176a30243fb8789108e3e7412982d31d7a39e2af6c2e50b5601fc05c8a4b119a233c2f98c151eda0db42eb8cc9008236f406081e10486120462d81d5054557ae03f95e512ba57a605c892b271a11dc23d88cd1b7b17cc6de8f6cabcf16ac040807f1122396caf3893f0aee4882af3ce5b111616ac23c84732b721d14967862d29ce1be40ee81d3054557962d5863f19ee17fc9ce85d2abc71e04af1504791ba411aaf1c529050a20a4040807f0b5631b4316863f0c964b3c761939d027a257457d801b05ca222c448893f271a11dc239821d067a578c14f824309fe13e42eb55e38b561d0c3d485d7153613fc12155e1904210dc49e55db8886557c03b55d38306055ca1f55bf8262005428d8060ab7b152c316552991ba54a2adcccbb157e06349ce553399764e7455f49b98a5226e2a7fcdcb29fd542e454953491cf239cacb54f5881624f20bec8c302f952d600b801914cd507e30c94f4a26b230c89a541d991a230c9f1c07f0102207c224893c9c3f50fc00c8e1ea6d7539c29752f5888a24e2931c1b10d9943fe1ca848e9eab11047cb80789d47230c87f4aafa83a2aba749c5ab126e189c444939d0bb134b60938d2d05a929de37a852b14ed2bfe454805b2a15290e9f180608c9f10e4343893c89f716c457f42858f0213ec607877f17fa0a1405c92f50c9e192445094b5171a498c521941f16e9) (q (ReplayFast.packedGroup 6 0x57eeafd8b888f230dbc3c8564f83f21c9ab26c2c10495592e15084089ef30a747bc4fa79f4e5452b23c03b007a0d9a732ce651235442688488f2a7ab14a49ea862aab470bf44b3439b860a1bdc13696470736205400b81390782568c9084e919232235c7485649817e037c0595647902e09ac1cd4e91978e3a445d056319eaa005c9d99630996b1fccaf78cb4ac8b1a1caed56438fba3cf2b20c05d00b61fbab1fd21100c204cca14563d957629fab1dc5970a09481e39587430e493bfe5a38019239a478c9038efeac7345e41384e9198224dd474856378d0e58d6221893a9cb7396c8765515921654544865633888658c27aacf55062604ec6da56318272327cb17c07d0d0e576cb16c52b1e493d56415826b1eaa1bd429587acac570bc48cb5629923a246420587f51f2d57fe46b82f1082a0dbcaff55b3ab662f3aa44d4891741589e46e88e318215216a428bbeac4b46ccaa8499d849a092415e821c8023067c1ba940b133a004287bc6e921ed588e222925aac432dac5cc8e491cba502ab0fc30f01cd036e0cf80da99270e34649561d826205aa85fc437217d585e2a9859cabd30b940fc904ca8f70a74393546b8c0a166c7d75461928e204ca08c59b10d128be21a8a2ea523010494850cf8732433a961c8a925851a6e05c869a9f6f04dc7db5357a39a4d5a820d04103fd3b9e4708ee69b1b22ec6c64d1b91425042645cc8b1a353e061898f80a8bb1924a2e50e7832a439a61bc8df186d4a3e3bd928ea8bf1f2ca3d4d078172341a722c83d2bd137764628e44847b228c4a6933d1baa08f2579c89f12a22bcc6ee8c9a9ebf1bac7af529780324a5a902c915240949ae09d926aa8573f64a1552918c0651aa857c6dd215d405601c92909e5f24547974fb79f6e517a78cd0151e314d5e5a39356a0832a6c82052bd91864af2773c8b71dcd36362658d8c9d2f238c74b54118c9250423fec38328c11d963b287fc9f0322647c05429860a50a29e6c18b2799470603e91c0a8bb5174ac151598c7e45629cac6f32729439e03e90e6986f22d461b4ca18f363282947c89f251d0ad63b382b49b3f227c6cf506d916e585a1bdc89f06f508de4548236989f23646274ebd8dd23af2645cc8b20d950764a0941caabb22dcaae4c5ba7aa316aa67c5cb299d504e2d7941299db065467653b586224ed2978c8d925e1341e4708d06a5ab1dd496a405185e6014243ec5f710f931d605c8c749a33229468c4dff817237faa2ac60128a9586e32592dcab1f016cac755c9817257227aec8b51eb957b645395ec9eab20ac7aa51e98d0647a2af4c72f2bd11c6e38d8a4c8acf22a42b354d1918a53429fdc8a927f551be179946ea72f23749cb532d81724cb28adc8c322b530ee3418c3aa43b16bc90e4af3913e2bca722c6f31c894d061c493409987228c6614e3f918638fa95dc559257534ee2d78d3aa54316ac950527d918249f295ac889256947ce45191f2a0c322e48304d7d817235f27f6c6f71fd930e605c8c3889070e64241506d914e41b2ac8c94f2b2157864a495e0a95f1bb4a5755838c92560a73ac8a91ce9306618b8c18989b227c62653d987064f6235ec8c50d794a260409288a527228c9494ff19152023a29bc5371fe1479e46091e6a75b24549d65317926a4c5a700c49f1c0147ee15091faa09b0e548265619810a021c23650a18fa2227c85056178cd23d72b0ac09704b1584e8cb94c2ac23230c49f83651042207ca60560f8a9a1fb2aa8c5730a110dee374955086e30dec6978370aaa355443ed8d9e9ebf1c8c7af84aaac1b07eca4f4e2d8b4a38b2907c1f5241d582ea1296099c5e1eaab03c8e715155816284850b230215ecb01cc63127d58060b581870375502e17c8375281548d64468015003248d4a2c805d0a9604f4313428997e22fa45f5828917e557fe4c78286a21f443c14355fd8ab2154443955fb97061ec45c355f99cde57de00e85b328b218b2836d06d2aa2429a835d06b2aa957d65258cc8abe70b2410e55f1981a1fec6084f9f80fe3e7aaf7c5590fe557b6376868caa6b01dc03d80791c3d08dea9a8309018e08dc9675291807e01ec94855eba6fa2ff2af4d4330fee302a9edc01727b5579e07580b2abcb0a5c14c83409e7f3cfc47755e3a9a62edaa5ac0152969534ea698bb2ab8b073401e546186064c44a3055c38ae64aa2921d243171955d69bf8bfc9c4701fc02e86410a36388a226c5ab0c92228422655518fca193402952a98c4a4aa43165547883a4db4313553f91f22c1a75cc2f911ba0f245a7840d1d71540646194d8896312c42c2884aa95f227c3f381f30e55322e44f8c8b11fe07f439554598aee14ba68dc89f157e2bfc6878d1b1225501644f8d0f12261cac14e83fea7eb017429751a383f64542015c78100564fd414291a30efe5012a10c6492a65468e4a1864323464ebca10888d112616cc720893b065e516484f5421a346190c4a19420a80b16aca0254598aee18a2a10c625089a15dc444909f127550163c093f528424ebc015940511425022a10c02b11424fd401580b90ec65084a0294592a7d50863c093f500560a143b19405089a189c4a294bf11865084737832f027a514e795891298c701fc63154239186111449f54219186111c49f541780fe0074292813d0c5947167c48627053a056c03051a38c86) (ReplayFast.packedGroup 6 0x10e4b8e8488aea30b9c0fb824cae9f2f047158b9aae9b39d4a9a574b887e5bfa599c13b0c3657dc316856b10da0a3c14c8b32ae930d14461830b226a45e4410881f02723bfab99c9492e1e16ac313893d1276207c44495d3246a2afc2e8812d21c2043cb9941f38dda07cc3925033802e40caba3cd0f00c2244c14e872491fb0ec447e8912ae8b0c2c7908e72ae8725142265741982e4d0ab9fce031c6652d2a79c6850d0e4ecc44784412b3204ec447888b077a0eec31094f304e15cf6173824d053e21b29d9c311002e099c9d983baae77300c7198bfaae734efcb32573787264832b9acb85079a300ab99c48b293a123ab98c90b121e359c89dcf2b2275514e4508e6f065e514c800572f86fa3672b96c8a1225e243ab95c137247d5c761b688d0a64b20b44608c59194a4c923c5c87b0f15502697488c12e525024b8e57299046230449b92e90dde4b3c324893124fa257421c8dc6a8134ba441186ef118216ac6368627281206346e357278dce5a5c78387232c8259bab92cd7b11a15bbe460807f2ddd5c762d586252b725c744459696ae4730343b58bfaae430b94243822105455c7e37886f300ed48d691a9532ae3b16ac31395b9031a222cb52571ba6be174238cc7190e855c662d58625010201f47839532ae2f303463a8bfaa4fb2304417927d2e2b24dc21b895cae27250c2265409918201f4417927d281224dc21b88a112b95c463a1933b231604f2b87c9412b25520ea418baaae1b2a344f4970d18c2411c5d2570d976a4e4c5e351f7927247dc4ae570b91821a143438dc698b31bc462c8018ade71104b798078a0572284815570986220caab83c3e105b6121ab82cc7500415c0e96786470c92186412e94e112b9558eb6188c1068a44d421f830b105a558c77f53d791824f5a95dc5ab114a1b9c4f987232cca227495d950906265a7a9ebd6970de64f5a61ac1a718695c067158df8adff306c46856fd842231fab7dc5ab0c9222842ec56f98b56186cb7c84b5007200fc2a756f98b56174432390150b3a134c28056f7a55214bc91f805d24295bd6108875a8023478c9828df9140246340088a44ade70c4ca0f56f1860a03c41f3829107815bbe49f818d247e18b42518fdcac0720b4b0155db8b560074189813b2bb603ac52696ed8b8202cab75c44528ad4be622292f8add346042a756e78b5617442eb86471606030437a9014adcb37cc1b556e38616507a7bac345087e3d548788f752dc5385e3428687003126e62d589b89a27292c57749b98d0a20a429489b90c5a1bd470b4a7b9a263d542d58a7b21961bd43428829137158be00a80190071057e0dc815f02c61752689c07f2c5d29ee7aa964514f6432c09d8d12adc758bc77f565391b21fdc7a040d7a482035ab26d6531ffa593206bcba7171e2d845bc80d7033e5b7283ecc6308922d2c83e51cf8b56473ab70c0c10bad473ea3685d486e32ed45e38bf117422dcc5c5837117ad31ce2d586191606170444c86f5016601e207cc0f9174a01445bd40f981f249045488a9713aa25dc63991ceadbf13eca85807881f32abc07c8b78adbb0d346979326adb7112449a818d0c5a48fc00e801f09523b52b6ccbe916d62e645d68011179d4fd62d585d928da034425493f4adaf45cc1df56d5886e4be2b69cf4901a1344e3428d12a3db209c8f656d1a0ee3ce2b4cd69709465a62b67c5b10a564882b66c8270f595b2e316862502ba505ab64c81925ad5b1e41780792d8b134c7ee56c3888249f2b60c5510b395afe10d875aad7b277c3c856bb80fa01dc18996389bc7378c00b4e8d91ae3a3448c56b98c42147ca7056b7978e10545d05639ac720f0ab5ac2c1057a1d62b59c2c3058e1d62b58c2650f9e1e9a30dc13b0c362932b57c75310d93f0e02e8fc2ad5b14a44128c98ad5715dc2b98ddcab7b09841e0461bab7a186ab54c4eb048d5a9e2d885b32d3d5a96b4c8b4b18861d62b51c2cd106d54c646f9530ad431fe446f87b10dae54c63c395311db95a7e01e803f0eb9316626b8c58ad3b2e0c1788b98a64b4c9461650a3a1462fcab4dca4d0c4a4ffc01f803923661412b4cc75d1ffa1d5ab4bc5770ae61d5a9e3c57713e618b409d968b278d5a5609c81910d2d5a4e44686270c5a1724a8dc5730a015446188951107760f0c14c951aad2359ac5b9568f8dba1e22825c2f120955a3637586ed00f15a2e37586ed00f55a26b20964a9ad70c4c6b5568791ae2474b42cd931ef55a0e44a88912d0309ac6b454eda05e53bc20a94ec9d5b235c756567f853e07fab3ed59500c159ee44992010c4d59e614a964b078159de526826704ba542403c5675975a2ebc5db8bb308b22ed2b39c6e904ca420c3d556719be6189ab37d6650e461534030566d91ae3652ad9d5b317a159ae5b68b7108b22daa31ed3b90c795216a428bc0acd350cc48d5667a3f60f02b32c729053e1c8ab31cba329122e6ab16c07d00fe58b2930cb85171a2e2c9308b82acc3017402d87f292fb2b6458a8b4d12f9597e5688b0d168a25f2b2ec5590fdd596e1709659841e092a4f9c6ed13e55666acc83c092e30f144b856578f6a2e1a878c31121e126760ff899cacab5954a6e891cacab3d74543454f8a12141c2a7859ca9570d3483094aaaca72d1c176523f8c5a48fc313565183b20daa8c4c30b08764622a00d4011065))))) (q (q (q (ReplayFast.packedGroup 6 0xcfc60b9344990b0ccc51788a90c2e16ac6199741118232cc5389139113928be19986490fd21a14323859d0c324b3c31786870b5628bc00d801d002a5bcc6f085bd0e86324c7528f6d162e02e416c82110082092c123836d072a07849ef910b19093a9616c82110eb61384b8e824a9bc33a946f097409d4b17cc7b680c104620384a134de191823784222830f04363796b8e83629bc34d0cb8d88d1281e180c1184a2f8d0e1a145178e1729e528be19986490fd21a14323859d259e16ac51784b50b7a1d0c03c8b4319275d0497c9224968723046598de0945f324c444888f0b7e2d0c222893912ba3794ba0820f145d3796447948d29a20e2c7f34b4384622d0a649cc9316873db4ba088c11685324e30185d70462230c222893912ba0b6c1c580411926083c07d90c494e332ccbc2423194e22c5c020850b0ec608c43894a7180824efc2854a438c32191c2209703240224e2199c6870d0a54542d58a71115256ac199950b018e175426e84f51eda5bd4ba04481aaaa429c95f4333890216ac53895ab1eda22a43438333096a533c99d8079065e0c1cb8e833c866737943f485ab14e256ac7b688a90902174455f946d2e8222a42d588c11966227458d830706620ccc15e82c3007a5b1c151851f1485379653884810d0e359ca2e89251d4a12d499d84f509ba01e46f294529d4b16ac5388d67124a5e3c49695ab090240dc7f388a9157e51b4752830306d6227410a84a900795e3e3b18c172d8e32cc18391ac9d4b56ac75256bf894640325a1c77904225b1c379875894e312043438b431112223c53896bf299e4cec09880a925225e3422291c0af1b3db4bc0578b91a230e460a56bf94e2007400d8b430b5641047b697411112222cbc08445291a086c8728d530eb213a42e9528598121b5c5fd4a719686228424080b90d0e1a1494284b50b865c4403c929b182e29c4b7452f980823db294dc88911163782942d6bf1eda12045a180b925f24a6c44586870d0a5e2429784a325095e26444888b0b5651b42e9978500f230b410b978789d21d62bc2c4d309554be62d5805d200218ac28f807925f25d02b5fcb4309021a142d586030ba65afca365783841e52e2b5fd1b30c065afc29784a324e15afe8d986031112222c28f807928ae085cb1fc7790eb1515e8069270a5f322244458217277e1d625a1c481017216acb1f921d1eda2d0ca6785d509ea13744668c172d7e5dfa5a1d21d1eda007400d86850b562afca3680a5014214bc2a6967d25f21be45a19780a5f3230497c843728ae5e069a1977fae365dd6a0788d0ae372e243b58b82a5f3257497c9724acfb40dc78f8912ac7f120405c85ab2c7e12d4a6780792bba17547b684dd272a4a6ab1fc6852b3612042d585d1157e17cc301946d27ea14bc251801f2e823b5646090e51da9566e02e84bf1cad120634386850902545670b801529e7005ca5a8021198a31d2240c6870d0a1104240830529e648449d983bb04ba58faa79c5ab2b563db418288a9097e542cba08c3119671bc4379807889031104a8a8c171966120444489252b364baca79813b1939566e2d584bf2e3512066599515088216ac24092eb2a0a562ca795505911e566cb3e54f38d0a1a1c97593b300f212d468fcc170b565c6a240c4412a2a305c2d584bf090218ac28f8d1f111e0f0c1338079208250328e3cb8717123e0c5c550418182180c2e94d1f897e017c02e85ab2b165412240c4411966017c82084bf00ba24e468f86870b56188409d95051116223c24084ab29e601e41d88710890312fc2ad805d09ca471c27185d301a25dd41dd847d23121202bbac2c30576091a240c47d090248b2659d515182e32cc220895d1272230ca5f4e578b56174472b8abeaa2b32cc22086870d0a23047d0895d2a2a5dfc29792eb2ee95dfe4ae805f2082537c03c8313027635acacc82c3057611f4bbb56b98be62342a8ac5ab096a134c378876109560b0cb5c4cb39a3e11042d588a119ba54545a98913124a47e41f683ef097e541465985d12df6006c189921d1ad617cc6a9977d85865dee1b59724aeef1de41224d1f888216ac3f48f2b2eee56ac1828eaf2436347c6b38f6d1be6099c161813b124a0dac03c91ad1af61bc4bbccc1711a95dde22086870d0a32ccbb9852f23f25dd655d93b300f15dce2d584bf0a9a346c3154cb39142007425a95051a3632cabb8c2bb1c5d5dbe84193e0ad9722248ee8437127d51feb5888b2a033424c45485ab010214a4b65807b0f5240640638e2f28fd5db620e86250c4e148c0968dcb28d15dae0fe908aaed310e44ae57678dd25992bb2cc032ec730ac60649b9905214a464c89b8aec316ac31390e1157d5d7e7168a2ca3bb222445091dca0af251482b5497849e525aa43d48707495d765e08c03175e3ae45cd4eff9dfe230c8f1575b8f520a3c43649db94024c144ed8df8a6b3380c6158020a46f0e1c1b24ec9924a24a449688a10c921a1c2d58f55246e43c470b832b235a4d6476487d70f5218ac1d88912a27b180489e4f17929616ac31f862519ee10bc09d8f17127a369c49d8577111220d42e885d92cee0b0430083bb07be5b4abacc38111a15d5e1e293b2a9ef0c2c89a843f0aee53dabaac1fd0fbe1c9a47ec5ab0c92189431388a1026623f489a843f2436520487096faae9310fcba457539c3e) (ReplayFast.packedGroup 6 0x8ac185843f1cb624ec9d7889d12ba039c9234f5b988a316c60b80110b564d7c6dc955f085e4f0a62dc0112ac65e32622c19f0c9200442d586030bae03046228f5b18b608ac88b883498b700440cf86490c06305c967909f222e3a144488c5b04c249c421794bea4e33a1444a893d07760f844ae51178af615c4938509f982e067c3248647002216ac41a8e8526863c94316967b247e110ca734f258c3a04e4792801719893d6e008819f188a19242208de5118608ac18582cb297137960cf862f0c96191c3248c17268639649d887e91bca321454888ef076e23642fa8bd2990b292c3899127183632143834de5981a2e2c5d08eb1180532160f08f5a988b180c3248647259e16ac4608e85105a16741188443027258dc316923f12ba128c7f094e125d6069c086828f090d067e00885ab0c4a189c5268139033e222c44488a11d0a520462290e10ba617ccba085ab2d864efc9924c458b5600443138139033e22244508e850c4a15dc7fe94810fea4ec444791b30a1a180c2e982311cb2305c41a909f254e52e41e28c2129ca23643c38c45279130865c5872d174108c6b618ca5002e58bc281419f8b56004431381330c4a46cc5268e5727fe3c1ca408573272a305c0cf87e90e864d0c2f98faf1ed9067e2d58625149a189c0998e5729024ffc7838573272a305c89a9743297d004611884c3114a1a1c3428011259e067c61981fd2e720b6c73a91fb277e1c9a16dc6eb0dda1b9cb469358833f0044967823109861a1c342819f18423db47918c85002a10dc16d934311a21d8c1b6848723f651ea642c6870d0a4fb426188a52d1a5ce20cfcc8500221924967862f04621a1c342866118423db40cf94272e4a067c4ae88c3088a0c3c49c8ffd1bc9067e5008a83219637e4522918d033e445aa13c4c3114a5a349fac77f2cc9308600886470462130c45285ab0c06175c0608c2122731a1c3428e17002e4052642c0110c32191c967823109862294642842f29c2507c148829511321caa642c0111ebe3214885cf6d2e4932160088f5f04621a1c3428c852dfe28042fa93049ebf10fcb714c85898622942d586030bae0304610d68d04671dfc15740118462130c45286870d0a16ac55f8c2104662bfca858011190a51b48d982412d7e4efc282966f0dda5a34b174c85846208cc7ac85ab046222941198305189a30840088c1f0c06130ca858fe70d0e1a144ae8c85196f3bfc6258e02990b0c1422092bd2e4931363738c30802316ac60f86030986542c7f38aff114a2afc05a86870d0a313499c8c8b1a1e24b449288990dda1bacb468b53007a0dac0084233846222942618abf0b56307c3018c210d0a438431582330482442c6428cb7227202847af53df86fe36727afc6ab1ebd4be66068b89079a2eca8bed735175d44e62d588a50986307c3018e5727ea59046f0c77f223532de9558de0990b08c445285ab09862afc60f860321c218ac885823304825afc61086870d0a110465b8c85062602847af8d2325793d7e7af8b89281e36727afd3431856234461383731735321645284c3190a099c12e85ab00f21dfc7af4cb792ba32da885c6870d0a385c00a959b0a5d32de45284c3157e16ac60f860321c2110464282c7127232740b2917c848323043b89726846716ac11888a509862afc60f860321c218ac3428c4d267224b44948925196e0904297801d003e1bac44e83151c2e083c1194de197125cbc5e24d6b970a5cbc5e04241914a1f94b3e42338b5622942618abf183e180c870862b11320294a02959b1fce016c297801f062a09d41b082cf048208cc3944cb784624ce4492892d114a130c55f85ab183e180c87086870d0a27cc65b8e17002a5c24b1c4cb784624ce449688a50986321416185ab157e307c3018925189a308465b831301425dea65bc5ab046222946108c1f0c06130c55f90e1189a45cc3c6cd472e491e2e3c5878c990b35ac6424481aaaa3cac3f68ec3090108c6343868504625452199ce79196e14da118c3331252290c49a892f0d0e1a142d5882f182e08c4454910b096a12fc84091390c563784389934306da3db49618309060e331289cce6f00f20c1c44e81d326de447e90893b2a21708c44548333105e305c863cc3326853786182941e84630ccc41782c1058e24a452187e90d0e1a147fe8935125e1fd46f086470b3a08c42de87432dd2431697c9740a06f186496794412de508c630b862f182e396452180b90b5640dcba085f31eda2c5c9aa823128ae1c4c1b6837d06c20d8c44c888f0956175c26380fb0e6e123c5298bc7218e2e9281bc6190c8e5b8ca524de1866620bc34385ab1bc25d047b680c120824cec09880a925213786199882f1252290c3f486851bc21d0cba085f31eda3a9602096e89bc30ccc41785ab1bc25d042f98f6d0ba651b48d996bf24e13786199882f182e0b04163892914861a1c3428ffd126a24bc2d58c85111e0eec1e293430be63db458b93550ba652e46f092c10e260db488f4de1982e4ec400f94570b021cb45d08b9d2ca62e7a642c5ab0ba22afc30190e12dad290e32488a11ace242c4879773145f0a843f643338d0e1a14a8a8a2f0666192430c86470b56290c6428309018e02cc649900f07264b0a649c8c32c4532161998649148628bc45487e9259e321425a94cf0e8601e418381f11686)) (q (ReplayFast.packedGroup 6 0x4dc5759534a18f00447d6927d11820c5446685c9259e192c26187e90e86067c25f84b50b56431c4168e1f247e440409b893b2e3e54d44ae889d041a4f44270875ca18f0c5426188cd1f5a067c008927d118216f43f487430172533c2d596ef127e24dc224847708f636f47d590c6919b067c7d693cf062a130c9d880b9095a00442d586250a1a52041158f5b2576305ca1588cd2792520c58b85f5079a2e9a95dc5ab0022189418a8f070ae63eb4a40822b09861fa43a180b911821d5c9eb888b243a3db4863d77f11993eb618a84c3033e533c88985f32e820c542d580110c9218947839481033e533c88984f509ba5d0c460875b0426580a18ac011062a229416d8647259e067c23c802b2cca1bb432585ab0dd654d43248fad04564ebca2c95f7273a4aa42eb90c70be610d495588d117120df45e250c7912224ec923895c9f5b004418a88a505b6191c967819f08f200acb3286ed0c9616ac3759535113219247d6862d10f248fc8d9850100fe180c2e095e69f5b2294b3286ed112211e405185d70be6180c7a881f90e4e47ec14d8fad11a20db460d84911256121a7d6c937127e257423b8437043a09126f2c1f9048911e63b886e72cc90c566f2819f002216ac18a8c17005611e48d9861d10f24d7c28048798ae6128c91f4479862a3794325819f002216ac31692a908f204dc051974125223db223cc5ab033e0044954862d062a305c6f2864924421d149d78183222e24f4444895d26be32146dc43159bca191c00885ab218e18b48d983150b7e11e400e887888f3379418a85bf002216ac863862d2366191c23c801f10f314bc3bc969288f3379418a85bf002216ac863862d2366191cabb84d30ef2140218ac0110b56431c31691b31bca192493e88c1033e1fa432392cf23fe09dc18a801d2bee14bc49b893f0ae6257423c847310f21de47d682a2a3ff007c29794590ae64e5218ac0110b56431c31688c1033e379432395770de222745368314a18f00446f2864924fa2304863888b23fe04dc00a882d0ef237da8ffc5ab1bca1874863888b2f0a16fc325819f242a004446086490c8e48843a29015030624ec575895d190a5e32863cde50c92004493e85ab23fe04dc00a80a3105a175c11590c6a3ff379430e80111182067c32487e9259e16ac910971f0e8a2274bc2893b11620c544ae81d103ae1de417293d10eba41342758db89bcb004416d88890b56189c0cf8de5182e445c9ce935f0ba5445e9d7818d127d379600882db1112222c2d586271a3618940cf927d222e016c6f2943f0ef25a5a6f2c5ab0022189c0cf91171a360b6c4478889031a060c49d895d16ae16ac313805b242a379416d51178b5600443138d1b24fa189488b81372b7d445e00885ab0c4e346c93e82db0c4a067c62e801f222e1d7c29785d32d56431a88bc19f0b560044312862705b6346c93e8c5d1112017428d813d242a574c0c6893b15d625746f2cde50ba6431e2f986032f0137962e390e1190b0e547e04c5d98ba23f40309577025a006247ec05d0a3e01dc09e42db8b56572cbb0419f8022067c16d946511fa316e261830511524b3c32381fd07ce31148638de501e24ecc00c85c1202923f600882db033e130ca328305115216ac3128627157e04e447e805f07ce431c6f2936a91fb1d7c2a688fd03ea47fa47ed5090efe5a6a16dc19f1152004416d84b5097e23f43f48743190a4b3c2de85cb18b65bc40788c17027607c47e44c85897e484425a8305115216ac31293ff29e214bc2bb826103e23a1415192131122321247ec19f05b612fc90884b5060a22a400885ab0c925d0c5a986252b564ffca78829f0a5e15dc2b988fd183a4e547b69778a18f1104aca42db8022067c16d8c171df722a48634c85844e524247bd6771df50b6e18288a90b562304b618c3118661bcc37882db1d0a591441694b50c365c1216dc5ab0c922d4c312950b0a9a55da0cfc011033e229426188f70c920b6c64284c3114a16ac461822b061610fc44e93c7106a557cb4642db8022067c45284c311ee4b3c2d582db222e379409d862d236615cc3bf8500a22f0b6c0cf9117254f1dfc95a52718032405288bc5ab0022186c16d819f114a130c47b8647259e27cc80a86eb27e90b6e008819f114a130c47b92cf213e379416d509f8c06006caed4de589862294b4593f485b717cc008819f114a130c47b8649190a4b3c2d5861b05b62244b9c42db9d0a4ebc16d93f4990b130c4608771257523de2d58627149a04cc72b419f8022067c96786470c9223dc444888f0b7e17247428c45190a379421f955f1276257497595051ce620d41308c5c9bcb00440cf864711ee16fc2e4864911123a14967888f188a321460b940d0022067c32388f70b7e172432488891d0a4b3c4478c45190a445c6f28834990b20b42ce8230988b110c09c917891ef067c32487e9259e00442d58c45096a16f43a18c5b182e321447b940c990b230c185843f113a24ec37c81d912ba0984ba248f78022067c3248c450b7a1fa43a18c5b182e39642e584b52762191c325862f0b563d6c47b8c8500fe0104948934d2c4a18b2642c0110b56186c84f48f7810201f4642861b152201e4bab88f69eb730345fd8b8b12062e8262dc5ab11825b0c7429481105a18b4a8796f8988b067c32480110b56311462d8f5b1186) (ReplayFast.packedGroup 6 0x5d3a11bc8a9002216ac09c955b060a10bc6558cb6846301f47aa813c83a316ac068862700220b6c07c81d1026e370a0e8c5ab01a2189c0e890e10ba617cc00882db114a08c4a049740846316ac068862703a243842e985f300220b6c4448d1b083a31b409c8e852c62208c11b802083a316ac31291b30022148c20e8c6d0c06410480a9631281200ac0cfc4d90a0103e641596ca81a3004434286870462034430b819f01f222a461981d11c2e2d1c00b8015007e3a74ba041d18022185c0cf882b16061bbcba0419fa59e192c45286e91d7a420c845882b2c1103e634280d10c8e167400880f90c0607444458b03104620ac70b945681f3067c34280d10c8e167430b8619259e18bc1188687002216ac7918f6d0e9220ac12f949316061ebc8fd889111321bbc37a86f7094201e4346900f01661c8405a850123ee102c21b8371183603e23a4c6870d0a4fb2390c82b18e61bdc58141d18c8e00442d586030bae030489c882b16061bdcb7340d1846200442d580d103a222a457f8c33157e51b429180612ed65d0218ac07904be1bdc18394d483a3034411886870d0a00440e88889111e0c547b6872121964d5c4684721802208c406881d1114a0c54447819f2f1a1a361078ea31c7e2572242c48509d3017402d8b070fe614ac9b94485a00218ac295852300f201840f582090901035e06b8ba48903223c44594a2862b16ac30185d328da14ac8d9945683a31a1c34285ab0ba2180c0e890cb27be46320e8c2310b562afca3680110a4614ac0e88891062a1204062976f00c1120603c846f8efe4bb20e8c011046216ac55f946d0a560c54374889d014a01e40e893c10e510c560688d1e8483111473841d7a81e1c845ae40d1802216ac46086ef10465c2c18a80d11152542c7f78b0a81a316ac00886ef10465c2c18a88c10462067c343868503ae2294120846f0c4212042e980d101425e34222948c81a31bbc0688b0b00b632d4a394481911e171c24080b3201e439410d9786890330b458584e9253511be37785ab28da1eb42e982c316350c5600e852b14e1090637785ab0c0641042e99789019614ac2918b0b00c209a4a39829f2491075e00888230dde23042d585d1157e32aca3680a50a5601e40eb8b1a84631a1c34280111eaa58c470b8b47002a331401f80211d3a08c211bc0111eaa08c66158e02833f1a1c34280110b561924ac196fb0be6067ca36852b0a4608c411b8aff15a6555211bd0572e821ba4a0281651f1108c645088c119561bbc41180a50656371c61684e91685067e4508ec91f4d043699c8a42802316ac008863f0cfa17fc67b91232e2618943f4810d1e0e1d0c03f858f0ae61b1c36485091296055c02081b4821b16ac008867d0c7e189467b85ff1d12174c444888f11520564870819f273a48540d491e9222e0634364893f0b2a5164269823129720d943a4810d0a0d08c660d87130ec645920cfc0110c7e19f42d5862519ee3a2445491230272067c78b8c1729ee52fa0cfc67d19ee04e42ff863f0b56174c74488a921c2222444586252d8631640cf852f0b1e135436481090a05067e33e96c30a3616541188dc680230c54454819f002216ac11b84c3097e090423784851eb61202242c237098600440cf831508de305c25f8241112a12149a187131eda0db49614485982e16acad5940c890311bc26184bf048222a42d584810c961214a4093af2bf24882240c4c3115216ac31286272e3250eca4091171cde112449b8c25065e11dc7ed446f898612fc12088a90b562304237822b0606520444e86250c961d32237c4c3097e090493e88c10fd21d0ca6784b5115216ac196864b0b7a12048d9861d29023c1c8ff8879127e580c96c8c250a12088c2374481918222a42d5862d090204dcb8f868d00ed12062d5862d118222a4a1f8ec314c2580a196c8c10c4a50eca408f072202112449b93d71da211dc184833c8483533c45485ab0c92189c3129439090108de18a88a9033e00442d58aff15d6090411b88c306062274196874d8456230c2d5927d105a1bc43a6923f2dee0dac0c6943e84832bfc45485ab048200ac75588912cde599496786249d5700ac57f88a90b5657b475592cf0c8e07f4b3287270dd647ecba64eab8b56189c88b9532848322a446082410ee21b9caf697851a9e5a7a11bc2370659121645485ab126e24fc4ae847708e610dc21c8fdb1c3e505c03d86f91a9d0cb660b8efb062908de57587e9033e0c5457f952d115200442d588c124fa0cb49678647046e20b470f8eab07e210e449d8fad0c3a47fcafb827701d2065c24295649f5b18b409b971f2f0a227418395349d570c54198c8a9186654b4b924237a4fa230457f88a90b5624dc49f895d087211dc2398c591fb608dca9a432d91822bac0cf83152a5a22a400885ab0c4a189ca8595332b722afc7a8971f127622744ae8307065a0cc447e848705ca1d7a575c3152a5a22a40cf80110b5619243139743284230cc57591171122230c6458d7b2ef12bae2d58649115230cca8594212e8654b4460971f235a0c0cb9248cdadb22efa18ac315098612b40cf80110b563eb4466862f0b922bac72c8c171d56230c7adc22b1cb64ebca4092209d571c4c9d88f5b224e532c7554aeb919a192c7d68315097e12d40cf80110b5649f4863822b105a387c91f96f72202))) (q (q (ReplayFast.packedGroup 6 0x305c73894be83a3432c8e68b47002e00e4010803f15123a7470197410bf2463496381d080570044068867d19ee448cb8985ab0c7e31b420e80f90bfe3a242e98889111e43841159633031a4ba401584d922c908ae86594b5002e4d5c2f641d19b8a37e207cc07d105608c403c86f709d1034600885ab01a2130c25f80f903a21a3460b8485061208ac53d84f90e421ff409b964928191ff600a8dc310524064967472181a2130c25f80f9090a00440e8822b09f220ac60e889118b113e623b87f28457006c2d586492a8e08aa242c0d1098607443468c1701f222a425f84b5002216ac242807709f20c1c73881f118461d247b6872123851d264548960890b034407c81d11616130c00884b5097e12143a4868d115212b42d58a83252e30b44ba88c31eea1ff45498a66985b305c00b8cc520252c2e00884b5097e12143a488a9098616ac03e8f55105601e4a3983070fe60a8414f936f0682172c313448591521924aaa90a715a637f4067847b860e0c560f6834083a303e445480d1097e00442d586850d0e074418480c7002a20ac6498315243a403c05986210262018481e847785420a7c73a431591524b3c30b8d1b207908ae06388a90c92415caaa90a7243a06ecb0e8ad283a31a1c34280d1096a130c008819f182e074400b8fc883a3004406884b5097e03e40e886870d0a130c415807928e60c543f941d1915216ac3249555222a37f44928fee81f3034400885ab045612140e885c901f231b4a25862683a32c2c06884850d1a130c008822b14f600ac60b85ab03a220a400a81370c4e16f4b7480412819074658581d101a2130c242868d182e08aca06801114f612fc2d586032c3648740608061185a224449f893712ba10e423b847b002a045c29492a8985b12fc261801112622c1c00a861d01be34ec44a893f2ed224da585c0d1098612143468c171616503260ecfb727c25472585c0d1002212fc24280810b3a1a341158a7b0056180c5754a7b9eaa347a346c0110b562304b9492e90dde208c63693b709b90746242822b01a2130c00885ab0c92189c90e80af19560742242c22b01a212fc26180110b561a1434380151eaa20ac242888b1112223c45085cf160e18840598a7b0d1a130c4508c170b8612fc2ce900f287a305c9a18b1726aa1b5457587431cce1ebc4ba8a930e260dcc5d08da9171d29ee26e8a7b0fe60a6c14a8211059d29ee3a196b30f4d13765a596a509be1d82242c0110456034426184dd1eda5d043428687002a20ac2d588c10dde32ac58180a5090a175226ec0d109861374008868504561a1c00a882b1eaa198425f84ad2c364874030862f0c32185c581825f29261b4c44c86ef0f5e47ec14d829f1a76305c06980e114f610dc167820116161c4c893870512ea2a4c9a18b171b525482585cbab17662de45da8ba7171e2eb467485f506e63f9253dcc1d0e25137611586850d0e005400880d1105613742618c170c924874a0644dd8b5623043778cab014a444c242c4dd09ea1d5a115c011090a08ac3a4c5ab137232da27cd4752a3908ae11580d10986121427c81d08457034430184c3090a13e425a8011045600ac752422b982e08aa27cc4b5002216ac460972925d21bbc4118c6d276e5a9426f8c2c890b034425a84c3002216ac3428687033e13e444588a10b9229ec5858f6d0e9220ac2424b0b8022034425a819f09f222842e785c3111e222c34386851d4a12fc25a84c30e861fcc14f805b282a473494844f989f22c2a62dc6870d0a1bdc00b882b16052c2e00880d1098612d40cf81d089f3004406884b5033e1a143018ea501a212fcb0d80610022130c25a819f0d0e1a143a184f9053e0a6c60b9343198a005c1049345048529ee60b8685045758c47e441d19eda5d020cfc6870d0a23043778823185a5c2c58584df1685034600885ab01a207449679729033e22a411580c70bae17cc62d8a7a9a3747ec95f4c5b8b563d544dc926a8457067c454801101a20744b9492cf186608ac53dc02b2ece5d0211bcbfb1a9a300a115c0111eaa26e4b18963318b6346a0cfc01101a20744b948647259e08ac53d85bf046e007468f802b1d0a20a42ce819e9d0b2224445801123ba24fc4988439002908de0e88a7b0b7e004406897290c8e08ac11b802b0b5632dc2ce850b114a431253dc0d103a208ac0089729259e29ec68f802b2ece3a12755c8c321d93a1600880d103a25ca460b85ab14f631cca064d1f937258cc00a4c738c065b8253dc01101a20744b9492cf0b5631cc6dc85f314f600acbb385ab18e636e42f98d1e9ce3230c8794d1f83a2034400897292e81346e00c9705296929ee00880d103a208ac4dc96312c6646349f48a7a98e703440e8822b00225ca432385ab0c0608dc6398cb780fe14a49104c7380561674575c041244908de00889b92c6258cc938422b80225ca43248647259e16ac040807d1eaa20ac07c859d005608ac11b8aeb003a3164448889515f603ac26c861d2dda140262cd715127d2bae008808100fa3d5411b802b04be20acb67807928e60a7c14d8fff041210dc521c397048908de01585ab0c06175c28080c12d9e13620e8c0d1002216ac636841d0c4a189c29181d1115256ac57f950b0ba22afc03085f3016a08c411b95332b7201dc9748fef060e07c4461908b18461d364668721a86e) (ReplayFast.packedGroup 6 0x18416e80a9015e08248408821243a473c7b684ef09ea21c4492821584825c92052c02b00220294452877b042a0c24a8580c7259e346c3c6421580560294008877b0d0a1a1c00a82150c964b3c3f5964e842b00443bd88a5104200742d58209157e0314a3687eb0a5e165c4d740a580221a14343802b002a20842d580a511520c24a8580c72a5a4b3c30c85d70166346c16e900f1186396c3ba821b042a17b2052c0110d0a1a1c0158015104216ac052864b259e0b7412d8949086e1e04435893923f622242468c73204d096e00886850d0e00ac00a80a5259e0b7430c88210b56096c44785cd016609d47b6900f088a1e04107971d0e3509d612d802b014a16fc444888b0d0a1a1c00a801d00223b5c3c0900d22c9096e00886850d0e00ac00a80a5259e0b7400d801d104216ac6398f6d2e4a230c72d830f088a09043ba821b0bda354c16785d715365aa2052c0110d0a1a1c0158015104200742d58209014a252417184370f0224e47bf88890a5e3fca052c68500561a1c00a82090b5641040088821003a006c0528889111e096c22282411be618ac297805f04ea074212dc02b0b564104885421589c621b2052c5ab005641047b686850d0e005455f80a1014a5c9446196eb1cb5082600e80112e1e04ec55d831308820ef429785970a9a510c7e1402b8d0e1a140088209098612d40158b47002e5064a5a803f0ece17b4701402b841212fc25a802b11521a1c3428011104201e4183911f299e1ff432592cf05ba07c412d8d1b27ca08543a1886d231e3f7c2798fb922151ff63428687097e12d403c911f060e22a499d871183da4dba104c02b11521a1c342801115fe30cc1048e17168e005c01f962f0bda1e04282859700c25d54388478d83fa1c9a388c6850d0e5cfa2f6c819239108260158aff0d0e54b40db8fe7115230cc0088209259e0b742f68949086e0fc424645edae4a230c181844504635c741b2420980562bfc343952d036e22a40088abf041225241718437091e0cd42464209805622a455f952d1fce30cc2d5820928da5c94a8084dd095201e2104c441060a5c94461836506d60cd416183ba80571a1c34280110056130c1049419296a1d8c3b396c91c05082601584b50022208403c82090c964b3c2e582dd04b6085411884370e2108c68c78231221508562228215059d082600888210056420425f84c32e1e08244a482e3086e1e04438893910d613bc44488950fe2547c8e74209805612d403c82091fce3db4b9284dd9186111410a830d06d50826015933b096a01e400884c32e1e1a1c10494cf2e2240040ab872104633f7c115c0411f71082600888210d0a5c3c220826704125442015c6870d0a00440158e17002e331400b962f007e432c3c085070c064faa015c0110b5600ac452877b2d1a0abcb2196650be6180c9678abf22e60b841158949086e5b4a115c685259e16ac4528abf21c218ac297801f002208c413a9725104208aa118d0e10f1900ae00888210b5600ac32592cf05ba1e041188949086e21ac49c91fb1112122424690270222042c2eb42318b56004401586170f024b3c325970f0d0e463c2f6823105ba208426e88c3088a1c8410781d11fce2a6c12d82950482091c03c886d1132139c25544dd89ba442a390c38d0082596a26ec62f1fbe13742e6929089bb306c92086030bae02d42428bfb278a1372118ccb3046117b6008802b259e0b7430b86190c5e2084b8785ab08823d7c12e941f206e3f7c1df8899111e0bbc53884ab078a47ec3c0886d09c6139c6dc85d7023602d41b6848509bb2fdc5c18bfb11b24422242cda3090900ae00888210056222426e894923c91376008802b042e223c44484dd0bda11143908fe704811c862d586032f06174a2f6c0110f0217b4885471b848a2a6c167468d85c2016c8c5886d09fa2674104824a8bdb16ac30185d328da5afc8b242179112222c7048775042e5b1a26ec5ab005613742e986031fce17cc220888f111217b4bbe83c28bdb1104015888f11121a1c34293f30b5613742e9860309d317ccb9244dd8056223c26e90e122e6566226ec4410056223c008970f019613748bd959889bb00ac44580110b5618841188441111e2224343868527e6306c00887810b8e02d4220970f0d0a010491285972a0a0f1438984dd09d213e660a88d089d31d9c5ff87b5180513762428da317ee437c5c1969d11b20152242d35511a108c6bc28e09042e01e2015c01110421a142d585d11cae566c55f860300b602d48b981590c5614bc00f84a9094600ac13a8ed50462252417184371e9108c641080d1045711140e8c2e11d0d03466b585d10be64d0c3b388cc805716ac2e886030be6004441084411a8e32744a49724802300442d580d10cfa18fc8918cf718da17fc01581310e36028c09b89910ba650fc4458889115220ac49f8437011e111426e8c1901f3305c389402b802216ac068867d0c7e189429191232e2633dc20e8c6d0bfe00ac4549527254a03e403b93b7030639c497486cb182e252c9e140f981f252d400b939d0042556c3b5842f087e4b7a015c01101a219f467b91232e2616ac31f8c6d083a03e42ff802b03a24e2403b93b70306062c37b826325d21b243658c1709e6252c115888f0b9e3ee4a48820b278508ae068867d0b56004431f85ff19ee060c365894b2246)) (q (ReplayFast.packedGroup 6 0x192c96782e91b9250fcae99101091e4c2c1ca871c85b72524a408f070b22372443482e90fe104de0088949097e16ac975842f1b4e189431692cf05d23b12088c0a5097e12d401580110b5604dca6781112902208440f86250c5a4aa4ae9864b287e233488095350456442c46188b104160daa088c137014a12fc261801100561e042d581110c960b6c88588c3284624fc880887885b7044405285bd0c9604dca6784b5005600443c085ab00820b6c03f85912522570c28442db8b5648fcb7b929103063ee2088c0a50022130c01587810b56189478381111eda1a348854111805616ac05286251e0e00442c885730f02044209bc0a5096a00ac00885ab026e5204410881f0c4a18b430d92cf02725d242e49032826f029425f801100561e0409b864b259e172c27e82db25223db43fe42dba26a0044b8785ab269a03b41899679166504de0159135014a00443c085ab0c4a3c1c2b98591221604463018fae814b00ac00887810b5602940888137129230fc16d8819103e193c32592cf0c8e0ba470f843912762244444966514ce1c767b688d12686449ca07871c94cf069c87f464f8022207c2d586272e66063491a42db802225242d5864f1d26192c967864705d2372470f41378222029401580110f0216ac09b864b259e191c16d88a50fd607ccb3287270dd60a5ca9a88cd103e164443648cdae56387a16dc2db0056004488588c3119a24fc40c899d9eda121624288d0919b044409b82db2216191c32580a5002200ac3c085ab088e21e670f8f6d0d1b23441928485aba21d0c7198b82864b084c96c42db826e191c967864b022200ac00887810b560b6c45287eb03e6599463986eb2a690b6e30181370c8e192c08880a5005600443c085ab05b6230c3468e1f088e24fc49d881910b22baa16dc603026e191c3258111014a00ac00887810b560b6c40c881f1c3e0b3c020850b10b20c9449d91ef2db6061c2e68fb8864b004409b92cf2e1e18bc08882e7248202943c085ab06490b6e30181370c8e192c08880a5005600443c085ab05b601fcb7782cf008212140c684e990f218b2242c011026e4b3cb87862f02220b9c92080a500561e042d5893f064b1364444801f0bae087405a824b048e0db40f093791e322a444ea832508ef2c5c46842db8c0600442d584491c3e24fc057888918e6488209bc11100225c3c20080a500561e042d586250c4e0b6c444888f08ee37cc24284e9103e48d409b818d12760dac1b2884f10b6082c1108d8718b913a624285ab0056189c00887810222189416d888908ee43842e98df30be62294447888b023e5c3c9e780a5127e102c223808f25aa539c274943f0b22146c03082e710da1ebcb8689f7271e1d0e71993e916d513a602e918b0a5e16442b9886d0a0a08fc1148366890b16ac015862700221e04088862505b6222423b90e109d2174a23bc6030ba602bc9ce818d127624fc42c881924310446052802b00221e0423b8949187e10bc242893d1276207c444889505b6192c96782e907c2311424693b309120064b1781b7007e0444283471b83f24b3a23bc011005611dc96797490e36442a242c0110b56427c3a14477814a00ac00887812e1e16ac3128627149a11dc09c85f329ce2334a2c857700be3f0c00b848512c309c473948cd80221e0401580a508ee17cc38d87fda26a5c9238dc0a5005600443c085ab0c0611dc32387430e3604e422184fd0c5a480449d887910b214023a1c61b027602bc316471b805600443c080a50c0611dc96797490b565bfc2e4868d8b223d922e4c0191e4a48fa27ec1390886480449f4485803240ca23bc5ab0c4a189c526813929ce02bc00b852f007e58bc2cb8fe2815f1644a8d40a5802200ac2d5808100fa2084af080a50c9602bca118477003a3b8491f939d2522442a23bc0110f022084052807d005616ac05792210c9604f443c94232bc2442c167c60322c9096e4608fdc815f004405292cf0056578441087812d86110489a893f11222224b3280ab98365bfc2428c14814b00ac00895e1104201f404087812e1e16ac312862705b6222c44488a5127e0afc222844125aa4e742e98603072e1a3483e813d09fa00746ba886c805700443c086850d0e00ac00a8821014a420405588a90612031c16792cf015e0b7468d894910d502be008878100561a143438015014a208484080ab059e096c057910a859f22a425f933b1576473c098806105ba11dc81a40af815622a434385ab0c06057c76740ab814a004434286870056005441087810b5602bc32592cf0c32172c16e80ab129210dc435893923f6225424684890166040c81340ab80221e0401586850d0e005405280af04b602ac885425b80224b3c16e85c90986208446184451cb6086c3ad82cf09b60a5443640ab815e192c8c780110056006c3428687002a007496782dd014a17242e585bd098620843c085ab04b61be4755929101562274492887109e648b42f6c36d09eb1c4c4688c1504eb1d9c9aa425b85ba084410a875b053e136c4364215842208260208246815f029484084bf00221a14343802b002a20843c0933b041204c403082dd015e252421b8871127213bc44491ce815f1a14343802b002a029499d8131041202a405790810b5651b412d888925223db410a425b80221a14343802b002a029425f933b0262) (q (ReplayFast.packedGroup 6 0x24dc49f813102ae218416480792c0a120411c8dbd11a1034603e81f1221502be03e808111824ba437796a4811f00ac7aa807d0b560284313939d023e107400888132846578404095592e1e04442ec888b11123dcc49f80b90f5e102c0478371208e306406b40a180221e0401588130d0a1a1c0508949015e385c00a8017198a034432592cf1b960406174886a81a300443c080af102605f48f185ab01a2432cad58a3923190346008817d1c16478a057c0111292556440985ab05c610dc85f80af10e222243258f49157e13bc2ea40a18d0e1a142d580a1115203448e68a01002e37e4b178dff231a0334301815f022903460158011020200ac05085ab2b563db40688ea32e4903462d580a12b5600ac45480110f025564409892d124a3fbc06884b500f20c2406385d5037604c4059925b201d06ee6e5806105ba40d2068c8a90b563fbc7aa85d92a165b7ca3696c72d7d0286015801101a20284080d2cf0c2e563a068c6870d0a276a050c01101a2130c3c0802b2ab2204c0508ea3015e0404b0d88891272023c9288c1909e9040601580a11d46442a057cdcb00c20b7443540a180225c3c057840101a212d434386850056556440980a11116173c0e88101037607640b580790c42067e13487ac8203004401595590142222c0e8805b1026067c06885cf0b8624b4b8780af0802130c3c08217003604c40ec941303fe0404081824c842f12d400886870d0a204c03c82691ffd07466e59450833f218c15d87a681431a1c008802b01a212d40f881bb2e1e02bc20081d1124a130c05081d9033e2672050c01100561a1c06884b503e23db405784c32ab2204c2d58dcb00c255cc81a93e100f2175444c86ef016a0284120874c83e34874b0d959f00f10746aac886305ba55cc03080792c3606ec0ec40d18d0e1a1400887810056204c05780d10c964b3c62d86171b96563c3d48b472c5e38bc09bc28f048d0346343868513b604dc008970f015e100434387810056204c2d581111d4606ec05c81d108160b2415f82c506e221c443587af0f92372c068888b011e1eb460c862102d602d402880d781ae2eaa068c5d90ba202d42718e9d01a1074640989392396222487b81f10bb104de3438685125a04dc70b90cb002a005c66294eb11a104de4968011015e00acaac88130b56044409b8dcb00c2097c9f0888b0dde1ba42ec81d103e302d406841378d0e00ac08881bb00225c3c0578401026e22940ec82171339076609890d4826f00ac08880af00221e0440985ab21ee176405a946d018a14ac03c8e7116860342088c0110b56180c2e885d31116032c6e593e129ad02be343868500563d54b188d1f1c2e3bfc6629276814b29442f38a4680570044b8785ab0f0200ac05280af2bc2252408884c3096a12fc09b8ed105b61894316864b259e0ba46e488cd2ba61d1424641118056004405789492bc202943c085ab15fe54b47b68111259e191c17483f11b925d4c1f88305085e3114791848c822300ac00880af12920294a968aff11521e042d586250c4e3d4408895b903b23b441d641d98b2e153485d4111802210bc1ef8d72815f0294454802b00221e042d581110c964b3c32380af098612d42e581d303b2230c18195011a3657940f888192902207c37c92a9273259420f8c8c3002216aca11893f10da44042c88e1e83b3442c01580a502224b3c32380af0b96074c00885ab03b25204410881f0c5a574c76741d98056029408892cf0c8e02bc2e581d3115200443c081d90b22318c49f88951a36579443641d98056029408892cf0c8e02bc25a85cb03a600443c085ab247e07640c18ece83b316ac25a96f7247e172c32392cf0c9622a40dc8ec31c3e3ee468d82dd09e621b20e9c8a9027b07dc07840af82224b3c32580a500221e0405787eb0f1902be09e80a50222191c967864b115200ac00887810b56074c4619501015e2064410881f1c3e111c49d8859094222a428085c103ee4542057c8c30c8e192c45480110b56508c49f84471c3e02bc1928e5a815f192c2d594170c8e4b3c45492212a6a02bc0f885c122a1074e19880a4827b0294a968111259e00ac00897492215044605288a9005600443c085ab0c4a189c08884c31e0e01fc04081d9299e175427b832d027a50ec7378449184a0cbc181950103a60d0209ec4bf1152004444a88c31e0e020403f813d02621c44612413d80c204f40fb82e7003648c2196d4cf0b56189cad586251e0e37cc04084bf11524c0c19641d98b560294ad5802b02223db425f88a9060a4ffca78921103e25c7419d41118b560294ad5802b0c4e189445480110f02542c57f85d10be637cc08888191042207c27e95b903b259bc37686eb11fa55da0ecd72511860c0ca80836b0952076437c44fd82725c0477f4111814a22a42d585d10be600acad581112b7224fc4619724822302944548aff2a1616ac01586270c4a00443c0830502720444b37968b189a1bb4375968d094258bcb1d9576822300ac0528305115216ac2e885f315fe189400887810222146c03092112e3a522a088c5ab0c4e04e4ad5811108824b5c27e41118b56189c09c950b2b561894008893f1182044427ed18d296a28046e68e0282230c14b3b88f705c23ffca9d9210814b00ac00887812e1e16ac05284c3097e0444af08949187e04dc16d86250c5a) (ReplayFast.packedGroup 6 0x3eaa585c4d10a052aee55d83030c060e5406688a9259a175c53085552b552aee30183951d9e033445492cd034e175cad580ed0aaa0c24530428580220a12544c2df2cb12a0e10882df049529fe2c5850494fb020403e82df04962d2c24347b7ab662f622f3c1ed041609222a1c01d01d9037e06f85e687bb29246fa81e30f6e2a3436b8ef71c4e150c18e83dd145a29ee4bf9079146529c63738ea094bb242c2a986d0942b15c42be86ce937316b42d78a7e9257195c853471593be0a1a2e2c9291256065a2b3c6e921061cac0fe81f52532152c03044f98b8a05648708ad320d50d264a691f082e70de461c410d8ace043427c8c0d173e0d245c48373137223420b8c17302e20d322b3c4f90e2a2e842d585670ed2300c37384c314ba3ad453845678e264d0c1b983790be6130c5c5856716e51c5627c8a7b02190d2632485ab07ea285463588910dd61c54af68e75069129ee53d8a7d0ed22e6c88885f30c0628e45b64a7d93724d0a53dc5ab0dce28544dc8a7b16ee44fc301977494f716ac4688a7186e60de45ae8603227d285632488a50b560fd46458c6b098a12f4840933b0e3e343c9fd834921d204cc183936e91fb17cc89f455f9856301227cc10d08aa198400880b90c0e13e46088c09181a2fecb91855e89f323f427c4a018bea30aa4edcc05219230aa47ec10d0c87254432193868abf237c3fc8e2513021b5c3d88a9f153a2a8454c8a4b14be29cc3838f9d192e2114141855f0a6e0a9c50a468d911622244478f991b8d13e627c85ab0c922e7c3468bef20b22f52346c37906e62dc4ad58b8889f319242d5868d0ed613e45cc8379224e56ac5b5468d8d1a2e5c72a8b928d1b19242d5871306e64d0c2f98f6d24522c5a086c10d11fa1a346008c0d173e312c4dcc5f322211a3608688fd13722e843468bc69373448c008895b2671043647e8c171372043447b49b9978a43445cf410d802204344638c170cc216ac45089db2b16280425689b8940322842d595832df622b43008d6722e6390247ec8fd0dce28045d08bc706ee16ac52ec71311a21d8c2f982ae940323f4373889f002216ac99c864912b61acc456945d098a4cec38c81332e8d23f647e88f713b70044a2e89db0d66256a4edc64911425cc247ec8fd11ee18fc2d588a113b6359cb96890f2b065bec8fc8601197e43aa4edc8a10cfe19ec31f85ab002222b435990812676264455d84b5097e3e048fc875f18d60a5414f83bb29be50c24dccc7914ba02e44dc898121a22efa4dcd0d11785260636b87b11ac2389247ec10d11ef2e845e3972321a10436008895b0219239e4608ef0919b00649ed41d1a39a2d1c0e848c9a2e22ca2458c12704b121e641594228d1b0ddc34647fd82de051c4c0478d8f721eec4bf474d918610fc49d47458032005400b8a7c8e3b07d43924711945a366c1a546f98b0e0b4c4e78a1c8d1b31046014687a32e2d3a342c6d7177d19f612a83a08c9f20840804621827248fa30dc20d1c1117b663a8bac8bcf069c7b545c9824e070c1d245c39c562e8228dc94926c913f682681cd043913de5cf8373171113d64608819129224da277c8c3088e391c00a964689c72fac240ce3317d111ee45391a2875b5c7404543719c662e62198ce33177d0cbe1488270865b07ec1c9833a85770c0c15d42dd91821af410982db1192329216dc21318fd0aee071923684830ddc61c4217a6c22e620f8c6f3041a112a0ecc76721a1074e63781f900c1074667590ca83771f4444f90a10e321caa0afd71d0223122424792eb1da20a840b084068203230c97a40d19c662f3a057cbc706ee2e82055c2f9117e3bf2050c6d711cd023e3bc96f48057243c89d890a80230044015867d128e550a015c0110056204c3c080af0c964b3c6e5808f12920402047c0af259e004401588130c96372c849956b011e0284aac970f0b5602ac068811100ee51a418480c70166064449f8891242e1e9c7178e74822302ac008802b10261e0405792cf0c96372c08890932ad6023c00a962f198a23441b6975081a302ac008802b10261e0405792cf0c96372c08890932ad6023caac96331a3e074cb17803f0b96170428340ab815e4b3c008802b1026192c6e590932ad6023c050878101a2057c03b81d1015624fc0c38447247206ec88540ab9122230c88d80aa83a3204c46092e90dde14f40c3844724721e9c717828f10da139c126839703770304115415f805600443c0808f015e204c967864b1b96276c088c5910a525d6a06bc8c10dde37da068d2cf0022204c3258dcb21265c3c4dc947f2c66099444c8b472c5e1ea430e83c105ce4bfc12340af8142004401595590b56189c05795ab1ea203444a48ed119f503462d5802b01420044409976d011e31b405795ab231a28046ff8df8815f16ac0158c6d011e028400888132eda5c3c5418627023e1e0486580af129224f4205842f148a487c3d79046815f16ac0158c6d011e028400888132eda276a047c0a100221e040159559102601f4af09423015e023c32592cf1b9606e40e8956b2ae61ba403c910b0c0603042f68faa811f0284008802b10263d5403e95590b561074313939d011e22a4a9985d5037604c40ad847b00f1023e04780110b560284313802b083a204ca118781015e57847aa807d0102556460d80d1111622242e181d11ee6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1524285403d85ce2044377803d00c23f945d18bc906ee1ddc11387591112224c3d2854b00b3152402c85f30ba1089e17388110dde00f40308fe517462f241bb877704521e942a48e2111a1016666f8bd8807b0b9c7f28ba317920ddc608877710221bbc05c805d007a01fc11387a70f4a09b402c82290eaa14f444991071c02141202cc77710221bbc02c875911263fba113c2e705a22f247f28ba3176e3fac24182f9079240e469d89f7040227a48778ffe807b0b841688fe517462f241bb8c110172074401e8bb71a76080496d403d85c207447d88fe508a201745e4877710221bbc7cb8dfd0f4a222494585750a4e016401e8227043e04bc9099201171a1b242f9917690cb3f945d1877710223d1417582e705c22f241bb900100c221940e8859317b23a9c7fc81af16e93fe646885f31ff140063e6859910d121967f28f4505d60b9c3bb8ba3179238ac40894110be6372c43281a51ff34a8c3684d3ba07234bc69d4f458eee20447a247558eaa3fe27ffc77710221bbc02c875911263fbc3d64ff98dde4a2cb538fee9fe74bac216848c9fdf441c9454fe7836618146424fe5918a084c3bb8fb6903b207440d81d09fbf17e49f44fdb86fa30e27e4cbd71d4e2dca7e3c88922dd176e4a88c9b0915174e2e9888d0bb539fe377881b129223044738eb30aea538c73f8c949f73135480b4fb78dde457a7d7c6ef1bd93e8e245848f1f46527206dcbe917f6415406d4fad92965b52521c20914853e9e06780609f0317fc60f4f778bf623427bac605008233127b9c63511e93dae0668f618c02005a573c35519ae2b9a7afc3852af24b927adc8e311d23d565e4801117750c962228447064a07427a5d2cf1fe5392e01980351c962bd27a4c3951a413d1e2fa86a29e7f27044b1812504b13cde0e8868121b531166228d0f0cb20fbc4874f3397462e4c7998f4e9a173c246498d0b0641367e37487d100a61c8c2aa8d9e9e4b111c0e84f17921e196483f4eff8f522c4c43784a90b2614b277ecbcf177e58845d64efb98c624e42be893a9def155c2e84ef18ba217542ab875e92430c141f58ef0923f248443a891e9de34bcc90d4ee1860a0fac7c9890f19b2343c3f3815d256607d4a144ed58f7a3d9a01fc8a1007d3b263dd83db1ef53b0e3dc8ef49257250c39a892b12193af647291289d57048412c4cd591823352701c1e320f228b262dcc5b188937e605c837d050d33c65698912998b166c3c08508919b0bac3c08f4680b31ddc02c4015802a233446841d1802a074262dca8118b530be79f8f4b19d12d1e21a83609687194c7024a85882a0dbc1788c32946f032c0d78114807f03bc32982a10e6900e61b68c38804316547f14015802a008438940179142194c2ea40158be6005c00c8015007247341b6803f1bf20df41c090cb1686463201fc5f30032005c00a8039239a4c1466285f91b8a4632010c5f3002e006400a803f00721d8c0108e030ece28da010c015002e006401f85f30ec600e4755850700421dac26194b4946f52d4261850683a3006400b801500722d1c468934306da1d8c4668df903a20df470190cb0ece09240fd94b4919b4d0c3b1836d0032005c00a8039168e28dc7018c2b19e2233251bc76306da006400b8015007247345a3933f0492008451b8c2f21960dcc7ca8a849d57005c00c8015007e00e4662859b0eea14220e8c019002e00544688e2b06fa2a1446281d09d4b17fc3298c1e991f323c30746178ba2185c2554ea1a53e4e9c96786ef10225ac26d3c69317ae2dcc2fb8da6998f064c45480e72336331a733c6011ccd3a7e54d8a8f04853a4e3288f609d0f0c0c9064ac7958e40e2742c6c70d9e058c0da4e758af61422738c1050ba939be2d688a5097a17648fd872a9ccf22948584e5b871e55e272bca772c79395659e801116b138be46d8e2e9c8319a43318e2f974600445ca4e1f80b6197a70bcce51b1d37f629e881125161e9206dcbbf16d6036ca0d4df5a5b647326d3cda716e501d645b80749b4f2f1c6d38ba09b8f40a46084dc3979a2f5c3188bca9b7b15d46164da798224dd443e8d8f11f72a7c4ef8d8b1eee23ea342d4ef082a1a126cdc3c1077606346dd4483a13a120ca3e4d87a05e2e826bad005182135ae5ee8be50f6a2f826b3cfc7179535865ca8415177534ee2418ff89a3f5ad46e943b987d20ee2659c2f1078e32ca67bc20f1c7d33ae8bc9137077932de6c784152d7a2a7a659d09515bd324e79b947d1235322e95b8bc517121e445cf4c7391be23845f04c6d862256f262ed48b00c1316e48787d91ba9316652592d3268612b42f985f5020a1742626d1f318d60fd44ad4c4b97de2fac5ed8ce11d3e2fca622c90d12160fb46ea4c3387aa443a616c1930d15308eaf4940294e3092c12482e503fd1af63738d490d7a10cc6214113913e01846878f3c81bf01041ca8a8305d64cfc8268b47034e037c14f8291053a5c84301919881bf010455d82eb072a4cfc826820d1846069c03081ff01be571426984b70a0a29c45338491032205940894a7190b2218493c888914e1037e1ca80bd01bd308e02e805f0b2e07fc26087eb2d5e141260ec899113612aa55dc603157529fe259801909a229fa068c0d117a113f61ca804109fa092a55dcabb072a01045a1c0cd02311a3e268868b8d1600443474b33835a) (ReplayFast.packedGroup 6 0xe3499450efa58230d2875c86910d6164c70097710f51437e40a881703a1365688390e898b3228479349e1830e06141b54963a28223ba257c963095e259245ec781148521363e487cd1b961f2c3d7840b0fea205c3ca881510222134427885310a21e4c40981d1031a06540c38c5921be22f46ca8bfb180643bc4f083690782226c316929f21d527860c3849108160db41ca942d18062fec3b389dd13c2292452b92d3046e234c25684c7221f17cc28050efa1ca33ec1b450e5860a0f026cac81310221f2c6e587c90f26205c40a81d10f9a316486f8187109e1fd43d78d9521de0da467d8bb708162e347f590e51b5143be3e587c9102e1e54408884d10a6204c40a81d1031a372c3e6879318b2437c216880d07820874182967f1485365640988110f96372c3e48793102e20540e887cd18b2437c45e8187031a1e543fa87af0816235c877910f06d20f04182891b1b2a2a743178a8d02d623c49e280cb286d443e0c38853109e1fd4205842d0922443c88a91110f5e447c6d48b82a23f0db46d1511586da368c5d6510f91ae443a877c187031a213c3fa87af081643bc216911119f62ebc3d78da9170944465458ce51f9543be46b88bd08160da45e083c1060a246c88f8b84a1bf02e420587af0fea2134429843d21de444488a8c0521be2ff2888c43d1fd610cc3fa87af08162e945db911112362de488fca9d151a3f3286fc6d5087a102c3d787f5109a214c21990ef222a2f245a7876721be2a4288ac43d1fd610cc3fa87af0816444448d8d93155d444621e8feb221f061c0c687f50f5e102c6ca862f019e05aa877cc1117f6300c8c193ad21d71b54608891b0ece2a7c86fca4b14aa332439c871303c233ce100836d048931660c381950fea1ebc20583c523f64e848de929f19e610cc21e84010172437c4788c1117e22fec601891b0ece2a7c4548c58a1bf02e45458ce512362ff46028767270133ce94f83c50816437c76892eb21ca23c46798bfaa1cb22f45458ce512364394af550df917a4a7c1e2840b06d20fa486f88f11516339448d8bfd21cb30143b393baa1bf2fecab48c02a1b7225c3d385770f5543563d387ad0a9a14b2825d04b1b1d431e49b89391e2243160ca81d09a3b0e2468e4e8b88763a2a858c0cb02d2175284fc07f0102113a84ecc671f2942561e083bb031a1142845d6c1244941f63fd8f4ea0e7110c22081d0a0d70ef4a8f815d00c141560628076949b107452680769b9f1b9c6e787250aae482a67ac5b119e92036136959c884320342108c56a08f254c93150418dbe41ca81ec439086e074281bc947112649d2176c2ed00fa593281ac5af0b5a01dc446889708df130c237413783d604dca48503389a612d4280502fa24a2dc2807c771201d40b695191d0a0530614364500f8be6403c89f501991521c9439181fd2805405645480cf0caa1752807c8a90b5e16b403b81f5218540165ba87f916dd01e63b9807890cf219c5ee432b8dde1534945832aa003064c9164fff9112225419d4ff9885a0eea7f7c8251e8b209c0e84e21885a07426fec759089620da6dfcb7506f22e8a69dc5b30b6201da62ecb9f14c30de45b846c19faa1b024dcd0431231219e3b58be28eab4824360d40711a101e6373920c809f0e3c027807b0aae15342ac875500f20fd49c281ed0d8121965ee8c7517c501e6027807b0aae15643aa8eb511520e3c03c820d03da1bcc0ef88610fd21e5443288932c7d21962e887790492218e275875a90c31ddc17582448eab22a406385af0bb11b0603b86f10b5a5e12298c8c526224c2203cc53100ef01dc03c4531809e16b403d85570a9a0256378978480f70e3c8188ed118b9013e44c8895060e0c243bc969f096a1de444a8309060e2264b4f889b012a01ec3bc804f1d6a1fa4175889506120c1c44c969f11360e3c76884d32f0a1d5cb4c884f0d8101ee3bc804f112a0c2418388992d3e226c1c78ca3096a3ad429887ed053e01ea298c89b1132025203dc7ed05ca091410884d32f0a1d5cb4b8837002214c203cc07b00f20742360c491030e0442027c04f060e225444d80c70dde5a7c25a84d32f0a0cae3c98756812b1534bc2404f8dde22a43bc80950d8222548f6804f25720caa360c8a9071e0cf453091fb0d7f155c2ec40959152224c44d85af0b5a02540f6969e86570e3c957902d14c21fcc40891da809f0e3c95788a9009e24146df8cd311360c2419584b50bb109be0c68486807b00f47f28ba30d7e09bc34646bf807a3f945d18bc906ee1a3686488d084df0de49f88abb16e908a640886ef0f9a21b42a387a4807b1ddc4088865007a08a43e6859910d908a6432803d0eee1bbc3608ed71f6e083435f87cf13724a8c7f28ba312a62f241bb87771f6e00f43778ed7041a1afc3e78dcb10c220443ab8df71fde069403f820d0dde1eb413788d10be61b240c98bd9045217e43468b7502ca08aa096c12d0c551afe40886ef10da1afc35b859303a21d54b53976c8eab1bbc6fe46c18b362f64449888910ca00f47f28ba312a62f241bb8777102221b46e587cf11a208a62f985f916ea4a8ca5440599d4e2dd201ecfe51746254c5e48377129a219c43182e7007a1b04362805900c206bc5ba82279d4e2f6202ccfe517462f241bb88110dde089c444889300b21e92113c77710221bbc7db82290f4a)) (q (ReplayFast.packedGroup 6 0x7d40a04f2991864682522c4191e51193e98f8b8f1112193c888893b126e111c40f8a44a63f22945d688a916f22e3c447888b273e45dc63a8ba5263e2eca99cc6bd16ad4ca60088bb6a64b00449e9531fa63e38cc5d7530f9286353c7519305a22224ea97fca230eee44442cd8f0e895f1b64383870503c612ba97acb990ed62e7a979c6f10de6354a80cd08320314bb64a5915ea5cb013c8b852df807604a48e1471586de1c52054c0110151412e45c904aa5bb0bc4b6e4e91922a3a4227cc64909f101d63348074950b22e45424e578022395a30bc5b10c2d4b669d296549ccb22e47324d3d802234f27a5c5ab1e954b5645c94aa991702e46454cb386de32ca88bc18f222d41f645a907ca3a30be48e8442191c61082750cea124e946fe45b91be8d0b0d1434240d79046035a961c1352d7548e669d93fe95ff0c1c57f4faf8b5648e22b3c3030acd3d3e4088fae8693194c1a44e8b916e3d3a1dcc3050771397e1858e8a94db208c72f45af83265a52187ca6d018d05062d6830e818f0c340a04077818e01da097c12f00ed04a60948076826b04d403b40bd817a01da060c0c100ed02fe05f8076827704ec03b40b1816201da053c0a700ed0c3e2d780768147028c03b4141861e01da056c0ad00ed024e0498076803b00740a0413f803a04fa074c01d01d1006e00d813e81cf006c07340ed803603b295fcc2b17114ae60f7877f0489356e05c8d5aa5531f4495487c9181a4ae460152bba06a3e0295ccbd716e617e461552a9a5521f243e890872ec94ace040807d0d1621e2954d29721054a764a58ea3227549f6065865524f94a5e06586550c0249f626185d29893010462450f3862635fa867c919297a4fba861c16102ae2032859d6b7182136e66dc8b76a0cb007c26c4f378256327a766cecd01d1353e75184471e6d2cbe20690ce95ff07d40ef4af79a6a23ba30fcd4f1fd201da062c011018a229c05987d5210618bc2d5861f15fe033c832871f15ee17523e9c37906ee2dcc55d8bc68687031484184c315fd03163ea88a521661f4c3e88343018a07bc86140c58faa02cc30f92cf0b5622948418077018a2cba876c8c521da43cc03b526ba3da49aa859c7c922461f5484188a5259e49f42d588a521662e1461585f324725632859c5ab114a4b7494890b318554a465f58d7d16d949f65f78b891afa4b745b84d95a7723652098c13100ed49d6b138feb176949c61b68ea68c3f16ac452852b097a3d2a059d27124ea19fc33d908302661f549dc81d124fa14ac189826b0dd21e4c6b48b4b26a63a2c30f9291016601dc0f793b4a52303ac3009142a4fb49dc9e5862aa4ef327c9898c98a4eb49c484181330faa16ac967862b232a14ac3cd83131dc20f0a938d08302661f54a8e431386220c4a8b7c1b322dd49ae0e888251bed498e2ac848b0912058c14d8060a4930fd40278f92a47f0334757839119864abc482414f829e05547a352398196192c2ea5237981a236c94e801117c511d606684748e2b1c548c35235953a24727d2c90f0cba41fa6afc5e3123933061b2811b0232466406581b88ccf357c1904287850e0f547d2463393fe281c4df898712be013466086670b5218ca918c0cd233942965f590a517e542e6783856b00825542386d0b90e193b9644c8ee52461390640e875a9b4f369c5f84db996f610545c64c25972e39045c945b38b5616cc3168c251b7116ce2d9801d00fe5caa791c4910912061c79152318de21bcc03b522182ca0a7419b83fe996f22e465b521d9786237c5e4521b970e237c5c651efa01647bc60452198782566413840a9861610fc3a689390afa4ebc41a92bd058e39cc1e183ef015204fa909cc73181623945f351ffa90a2f1a8fbd69116e947be4728be4a3d720a441581d09a1b23046864ee98dde472c41188e7032a1a2c77d8ee90af23772277d39909dd47965c985a11729478e5ec85a117cd477672c8d3714593bfe14982991dfd476e6ab86532b62005a8e8c41f233d473603f807d107546868d088af0c9e3c928e4cbbb08222ea28e1c0b300ed22be457911100ad42b68568b82a35b24e40ca8936921310e424641db82ba24241de81db04e103965db82f3171900ee072803a9a6f34dc5d888e917c10af616582bd10d5248618283eb15860f0405181591241468e49d843903a1463e0d98953092146363bd9642a317193c89d518390da11fc434506b8ab247ec835517b928a230c6408f1b22e7449449c516f8c0a1b2289dc8c3187e47a489d5165918610d464091e912721a0416081d0a2bf06cc30286d0a283194caa551218dde448274bc7f91d2d44ee34081d0a0932df4824866900222e3289cc6e91d0d430606490c09dc306543454309860e0c2403b4cd99dc20fec1fe8d0f19b13b864a191388acf03242b34cd99baa1cd22b3c3870679003e77087d123e6336400781690acd44e67c9890f22531f9c6ea40c3818601da888c681222144962be868aa2231a0c0e84313862601da4ccc579044f064c0e840e1a22226640708e39071a2dd41b68226a22b16845ec4e3984261ddc79c8f95032241dc98786f304261ddc3ad92db03a20b84b2d977709ce59fc43640e1a22226641098777070a4c0c984819120ee4c3c71c875b01c22f645ba911509aa14c288ac5f92eb22f22888c777118a084c37891eaa20f) (ReplayFast.packedGroup 6 0x2e47ec87af11ae53b40358e2b21a21d8c2cd816d26ca4dbc0b887f510da0b448d789f913ea277c6728d8f06aa178c6b587912a4e4daa0b8c3d901723f2c7568aa502a227ea0b6d3a514f249c44758d8706ee066a035d3a524e253b453c88eb1b0e0ddc0358aa512ee43443b1816d02e2066e753936e82e301b49da93731fb2166c6d293a514f223ac9388d8706ee555c9d9828d12ca26ac3d79365034211ac99382d126d621b41c9946b0ea640820b6cfd9270e05b440e8da5274a29e493894ed11d6361c1bb806b154a25dcaab93b3051a25944d5897b136e2a7c868876313be4ed49b980b90e5e1ebc2cd886d05a2066c235950d02e2356c17d8206a70f36949d28a7924e253b44758d8706ee01ac55289772aae4ecc1468965139226ac71593b51fb220f49b785f903420b54235406ba74a49c4a7688d701724ecc695806b00c601949c3406ba74a49c453c88eb1b0e38ac9d2927129da29e446b80b91a564ecc0359387148a4dba035d3a524e253b47e58a7911d6361c9da93730172369403582b70e2a4dac9b785f906aa4d94a938d6aa76b4e9453c88eb24e2361c9db8e2aa74b4ef49b993b711d63f649d2807f276a49c46c388d106f2037c9b253bd9fb24ed43d7895305d6166c439485d8356254c42e85991fe54c2e341930aa76f17d49b753a5a4e21ebc7ec93b515ae4dbc47593731b0e17d49d288d126d60de455d9364a74b23ac6c38373274931a609c8c68a76b1ddc7ec4bb197621ed45d653b38f861ee45fb4f87916e3e1a9d6c77704261d6a7bec5a10c623df42f453a5a0b24dca938d36f1fb21ebc9d0838d24e24d929d0c21325b60c3c3ba8f391f2a06440e8881d057e596c04784e710d94e7e4a49516a1df1aac7ec82eb00221ebc142939910da254c877937326ca17ec7ec859727d24dac181807aa1df3f643d782eb0d560a144368389209a40842c8820b0862074455d90eea73321ac7d9883aa72b2fd43da8bfea1771d8c85d538f977e23ac6c38b4515a22c34a76871495af254c40e8ad7271d4c2e21c930aa71f20740e882e310d54e2e0f68860a71320744365373a6e62fa29c3d38717ee1f144be53878f761ed4b2f53678cd24d9c9b9c7b517d94dbe5e987b5179d10c6218843303a14daeb2b8b82a6cb2dbc3da8b6aa6c3254c768848b091206c41748060a6bf444449e5329929220642178fa0a63f4c7c0c5801aa63f52c40c5813e9be3252c6f849098356242289dc2e724d937e63ef9346968725345a14df7a0ee0d8a55ec7790509233e3b98284884b02e4212453d882a37e227cc4f90a7a1de45d7453d8a7a13e43c08bb30efe1d8c44792c70e262e941b98b8f263e22845da88cf2bc5193e3398419123913e627c853d91522de227cc4f911422ed227cc8a509f22ebc5d68767277a37dc45284f9175e2eb43b3853d0c9e166c4a987130bfe0c5c1b691030366457c2e68faa8c9f2294af1453d957a37dc27c8baf111e1d9c4548b790a7a2e3c3278bb3258e2e94467c94b19ee44ea18ec6d514922a345168aef063a23c2327c9470c9d14f605c853d119d37de5d38bab263e17d429e88d09a3f06cc4a98f488a7b0ddc6fb8ba489f313e429e8df726522e9c46887130bf222945b08bad0ed62ecc68f807f01bd4ca627c853d174e2eac2fa88d11bef0dcc1bc8b7915762d8255ec8a5175914f65d38ba506ee0d14444888b0172228445488a5176a1b0c5bc9241175a513c61c8bb31bee389c6308bb10f5e3edc29e88110f4a1e9c1008e4f157a017c008928a9bef02e45488a8b13aa33945958e2b21a21bfc4c785a10bba2ea46c7932889f32e9c5c788a9114a2de45d69325174a0df427c88a916f22e941be88a5111e38e41c68ea716c1347e444888b0b36254c68f881d1bed4c96447888b04262d5c1c490769dc315d477050eda06a0aba209c6ef21d9066e209819b08d51ffe0c880e68ceb19d43ff4d9181a617c255ecbb7171e2af45988af9174a120c38a48fb9d0e11ec907887d8dd601da2fbc87d1b2217dc33488faa61f166c77f51c583660e2c24750ff836643fa78bc6050b1e215277fc7811e1d34de9928d368d872ed493a80111a69195e461930e8bdb00443e58f29102617b432c8dd50cae1b0c77f8f168d873ca42f68dd510261f2c44588890f4e22bc8d6825f089117b640987cb1c0a517c4458889275646b422444f998722eca0ddc8e3176624549e99043275a16ac45086490bda2eac018935f1226242c27c86c30dd206ec26291c524421acc00b46c38c9222840188ba50b562eb43b5936128da1c4c291837d0d854d8632488a10b564a92361d55516f113e632488a10b565becac188ad0c021b0c27c8626a6bf22840188ba522462b4c5d6945516c2473e1c08c388bdb410c9d688e3122a4f4c34991cf26c217b2626c64911424d7a2f6c64917664f4c2f68c4d220633e22f6c3430bd94d863499043275a1924450891527a6577432488a10b56032ca368ad30a464d7a8e7c64911421a4c2f985fb239e444c5b0852301962b4c9afd38b12b6242a9acc8a300614d5e450961aa6ab084c462830f06d515a62b482ad130d35de184834087e70bac4a484351aaa4d4c6bb818507e54d4e21a838909114cfe175859b0f02233443987cb0fb61f8c6578cef208e06c42be8015a12212341668014a34307e46ea5025a04a))) (q (q (ReplayFast.packedGroup 6 0x310439c836d04023792062cbfd09863e94607862f1b8e22942d58abf0ba2233c2af80c51eb244743f788990dd61bb415082950b82028c1e0455f914a16ac2e885f30abd3d6602f8bfd114a130c3178dc70b5617443018abf1f4a15349508f4b1eb24382907d0e90d16189288ec7232cca1fba7d2cc0f179243247d28bfd09862344615837d22d53e96864911d1791157e6ae855e9503483c37580be8db71b6c17f898c921f243c8fa8fa4921f242c540890e825b34ec0b48165025a14ac8e153e1918a5344a608364a7bf18fc09c867f19754f6e06085d6a7af007c37b939e8b8305042e0946d0146465429753d3853a059403053d1826254729a8c8170f4e097c9a853cf96e22f145cf940b17a94f2e2ca84c10a154f1e6978f149a27344c76a53c186262272689cd13152112e62d685d50ba2032c56984b8a77b395c22992cea76b16649da53b78f5e23d27f9c1ab1fe54ed63288d50a767063400d53a5962620329cfc7a70f5615dc2964d9ba04620e2164c3bb1b3642541648758a72b0eec21e938f887607429bfc08100fa1a429b7c08100fa1a2cb61536b864a4c229b3c0bf2385494649c9251126d4d963739170a4db1bc43798076a33f2f8c3fc8be09cbb39748cf4f23920a47ec14d8f22a4ab2eec3188bc6a47739146025231abe2300a915c0cb0ba5486640887a6a35b27a454683c91a2e182c1d251298ece00f4602511d8df64d0c7198e2b0ed630145d180e1181d32a665495990c4e18ac2ba81d0995304e46544f9d91be1fe47ce43db87b644748b650ef911e226c2e850bb8862074427f820f2bad40f63bc8de68ce3193c4c381770ce1361e8708cea867f229419f8d8706713d5633186691ea93f6605d80072c293d1644f890f2252243278cc66b0cde262a737d07d1cc23cea71ec8590eb538ee64f8f972d5a04e47a2439b8b56556c1cd85230f9a191c3158a770275361e44c8e6f061107f648283fb03f921f6376887c83fb22a432e89051a1e07f46c3834111320c246d2c4bd0e55361e48281fd0cba343c45485cb0e5652bc43e4d5ba22258d40e84cbd8e521c9c37686eb0fd61f7c1f1812f24312ec684d820d026d00ae329802a957302c471e4a7b8b42179a53cc7bd169d286e49c893708824442080c9370202444243bc877235a04040e848ed835607422f3c8bf24550aee92a935e829f23b49b993b7057629ec0a78a7911d605c46ba80111ad623b49b9863122ee4dac50d9365072601047ec87810bce1c84181843f09de3c642c88a910a12362c263932d26dd179e0a78a7911d6179a15dca7b029e29e447581711aea23b49b9917726d6286c9b28fd90576179e7158d8685770e4c020878111861c842f38303057607441b285912a5613442844a7b91da4dcc50d860326c9286e0a78dff14f123b67ec878111d605c46ba87af0b36251c787913b222249c2350c393246116de02085e70b361814a35850b093a02fc101d52b0231029e05680a7023105c60a78a791fb223b43b1817111a20db41c0837d26ca4dac30186a082e3356c476876700d61d8c7ec87af0be6232c0b881050b5a3054753859b26ca0104a3584a5244a403425f85b70af61b2443681af197905c66ad8767182a232c2f98d5b0ece1d8c0b893650bf24dba0b8cfd90b361a4c5fb814f0082142c25a84bf12e24f140b8838d1436032c060806104160b9c8104171829e4f149b58bf70f7601ac9bf8b45161a29e405c8d5b1cb236949d988eb1b0e53b49c795ff1d5a05c41018a7a94373f64a3580410b3624540a78a791ab601ac7d58199035e38ec03094ed2e7a1c842bd883a92e3033445483932ea24bda476c14f14f23f646b1934306da0e041be85f30f024d949b586a19d9e010406692cb2ea204648ce92a3259a52da15bc73b056e1cda33ed23b11e516260608118829f4dbc93693730bea4d0c93688eb0d4235d49b393730bea356c6d293b31fb220f43b382eb17ee2d143dd8f5d20b22a8c1b68973207a19f41e288ed029e2ae47a389650332286c24385890aba10c233ec8eb00d649b46ad87670d4235d49b9905926ce2fdc7ae903d153a2a347ec82eb0ec64d743d788f30c5e18c46b585ab0cfa21b48e6912512e220ec2bb862492e31c84b3886aa8cfb36946ad876717ee1eec9d98b4524da4dcc350935d11d635d49b38f5d153a2a34479863b12ca25ec3188d6b00d6416454f903d154625cc4f48d8b06da2c343b185f501723f643d785810b22165c353819912e221648778431286a034c97585eb0bde2ec44428e2d0996436433e503d8d822aec893497185d6487c9cc82cd091d1a8693693731fb21ebc4758011129247bc6b5863126de17d4331934311a242ec1b682eb0b021644350903d147a25c424451af92a646ba9c3c28510d149c695191f0a4db3f644a987af235f0bac863c59b24d93e3631b8f8c9ab701ac9ca49fba54644f24dbc593273d05b62fc8cfe80d723ac9388d871fb24e9453c93b526e601ac6ba8819118226ac5d8840d274a29e47ec93b526e623ac0358d75103223044d58bb1079249c46c382f9002235ac8f78377017205b44fc89f713be2a344f490d11e320e8c3b1860b0e2105b653c937306ee36ac0b649ab928e3c440cdd111126d05b67ec89470f5e21ac43482d10b2640e48638bb080d74ed49b993a514f223ac9388d8706ee) (ReplayFast.packedGroup 6 0x2a3446e83cd11e636a42a28a7513d2274c179837d1c2241a41e5828b146625fc2d08b0105b93f4e244934b02213bae44487449d571b545e74ad98da602e45164ad7911224ea3a2c939126e10dc8884101918604022dec0b7002229d44f489d3151a23741e682f3073216f4755814f17c22c5456c8bf70e8a02e447a8ccf0c6a18dc0f2897f05ba47743bb930b15ad3aae05b894713d2204c74a8eeb26bd3a5620584372a5244441279203126d16f605b894713a60f3445285bd03c23c047558745928e1d141bf81b316dd1d161b9837f173a2dbc21a8f488b7b02dc4a385bd087210dc0e88593103e4cda2dec0b7128e3f4caf0851b127a207c3a28e950b7a1c9442bc891127516f64a381ab10ae1b342de86ce9d2b1cac39388911d293f4e05b91111dd7166ca214eab902631de3be921e8f831df485a40b7a672004453a89d3151a23741e688eb05e636a447987af1fa6229405c80b70f822b245ed8f8f18ee1ecc3c68be3132a3aac667832303c242245ef82b917b602646be80ba9d5700441b9837d06fe2e5492a8b670efa0bac21a921f1f66299c4108b3e98ef4ce40088a8d11ba0f344798fd30f8236a43d7801117c228063748de08f83004454688dd079a23cc05c93391fa623ac6d487af05e6370c2d08a2d0da63782207c9e91dd61e149ff42dd8c1641e40e1946e816f004454688dd079a23cc05c93391fa622946d485450f5e29d44e982f3073202dc671863716122b3416e8ccf03c20a2c4bf840f17de46dc844894917d62ef415c91ad04aa41e2207c3cd151a23744798da913a60b7466781e100224ce47e988a50f5e3e0c80486e924710b761e68399151a02dc6718acd161223744798637002202e499c8fd311d636a42a28a7513d20bcc1b9837d06fe2e5c5de8b6905ba25245f58bef1b8641047c187c10b42260c51689c50dc23aaa05bc8eb00222a3446e83cd11e64ce47e98bdb016e0dcc1be837f172a49545b382dd12922f7c5f18a011b8502de54688dd00222f6c7c78ac9079a23cc99c8fd3114a36a42a287af14ea27a44e982f3199e0c8c145898312fe25ec4e28995133e103c4a48be31f062f847ec86e9016e31dc26284bd292e4e7a207ca8d11ba2f6c7c78ac9079a23cc6d4854514ea274c667828b12f6267c4c189b511d627a492a840f03d14ce600889d3151a23741e688eb27de4fec5ed8da911e64ce44a493eb24a94ce600893ef0df62a349fd8da9029e204c46e83cd11e618bc3d789e905e639dca02840b2a52093c3d38891267150160088939127a222444988c30aea2e5470083731b3939de3d487a5049e224473b83a0a7ff04841d253fb80224fbc37d8a75151a23741e683991b5223cc24a8ce3029e151431b8b09159a204c4bf8e03177a25249fd4e038172274c46e83cd05e60df47018e10a7f71ebc0be921f172e1d8c3964e03a36a380a9f7ca8d079a0e646d487bd17de338c5f153b7892a1f045fc530d85164c348a25339926e24e420581952a521a2c12785750f513b1e12781d51d8e0e82574c6ef24312ab60f491450f7a2c6405c975f17a929d64e983cd05e629d49db80b506460dfc592837d166a0dcc596804700860194033804500c64ce4b2f832703c607841b680b915d22ab44f48a8d11ba36a44798e270f5e053c3de87010c5e2d4451682eb27de2cf43059079138609629f7ca770a6a0304105824494eb011c021806500ce011403193392cbe274c5468da914ea2cd49f5c37d1c221c0c3894a75808e010c0328067008a018c99c965f151a23746d487bd16a20f34479814f0f5e222c8d78b410c622cf472a853516820bac18b8b390bea29d43fa87a715364fa48268b2494eb021404486690bea29d471b53b7951a4edc54683cd07324fbc59e8ce316824fac1b6837d06fe2cd459281b30c023eaa9f5ca8d27de2cf44e9804700860194033804500c64ce4b2f80b911ba0bcc66793fb27d628b29fdc7011b514fd63bb921ea7df011c021806500ce011403193392cbe2a3446e83cd0b5636a4479814f0c5e29dc2ea85f311a216ac2ea85f300ce01940318047008601141b98b2d082638cc80d533993a62a3446e83cd05e60e644529339167a16ac6d488f30f5e18bc46793ed0baa17cc46888a506fe577459253ed914a02d419381e1240e1c9c37494cea6734ce49f5c5a116714ede3d78da8a6732a346d480b911ba0bcc51686d30f5e378291ccdab0e4945163809144a2d7229426185ff0bae174c44b862f276e1caa4c4c63f1311447625a8ebb0bad3d661c68df29b8f18fc4678dc7259e37960fc90b49b8f192400880c50c961faa6aed1b103a12afe148813b13b70c4c1e0455f8ee6157a4c4c0110c9203123f7cd3b24724204315471b8ede0a12351c139131114d63bb8284818b303c29a8c0f17fa03143d78d5d13b5170621594250a4655f22afc30f267103168648bf3181e30442af8be71ece2a4454a89731b162ff445280c5098623446158c051aba11e48b586a300c240d41bf85c11bb11a8e5f380b917e6154c5ec903f21924cb401786a311a24d0c26380f30ec614042e0c60316e9157e5fe88a5018a130c6078bf30b56157c2e086470ba217cc3018b75185635f48b5455f8986303c46787270e36157a2e0c4c3182202e46078343274e1fbc47788cf08f2599414d8a91180a48ec3698a550ed2)) (q (ReplayFast.packedGroup 6 0x9c53a82dc85d30ba404c802714ea2a3446e83cd017236a4479854505161b8c38d8aed16ce0b7631b82dd12fd1c6e3b1837f1ac51b8e3d7871b050a3ec40a742e98b26254c04c81e1151a23741e68da911e61ebc3178fb310d20ba440a857d029e411ca0187268dbf050497b411f8366047c8c7450f85d610c47e991ae823f164c7d988711f6a47ec8de409993a60bcc1e68327004a3c042078a7513d22a3446e8da911e615140a986df0df6026408f896d236e265c05c837f145a1e141d2809701750a061b9878c823f274c17983cd064e23744f48a8d1b520a041d28097023e41bc0bc840b0f76026436f88f302a61ebc37180b51e020db41cc80b91c220dcc1bf8a2d01761b4c4c9899f024e181c671850f0f1b2e5c5c88d1f281d1d1e17586e192a64712287c77d0732229428787250e4607bc25e80c7238654ac01d8b6916de2d8c86f895321d502664e982f3079a0c9c54688dd11e6054c6d48f0114ea27a404c86e1050241bc1d281790c16049c4d189950e8d1b8604c81530a8a00944b689970e8d1b7e4e982f3079a0c9c54688dd11e6054c0128f0101721b7c04c86e10e8f0dfc05d46e1951a23741e688f31b52151415d8a7513d20bcc4c98997133e25b424a828120de2ff41d284230c16049a36fc9d3079a3c041bf88dd05e628b45468da9029e1e0c4e983cd064e23cc0a985450dc60094780840f14ea27a418b8747161a46dc89382811fca0e945fa80970dc21b7c4b4899701751d1e54688dd079a23cc0a98da90a8a009453a89e905e612543c646e393a60bcc1e68327004a3c0453a89e9151a23746d488f306fe15140a986e3029e4edc3c1878c8dc7103c1e689d31e020dfc5b88373173e0bcc1938a8d11ba23cc31780b506da27a445287470a1f225c449889b028207bc7639368881f29d44f489d3151a23741e682f31b5223cc7c180830a8a1f1c31b850f1e020c9c012896d1306265c4e2840e8a1f02e43e389e9151a0f347c188dd010623cc6d4854514ea18dc0138983138a143c30589b505e61b8a415c6e9114a481a3e3ca8d1b521ef446e8083079a3e0c47989e901721f1c415814b28de143c0e18e29138520ae0138a8d1b521ef446e83cd11e615140418f8314ea27a4179896d13064c344d289b5138a28b40f4850f013e070ca4a47c7951a23741e688f31b5215140418f8314ea27a44e982f31e020c9c1bf802502a61e364b68983132e27147ec440f86fe3f6216eca8d11ba0f3447986371b52151453a89e905e60b74207441ba28e54a215dc9d305e62a3405b82b9038a106c83488dd079a23cc1e58a751b521514667828b009a29944bf80b90d2628cc3c68b19178a0aec70187c68f1b2a3446e83cd0572071447989d3016e106c1e58a7505e641a46d48545199e0a2c3498a33130627144da80b913d23e0c287860b0dc74514516450f91ba0f3417983a328de0ac48a3441b879a36a43d7837d178a3e0c3de8bc314022efa207d30d145909f64a588c110461d120e2c0b712960ae40088a75145627a44e98a8d11ba0f3417980b9081e1b8c8348ccf0f1a44444158c3f11ce39dc4488889136e2c645f18b9f18022f5482085a1145a071436a8bf9083620a449e840b1d2a54a49cb87af04fa3dcc090441b97c6168458c81e111ba07440d58fa311ea1ebc145872b1e7e38043d5824f07420e9420d81210cd6143c3074fa38c5e17fc3654e7792961d148f4882903a126de46e8a8d01060f344798da90a8a29d44e982f320d20f2c4c189c512da265c3178323016a27a47ec88d10be617e4738482b816e274c1e682f311ba2a3415c840f0dc60c8c05a8ccf03c245ac9e4478d93a60f3417988dd151a02dc15c840f0dc60c8c8348a7513d21e346038da911e6020c2a283cb12da260c4cb89c51fb23a9c5e9478d81020f3446e8a8d016e103c371894b105642fc4448893002227a454688dd079a0bcc6d488f30f5e18bc73b8e011b391b8e4a5836d06fe23cc3719111086e0b7c24781b316de3a8ca0746e38c5e252c61f913d281d103e05b894b05722a341e688eb062e0e647c1840f06da0dcc1bf8b9f16e210d40d991c51f46122c9a082e51876101c88881d126be16f60b485710d99103e00882b9079a2a347c18be316322b7405c89d3199e0aee53a8a8d11ba0f346d488f30c6e0aec3c642b9816e2a346d487af057216f43c1814f07b6251c1b682eb0efa26dc435882103a210e48b043db951a36a405c87bb079a389c46e88f30a8a1a4c53a89d305e641a466783cb14661e344d982bb000a07a215dc54514ea27a446e83cd05e6103c16e8a2c857346b48048a8d11ba0f344798da90a8a02dc4a3883d14ea27a44e982f301720df47088a2d20d20c8c1e583db236a0714369897f236e1e0c15c86e30f0a053c1d083a50816103404b896716222bd446088190ede0aea8d6d009151a23741e688f31b5215143d780b7128e004453a89e905e62b0457e8bbb017228b436991ad081e2f0c3d3824f23ba53d41d051dd85e60f3446e89e9016e251c5468da90f5e402405c91ad14ea23cc2a28ac115fa00445dd8a2d081e2f0c73b862f0d02444434191dd28e63a8c49c8e01028230644448d9c881f237437287bb081d477636987af081654a49d58785178546b6409881917860ae45e05009802240245dd90898b422ee2804c0b70d26) (q (ReplayFast.packedGroup 6 0x526c3158627196a10c429183f105361aec088435d86862ff4607876b11d603140498b8d0e264d0c9dd836d06fe17cc5ba81b30b563f9c020949b01c64f3485d8cb48127024c1a18bfd06ba0c2c18293f106bf30e43899129181d0d76049835d112e1bd437b87970f3204ecb33862a86bb024c1a18bfd0f5e0b7447583ab04d610ac1dd8d69078a0f7c40b882711e2303c0628c05182e2a4436a8a4b18f61c4c9dd81e106be0d721d5c09311d60eac69d83b520d655f452685230f9a18ac062948f02750ed61d58d3b085a4c54294841d15f61eb41d483b50a1f4b3c654441d8a5234ec04988eb109a4c5c062862d0c7a107409d43ab81260d0c475826d0a1e32642e0931521be5ab42be8571181e031460b85c908522624a4d8629111a0eac9dd81ed19b51726049834317fa41ac1dd95030be631d22e0c42d29d1143e3c985291c423e5a20ec52b2ad6547c98b89890c49106e37a852b14ee114c9dc43a5871e0f7c182938481270e9437a86f70276106c04992a1259e4bac69e441b8dea1bdc09d88990f46148c97583c0874b0e942e0841b0a4614a497586a303a1106e75f93bc874b0c4c188852b27790b76475929f26ba0b745fe839b8efe1ba41a1911a85bb23ac94f935d1fd60b745f980c50f0244a41759559007a55fc602839b085613f4ad6439b87364eea16ec8eb253e16ac9ae8feb0c7e4f7ca4d931508560b741ae8da3180a1bbc3bc91ec86bb0db48c48ba327e20de4a938b7485bb22541e5957c81330b745fe841b074a1b543b3889511120f2c31f8e8900f612b45c6870512ea2a4c38993bb11e20dfc1e2809916ea0d74030441b8f5e1ef48d78c0e874b0b745fe87670daa0e9444a83cb08361d2403d8b7517920e0438943d987b218dc31a898287b323cc47783d90f86260a20dc2dd17fa1d9c36a83a527761c4c1afcb8d079617fc1b6837f29422dd40d98fe700823eac1af80cb04860f6e1728060874b478c1e583a515360784475929f17fa225405c93bb07b612b43848a47131a039438994a125d655021edcbd907960e942ff8893111217442eb92a327a60f6ca5d835d871a06cc7f3835d09fd0f6e5ba83d18bf24d0a1e5c5ff1126222469943a58bfe224c444901503ee0e8e03092a31a610ba661c8c0e85bb17fc9534099912a224c1e283cd176e04cc65440939d7e395a036c5ab083a1894034c3090a4601ea003c56b1c01001615d806d062e024c00282dd29420f6a002c093057601b405c8099004e29d44f48a8d11ba0f34179839917e6338c6d488f3051615144b6930d134a28b40348005000e070ca4342dd8576103c0368c0f05d60c5c4a982dd06da0dfc9f88b750e8e10c43c0811e85bb0aec207806d181e02640f089d3151a292446e83cd05e60c8c05a91af119a1ebc47a862f22d617fc5fe85d328ee12b440e92d3180907a625685d282f346bc8fd814b8bfe475a049c2bb081e01b460789e913a62a3446e83cd05e60c5c47983d102960f2c5f983a306fe52849f8840b0e8e2dd2036c0b9151a23741e6800311e636a43d78099081e27a44e982f3073201b431d814b079618dc1d1946f06fe0df45dd81c316c62f1457e8bbd0a6a18045dc850f0dc65132036c0b9151a000c6d488dd079a23cc2a280990516009c53a89e905e625b498689a5145a01a4211841115fa0b7400280070b9101a654688dd079a23cc04c89e92a524e5c0e1860b0009000e0498455013207844f489d3151a23741e682f311e60ba4001863b0c6e052c1e583a308160bac14086e117b614d48264003951a36a446e83cd11e6151404c828b0172009c53a89e905e625b44bf8983134a26cc4e28701261a28b400182dd000a001c0e183a1074a108c093400581322a346d4828b11ba0f34479854514ea009c4c189c512fe26cc4b689a513d20bcc0f48e2704b2027c093806d02f2106a001c8dd0732000c0348005161207a46718e2711611c0604c8027151a36a446e83cd11e615141458a7505d202e404989e905e61a4c4a981b3261a28b47a4840b272e182c51942e98172024c2078b1905ba0ba42078bef17c62c641cc80b9151a36a446e83cd11e6151404c828b0f5e009c53a89e913a60bcc5198601029651bc5ea81c30a1e2fe446786e3a7da450a287c28b004e27a454688dd1c4e1c0412c8a2d138a16942d1896a85d3103c05c8b1905ba2a346d488dd079a23cc2a280990516009c53a82f31f1e25fc4bd89b305d2078c55642e997c61ebc0f08bf9119e42d2049c40f012602e458c8b7105ba143a049ca8d079a0e6417480b901261b8c6718b0905b91b8e5b38d7d17b5024e5468da90f5e02640f087c1151a36a40a787830c0e23741e688f30a8a0264145802714ea27a44e982f30126503c19183cb12da260c4cb89c50a1e3f62049ca8d05d236a43d788dd079a23cc317814f14ee02e429a860705d6151404c828b004e078453a82f30712091410580930a1e2bb45b48b6b1f1e078c380897f12ce28b42d18b648a1f2a346d488dd079a23cc2a280990516009c53a89d305e60dfc7c58d7d14650ba617489d3151a23741e688eb073223cc28783cb07b5143e4a9831706da143ca0743db817223741798a750132009c54683cd11e636a42a2930d145a0a2c4c189c50d2627a451982dd0c1600141ed825885bb02645468da9051623741e688f30a8a) (ReplayFast.packedGroup 6 0x2cd41be8b2906ee2cb40498b4106da021404486690d4e290451d809d19ca1dac0468b45169a1ba437140dd80062cd41bb8b2d06fa2ca40498b410172019c0328063008e02140218089008a395459c86630d4e28fc6c5802f01a64c0c615901a8007000c5a88093168203745948373165a1c04137409d94e6027206ec0dd0606047a06ec00316a2024c5a090b718ea2d140fd88a706da4d0c3b187691b9e2d2204ec7492265000e0498b4101ba2ca41bf8b2506e62cb40018b55129e42dc175836d00ce01940318047008601149a1876300821c8481e901b1c662d1404e87db10e64e642cb8c9b26a502761bd901c800703745948373165a024c5a085c916b21a940498b4101ba2ca41b98b2d0b922d6485b808501121a9c46b809316820dcc596837f08aa02e4033806500c6011c0218045147e28f451d8d8b00063394598891d123200b4213901b167227c42fa899b26861cc404e46a58cd22ce22e4c2eb010a022448a8949187e4d4c72a8661078a18c446d86a511e5037606e811f965a0de42e440dd81ba245472a89490022024c5a090b700ce019403180470086011418183f3118610d46aa8f1b22f64c247dd8b55203634d4318811e81bb2aec5928379165a03745a4849184264b6c29840dd96b20db40498abb164a0de459680dd16aa235c1818b41216e019c0328063008e010c022811f0c622cf429a88fb1b9a597a08fc09316820db43548a3d151a38cc4798b45078a340206ec2eb27b20fd44a780dd092210cc98d409381262cb41b9837906ee2ca45928abb1669024e049811f164a0dfc1c08b29166a1e14033806500c6011c021804505d6254c46693430ec61e3480d8767168a229c0fd8d591f791e3640d85308d771df46ac411f81260db435d8b2906fa2cd408f878596a21c049a147498fea1fe43fd8b4d16921bbc866471b8dde084c4628761005a2d5c7698b5b018d1c063b58769168a157c5a4411f86da024c35d8b2906fa2cd417589531a3e10c49df811e8d770c0c36f86ba8dc71dfc74346df8e9207b40a046bba6861d8c2db8b510ed21dac5a48e691689103e06688a90e9207dc97b4093881e2cd41c0837706fa2c945968b2906062ce404988a90e9207b40fb86de8b932aec592440f9672232c2f9836d0bf22c9455d804103663f9c594811d06e6032c59680e30d761b8c2d6840f254642ec2c78b0a881f01047f381b3023a032c35d80e315762ca4043806700ca018c0238043011201140a58b510b9218ec73380ff2cbe22244508b550f7a212c537840f166210a41de918923fa13fc53f875e8dc71aec6a9820b0dc2018474985950042142c3bc900c8dc30b948d446bb897e12d40308d530d470b9410591a88c77031c25a90ee8b9306cc0a58b51008204740658abb1652182c25f90ef0b91182e033806500c6011c021804519364bac03093d316aa2cc417295d7081e09346f8903d0402294c3bf8b5920363cecb2f45c99fce06cc0208e930b2a00841e5915f1332083c79045c186164b8a231c30311460fd4973441da0b22ce2206c4b50ba10d767b688d085bb3744b0c426fa16e4d0a098c087010a10342314099896a175a049c5f9019a2c92036c80105a501a603486e90dde2ff4602806d16ea5584719406d80d21bdc445826f06ba29dc06095dc80d309bc1ae8a7705ba01a4036809317fa030c9a1871327760db406385ab20ce10c45ab8ed321920264602409383de20aa036c069171a09bc049806d16ea0dfc389882b01862ff2036c09300d22e34137835d14ee01b4098876301862ff4611872682634d0c9dd90c92a563f9a036c39514ee01b482a882b17fa030c9a185f31f55030e894876b181d024e1ae826f1a76419c0498069171a29dc475960b0a46030c60780c50b824c549d582df083a0184098806d20aa189c5ec8fdf16ea0e5424786b31f5510765c681f9053a2ff461c93f106fe2ad45ba40c384de0d7469d906700d22e3453b82eb0186016c0fc829d26a22ff40e8912919da30d4ad2871281870e6c0ff406d836206b45f98d7d16e901a6137835d14ee024c03680692c1501b61ae826f00da34ec833838f14ee23ac20e80c50b824c54a1285231da20ce4a5380c300c110761ae826f00da34ec833838f14ee14d4175803d048a17241f894a71ffe0a8c20e821c8b9309bc036835d14ee024c034929880db0e3c137835d14ee024c47581ed00da14d4175824503aa01a43d5406d83da29dc18480c500da1724305406d8cfe01b2305d47320464c522e4ca77061214a4a4d867b0c52225c4468e23273a582c9f245c1a6da19fc313441d86120e0c9888d0506720d8c0ea8d5286bb18fc6e38bfd06ba44a49c043b5861201ea1aec8eb075509be475826f06ba0eae31f80c486bb192c6e5426f86862ff43d78093176e09bc6e5912906ba2e346d48a910e264d0c525803d06fe17cc6028b7525a612b4915435d8b5609bc1a18bfd2252372c45480cf273509be1a188eb018a0d741d5826f0b56526c3158627196a14ac3cd87970cfe0a7c18481d111524a9444e8077248a231a137c09306ba0d0c475826f0fe6148c2ab88a91e9509be049835d06862ff460788eb018a00e414d83f1255e4e740d5826e87570d7447580c501260c0c1c185ab29360eac1da829f07e24e121dac3430fe6365402e81d1242a1aaa1d5c3830686))))) (q (q (q (ReplayFast.packedGroup 6 0x3394374901b1c3225f215ec947057a4d7c888881910ae253c10e485d86f6254c42e874916b121761bd877d12a60bac6ac897116aa235c42e87df0fd64a8c0d8814a90e72144b5c86d090bb254c175811f040202345968003243e3ecc43987f51ffa217459882f9083e39924b8c7db193645024b4c11f0402023459680b90d4e1054a8c89f8929f073439249098b263ed436348dd9142339a464c88b0de64f6a457c65122a9213644f8f268d4f02345968003010e021420a846a84df07f42ec84c5097a429c6bb411f86f61a9c5a4811f16a209bc5a2800311a210762f9819ba06a44fa08fc6a716921de420e808d165a4b6c2cd811f1bc620740e88c7f0eb20b8444b8b3910da3ea45928041041225c4b3f411f808a019c02380650086018c3538b490ef210747db897d03362d6446f808d165a047c4a9894d166a2d543c6884d0fea27dc63f8759151a053c44c8b3918c23ea459480891649047e0228067008e019402180630d4e2d243bc841d1f6e25f40cd8b590006047c3fa878d166a1d1c049cb25012623423c6c08d165a000c05c84152aae418c76e411f883a1a9c5a4859b0ef23edc0468b2d18fe21c4434829b167233bc7d4811f164a17cc0d486d08337166c3bc894710323c3c0cd47498f02166c7879111119a46bc175881f03a206ac48491fb0d991a9e20e86a706f61d243c08b35011a2cb4001859b11922d544a688af16b21054aab878d13ea1d9c6728b451c32227c6cf8b4c915f2cd43a487810b3623245aa894d011a22bc78788b1089244440c385ff1d6d2326001884d13f227dc4fa89df151a339446887130be623245ac89471e1e22c48888b310d8e18bc68b48c98ece2d140468b2d0172105470c8fcb169a1ccc3e486e9230e2322458c94713563c4440f8d5a909b02345968003010e02142359039081610545988b59128e3c449824817a06a307a3d1c87d0bb11d265a887690f451a9e00186a70e8e2c940018ea711a21c4c2f987490ece2d045a291af020a1f7c9518c1e8e8f0bac3a347c78efe07ec19d88990e0336cc184441d80ce019403180470086011420e87008f471e3459a479b80061c4a3cbc041072a06cc7f3922d032606444fd82e514cd1e168d7933f0fc2326a354c7f5119910760468b2d083a2cc44608b59083e2ce400180b90d522cd4aab811f13f227d44ef8ce520c2178c7a946a98ef22ce408f85f90d522c945a892db01bd107608f85f3083a102c44a808d165a000c043806700ca018c0238043008a1e144608b59167217d42fc8b41164a4a9c3bc86a90112597c5a88b2925b6316417880df16aa2cd446b83d50f1a0b743818d388f0b019c0328063008e010c022901b0f0a2cd42f9806700ca018c0238043008a4a9cb2f87670f1b02348688b2c8f0b1074046842f118d1d2617585fb164a1d1e1ca9020883b019c0328063008e010c022841d0e03406c08f85f30dc62d443c080030e261d9c95a8b448dc7000c620441d883a2d4408f86a98006019c0328063008e010c02285f3254e30e4b2f441d967223045ac841d112a22240468b2d000602e4042811f0bea17e45a08b251e4e347c0448b55166a2ca499392dd11ae27d42f18e168d4f31045a8441d823e107408f808d165a1a9c20a8b35112a0f2c97583bd167202342fc934d1fce2c92353c5f30006019c0328063008e010c0228b591182406c9538da32cbd1a968fc80ee8c1704bc03045c9872a4532046c003011a234204ec3631eb20daa046c003167217e4592838d011a225c449889b0282082c76987130ec6027483b8b48884f0a54778408d967217e45928041071a0dec04680030e261d8c04e8b4904264bf46f38249052e07fc379830f2da102763b18b390bf22c9402085f306f6027459a808d16521d9c9638b451b022d421bdc37b1681027604e811e881f06cc1c486050efe3f9c0208fab2bd2038c9e5806102ca059c53e81d10b1e40ec8b7409d967202742f990b70bf22d04592927d206a22943bf95e920590276001806700ca018c0238043008a597c04e840f11a61d9c1878b48881f103c20ed0b71681103e046888f1136031c20e840f06b23f9a207c40f167110762f984b51bb24472207c5f3018e226c4478389011a2ca42fc8b2503661d1c02084b50c763eac5a88dd92546194430584fe813b0114023806300ca019c021965f06f62d04207841d013a09bc5a8409d8e8e027220ec045008e018c03280670086597c001843516b210746b2901a883b10d45ac808d000610745a887011ac510761c48e38881f0114023806300ca019c021965f0006234c67f870116922d441098b5725b610c21bdc003083909be0018c38811b023408fc00311a103761c2877f11f50236046809d964a024e2fc8b38811b0c0c59c85f51682022636f840e8007024c5a090b700062cd41be8b2906ee2cb40468b5101122d6404e8b4926121ddc192409d80062cd41be8b2906ee2cb41c08b2506da38cc9a18b450ec61b8c540847a811302345a88003166a0df45948377165a024c5a080b900ce01940318047010a010c0448045167219a43538a3b19ca037480d93430ec6027206ec06700ca018c0238043008a4c247f2840b12fa237c48e409d81262d040018b35010a022459c86690d4e28ec672837d16520ddc596836d20da38cc5a691391689023659c80dd0006) (ReplayFast.packedGroup 6 0x54457a83771c96278c51389dd05e211541cd8b11006e0044582881911760844580932d16120a3416e894726be166c58e8af908160ae245dc39b1622004458288c10eee02e47048fb70da62c544728a2d0b422c0242ec15115ea0ddc1cd8b111872234447e8b0c86df054457a837701720e6c5888033006e225c2cf889b020a05042d586df041a2c145788e4b13c6289c2f8866d1642382481a8b1918722c32146c601128600fc32980ef1ed622842e890b1225e0ffa0a8c39b162205443b9828d15da0e3447d8b0115e236c4584860103350a360a88b010bf24fa406e8af082a32c341cd8b1104261de4187815109aa134c146836f15da0e349f0952b0a8b1bcc83b436f96020e04753428d96020e6c588830f26060a347ca415196020e6c5888779042623143ae8e430eb61bc40a89303213a0a36578838d1fbe2bb20a8c39b162200eca95881d15da473c58c40438006105446b8b01117e27d45458033154e32dc7eb8fcd06de010c3368151051a151451947dd95762bb21cdc39b16011e6e453838f0f8e1df40fd8ed10e771f747cd45ef962609b490b439b8e762c842f7839b160a168445d8033006e1da43b38b19161a217458e89710f361f7c4b485f1265a19849388b0892d317bc3b38b0d0ed22c6445d839b160a1cec590885d163a25c43cd87c9162a1b743ee85a114423af4177897d15e20bc457a88c312d125f60fd88a724160db41c98ea715d925c646d8037128e25245848afd265a17d433186311efa288466f8af1151a0db445388f3078a1f1a3cdc5ef0ece2c341cd8b050f3622ec88d90b5098640d4369889103f607e45788969114a168401b912b265a17cc5848dd9205925a61cd8b0510ba2c7446d873b1642168445d8035006e28845128a2d000a295c1788af90e7e2bd43fa8ea890bb17bc3b38b0d0ed22c6439d8b210f3625043ed8053100742d40fc89048e7717bc1cd8b050b4222ec01a8033006e19b42f88a2514ae2b2c58a87690ece2c6458686e38dd243e2321c89f1b3d17be1cd8b050b421e6c45d872f006600dc9a185f30bea17e45848aed0bde294c52c8a49144e17c4330866d1642190c58686d50dc64b4c256873b163a236c546871306da23c451683c506320bbc8ec8af08e77250c45086530d9617442e9810909491b8e3d786e3163a050e45081428dc71ebc58687bd029e518458c46438be61e6c37d88a509861b8c39482ae8bdf17cc3cd88bb006a00dc6a5873b161a1b4c26186e3055d0e6e3218b090bea00445908037117600cc33485ef1c662c3401a8a2514ae2b2c1cd8b148c8717fc4018b1d10ba004459088bb006a00dc4b48b190ff61cf45298a5714922a8489195830c862c342568afd25a64b1c74d90d10f5e2bc457c8f5f15e925a6401894f963a2534ac9485d8ed21d9c58c952f1619200e31f85ab00222c844a78803162a526c42e8b190f361cbc891859b161a48943b393430bf20104576494f8c7e16ac42e8b1900222c8446b88bb006e448c2cd8b0d0ece35346d18a5715424d0c48c85f90cc22bb49a494b715fa0df4578485d80222c8422c912316191e6e3b188bb0e5e00d40198037050a2c142d0879b15e24efc2f985f50bf22c24576877f161a352c52c8a270be219843368b210f022c649638afd0366252c1ca879713f60b946f8479ba77e1e362f985f50bf22c245768785819a3b3c0448041072606a418483030a860462394c6ed0dd64f6a371c88d112e2c34394814103de2c32353cb010bea2c2424cd03525f90dee17d95a286a3224c44485ff25460f2c2ea86d100c2032c93d42bd8eea374c15f8d0c85730ae44fb87132b121d8c168887082630c0c1099309070a4c0c83b92f30679047e4019401093254c2049cd3511d22f92046d0491701021e3b18723182d02161368265026a04ac290806080cf01f403f9395212901961fa8f9280c71e0490f4047834e4994642404588fe092c126820d2581010e1b792dc80070dec022804700c601940338043010a597c3cd876b16a21d9c5a48763023e000c0438b35119a1d4ca358092810f04c45aa8045008e018c032806700860214b2f879b0ed62d442cd876716921d8c0468b2d0006021c15e835116b2251c16e886916621ebc563435182622d5408f8201011a2cb400180b90d4e105446b89f913ea277c672835111a2363c2f18b3885bb23044584131808a011c031806500ce010c042965f0f361dac5a8859b023e1d9c5a4820d04221d8c046894d0f0a2cd415e88690f961f847c8813105ba3c9c4458889111e494416442dd808a011c031806500ce010c042965f0f361dac5a8894d0f0a2cd43b38b49023e08040468b2d000602e459892ff1e2a2d644ef89f90d4d04c608f8201011a2cb400180b9078a47e409842bd808a011c031806500ce010c042965f0f361dac5a8876716921fd440c881116b21e344be413196624f1c098408580062344042841d1691021604286e316a102160468b2d0006021c033806500c6011c0218045114a217459a80850f5e1f243ed87dd0fd625f45aa88d905ba2b1c1ea8b31165207ec06780f0810b217459a88a506f61df408f8201011a2cb400180b9010e02144a78b59057a102c23589f913be3c548c38b3116523614458494f90ba2cd43be808d165a019c0328063008e010c02289690d4e2ca44fa917126ca)) (q (ReplayFast.packedGroup 6 0xa3c23c807f0b5618b478383e1006a007c1168197090e0db407e96b90b6503f608380fd0bad043e23c842d18d208b401a801f027216ac0c485af21d21fbc28f85d90ba21c6497594e100b60a3c75d810f090d16be01a8189085a04e4634822d259e192c32383e129c20a3c24385af0be65c722d7c189032616ac642911c88f310b401a81390b5614ac87492a1259e08fe13294e0845b00d400f813900fa16ac44785af045a10b434b84792c7108b645093df0b5e22a44478889111600d400f81f3027216ac0968195030e10f47f88cbb19ea13a460c85cd0b7e08b42e38285047d17de0a788ee847f267408b8115047e08e452145c79b561d72116c035003e223c45488a10b5e04b421e822c825b04e403e9179077a58e40968408845b4f7c2d78139032a061c65d85cd0b7e08b4885403583e64f7c09c85ab00220c4c01a85c719765474317864922f209942058187032210f42168067078a47ec14e85f711163fc42e685bf0f4e02e460c91c30fea077c1168da71d5a0d7e1af8bfc845b045c11681148bef04e42e38cbb2a3a00441899179085a00d41328067053a47ec21e85f711221e9c31081df0ea2231a310c0350272171ca8e8265197600441899179085a019c8fd85f711221e9c3fa843d0c920f149ef8191081618bc2d591c30182004405c88c71b4e2ba47568fa48bef04e42e38cbb0c924f7c189951d22f210b40088959006a0994033829923f610f40c885ab0c5a07cc878889d23861bbc3ce80c1050a21ac7d285f72cc5171e01a83130b5606540c98479a83e299487440358b560c4c03f8621032a507c874852f02720f0c96181cf03ba075499d8f99032606240f993df08f222a44508fc3006a17cc6428f6c806b5c74454807f0a5e22847e180111112151c2a6805d00fa00d403885d30b8e0a148e69183182e03147e787b68b8f218458d4035806a13b630185d2806b22a403f852f11423f0c00888890a8e064c0c4807d0b8e046c2768285006913b6276886190c220da276c76109da1d6223cc5ab062601fc3108195283e43a4297805d02720f0c96181d51f3216ac09c933b0ba217cc2ec8193032a11e463480cd066a0d84b9244798b5604e499d85d10bb2180c03841f3827201fc2d588a503e6233c189847922f20f0c44892cf2a3a43a40c98a650a5e4b0c2a681cf240d299609c83bd22f2148c64f812d00c1233e46780b3190629dc13292ce919f12f4375801f03e6229409c807d2c720c1446787192a39233e46796648e33007c03e85ab259e09c487485d9234e147c8fc816525d6102223cc9f321e64b0a0f9c139032a547445285ab14d207cc5328285114a065409c951d14d211e40f9c139032a54740c888a50b561c6488084bd01660c4c0f991c294d304e40ca8cbb2a3a22942d585cb119e299603f96652ece1bac3104a418b5619ec30086250ad61b2251fc26d2b6d28f669d813b0c5528ee7b88a6e946715c473a4a2596fa16845bf4a019d562f424f8c95f12d127be5628bd713662df24f1c6d51dcd0f66449888925463bdc030437ba5d61222019c03306f5000e00183d88a7b00cc001853c938700cc0018f188cf300cc00186788ce300cc00186708c6700cc0018632895f000c01984ae8ad3000c0198568936f00cc00189ee8e2b00cc0018714850f000c0198286936700cc0018a84934b00cc0018c3287bb000c01983dc8ffb00cc00187fc9347000c67e499f806638b24cdc003006657fa4cac003006629a2090c033000604820bbc033000605da4c9c033000641424c5c03320f1262600190748db300cc36c49878066000c86c4983800628ca4b5c03312d50036019800c92cf00cc4b3495f8066257a4bfc0330006314a4bec0330006262a4bdc0030066261a4b7c033000625ba037c033000601ba4b6c00312d90136001804c92e3000c4bf4965800625924b4c00312f5253e86f8dec8bef0a248ff87b70bee47da47ec8931112191c69848bf977a3d545dc48bb8afa1a4242ec5f324523db23ffcebf0a964f5a3eec3670ffe0d8a3c6d2a311523e9c95246c39186204c7518d4f26bd1a9e3d6857521a914fe3bc86ef24d514061c787c68127024c3614087810e1c4a1cdcd3511e50dbe29f85868573180c04c428d98722ff204cc099270505e646b8e2e80870c2444d888f0c06010a0a8c1950d210266184889b111e010e0668098806f1ebc28687a8806b5afc280403380662bf401a8151006e2bd41bc87dc806f0544021803506da00cc57e839b1622013c2af93a1006e2c320a8c03506da00cc57e839b16222bc41b9837f15ea2bb43bc8041061e157c1098b570a8a29c2021c03506da00cc57e839b162217cc58085f50bf22c2457681b300862bc41b98af50ef23f9c7d588c5061e084c97990772971010e3c68b00806b0e6c588871300862c240a88b190ed600d446841518bfe00cc57e839b16220bac4a9859b119a20740d5817921221b3a094d055025205aa01bcc75163100d63538b0c806700cc0a88af506ee2bb47538b008067054457a8377017200d4019836f006e2bc41468b1d00862c2404494b705de0c14317834f221a2be2146c03715e20dbc0a88af506ee3dac5848043a0b22c0201bc36f10ba2c6401b8b2102a22bd420a80b906ee392c4ef8a9f18fa2c046d883551612010c4a78b04806f0dbc42e8b190172) (ReplayFast.packedGroup 6 0x1134167850b1c361544030859d05ce1cb43b38bd109a62ec49ed444d8ec61cb45c94233820a130c11982d9914a1ca20dccf6d0be60e34020844d0ef21dfc5e88bcf0372038c08d8119034e033416c41b98dc211343bf87790f0229a40dc8f6d00820e3408285f3096204648ce85d30bae222444788a10f6e197c21a8cf70aa23b4c0e88fe309a254aa258c6e1089a1dfc5e78bcd0f022f543bc8a0117a21d8c53481b9179604145628f6d0be602e40668b17150a11543518bd71b86236c3de8ed51a2630e46748a91152607940f1831b131e29cc3b2898b0b4e16a44e5895f05a627fc25846a380820e3445085d10cb624143fb86a327b51fde5ea8bcb158a124c09f8a8115562e9cac388e914fe2f4c3fb8a4914be3af47798cc91e9a16a40f18e79001a281a3fbc7f714a629bc73e8845098e16047f04a8597aa4b1c5dc4a7f8fb229fa540cbd50f5e1ec45e98a7f8dea573c28184d1251650940e846e1889a1e045ea877f179e29a47b68041071a17cc25f84b500c229d406680c1162e082c3708fdb177129d61c68119233a1a8ca95444d94d204147b685f3089a2692534c1b917963db4020838d0be6032c980811903324b2c0b181ad162e174c7388bb906fa12d444488a12a562f5c6e18ed307aa236c205867c934b01041c6841903a2083c125829705be0afc030919d097e142c2a8863b0ba22224a5c444d9eda01041c685f32332038c9aa811b02322f442b681a7019a2f3c16ccbb92b762c5a0dccf6d00820e3408285f3089a2af416c84190372074447ec0e318911066020838d0832018470d84b5052e082c2c4d52b0b110a5e12482970495106625f858b0a150b66107824b05b20afc03092cf11fa18ec1b141b9957a17cc7b68105089a01041c6841903a22a240dc44198be63db41c68041157a29940088bd9020a113456280b901fa038c0d38ba702322ee43508419082202d458b958717ae0df44d24a65a07630b434581890235113632580cb2602055c0d18627232a1a2a20cc041071a192422691132b064d5c4ad84bf096a32bc03080c1083231aa51dc66906fa1a4c46b83d50d36102c20a841117262e9c8bb830b0be63db43898763071a010479c8bd10ada1d9c5e745b78f0216da0ecd29f23de286c0ec968326bd17be37b85ee942f4e8c2c985991fe6074203ac4c700e91c5645c8714941324e477087a483b323ac94f91ef1a6a110c22081d11052236c21f8b95085e2eec44888c1124e2f7c1bb81d917ba2824507cc41246d28263e4877d0f4a15ac43449bb810201f4345420592fa26ec10249cf8352499408a49c3941e131403d499d832a493a3eec99d1052117a186c30d0fb915b626185070a1615b425084a5055d26767cf844e91f71ec45df48038efe19746878802919f0ed403d84b51839231e02f8e1e90570d0c41548b58dd24062183c3070de62272430c1ed22a11fbe1c98f308ea310fcb728d468e330c0c1c2948a8df301dc2ea46df904a1eb2360c8ff29522b4a34ec3f5161d1a662e985d7120a52bc0a04697819a0e4c30180412b564b3408c468f91361b7a304c0cd072607ec19f45659b5e398c7814563918a1d6228bc77d099b0e1447d445f888a3c9220cc20b2bad0dbe4b389c2868f17ec9a1427f83f61dfc85a41c7a4421caa0aad5811719047e37b87aa80031da400086dd11be1fec45a856312322a7c54e8a5514be1cdc2b28f4c8003237c3b487fb116a047c20c8e250002298c52f8a9314de4d0c47788450d320dba000c7690d1e117c0bf897d137625bc50b897f11be1fec7a6968f00022a4452a8e311ac60d1c0e3820480033dec477815504fe14e430489650002145a20cc769153a2a845468a5f14e64d0c4778f4d108a14e434e8586823f117c3b4868f11be1fec45a8a19143a047c4bd89cf12322a6420c8a9d151a297c1698f7b04fe5a3a22fc7690d1e1b7446f87fb116a246cb369401188254c454e8aa10a7215945468a5f14e64d0c7bd968f108e211434e827f08be1be208fc6dd116a28244bd817f0cee500408f84cc8d1f1b7446f87fb116a1a3c5508aa910020ac451d94b28d1f1fec5398a57108e0aa4718468d8dd61bb405f42db918a0b6a310d035166d185e0f582e50489171e0f683a48b7f5c9425494370b672db42fc8bd0895345745b54479a4225662116c8a90be6185c744868e83e705544c1410f9c661b02086c1d9180503f62d5807d02724f7c01a801f045a043c07e83052c720654880951d0c5a13a41f384a921ca22741488fff06da07ca07ec10f045a00d400f81390b5603f4475864921d232ec3f7851f21ce043438c91f90fc631aa07ec0fd021f00d42d5962d0a561bd487492cf04ca114c15091a681fb00d400f813900fa03f4185843d2c7103f607e93df006a007c09c807d0b56306c0879639032a440427481f38e261d8c46882cf1ed9043e00893df03e603f460d93a7017208b401a813900fe16ac177810f0cc24dd461288bf197618b43178f070bee2a444ea925311a217cc8648b170bae105405a89a4821f4de460d93a7021e1a349d380b91d224b6490287f5085b225444c84d3202d043e54e8a8d11a217dc2f9862f081903f61168035003e04e403e842d18d211e4b1c810f061603f40d385b30b5f17cc0eb88d0851f2e1c1b98b9c81fb10b46348139021e32ec32394e12a3a))) (q (q (ReplayFast.packedGroup 6 0x16c37b826328e22bec36f8dcb082720a4144403580be066c7b680410be616ac55e8291006a40ec7df40358be63db40cd805f157a0a441408011219216ac843881704662c5c0dc85f5241e14ac253841305120b9c3e78565018207acab79573209a00d42004565902e2fa45f5876700b6010453a852f8e5a2e5a209cabd0b5617d4505805b008217cc05c841314ea17545cb88890a7e00d427c8005083e277454e8d5f2b91104e2d58acd016a03042e781eb041a104c1238b9705ca26cc5de44a780be01042e990fd059e03043e784d904c62ba2148c5ab0522483c2978f0709460b3a148c0411c3640ec85c8624850317cc0cd8f6d00820a042d58abd2b06444c25a80c1052242e4907903b0c490a4600888a100b6017c56986f704c6424c4858c4d29fe486442c9224850308cc58b81b90bea0a045de837d0be6066c40b8be91eda129c1488bec894f228402d805f19e22b4c14993d7028236742ea84b501810a461198b1706fa06e42fa8bdb19c2168445086d705222a7c25088a100be06e42fa80b90fc637ec63590c9207e47e47a98baa8523017c05c898f187256145f791f90fc6244a140c1b90bea2f6c0cd88a100b63db402080b9072a564417283f717de33c45f6924d128a43248df8a9f14aa244c687829f17d24134121876b0ef20804643419b837217d47b6819b072a0e345cb8281052219245ed8ce10b42200c5f48233162e2ef41b685f3094e434461c87630ece2fbc5f582e70fc61b84258d0c9207e412a253c05b00be1b4c36a86d717d62fb41e6c3cd094330e45f743cd8ef201042eb88111bda380494582ce852306e42fa8bbd0c5e08cc58b80b9210e231c50580111bde432454584151dde33946af428184662c5c0dc85f51eda066c1c68b9705e20e545de836d0c5e17cc05c92cf120a2f6c84385a119c20f546f787130cce2a443b1898f0da61bfc8768be8833718bc7b6804104662c5c0dc85f50be602e41e6819b259e24140308bdb210e12fc2a885a119c2142c3b1877f0f021de45f48bef17d61b5461c87bd11de48f4548831b2be9066e25085f31eda0f341198b17037217d4172828117de066c5f582910efe2af45f488c7094e240c5cb44a787ee06e42fa8bdb0b421b545f782e51eda01041198b170172129c864903f0ff639bc48382011756090c18584291ec5129e4a29352852301048458081083213f20cdcbef05ca017c02080b90ef2066c81e8a83209a0a5c87e8be9172e0a440f5829f040212b425a85cb05e20dcc023811903a2034c26a834f0a1227742b5857114921ea456d428189423db402085f30f020a042eb80de850306e42fa84a11eda1e04af48be90082129c14f829103c21d1c0e6820108aa17cc1e68233162e02e45f586d50ece328c84388c7096212b425a85cb0e1229d408c8a47172e57cc14080d329f112c65f58be900820b3c70d84c709b2352c5298a491992320c9b944a18be63db41e6804104662c5c0dc85f5177a0df48ce85b90b96173425084b10f02129c16781f903d62fa49ed84d309b7368c5f544b180be36ac87e44a78f020b9c12644a184662c5c0dc85f5177a0df42f980610aa2394438943cd8196058c7d542339eda17cc020839315760f3434b41b99eda17cc08281b904662c5c9148abb089b01041c983cda1821a82119cb9306e608cc5e78041079a11344458889111e228425380cb09621de4167850b09a60304106813700c2165c25044b189b62f3a253cbd706e608cc5e784db0ba618bc0208373020a2f3405c8779059e142c70d84d30aa2167406f84a7177238243ac83d517b21fd451d8e8c879b2e4c1b98233179e0f3425884a0879b02d42e783cc89632e4c1b98233179e12c426dcda317a112c63c084b500822f345c983730466041405c84b10bae129c2ea80df111622244508bb91c123edc5eb83d517b2053c20a8a3b2d0d12c63bc862f008212fc5c9837304662f3c05c84b100c22414967816317ae2f2c7d5822b11b60e540698c3917723bbc5ea8eed17b2175c20588c1103230b449f44b18ef2010425a8b9304662f3c18b80b909620a5c1ca8bb90aca2f54173824703c20a7c14881eb25822ba45e984db0fea206440e8bd924ca105446f81151236061c0c18a9f077e27547088ba689b721b426d875a8acb240c5c944b1896a0dcc1198bcf020a02e425084a78422083410087790082175c06f81d11772499408a81990306470c1898ba7278e2b7a1e6cb9306e608cc5e783cd094330e45ea43cd9726129c5e882f106e6128402084b5097e0414258806105ce0f342ea80c1213608343798136879b12fc5c982f106e612c403082e7094e2f445e684a1008212d408283cd0fc619245e585b517721a8c26d8565064627446728daf17b21b864a08d148acb0bc41e28e0717b2159448682011c791a8e5dc8b9306e60c5c05c886d0a121fd43a7881910221d2c3a9889d17b2484c521831303c22e9c1e38d0a8baf13542c885088b6b037c2c891de879b18bc17382f1062e2f5c463801117b23a844f7910917720f141e68747209a2e9c1068abe89633ebc0658bcb1ce218bc32e816317ae3eac46d910907aa0e545dc44a786e608cc6d18bce89430dcc253444d97260dcc082844d0942129e3c087790b6a2f52250c041059e386c25388c9094111365c98233179e041402085d11bb2) (ReplayFast.packedGroup 6 0xe425f80610196068c5de837d09421e041488bdb0b42338414088a1210e053c0528c612c562e5a140c2810be606e42fa819b1eda001c01c84bf00c2032c08c8035102e2fa45f684ad034608cc58b8bbd06fa12843c0829117b633842d086d7017217540a0861b17d61d9c0528b9705e229443d793731bf6421a140c1b90bea17cc7b6819b006a00e425f800700c2205c5f48bed0196068c1198b17177a0df4250878105222f6c67085a10dae02942588b968233222c44b85d4814b205c5f4838d0c7638e426d4039837217d42f9819b102e2fa40038f6d008208cc58b85d30196018408c8bef00723f6c5de4039837217d42f9819b102e2fa47b68041000e174c065806102322fbc3b590ef006a2fb41198b17159a02e401c90871416053c1ee8c4f14a630e41b98b97014a01041678e1b098e10c473e8b5717d504663c085970a1500e60038f6d037217d40cd85f30ba6032c030803517da205c5f4804104662c5c05c88a12b0617445ed859f028216b46518bef0ed600e42a98fe30a16131c3bc8beb09b242bc03f82f12b0a006c5558b968073328c45081b90bea17cc0cd881717d200d45f686d704662c5c05c8c6b19ba0f9486490a3207e241c5d54035800e06e42fa85f30336205c5f48f6d008208cc05c8035210e228401c8beb0daa04642e995830ba2032c5ed859f094a01846788ad319c21e04140958507fe28b482b8a9d207e312a140c5ad028209b475f90db0a8e13647f141198be6001c7b684bf00c2032c08c81a3872a2cca08cc1b90bea3db401a9087000e12fc030935717b6032c2f9819b102e2fa401c8beb0daa22841198b17177a0df425087cb18d637ec8fc8161219256145d59301200e3b9a01cc035210e228400381b90bea17cc0cd881717d208cc7b68779023212fc03080cb0baa224c0a0853f041a068c7db8fab00722fba08cc6ef0ef2228402085d30ba2142c065814100c233c4569820d0a8e3afc485960b07fe11fc1234035800e06e42fa85f30336205c5f48f6d008208cc58b80350ba6032c030811905020c745f587790a1616042cb85530a8e2fbc75f87bd0ed62eac9a28005049629bc846431d9416205c5f4804101721b541e68e1b0b16147455e855b1fc62f6c3d7857b0b42326418e43cd8daa1cbc00f8a0b008202e426c82cf1fc61e0455e91b32c2e2fbc5ed8ebf0f7a168418ed585232e520a140c81717d208341058beb195a2e5a08cc5d3019601848778a0b102e2fa402080b9028207fc06085d10dea148444484ab2f0a131c2688beb241e1d9c36a8bdb0b424d1408c82011a96294c51682f1172e083c0e88f1b01c6330208ccbe917d61d9c9a28a0b11d6010405c824902321e0407d8c2d17de0a243de831d2372294c49f87f51a9904661b3852e806b001c0dc85f50be6066c40b8be904662c5c7b684bf096a0184065803502320504140888f0ba9046602083cd02320454796838d0332430c5de8b97175600144fb8ade879b23ac1e68199035a040c8618bbd289e0df461c8bef1756408400282d11a850f369808fab269a03b41ca816b03223cdc20042818196205c5f48041028207fc14085d5111214fc5f5876704062e5c1b982d3079a3eac1ca90d117790f360208103049230e43c08bee85a704540ab91c284070e34a958366806b3db400384bf00c2032c0a284b5095a06e42fa85f30336205c5f4804104662c5c01a81410baa222c44482810a7e0b4c1c6820285a70874638808113760b2c9e890d48503032c0d19265045500d610085f514162b3405c81bf041a082c5f58b970ece1b541788373006a1f143e18969133e221c4c289e514ae0d3c2f28d4a814b2af41698bda806b02e4100820d04162fac5cb876725a60bc41b980a4800f06e42fa8281210e282c02f82790be6066c40b8be91eda01041198b17017200d45ed85a1000e2fb40a786d705a60f342098bef21fa1dac2568a5118720c6c18c870c88271b5c505804101720b9c2eb80df177a0f547138a91131e0bc49198b96879b205c0a78bed00b6017c5f48041079a0b9c40b8be917d61d9c5f68a0b00822b3405c83dd14a61c4c1b6837306fa40845328b97177a080420c863b1cf610c4b0890a4879b2fac3b386d7141602e45f790fd095a294461c831929b50b4e5f686d714162b3405c87630f021de45f78beb19720f745298a6f18be4e44a5992c7098e0aa41698c2f139218d431b8964800f06e42fa82810be6066c40b8233162e3db400387630f021de45f78beb05124b1c3898bbd06da0dcc5cb92b30c7610d44618f1b1da621040e881412a564b1425a86f52021001e01a805f1eda01042f983cd25160b3c0038508879b0a042f9819b102e3db402081b90bea0f340a084a70ac90f360dc85f5006a2f6c2d0805f0be6066c40b8be91eda01041198b1701720f3425a86f50ba243f4bc28afb0f9e204c5f587f508a6432481f86d5120e13e21e6c5f31eda01040dc85f503360a04209856501820f322b2c05b00be07ac37b947115f6372c14d90fd0a9e5ba43a98246879b17cc7b681b90bea066c1408413006a2f6c2d090871416016c02f881717d201041198b1714ea174c2ea8b9711160dcc57d83cd172e3db402085f317d65ba436a82e72b1e204c27e84b11779104e40b804100fe386c25a84a701821754445888915f614fc40a8412894f)) (q (ReplayFast.packedGroup 6 0xf1c0028ba908523f145ef8d1f17c61da45468a490c022794207812717ba1ef42b4c707063e23c21e3c9e503662a742b483c726fe252c9a045698c0206cc2b48bdf081e55340d18e9317ba2f8c030845905ca37c45f34569842612c630081b300821de40d18e93052e01821e3c0b90cc244445f38919123a1fd42058d1f17c6467c3fd871b17bd0e865e5877b07423a9c1598b670fbe00e21d0c37d06ee0e045bf8b9516ce07ec31c847a856723442f98699000d089e454861e82f744444ae41758bf22f2a04cc5f30bf602645b341498efe1ba487641278da61b545ee877f21d902a623f83ba812f15f41098827044e0daa02bc9431186195c50d80a9127620bc888404980920df461c92c7140e2f72024c0b900ae2f9c1cc83e508aa47240a68e9b078e0df47a98d2b012e119c02488d0812f0f1c17989f913ee27544f4832307424e4c159817b012e052409340498172015c5f3839908aa47241f2814d1a563d4c74d83c706fa05d44f784b113ee11942b482ad1352271c33c82d50bf201240d044b1878e0bcc4e989e906460e849c980f705661ff20a6c3c705e60df454f8a9d154a27544f4897706460e849c98467159e11940a682a702de025c696405797c60df402b89ef17b644445e587130ec60b8451d405797c6015c0cc837d11a217cc4f78bdb128e340a02bc3c707320df422a87130ec612c402b8be5000a27dc23682d114762f2a258c37d0e261d8c1cc831708aa02e45ca8adf196612c44fc89f7016a034c4ea89df000a384478a8be503c208044a08a2317be1d9c5ee87db0e4e4a3c45e84b7112e2264376885705c2464c8e14a3b86fa36c44688bdb0be617e44a38b670b3637244388821222249a40e84a31907a28763b48a0b90ce281e2d78bde940337fc5b349ef9b622f2a02bc8c300ae507422f41d983b234d24f2c8eb20164a7494f49cb8ece2f724e4c71321a20df41c08b9516fe2d9c1858088938300448688b950e260df41c08b7f134f2d9c181808893432f740088bfc8ee30c44ae345af89863ad43b886e7206a0abc30192fd0b5e23140eb86fe8b5f1dc43739035055e130c75a8603114a227418785ae933f421c468435b86b641da380c38f0e01262e3d587a71f3e15dc7fe446f914a1bb4237495f83de1dcc92b491b86aa2df2488c8a119e1240e408886c91eb064c81448e9828217442ea84bf20aa018237cc14111521be2472c041048e085410681d1119f03044e748c98dce4b943048d7a84530bac408822900f610b41da47c785d6122467d921f030e20721b8c5f300222e541b88b9d11ca180c2ff8b5f172e1f1c54593e916ee23245d086311ece17dc3d7827e91932d7c9f48b7702462e7c61597251736251492447c7973a1f1c5cf8b5f18ea2e64261901327d247823e3c01123ca2e5447280b911922e844a087c7131a1b4c36b928f173123265cb8b9300222e5450f932d098e27f461291e516be23943188dff0c1e2e44286894920264fa43b18b7705d6231c46788191efd1f1e091894124821f1c6ab43718c0623245cd85f311ea23a43bf837091eb1ba41b848e996be4fa47198b771732130c3a748c996be17cc46088230dde1de43ab875909a608349f48b7711520c2430f48839152220a15bc6d51a960adc10248c7973630ac087879b173d1596453856491071bbca33488191021b4c5468a2b191e2bda01cc60300711fde4619173187d00de4748887134e263c4f68a3115220e8430788f5049e00da3f1c56f28391f1e8fa902a8883110c22081d1103e1f2c3fb8c8d0f8e15d444587e30f511fde3e5889111121e9c3f1c3a912191f1e3e58813141224da3a9c45f12751d3e4538c2883b323ac94f900b128e204c0ec47299f6a0742386c4390a351c0645381fb0e024832346c68d25191bfe00388d08d2b1a54468469f954a25dc468869f08cd1b8644488b08dbf198c7a346c1928e1d22351c8950e8907e60fc86a18bfe1a6695188168ccf106439081d08c73229c064868d18dd18368fc8f89234242822e7c3830b32164c21893608b9b0bacab645b98b36253430286d1033206bc657886f12220b4466545b58c723b0a26dc4db0f51167666b8f86823706a4071811a8b172b5c92f9172824f049c4d0897e8acb1f1c75a84c11da114be09a83bc89f3082c51f44db8a520742026c587009a287216cc2d9055d12c656f8d2f1c69129e21f8f96894b230493c44a1938225fa23fc15b263d104e5a78eb9152218344c744018872299a1c8c3912b990f968279043176d0f3645086c08347032c0d1431da6e21dac8a942cf87120c3c109931c85032404450865302ca0a840308a5d0aa61b1c0c485570ba216b40a083d905024c1c757807085031b1c0c4816500c24bb4066810907fe008450d8ca52019066e0cd80071142194c489419b8336001c45086530be60a044a682cf21de174444b8141063a3cac1e642e985d22ff21e6c1b9000e17cc3898763182e083402081370a16165403042cf800e0a044a6819b059e0c7656980cb03710b3e25a8557000e0a044a6819b03721fb4060829b053e0a463898763182e01049134281a29e001a0dcc4a9187240ba0cdc0070ca617cc40b40a5914a1a62006c88305ea0bdc384800d2a8900e62619347112e0b62003c233162e06e42fa8f6d0be602e40cd881717d2001c01a8bed0dae) (q (ReplayFast.packedGroup 6 0x19e4389409797ba00545dd804916fe0d141bb906111a2434406985f310ce1d9c5ef881d1ace06241c98fc080d700545dd8031012e2e546b0837707721d8c0d8853917ca190c0358bdd1022219229cc6610fea00545dd891f154a25dc54f89d506ee234429c8bdf10221ae443341b18062025c5ca86610fea00545dd8d61123e2a7c1dc8aa512ee2a7452f8a8d13aa0ddc2be8be118e606c43068be511a21ae45ee8d6b10ce389c36b8789103a0f1412791a48d731cbc1bb8ac90df607248078b7e83930f5438a82f1039118364508c451e4e219a1dcc01521a22eea0d8c01517760ddc48a8bdf106220ec16082c721a200545dd87f501721d9c5ee884d218e2f943d787eb2cda3f343178b7f10e6055c1dc4097922a0c2c0d88be502ea1c4c04b81c50c1a473445d460d842623146d6881c812f14e45ef88c5012d14e60ba8015177631043b38be303e70e845ee41b18616245401881b103e6316c444889f012e2f741c8cda317bd07ce48a8c59038b4dfca4c41b1802a2eec1b6837d07023f145bf8b67114608f41f5856720fe20c2018c015177624a43578be700620f9494f8c7303620ddc1be8381172a2dfc5b3830b07d656a20d8c92900624a7c4a68be718e60f94035c7130ec6219c306889f0fa21ba479e403192522f9c3fa8661002a2eec34980b91592246454e8a8d14be00c44a68be502ea358c0938bdd0ece0f5c5ef881100d62f842fb88f1188e14e40f94127802a0e845dd403192521abc359857d002a2eec9bf88bb107200c4389881710cd00c61bb83810389005601881270d5a0052032c2cd2189005600a8be3036200c4093857d00ca2dfc9bf88bb106e20e41c88c3911a22f7432cc5f302910e461b9837f038b2e5432c8b668363049c00a8be3006244445e5882f17be1da40d887490062049c88882c1126a252c87f41b18062049c88882c1126a252c0328b7f06da0dfc0e2848e824f01945bf81b117ce0e44093837317ca32045ca4391802a2f8c4d281b107211236aa7939e836312340d88be4891b1234358c9510ca6576232cc213220d12360328b7f03622f944a8848d06fe2d9c0d986530e1d12360d88be5002a358c46888670be6376c68741b1802a2f8c50e8744802b00c48d781b1002a2f920d8c85110a6254c3f08caf193619640d8848d0d9a1ab6166860b832a15f40e8401582ea00c48d7885110a6254c38988d10be6182c3688a150d9e47ec00a460ba35e00c40d881ab0fd62074457451d85d61aea212c2f1084910764a9893d24ba4d7a018c031119a2f8a0e2c1b316cd00c620e81c517ca2544018806516fe0dfc5b3865322bd10760e28be5107a2bcc4338712810b09ac132808503a21474944860a838b10740e286ad17cd00c60188be50d622f9c20ec17508391ac60188be5038a1ab64a5935f07b705d441e8c41134e08445ef4031907a07144a883db1dd62bcc49e80310d5a1ac435c8735161e297451743db97ce20f41ed8876934b31045ef487780ca2dfc5ca837315e626922edcd6317cd11c6461887687b707141c485950567254464d85db091206c41ed41c580ca2dfc0e2812706e60dfc5f28b9516ce254421886530b1e457a0e2c2b308e207145f3841d907a1072159c9cb038a2f9c15989ac939707145f38953135b2f8c20ecc4117be358c468841d10cd0ace1598dab10e111c62cd8be2887310ac71041c58566102c0328b7f086a10bc21c843722223c245d481d1038a163c32984372222252c3668471192107165ca894b00ca2dfc05c8be5038a2774ae4834b0402163c4d388710ec6234c2f993491acd269e5f18c410e262f7c43388c118fd26964338d6285670bac5f182b312cb30e45ee42b385ca0aca47ec00524691d269648b66872315945f3406587222f8c4a980650e922f9a45ec1750e250ae65ef879b139501961c88be300ca05d44688d630be60ae45b38ea7020a40548d787eb009e22be5ee88658ece2f7a413c7c312c91ff680788d08e8b05d46b145659182252c7d691e90aca1d12351c8c112961a8c7d691e90acb20b40e8439180ca0e445ee817518822f7c231c38f0ac90e46032817382ea30e2032c7fd17ca01942318b9515e62f741fa839102e62d9a3fecbe5047a2f8a032cbe515e625449ac88a300ca1a7414f8cee8fdf05d4468469792da26b20bac1270c7219e45dd88a902ea2e541bc8b6704e70334044889b25ee0fc43f741758ffa049c31c8679177622a41b6830300f6194438d85c710c207b4105938502ea270c43e92b915fe0b7c1394175824e0c0c31c808916ce1a5c433817526851ff62ff86388d2f049c31c867917760db415c8b6706f22e542ff85cf860601ec32885cf0572254c8aa86c703561a5c238871b0416039c1b0471b9152050468886f88d3322a40f683370282175234bc30300f60bac4548489067610c40f6856f02823bda15cc1b30c0222bc76882b88cf30ddc1c089a7172918e60938bdb06da187c5b385fb07020de45dd8b9501ba2f7431c8be30cf238cc5ef4679809e4e8231cc1270c3e2d9c1bc8b9501ba2f6c2fd883d10c9187e55d844d8c06113434b412796fe0df41b9837f16ce049c5ca8bbb09b21d8c2a7c0072685136630181a3034e0f1c02089a50832225c2d6854f059e13621e3c6030f02199a0d3c1a711f9049e1be8bbb06e62e541b6837f16ce) (ReplayFast.packedGroup 6 0x10362058012875b02e467f876706da365c9c843a1801e001c1c8cbe3268630ac50542db800e38ca104c15b003507ce5f281750dfd03ee007800680d7003c003847f001e001c46888c100d6003c1b6821301162ea40ec8bbb00920e042328b7f16ce117c49a83030af203ec6ee820283b310d44a28b4703261fda035c21300d62f8c511817397ca05c60ba8097801e1bfa035c06b177632045f2817514621c4a035c00f00d62ea4460804916fe0c0c04b836d0c720e042328c5509de2f945b3882d114603ec10181ed08e903ee46086f11c8e135c3b04097987216bc5ee406b801e001c10983ac80cb1a5ca8640319186353c49d40158dc23c9a007c015177601ac5ef8031172a0ddc0328be3012e2f9c007834917ca00540f94097801e0d245f2859b0bfe251c8f892710d9e025c410881f03a2061c42b8df91b462f7204bc00f128e1b3c0cc862f03b200545dd893d0816061c33e8e8507920f545d48b7f11520c1406695e51a3621ba032c015177632c45ca403180d62f7c00a8bbb012e2f8c3b48173006206c4329806517522d4c0b84065802a01945dd403197ba2f8c3b480fb00621f64104403181f62f745f18769006208265f28459041100c69518015177617fc45087d715a600c4120c141081a23a2018c03110c205c2018c75f02ca033c406803081f72f8c2ff800f002a1fa47958653114218ec12087ed07b23a4c25f85d10ba6050410589e1036a0e3407d8366848300545dd8295053e09045d48065809201946204241924205c20b9c06b17be025c5f1876902e61ebc35087e70faa2f945f08001041312645f34173898622945ef8015177604a49518f81112e050439581f502e34b1c5bf41298efe379204bc5ff012e2f743bd8817254607e43ef90b4812f003c1a48be502ea0e44035c5ff001e16bc5e5806b012e166c1a4877520662f9406381751d4e2d9c3c2838d1c71025e03585af17ba2f8c04b81710bfe194c31d801517761de41098129175201245bf83db26120e142a2412984261de42ff86530c7623140078015025247e474984bf0b2a27847b29306825322843bc8173002a003c3298209025231aa104c2130ef217fc31d88c500fe163c0f8844b0d9240cc101927b023104a610987790bfe18ec46285af001e00549ca8a8f052a2a6c10482411d261fb4030853f1fd209b4094424193c25524acc8b3e82e70fac09841718b5e219c3a28be4812f003c5f3809702e62f9204bc8c5128635043a9406b8b5e2f7400a8bbb172a0ddc0358775012d01ae00a8bbb172a0ddc2d78bdd012e003c2cd834917ca01ac5f38947103221a4938829b10e1025e61c8be280d700545ca8d6100d600545dd8377179617fc05c8ac911a23a9c2f18b670f0a2dfcb5e853c80d700545dd85af17ba09045f181d906ee2f2c2ff80b91592363c6b18a9d151a3a9c5b3878516fe0bc414387031f99003e00a8bbb0172198404b8bcb00d60b6c5f3937f001e05d42cd853917be1dd41d088d11d4e17cc5b3878528d601045bf85791332142c1ea9355146e38046b08f4f02e25a1a29cc06b001e005416d81f317cd0f6e0a088a9081a1be20f9c1751776358c3b381f2801f00545dd806b0a722e54007836d06fa0e045bf85b716cd003e1ed8be5002a2eec16d8be700d62f2c0078661017217e45b38c5922922ea47a98049154a2dfc4bb86790b7114e65f2801517760b6c5f3806b1796003c33080b9068a0ddc29c85f916ce31648a48f3520c616e229cc01517760ddc1edc2db1a7e2f9a16dd11100d6251c987406b812e0b6c5f3911100d6230c1ed925b16fd0f6e03582db17ce444400a8bbb17c6025c00780491752015c1ed4499802a27045dd447f8fde2f92035cb9505b62f9c8888be3001e01ac1edc3db17c901ae00a8bbb06ee0b6c5f38be3128601aa1dcc0ef028617fc140801685b72f8c00a8bbb07722f7c3b490d1172a11fc1dc8bdf17c61da416d8be5002a2eec04b800f0cc202e48a488a10bfe3e0431d85d117ba12b425a898117c212645d4804900ca1c4a24cc8a11f2e384c474447f87722f7c3308be30ed200545dd8097001e225c449889b028216b48688b9508fe08040ea8c370d4e2f8223fc36b06c6064c1c680e68773003c1dc8893112e0504106963e877300545dd809708ca0b6c5f283b917c511961bb837d172a4c245bf43b998723a945ee42db97c605d46b18c4110ce12645ef41c590d61adc436415186164e54093c47f0785025e0ca809701021a4400a8bbb024e2f8c04b800f126611145ca837712ca00545dd96fd17be1da44e0406b80d62592093c097024e24b49874127812e02040a84097832a003c00a9111167e3c742288579012e2f8c0938bdd038a00544e48bba838b1d9c9d68bde812f003c41e80970bb6219c3b482db17bd025e00a8bbb06fa019633c8b7e801f15f4032800f17ce44444978821105e025c5ef41b1917a2f9204bcbe30ed200545dd809713922ea204bc76900922dfc92d90d1172901ae00a8bbb113e3364622803196fe01245d4400f802a2eec01887f50cc202e40358ba9137247245528977001e2f940ba8d630792496423287af05a2210c8638be2801f00545dd806b175201245bf89150062228c04b800f047a071204bc7f50172198400a8bbb00d626e454f89df175201245bf8bdd012e2e549848bdf0ece)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17bc03a852900b61ebc1a187f317f614d407e81e1039a2cac67c872d13ae17cc3b3897518061c2c7db84ad1112224c6ec40fd802249d464f83a101fa2d2a07ac0f5002249d418988751a76470c069879113ba277c4e989f91656119c468871303c206642f980f70ec62dcc93290871056264431f8a412e4622242e9853f230251aa07ac01124ea0c4c43f8875064627444e98c7d13ee0d2cae4846711a20804069819901ea17cc5b98117022a08e41d08d3b2385182e7e1816527a633ac38980612c9617bc1d4876305321e9c37795f314851516008927506261514294879d0f421e4c1e193ab01fa07422e1c0111b8e0d7a2a2c01124ea151431686291a7609b408f91fb1019151600892750626151493b8571a59e28f22aac38116e91516132917907820b3415087ab112e182c31644fb802249d429585b119ea18ac967956b0afa1bd4132845305420efc8d382cd0031106e00892750266187420d813b0dea150c27d8ded2a7d13ee0089275083604ec2a186f50c3a04e460890df2e4613ec00c82cd284a15648fd95532ab6358c185952289f7004493a841b0276150c09c90df2e461fd45fd86f50c3a04cc608887b017220942bd8c03050a13ec256855500c2114c14d829f0f5e1c145238ccd0e7233cc6b1441b8c3a004493a81390266304443d831104da1bdc64c811f21be1ebc2ac91fb06863034030955317f65c8c14f93f7188608045a596ad0ae2300c1428f3b14a629243829343095a443a11fc41b002249d411f813b0c3a326211fc64b002249d411f826d0dee4e9211fc01124ea106c1898d3b047e2f1c2a285290c5a19ec5f88dff16e603048e1952b0b85151611f8bc7002249d40e88e5f0b85106e00892750dea14ac20d81330272253c00892750836150cb8b441b802249d407e8cf50dea004493a8b03224a4ee4a47841b04ca0a8416683be8a8704e409985b10a561bd40599673284a018477c81d085db004493a813b026629dc6e583432e464d0c0089275026604ec53b8dcb0686293429586f5027234ec2f985432506421c914949b291e09ac55e820f00820e343d68a7105d908fe00892750e1e4b3c2a28647047d1c3e69d801124ea18ac291852b062632a49759211178e45dc5c546e185b6300a35ece331805059e94f8d3b24ea0c2c29a88910dea34748e1895902ce372c43446bb96e62f1c1c08ea717ad058e020838d0b361814888811b0d9e1b1c0b183c68d73206408043518b1e0d4234fc0410d2a1a5e301856c8d2b084c462830f0dce37da346c7db007112ee3b384bb170519f63749083091919e617c91851c691716008800e894317148f5432f839e0cba12bc4a104ad190e9339243170218e6332833b20b5186e3d7850d12c505d644c81748c1b15f42b886c88bb70c4c73593c08b73156477b459d8a5a38042a585d88acf47ac6dd45458b5610e49ea85290c8e4b3c31692eb04ca1ab41e08899126114e602d815b12c114de0b4840888074ebc0c9913487cb07540938f6887431bdc3b84391ac5253f219dca8d1ecd0cb67b388f117020f545de426f8b3a0d520bac6f50f3204bc1e04025804a009c194409790fa025a0b9c5150a2227c20b8c90504810246450890e80d70b9c151400f801e0242024c9bf0806095c29b878a801f003c5ed806b177601240668a00809305c45f28173120a01240ba83e503ee2b0a0bac17107422f920b9cbcb001e2f6c2fa817117ca01240b98b5307ca048c1c84173872205c45f2804902461f2c90940979146176413784c50e3e5552024c0490123025c5bf40758dee0242024c00f17b601ac5dd8a0100922ea4182817307d611d2024c06b177601245bf817517ca228c03a836d06ee0e045ca8b67065a0cec18188a322a2003c00393430ec614e434697368a73003c0038bdd10ce38cc78293a117bd0cee0358bbb001e01245bf833b00ba001c0fd8bdd268638cc4338bdf195e4e82196c00f00d6001c5dd804916fe0c0c1968bdd268638cc3b1813117bd0cee18188a3214e159c847833a80eb01ac5dd800f17b6012403a8b7e8883104405c869f0d2a3d4a0bac06b17761104208800f17b602e40ba83c90d36247434f924a89af21f44538717115512ee30190bc8933225c45381fd098a1e8a23fc4bb03f61caa196c8a7065911d645480cd27b91106220817280eb187c03a444b8de6186a220cbe7012e2dfc1d0c123074110363758da487df24e465f8ca683e7204c4a087cb03e6110449c91f907de22444448cbf1bd907ce40989411c0e1104a3c40fb85ee259a04bc06b17760df404b4099885e4ba2035c00f03e601ac5e540759eee2d9a035c07508962f7c04c8b7f001e2f6c2fa868900d611d203ac49908962f7c0078bdb01f611fc5f38bcb09ae00b4109904326861d8c20680750d7a10c496d886680eb084c5ab801318ce034c03a440d8a722a7c9a187631b16112c5ef82130172102c2068b5701a63dbc633453988962f7c0169043001e2f6c6a2840b09df0c3c5ab44d781f6026423a8b7e8933112c5ef800f0cc240fc23fc94523ce23046a091a288eb382c5ca4465800e30aa225c17117ca03ec6158ca317c50ae6301824083630f7c182838f0679026604c800f000e05cc0d88b95157628e45b341b18572228c1fa8763026102660078bdb03620fd404c934285732f7c15c876917c5) (ReplayFast.packedGroup 6 0x10bc3b380b2821b006400788db253e024c89a8ba101ea01a43d387a5010a04340bcc37706e62f1c6848b8a821b0064086929f001e236c04c8bfb02ce24f2086c0190126003c46d929f226a2e8404c8bfb085e2f1c0bc88c1021905e600c8093253e003c46d9135174210bc5e3837701322fec49b8167801e236c94f8c3911a248dc4a390868133006494f809302ce44d407a86e90f4e01a43d2808504ca05e4700849f0a9201fc189848d013224fc1de8889112648040b291c3057203aa04cc01901ea1ba43d28179012638042b5800f11b602645e3929f02ce44d45d08377045a006403480f50dd21e940498179114a127c189823e82f3229400c80f50dd21e9404987a704d64a7c0bc844303a215ac1d98167226a02640348239047f05046bf4239801e236c5e38ba106ee4a7c116c8c1124e300c99b8a0e82f3006400788db01322f1c94f809302ce44d45d080f50dd224fc44487230ec643420b3c0990032024c07a86e90f4e09ac3d2929f222215d43458e010886059c447889502f21c8a0b3c019253e024c07a86e90f4e09ac88887a50aea1a2c2218e01185a003c46d809900d202141de816717160fa445392112cde1cac29083372386224c0bcc77b02b9059e00788db17ae024c9bb83b6813305e400c800f11b64a7c04980f50dd21e943d38069010a059c5d08d09171610bc04c851b180605ee758923682f3006400788db01264a7c07a86e90f4e01a43d280851a122e2c135816717420dcc88886fe82cf44d408f929d1b7a348a07ac019001e236c07a85af255103d60348019001e236c049929f01ea5984b918167118610fc89a811f02f205744ae807d04d6397c35786b31ce604fc15086f9081105e600c929f253a153a0b3c019001e236c07a97231742059c389837306f22e2c55d8b7282cf006400788db01ea23da0aec93902f624fa096d1cb02f64ba208fc8c31d5103d600c800f11b62fec049929f01ea230c4d586e10dde46ea07ac019001e236c049929f174203d416e9329178e0ddc4cf40f58032003c46d80f517f503f64b78a6a81eb006400788db18061d9c5d08dcb01264a7c0598949085e0f8c175841d1d8a3272059d0d1178d01a600c800f11b6024c94f826d0dee129c03a8f97174210bc5e38069101a2c4c0598bfb2cc2112c08640b38032007c049826d0dee435464c929f001e236c03a8573016501a600c800f11b6024c94f84a717423e5c64c801f04da1bdc86a85730d4e01d403480b3894a4aa2034c56b00324a7c049842f27660574861800f11b62f1c5fd966100d202cc493885f06560432059c019001e236c94f88e70dc101a64a386cc8033004493a80f502720064189813b04da1bdc03487ad1ad201d465085290872544c2284069802249d407a8019027609b4034861d01fa047a034c01124ea03d409c90df246e05e43038019062604ec46b80b302ce16ac03480c50dee04cc096949b03a2408c166829f1bd231d420485f30d3102ce09c81331b8e02ca0bcc0f5002249d400c813b062604e4099841b02f202ce0598ebf0c4604b20bcc0f50836004493a813921be48dc00c813b0dee0c4c099860710fe21ec0b397230b5604b43d787930c4a4c4c2be8e3b1bd2366c1e282a103c2018463d93430aae293c2f989d91de2174c45480b5064e4982096c6f72a0e419c03081d11ef2408a07ec343002249d407a813921be006409d8313083647ecaf788d71bd20a7c03484f90acd0066008927501ea181c2a181670032030c07e812d268503f600880190c0e49d407a854302ce030c608861914ee01a45e493430e26434407e94a117460a8438c401991ae004493a80f50a8604cc20d8a771b965c8c00f8a4d05da14ac37a813926861c4c07e836d00be0994ab5857d0d5a00647fe955b2d9a0d8493083732cc5059e5fd88d7134104b6008927501ea04e407e956b21be14ac2d886250836235c1d540fd802249d4459801124ea03d409980610be6150c2d8852b0dea007c09c861914ee155c808801904d65b343d682850d5a3ff416090ef045a174c1dd964b03fe43841ca824481eb13ec0089275062603d41e0880d04ca34ec28740f58a8a004493a80f511ae08e407e83e724220fa429185ef147a47ec9dc855111f2256406286ef270d03f600892750a8a03d446b8b8d025a01d407e834302f22ff4061872c825b004493a854501ea235c11c8fc302ce0c4c11f8a4d27aa0c8c72f81d1032a064c0964323a7aa293469d801111ae2e345e483c50626181c43f887502f20c8c03081652386034c0c981d104d60f0c205879113ba274c19093bb03c2030c41589a08647004446b826505421e9c374835e847f03d446b81670b8508e6008806882cf004407a88d702ce01a4a504167802203d446b854524ea0f7c1f3921107d22f2429185ef07020ddc51e8b7517464ee42a888f92a56059c06240f58a8a004493a8313047e2f1c07a838106fa0ddc5b98b8b174203f411c8d3b26cd03d6008823f0a8a49d407a83e724220fa429185ef0ae108fe2a2801124ea0f849758523193215c207ac545002249d418980f51cbe03f469d823923860594675964b075210f426d4239802249d42a280fd1cbe54ac01d8b7303a22f5c9ea85f9047d03f664c8c9f0a52544a07acbc71f862e2c1e28545002249d4189887b21662e8430580f51932)) (q (ReplayFast.packedGroup 6 0x41c35d4127ae461c4a083c8d1095217e49788b6e816723d42e984f109e6091a04ec43f11860c2c00883e5013902a6b1c80b30151040e034843f0616230c008836b0426082cb1c8093222e2ae429c813e8127230c458830b087e0d941c6836b04260db403488d10e2609d47ea406980d20c2c21f88c306d6024c7b48e7305863e441978841216902c6109836a81270c2c21f88c300d20dac04981d505860ec4b1c409391860c2c21f806906d6084c0818107118601a404988a71a3a5a22049c011061610fc46181070786445c049815b027e02c4081806906ca227409383852c95049e21f8069248d040e185843f0786056c46180690205041e185843f078601a4083410d937644d2083c15b0fd6230c185843f02070d941c28d1d02521022034c43f061600440348127077501a6034843f0616230c00880b3058e44d408189ab1375040e461830b002210fc03480b3058e047c1618103077a3c84045913504ba2574359925b071a33ac8cd8d18820701a4008830b087e02cc46191c0816758e4138805b263d01a621f830b00220264133806881334d3c04940698616004421f83e501160db44618099116201a405987fd080502ce1858011087e0f940458069070e039a034c09922224e3489a82610616004421f83e5011602cc0718103020e01a40e840b3918602644589111271a2a3c89a81cf04c202bc1858011087e0f94461928719aa1dcc3a882470a6e139c27588f4815f4ebc07340998616004421f83e501160db437f4093877608241e140698c1a14dc0ed801b1a8d006600c91ef00224e9a00cc019001e236c94f809300d247ac22180af01322fec08684b70032003c46d929f012601a48f58823088602bc04c8bfb2552304c00c800f11b64a7c049806923d6208c22180af01322fec95480b32232089411d808a8167043400c800f11b64a7c0348823012647ac22180af01322fec95480b302ce0c144538d27077604ac132847f00c102ce00c800f11b62e8405981678032003c46d8b8b253e01a44118ba11806204c0bd40b38032003c46d809300d24a7c4118c03102648dc3b483df0165043600c800f11b64a7c0348823012647ac22180af01322fec954810d193e059c0bc818302da2e820c1c31322f20ef41b58365045e0e1411083890e4a1024675888d25bd05b600c800f11b62f5c049929f00d247ac221810d193e0c4c8bc83bd015e02645fd88231806204c91b876902da4b245b988d3000e050445280c125ed05e60b3801901264a7c03491eb0886043464f800f11b602bc04c8bfb24ca00ec4528ecc82cf0064049800f11b60c4c94f806923d6110c08683bd11862e840b68178821b00640498313001e236c94f8069104647ac22180af01322fec954818f031604ac0c181350cfa09b46f487ff1d7e151c08688c312462e84366816d210e33e2086c019253e01a44148093001e236c41191eb088602bc04c8bfb25523afc7008c03102648dc3b4810d111a1cac0e681f506d63082086c019253e024c03491eb0886003c46d80af01322fec45289f2815f222c44888970dee1bd409a85da8133006400788db253e01a44118c03012647ac22180990f2a02bc1dd934f04b503d6189852e8133026400c800f11b64a7c03488231806024c8f58443015e03d411c8167031608fa07ac019253e024c03491eb0886003c46d88231806131c1dd8f99077a09940c5812b030601841168ba101ea0ddc1b98379178e2e2c9c18b728133006494f809300d247ac2218099062604346f4852e821b0264086801901260c4c00788db253e01a44118c0323d6110c12dc239047f08b45d0816d86ee0dcc5e383df1715043600c80930626003c46d929f00d2208c60191eb269e062c136816724ca2dcc0b68bd68133006404980990f56114c057810d0762059c11cc019001e236c94f806902f3208c6018813141d059e00c800f11b64a7c03488231806024c8f5844306da05e45d088c306ca038c5b98bd70bf238ca086c019001e236c94f80691046300c04991eb08860ef47cc818b025601841168ba102ce2e2c3e98019253e01a404991eb08860432116c8c3223e0d920b3c019253e01a404991eb08860dcc086c4b30956224c0b3893a81eb006400788db17ae1bec94f80691046300c40992370ed21fd443a823714b2289c99688d302ce33842f986510d9502be00c800f11b64a7c03488231806204c91b876901260c141858c208133006400788db253e01a404991eb08861e8404c83bb1ce6469c44a8305174224ec5c5837302cd026629080690032003c46d929f1046300c409923701264bac908861480d3006400788db253e03d404c8bfb00d21bd43d284a3015e1d8c3b3825b180502be00c929f0126043407a80690dea1e9c13591110a9d01a6034810d0032003c46d809917f603d4049929f062636d48888007015e29b435e40af80324a7c049810d00d20c4c00788db1b6a444404c8bfb0aea1a2c221822d021a006494f8925001e236c8888007012602645fd80f5268638cc0b3972318060db475993a1015d08b600788db000e4a7c7d086bc80d3006400788db01322fec049806901ea02143778c030dea028c44b888b021a4a7c11687a90aea1672116c26b22220b6a042c7a7010a1e92086c019001e236c04c8bfb01264a7c89a8ba1021a2244377893f1806) (ReplayFast.packedGroup 6 0x2a65c5837d178d02663b487388117238c48e4065ae4a043c46888c706f22db201bc0a90dc600dc032808b0132001c05b40c9971618c45c040b791a238cc1be8b82815300dc30f80370dc601940458099046612046ff8e3316d502665f5800722ee37fc5c2861f16d9022e04580a92362204c03a8a6d0dde23040328455013200447dc8775202e035c269907325160c4c07a82271f8502a60458a6d10261bbc3d388c1002202a4727805f2516405a055ca8d0022003ca278ce3175602dc5c040a98dde3822045c06508aa00dc00887cf015202ac460808b10be0cac7db8e4f192902ae0548099006e01943718011001e02ac7b6973b01d63db422a863101b637fc7198b6c8157004400786e3006e026403287af0152372c003810301562a4454a8d8b12e64d0c46880d106fa001c05c8455021a0db45f595d10c6200bc06486df01a61ad2086c7670c3e2e0a081c0072e7503ae5f48beb2b422da2055cb4f1ece2eaa054c7cd1b9600dc0328455000e02a444c86f70dea1e640ba812f07864844ba540a9806e001c03286e3015202ac7158b99016738cc5cd40ab815200dc00380b90f5e026403284550dc6204c008800f0f060d14461830b226a10fc253811f2566198442f80ab020602cc5488d8b11a20db41b280d3208a03aa081c099006e001c371973a81d72f3c7198d9881670064113832c815710fc18588c3133208c2054c03700ca204c00888c10eee0cac64c8fe508aa001c0a088832dfd01960328099806e204c0f989410f9602ac7028e0701520fdc04c8c9a815325040558e0501521f2c01b81f3102600440b483ff05320a4c3f192ad0dea375c96840ab8f96250401b8813111622245048c8881531f2c4a0803703e6204c99e8f9323e6228c853809987de152c94a408b91823ba2032c0370dc6022c5df806505b62f02032c037011622fc008808b001e422440980650dde5ac40558317002202a40459255006e2f1c00c800f013205044608fb90eea405c9b7907325ae134c49f8135032603d41899137238502ae00880a90116495401b8bc70dc62efc03280191026003c5bd830505b62f0446086ef117e2ee42d082270133326430d8074811701943718037102605f40458099000e02ac058cb831c662e12055c0070156382c5cd40ab800e38cc89388d081531b8c01b8be9177a022c0038e3317d502664098eb3112210bc7cb8fc71a1206c404281591b9501960328037000e252404c870d2bc207449a1876305d6372204cc099126600dc003881312924d0c3b1921f05d61f340af4099806e001c409894920be42fc49b81d126861d8c940408b929200dc40988c109ea39fc82f868a80cb022c371803700ca2f0437788c100222ef492a8ba5178e0064409800f0ec61d5c7db84c704262e4400388bf1772168499680ab11022882045c0370a9d019616d8bbe806f204c0328037128e4c3c9af40658d82251c00a85ec806f1b044098947006e22c4221907311225ac41a8403781321b044a3808b1026318c0548bc10132204c4a386c10116318c0548b9b006e44440e881871c5637042d940378132204c4a386c10116318c0548baf17360be43718bf517a2300c56a80190172004400782a5006e1984335866f126e25fc44893ab0f5e5d7420981250db100de04c8813128e1b040458c6301522e6c1bb8baf18060f24008800f17a2168417c8ad50032102c05c869301621b4c56c8887131a00dc33c85e713ee27b454586370c6a0192058c2c50022003c04c881317a21684601801927561eb43d7850d11a2258c2d9862f016102a600886ef11ce06548888b4b058a3a74b6684a321a9026640986e30116251c360809920e617b42cd80a90ec61d9c434887117f62eb45cc8bbf0f5e0b441bb8ac68153022c3608099015102c62cd89470c0a1b4436381af2222372c61e40a98e5e02a2057c78115d502a62cd87131af602763c080410c0a4892032c3c908ce41bc03240998d82204c4a3808b0d0240dc2c993e3126e225404c86c70d9a01fc30280eb036a552493d90c32386149c268857e8133204c360808b128e1a049f1893711225ac495140938f9200e2045c9470d8501a61858011087e024c03480a907ca38fc04e8011061610fc0498069015202641f2808b039e098405888c3151e05741c680af01160e34461843f02060db4185928703261d443a6853712ba23442f980b2820f44449c6409d8616004421f809300d202a41f28385011501a604e8011012610fc04081511186222c03487792d65040e18594b91b0d01a60348011012610fc04081510586022c1b680f901630c2c008843f0126040c05483e501160db446180b08207230c4588821021902c645886fe8127024c185843f118602c2049c06911860c2c21f836506da024c07c409d80d210fc18588c30022027403e810306d61374161821b07760f0c55c815b027d040e04e8011010210fc0a882c7226a26ec08186b30d5e0b0c0458107070e331a083c09d020e230c0088081087e054416391351376040c4a586b30d5e0c2c8e08ceb0ba9041e0088081087e054416391350586022c1c6919a820701f4040843f0616004408f92bd058e054204ec30b002210fc08180a9118602640ee889d020e02746a34107887e230c769838d233644d43fa836d061600441f28ddf0132093c03483c5020a))) (q (q (ReplayFast.packedGroup 6 0x268a0b8c8a102e1015e18884f8802b005402b41a38c06068a0cac7750bad0636453850083171de49b541838ef20b3a0c0c949187d05fe185939482fb47ec931417b91163b920bcc945247d05d64a1916482db1de419241699292462a0b3c5ff1d25058e3bf95e8804317fc010415f8c0228da0adc42b2e0d056637791ec82af1bbcb664155914a10320a8c28b228904d64508b428257250c238412592823ca201ec0370079048625b9166822f306c5bd837f16c6024c107860500820db47518879023e1adc7f080c68023306c5bd837f16c6024c5e280731772083c302810d01720db4090830b174a045c5e48011001e111432b88790b420d84054866101a60aec51085f0822f031c25a81168243306c5bd837f16c6024c5e280731772083c3028041021a57443b4836d023e528484b812106c20d8c4488889112605248ff8e9f0ca6005c07f80cb096a0e8ca48952a8243102c15f8ee304960a143bf800f13c62efa08fc8c325c1045e0a490ef0ca647fa039c073098e2ee408695d10ed202e45e18e7d14ae30ac5508a531836083c152836d022e0044461800f088a0d8c2d082ef215d045e08695d117861b745bd80b918360d1408f4073821a57445e186dd054a1da45bd837f16c6024c05c8c1b068a0db45dc81171cfa294c52b8aa1185601cc08fd4a1243a50047ae8d6d02fe177482989b6822f0434ae887691856306c0498b7b06fe2d8c5dc8bc3054a0434ae88ac1068a0db403994a10bc230dc26485df0bc23fec17b82f5021f25ac9114073841e020430280410022230c22290e306c20d8ca958899113612d40108072821b2dec1bf8b630126306c1b680eb8082181408d80ea81b7207406d40eb84260104081409398360db401a837d06fe2d8c0558bc1012602de02087790219024e60d803506fa02ac5e0821306fe2d8c05c836d1fca036c40c881d177222fca50921d220e024c05b80a88157001c9df8c1b006a0df41bf8b6306da02aa05bc40b087a23f45d2403598360db45bd8b8107022d740038b7d01d602dc0208103006a5742081c30f0ef23e54086965b1be903ae60d82132ba22dec1c08b5d000e00d601a92be816f02dcae885f506fa38cc5c1837d07022d74020877f0d2d02de60d837d07022d74071836d061e3e52049c00718360db41be837f16c6038c0498bc104263f943bb909d1f2a4cac1b084c711365284205818d032a09bc274800e8127306c1be837f16c60db43018781012602ae003869f0661024e3c087210082046c2cd946b129a02dc0e8403598361e0439080412ba20db401a80930156046c2cd946b129a432c05bc57b0af221a4838973d0d8e1f2c67740ababa2029e58b8e3301a22e0a049cb7b0be61a3405b40358c0600d401c803729422dec0538b79021e104448d800e806b00e45bd8c1b0f021c84ae880ab006a024c05b40a7807200dca508b7b01520064020878106da029c5c0803516fa29948248e371a8a1fd4205845708ba040c74086f5019251fc00740a7807200dca508c1b0f021c84020836d0236166ca3580eb16fa432cb9e84d10ae615e40818c990816029c1aa863d001d043e0088c1b0f021c8402080b906da043c0aa8661011a046ca3590cb0ae64562087c039015200645bd95d1153a02ac54694c3006a18bc40b80b6821b084c187903d052e3c3479c40f581d6306c5bd838116ba00e405480192ba20db400888c3001e00dc8889135184e2e248ad944f219618142ae8b79144a2df405c83450082163c07a8a911516292c6c58a5502922e0c9fc87bd1de61b6c4c784ad05de140c2638d4b056e08043378d9106cd03d607a8b78815703ac60d8b7b07022d7401c80a906da2a745528a8d12ee0104302811b219602ac0088037222244d45c48b79289e03d61cd8a790c5e205c5c140ab8b1e2dec1c08b5d0c0a010460d803901520db4a5080ab20761424268857301ea32642c4410398360db47cb858881eb2dec5bc944f298a1044557862f0f5e1b1c3648957033221b4168846881d7306c5bd838116ba0db407580410c0a02ac08d8a33219503ae01c8b7b07022d7460d836d0022230c01b91eb1712111c07181a918760d9418580c7003a0564955811681571e043bf9260807300e407a800f0152574460d80ab16fa2c5c08140ab81ea003c5bd80a900320e045ae95d10172306c05594a101d6190a055c00f01922e1c00c806901562884a618a8b13fa2de45c0800f0dba2adc05c8b7d144a023499696131326184426482ff0f721eec09041039702490c03480ab14424d0c398932c807303d45bd838116ba306c01c9243023e458a07acb870152574400880f5021a528201ccb7d16f602a41c08b5d2ba2306c0078a2502062e340348b79289e043c5298a8d155e471c3d78039029d043e1c08b5d02062e340348b79068a043c08fc7810e42251c0b1410f970e1b7400c80b9184e2e248e392671e821cdc9c88f4312f22a4454b85610552116c2308255131e08149a1839f0cde17940c04103970e3a2c54f8d8b14aa01043028103098e3314086cb8924ce0002081c66d01723e14465883281eb2dec1c08b5d2ba2306c1b680eb050a0104a35859b0c0a489408d867b0ae615ecb9e93b90c521b240ab866681d72c5c06880b681b71ddc10988c518fe352406bc8991c71034601c84c30c06229481a8dd90fd5) (ReplayFast.packedGroup 6 0xb4456340ab81562e0c2d7802a81eb23040ac812c815730e401582d706da306c063816d1e7100d616b86930063024c37f402b805600dc5c48143170630e4018802b05ae306c32b803480630b5c5bd802b006e2e240a193f9170602e42e2801917161ef4206836d183600d41fb88c3006203d44969189041e2df41b18b790b420bbc343402b828600ac1f24039970630e45c4402b970a050c16b80ab183600e42018943024a2284015440d82860f92201c2d7183600e400a803487cb2e0c6d18b8482e705cc3094143828607e41f24277858e09da0fcc1f90d421f7c3e043e585ae024c46880d12b19050e0a18c2705ae0f945c08b8908062e1c20683f70e2510361f28b8105ae2e240a18403170e309c5bd90d116ee00c43598148806300c4751911088072e143c180391881050e1f28b8112863d140a191fb2575050e0a18b8087ef0b5c60d887901e90f965c282d70d26024c6208b8885af0fdc58b82d7171230ac9a18b850b5e5c6a16bc3f708ee0f944a482d706da075c17580410f0237248268e1524de0a7424443e58ef60b5c1fb85af162e23440eb83e505d6208427e43e58ef625241b682eb18ee37247bf87db24de044216bc3f707ca2e24003934311a21d8c16b83f707ca06045c443f7880610d41fb86a316ad0fde201840d184e0fda206c16908071b0420144099a3e075a201c4030aca309a201c4030e260ffc88881d712960f7417289fa88071c4c1ff911103ae3c5c93743ff929610dc16f83dc87ef2df49a1894b0bf22d741f9c1b32682041a1f2c007107a4d0c4688763184e5c6c1b6869487c73a9c5ae43dd86da46ac0eb42d7812626ec1b6894905ae075c17584010e510b5e4a4843505ae1a2c0c48d2085af230c21a8949103e24e211cc31706fe440c0028b72839f1dd418188c506ce0d8c96d82250322222c97981d1067a10ec9d081cf0fc24ea20ffc8c50de608646fb41eb908e150442441cf870a4c247f2869527420894957888b00c21fc41fe813081db2ee42f980070bf216bc2cd8b631eea01041dd850b097e04349518061035e057c06593010d92064c4cc80ed05c207fc0e7410d9eea1354020859b20660b9c472829f03d621b406089cf103900460498c1b021a2dec1bf8b6300220db43c080411eea18142cd92250af61344806973d04ce4a8c977411f8c0a099c054c34325dd01ce3008325047100465bd837f16c6306c086809306da01cc0088bb90c0a010408d81d1015212b41ee84c317822f143b480b9177e0f9416b8bc9023e0fbc1ad42d781722f045e28769177e0f9488882d70fea20a41f143e58daa15dc2ba83e507de2f2489a812b174a00645e382f30f7a29421f7cae31cc241f21f2c5c5066239141f1c74117850f762568bc1178a1da405c859f0b4217141a1835b09862f245df90971b121ec41d18331178502a62c785030a1615ec2688573201a1dfc16b859f0b4202a216bcbc1177e1b545e280b9023e2f2489a812b174a2f1c1f187bd04132a2c6d4411f97822efc5e28ae314ae2a8483e8117864a02a61a183a280e7306c0498b7b06fe2d8c302836d0082046c0868bc1178a131c5dc82d7023e00841ee80a90a06459c2c781d1041e01cc08b8e9f179247fc45086530ba208242e98897292228d21eec5df185502a60868bc109862efc36a84ad16f60dfc5b180410126131c0108bb90c0a2f1405c83dd0bc202a47798a4712ea339454983e3174a0f9400c8bc7131a0c6447843e59142194c35291f92e5a2f244898e2520fa2f0c19283cc87c73d6cacb40a997821b545e28b7b0f5e1ef40548653028631ac5e491f9212e241c5d243dd821a0d5e7198bc0823f024c60d810d17822dec1bf8b63178a18141b680410236131c16b8121003e12d47f081410b1e0744107811f179223748ff42d79772181405c82ef0616031c5d281211eb62efc36a863b0ca618bc1a18bc70b421ef491e427b854e09ea036c06d05ad000e46d8002858b1ddc16242818502050a142c773050909be329826e8473228411c408580ea0212112c357044900063d980008777085430f4015887e00521dbc6070d210ece303865e803b181c00e401b8c0e006a09fc607027d0ec6303852c8757181c29943a98c0e1a22007c62b001d0e8e312800e8743189c007413b8276003a1cfc525001d0e6e323800e870f192c00741338266003a09cc139001d0dd6324800e86d7147c00743618c9a003a1afc67f001d0d6e33d800e86b3191400743518c82003a1a1c63f001d0cc6294800e865f14ac007432d8a46003a195cd3b001d0c962d5800e864723ac00c8f8e862323ac00c8dee84f709ec31942ed91b20f72167c37308490b161c787c685030a0407742c38c061e5a022c47d00890b0687b8cbc8577237c33842b9a3a612ba154c94725fd0a962548efc852702e4902428b91b618e2142c4cd119108a63c0822884eb0dd45974271871e173a137c8ff1e45099e301841884b70b343ee424f8b5a4472123c8a1097108fe02e93b484770e2485d4239929a476a119c0b9192508c645c899a845f117c95e422d8bfe0e8a113c8890b15074e3be81d2844b0d641ad4221916e19d210dc5af0ad9080e0638202842b18143c2420982824f6a033cff900cd07d6470864e83e70e1c2db41dd916e29120edc16907e5037e3bc80de839f1de410a4027804e)) (q (ReplayFast.packedGroup 6 0x18040d988a5081a0ac4358814101822e2c14185d4811b0a9c3b1804706e601240eb82af00322e2c0468a8d11e618bc16c88a5081a0ac4060862085b3232c023837303ae306c893971b1c662e14165c0410c06065406f408d808e0dcc01a8b8d01722a740468918855f0a9c089c7631836328c157865d02250abe3b180491836328c63583f902250a9e9a1800704f613dc134804706e62e2c9a185f3003202e40eb8c1b06da06cc14180411fce205c89387bd1e8248b42c088f4850700d45c692a305ca18bc9518deb1d5a2de420583e1090d09ee9a1821b163d09a60eb8c1b2686001c4a882c28227011c1b981d71836309cb8d86e702c6044a024c1d718360db4165804905d6093602087811c2a0a7c126415783a209a40ab41c38366070c3f442558daa1fec82e416b94922a342b440498596449c0238c1b06da0dcc27b8035009249840b58007241105ae02081b30c0a3f9c9169199032605ac8fd84ff2bdd05ae3bc86cb0d9201142ca84ff0fe50126165804706e65c6c01a84f7183605ac14790a9243642b40248b81036618140e1c951055e1fb42a984088093011c1b98035171a2adc05c82cb224e1ebc3498255073201240468e2480932a7c54e8aa1149628ac52f8a731c3a31ec7ce8c97108e21148428497050639e415381c30b0627fc13d804884ab2adc05c924116f2107c83d8e972d422a7c54e8aa10b061614525898f1456297c5398e1d0936325c42383331cf2095413d416b9836068c56940bd826620340b5832b017a0cbc007412180823eac642895f1aa6134c09042cb83ae0b2c06880528597075c60d81a321050ace21c8488855f0b94150956c839b0cc4059c35b0745011e05984f703ae011c0e68465173507362d781d7008e001c05984f7039a0a5e904912684ff0cc43d240b383ae034460d81d7043a0db4023878100820bac00391270166385210ec7470f020bac16584fd1036037a059c0410f025cf42c880df016507be3c082eb010216449c484fc839b075c0208c1b06da07bc17587810e8e25242008dc9049a3ff47bf8b4b039a487c08887db2cfd07be0eb804709ee2ddc16c9127023b001c63a40478082306c1b681b30c0a09fc08e82af0b2a0acc0238ba312960f7424582e502ca4bac2034047922a011c10d8c1b06da0abc13f85950566181402081b3023a371410e82972cc61dfc090824903de354a14bc0410c0a37140d9922d032612c210ec0410c0a0db460d81b304fe165408e84e5052e28d2023cc1b06da09fc2c7860503660f04023843720ca0872023c0411836181413f858f06da06cc1e081d107fe1de41068507096a011a1ffcc1b0c0a09fc1b681b304360abc2ca82b308860f06020844484ff075c10d82af0082306c30281b306da0ffc9f883c104fe111603e922c84ff01043028dc50366400430280410366047413f86cf12a210dc221c21d08de598a21bc6050366010410684d3008e48b21e0c605008237141e08b9b0ef22a0c284899909610ffe0eb8c1b07fe444442a43c18c0a01040d9811d07820b9420494890efe4f2c28482490a1601840f7849d017910264a88dd50da10f06125848f0efe2544a4442af8c0a0db40208c1b036637140c8922c84ff1814020916f0b96140a10dc1d718361024aa68f75133a1d1a051d2f506e60de4b8d861f16d648245b8409986860c947c04053814616bc1b880990efe130c029874f206a3a947b6844a812f3db422240538132200c31090351d4a0dc423788a511222264375809720aa354c68780531226028c1b681d7012611cc1b240a3813240d41b88ea506b902662d7837104fe026481a8f811eda115c46840998efe40d422982af206a114c85e80b508de226437580a301321bfc9518129052a0a843d783c1043609fc1b88c0d1712110c9f3421b8e261da4228409986da11bc375903508a642f46a980a31132224436985af0efe086c317827f086e00641b880b903ae0d9c1b28201041e088c20590b50f5e47ec7c883c108b6294c54e84572cd240bc2d9843b0131116e00c8a8d047223bc5c54457a686309c222d3e9088a2db2229c27f0b5e0dc42f985ff11a2112e9a18c27088a4a4213fc77f206a130c452827f0e9e226443e85d91a36597221bc437089611462d783710b662342225c43706e2310481788d0886f16bc01a8371086e171405c84470b4200d41bf940f16da2dbc5b880690dba1ecc88196071b51111e1bf8b64888b0dfc6158b7086e31dfc2d780410d2d0b663bf903509860dc416c940e88870bccac38fdf16c110de21b8c02887748ec607443796e63034217c37f188110ae376871c8203230c49d8101103e117a1acc59b0f0221a21a8c35106b20182212c5090af6489220ec1ab1039106e4a9851c8833254c1af81ab265d100e3be840285631bb478942578562095a206c8a50dd612f4391440383f62c9c26b872687ef055403b4361921a242c1b08c9a87cb0e8ca2d800e86c7420478394cd07410bbe37986f101810aa63018d3082db228c4954143978a23ec5e1412d928e4d7a056c30d015a0d9a01ac0350056134c16b802b118200d4378812d0eba084c60d80ab171230e42d78b82825b1de401540ab805600d446088190eee5b1201ac02b118200d45c080ab171222c45bc894710320b5c5bd87750b360aa435c886910e22e2c60d8b770f5e) (q (ReplayFast.packedGroup 6 0x246a038c653114217fc038894d02db166c6a886d102c2452a091d1f9062609448bf8c6a80e3007402388a10246039c2d784c30dd21f44043405ba1c2016c0b283ed00e205c202dc911101a016c0b8412380a6039eb9293c309521dac81740cd8ca6228419285d1002e43841d3405d808e2342021c3a70bb1007600e90a70cb60ccc00e8043019a039c7b68123214e196c0e3805d11aa04ae0c58c1681cf230c18190a70cb60ff4450894302da04ac2ab85531aa2464436686810d06117c1178ffd28c64a0c0738d530bb103361ab804306060074853865b07fa0fec45084bf0bfe08b41e580cd0e36174c44b8fe9047a1f5c19a80ad043207544c541b5981e10445d94135aa7a303a074cb6506aa2dd2021c05d00860d72061cd3717f22ecc6038b71173e2f5417c86d714f5010e021801d12864a4c066404380ba0d74074801d07d6120c853865b038e0ff41fd805d114204d4021822d0b3e04140da8bc917fa2e8c06190d0836b0d543368a9f054a277c61c83ae8087429c32d83eb064a0cb41f2804281d30174074835c827b228419283690ba903a600e80cda14e196c1fe83fb114212fc2ff822d0b2a1c6c1928d51003e24042ad83ab0aea01fc0da816680870c9432d88a10bb209ec2ab8cc2803b00740218474803b098400e8719120900760668261252623fc329865d037a07f432d890506ea017445082bf027a0f0444c88950612007412f8f6d01d2048c25087a509463834bbc426185b203bc0668911019e31ac3e58f8900ba2284130885d0bb212d41848cab2ef10b660668911019e31ac3e5929312b617fc1d4801684c3226c18a814083cf1c1c38281e7136a281473c860f0b52169c4b540cd80ba0b6406682610dfd0b6616c826106ad0f7674589190cca2f321d4cb2302810e9e00790810741098645086530bfe0ea41ed85d50ba6434c25f823d0fda31aa033c26118da019c00d42d985b20d5e7b6835687470e9c1d18bb885b3228432985ff07b60b6415f43a9a04a3a921b4c8a1064a0d8e1f283630ba10afe02e819b2e49097e32983750752241432e929312b6097c0de82bf01d20da400e819684bf1bd486f8ded255a149c12f81d0878307dc1a043bf8cc619945ec439f873e2f0c5dc91bf17890e7e1cf8bd317aa2ac45d3439f8cda0d547a99447237e2eca059c39f01650ebe9e78bb2874f2384336829287472f4c5c98bd5073b105455443679a0e0d545e6435780ba23421a9cbfd1c6630120e3d0a707d6228481287e5098a12640e385d885b307b4a4f42cb8e36018215fd567120901761b6829706a60c0c16c82cb0cb60ac415f822501ba01740de831706ad08961818f391f2a49b43bc822486af3db41b3838106ad0d9e7b68b6b1c660eba1abc357177d0d4e165865b06670334186c4bf09d90b66165805f00ba0a5c1b688a1056208b2165c29706060db445090a7067a4e14067908e8563224c15842bf91420cf42ec84bf214d0ac60a0868f055f082c18642a786d601da121c20b1da60d9c1218191057e113a14bc3bb1af50a3e05c8a4b131e1c1c18d8712850735d46308c1084ff0864186427b864a17542ec86b30a920e8a134c05f0459050e5df81430e0909463f688a100c224142ea816512250926442839d0c21091625a8094843b011c38941ef803e3fb464c805d0761075e453960c835b1e04122419391520c241288076831f22a444d82510281058e19687aa82ab07ec4e181550611055e09981571fda04ea0abc32f0dea1e920a4c6f31d9504860a48052808b180c0d18779008206cc0224113811a0cb494c800f0746063c0ab40bd83660d44089832d25d602f40304113a84a3afc0e8832b06be0e8a046c6ef104a09fa024c6610745011e023837302262de40b1808d078a075c60d836d00821de40248b81036618147f38121032648b49a683bf15360924106843724ca12d428340499836075c024816301be13dc023837316fa00d42fa85af052d064e0208605233248b2090c1b30c0a048206fc0df00fe07ba089c16303ae306c165804705f20dcc01a8b8d083e044c5c5801902c601240d68b81043a3f2c76087f5215219843778b7d03260d544f5832506860e841d387a6843b2a7c0c9c9df03ae011c1b981ad1702180460d81b305f200d45c6841f02c602e41b680411fce48b4069819306a6080425841ad808e0dcc0b186930b5e5c6c2a74113822609a20b1c04706e600d40b181ad24c2309c13441ad808e0dcc01a8b8d02c613dc6138b85035a0a3c0008269171506b60238373170a058c27b86591855058e0238373170a02341e2804903ae306c1b682eb04f61d8c3b39127008208740b184fd14fa21b40d6859700c1086e3d296b1065a0182046c08d0436153a046c2a7050602343fa804706e600d45c6804903ae306c1b681b30c0249cc8558041034601167f3922d032606440b380610586011427f42a78f0202340238373006a2e343bc90aa850702340238373006a2e34141877d0ee642aa141c08d008e0dcc01a8b8d050616bc85542838092086c04687f518360bac4358953163e4d0a10dc08d0fea011c1b9804903ae1d8c10d88a5081a0ac40a080c1097616bc5c2421b8ec6011c1b9804903ae306c893971b0ece0bac4368b850b22037a046c04706e602e402481d718360db41538763011a0a0c10d971a8507) (ReplayFast.packedGroup 6 0x326a0e1c0150712320410981d8835f06bc60b821c835f011c0518015015b159437f40a3815a014c05140ad815a028a066c8e107b90176003805c815b1ba43e88de08147005405180cd015a001cba0877909b10336051801503860fd445180ad019a06bc11e9740838702b40668b7117de35f45c440cd819a07fc0518015019a0fd445180ad03863f54117823d8ef204c2117cc2b17e907fe55d8014819b028c056801503fe070c066846517e903361c582130a9e1d8c1878041019a29c210cc37f16dd07fe05681c31faa2dac9f48b82838702b408e41bba6861d544688a6125e9028e0568007014506be5b885fb17dd0076192801c814702b446880a32685067e25a8ebb0bb104f644a831309a63832056c13d002a02b4aef81bb0be6070cad340ad815a04f65798014815b08640dd81ff0be6070c1179433182e00541c481af033e194c4508951017212a481785b3037204f454f8a4b14aa39ec10095d90c761ebc795824f25a612b42e88893015904f609e907d088d08be32985f303d600520e1c653002a25440e195d883ff00544a881af03fd0866aef801483ff011c161809083fb103c5ba41f191a2103c22b40c38eaa030a0ddc01515e65d040dd80150ca617fc0f5c63b03064c8c979811881872e7c53080c283ab397472441bb80ba06be00a88a10ca61a72061cc0f173e2ecc20f80c2833f00544a888a10ca62cecaef832506c22bcc8a782a12c1e326c1f286be8337230c340911108be496a03cc303070a01e20cbc12b268505c6264898912ce094c4028a130a7505b63b38b6a82af0ab4ac44143979e55d4745413d96fa490c74540db86da00447ca80e301b504e6aa483a0824b315c20a8f32824704e41af83a08037006c64f411b88d63a3c2334115918a14fa085c6ef118a1de4109830f1bed01360f5804c821302e41bb8f14820b04cc030404d809a212207ec0fd101d03ee5df8bf717fa2fe41ce8b9881df0bd407d40a5980a53746db40a197660284603401d865e091200ac015003a00c2039c32d001e016e0ab813921bd00fe3bb820d0eb500e61d385d0802f438475d89da802b007445086530072005c09280ef002a00fc39a86571e3e01843f681650bfe130c0524017802e016c0398601129a194c1a4859b0da206bc0d48caf076e15f41ac405b802e253432988a10bfe05b2008c011070256d200bc5ff0242007400b8141064a224c01c8653020a042402d81970bfe18ec05c81bb0cda04540858c17219e2a7c525871306da0044ae8804104863b4c08d837d03c2427c12d94731c1e2e0a08ac63b01720e7c0858a9f182e292c3898041071a0044ae8824306fa07845c195fb1991042600b80b9003a016c0cb8105003a050419288930bfe00e432988e10cda0424b14826d153e292c05b8c170e26015c020838d002257440f0811b23120df40e88b831c1e436a05bc38d016d042633688e10bfe042c60b94fd2866396454f8713149629541b680112ba23b4c020837d0e6e544c08484c70b1e39b2085c63b019a1c4c1b680b6819b1d8c1c681fe80b7005c0a08039003a224c02d8091819a30e4033c4a911a1016e1b682ae802f007401c805b0ca622842ff85d1096a005c752863b0172065c03380cb018208b4048912112222b4c37b82632442262c0ef40918ca622842ff85d1096a005c05c80390c763a9400e805b095a065c03380c1027a0e7c54f8a4b0212024460b8e590e260df40a14091918a0bbc10c94b9213e5a8c6ee84df0ac5019e32988a10ba212b400e80390122019c1cf8a9f1496042403881b911a104265c18b872bf65c6c7fb40cd97122dc481793e88123007401c88a1019a019e8908c17022a1214389902f0bf216cc00892c716b9016e32988a10bfe174425a84bf002e3a9431d91f918d6016c04880cb0182048c128817100ce0a7c14d858f06b61b2408581092ba9016e45085d1096a12fc02d90e10245065ea5082e882e32284635842702fd04565be84470e25021e21e819680e30df400840398ca6228401c80ef0e6a250c0388caf02c217fc8ab40718072250c45086530e6a00fc07785c50bfe05c41dc82810ba6046400f8893098612fc8978efb00c21fb41d881610d961a0c8f5819e8073194c0388601007225342cd86d1035e32bcaec403980e200740238039010e31e201cc0710c020074023865303e2075401c81fd2482120c1178893064a04141aa8a9f13aa277c468871303364bd460b92d5008214fc06981a9022908be3008653003a22847b082a90ba2032c03084b512220a740608f0b052107f600e80b9008e091c1898091112e224c1928141020a2384336826d2c522a7c4ea88d10e261d8c97a8c1705920bc48fc819b0619024604888a105520f349b1403980e207c400e8047007107c600e8047010f228475285af09864a5c6878897010d0756038860101720074023865311424d6c0ea9241090604f41cf8a9f13aa277c46887130ec64bd41a5834d00820804069815f03360c342ea811900c2226c09b8140833702d487d819a83ab00749ad80710172011c0ea88970b3e224c44d8325028223841d18a9f153a277c389876325ea305c178820d03e201046fe81fd0d0a28b20fec07d069a1c4406996a3058e057c00d83c283ab007403880470ca622847b082a923f2066c46841c7a15a3b9c5be41bd9b72))))) (q (q (q (ReplayFast.packedGroup 6 0x164568803300061cbc00288d11b5227dc2548a9100a202dc4ea8bbf010a4bd2033c0190bfe0d0c19287af107e315c046944d03d64df202ccc39004500f6011883d000630e401e8a9d151a01440be403d804630e4011883d0172024402880b701f500e637f8023006630e401c8019177e2b44011883d00061cbc5e7866d012202dc5cc8edb0a7a105455289d512ee072201cc02318721de40228066806700540118c3917f5008e37f80230072303c5ec803300b100e601c803d0dfd0236091808d1ab900f600a8023068600f45e28add181a0c94001872f17aa023c3c180a9024614fc08a8889173e4a9405a89b28153005400c8c0d01722ecc0da8005029a3a6c69589f703ba055c07e408f802a00645ea8c0d000600f45e283d5279223445488a8b205e277c67280b70526178c6454039807a008c05486ff01960c941a18123103a1ddc01985ff0b36037c1ad81d104220b84047886d1ba600e41cb8a43049659fc270929b1159032e05c944f0eee00cc2ff859b0196120c06f866106be0d6cb4381d10f5e43740a740df86860c9409c86c881971ddc2ff859b20660d0c19288c504263f9406380cb103a46ec44583630231032e1af89e10d9102a601e8003015200545f88bc71b622f5a054c023002a00cc7e440399fca1ddc2ff859b20660c941a18123103a23148dd8149111604ec01c4085882a072201ec0230dfe00f4028c71301221d8c022403d8686052a011c00300462ff401e86ff002a2fec9e28bbf01722f3c2d0866d0e262344254801517f22fec568872f0eda296c07589b117325a7420a82312d0e0544143403d80462fe45e780df004b3a9c5b54023802a006400180b90046303c01e80e118162e8c36b82f10dfe00945e48283152244544c74025800603845d182f1007a302c36b80b917b2005400c8c11007a053c2d0814b0c5e48f2011c8d1000e05bc46887130152000c0118019178a0f5405c8bd5205e168433680b7256e2e7cb4386fd2095008e00c869302de23442f987130ec602a400180b90b3603b481983d502e631845488a8b152e292c4ea8ce512ee051c0fa8023004a3f9440880850f9e372c951812500321cbc0288d29055a2652028c6ef0e5e102c2418417027a3e5c09780fd1ad2050482a91c30aba09ac47a81d0804b00645e9866d0bf22a1c0758b6e8047006405c8c61151633940fa83d5152227540128a9712ee27f45498a630dae032c4d489c702360aac02585110342311c3c780f71012201c028802305aa095c6944173803202a400187130ec605bc46880ed07aa17cc81987af029e1ed43e287c30e063f94408890305a2021454589f513a23e34236802506420ca44b882f701ee43d2042c0190e5e02e46728c7d03ea02141aa8995059e2e4a042c0150dde1cbc2058483082a105c09e80851e6603f41de87a50aba3f0c1d8416f91a202a400387130ec605bc0488045872a068c7f38041008a2a0c071826703a105be086816f151633944a982eb119a46bc0a587f5103a47ec7e581ab1dbd05be00c88ef0c5e052a086c7770f5e053c4089272815300540018c0d02de2f1c4689087002a00642f9877717ae19b42fc8b7301d601040868ba1015232dc25f80d302be01820b7c015181a234406f8b730bf22f5a0a3c27903ca0f4c951916d016a07a4385411b8032271c5148969055618dc0ce81470bfa16843368610819702e40fa82bb02ee105c7e540a98eea166c0d74003970630e45c4800308ee2df41f180338bfe166c1a183250eee01040868f750a1612fc03080a902be032c4cc92f70232222476b4003802a00645c4823d16ee2e345c18ab7171608bc5bd8db90e26090c7268b81037a2a7c54e8aa513be362c5468a2b14be25dc1eb8003155e27144e68b79023600cc477411b8eee17fc2cd9033062602e437788112d622df42d0866d1d4e2d740208f75032a142c26381ef097e17c40a080c100c2034c1694033802a00645c58637156e18d44b88969170e42b40198177101219cc08d8b7d038e05bc2d082fd05f605ca019c0190f121e1c8ba851500663c0a0dec1bd1719090e00a8b83047a08bc6dc8777171a2e2c3d7814f0dfa20445be8ee71d4e49045ae80752362010430188d1032a2c5c0e8859b2066233a117c0df045d052e0a5841d119908f65c18c39171211dc075822f87c62df210ec2e303a1080e2cd877510d107662de883483070db48988046805b00541b6804706fe23140168183061e084c08586f30de22d5c101840b16e62dd411c8b71200a4dea093c015024d037e06b81d901bd035e1c480d684331d0c5b640d781ae060a0ffd1af03b30bac1ca824c8387005401a969d05e601a45d6405b8266372c02d4179928e206401b87750c0a166c15e887110d2444414d8cef0d8d03ae1c6817901d505f600a8019177e2fec0a78c6082f31dd44a982eb0426060c1c488cd01461d2c7204019802a006202ec0071a7d005600a8ca300b905d610c8b86814706ac219848e80bb0054051805d071e00546688eaf02f209ba02ec0a302ea0054579817d00b906be2ff850a82eb00540518945035e10d4461817d020e05d48f48cf703131aac8e2961e82fb005464088c3128a10d449c81c302fa4ebc892417d802a25141c48435044e320446189390afa3a8c8f5901f185a06240be8365248e122c6d087ab0a96) (ReplayFast.packedGroup 6 0x17498c9054803341b45518973153a297c54f8d8b0dba046c7fd85eb0bd2035404d82ff01e600643188f46807b001c124809301720dfc10c80d116ca2da45ba8b6d0cd209241b6804705d609341bf8ab301761df4371817520da2a7c54e89d51b162a3411983231d9216d44b68971132e00f42d088850616229426182c103c256bc09983270dd60f1409d9320807b3fec01e85e881a3034410cc24906fe001c04980470432093e3c084d8849b082c95c424b8d821bfa0d4cf331d1631945d340e396c23a9c5d340879cbe07441af81a901c6021a04ec59b0139008e4a9877d05d6028c01142498dfe07e4001417fa5d6018412e817e80471f2401142478b5e000a107c13311221bac8c4813b2c7104ce452911b231a1fac0999524810b1bd404240af8b361e0402080af04ce40ec97740b38616048c107820b03a258e4059813a8233426408c417199ca287c10d84ce803300640b842438032092211ec01904a9079e00c81e684730064147416b803205aa11bc0191f19005600a83b28467005411c4231802a59d2064c015019108be00a942e845700547414069802a01a20aec01502b9088600c8390843b006453d421b80320882108c0190825081e00c85f683ff006436d40c5802a0312036c01900d907d600a92b083df005491841e9802a47da0eec0152ec5072600a91fe838f00543db41c3803208ca0e0c015210d06f600a917c836b005497c4111802a04420d7c015250906ae00a823683430054ad9419d802a5c5a0bec0192cd105de00a972282e70054b31416f802a49820afc0150511056600c8e5282af00647974153802a54e20a8c0151ae1053600a93b08297006412c414780324f220a2c0152891050e00a934a827b006491e413980323fd2097c01919d1049600c8800823f006434d40838032020a08dc0191b19046600c8984822f00644c741158032263207ec019145903ee00c8c5681ef005457040f580322462077c015181103ae00a895481c300545d040d9802a2f1a065c015171502ee00a8b728153005460640a5802a300a050c01517e1024600a8c10811f0054203408d802a101203fc0150fe101d600a8bfa80bb00643c34049803223c201cc015176900963e288268007000c01c8bf5004a31045fc4025802a0064001803917062fec05c80250b8a00dc0e18e59029e01245df8c611522263c2d08bce8093005400c803917f6009401b814f000639640e185c501722f3c2d0898f15221b0400a8bfb1ece2fa2012c0150032000c01c8bf517062fec5fe805d004a01d4aba8e5917ee053c0be8a931516298c672878702863d7428683250686012203ac01900722f3c012805d17fa000c05c807514422a7446885f30952166c7ba8041015e131c03f85790ae6045c33685a11db617c41e380d302bd01d600a8039004a2efc02e8bfb17fa000c5c18a8d000a0c447e68bad0c5e1ebc6b188d10ec617cc254859b1eea0104057842509a215cc03a87a5010b030408c4035a35e284401a405192a60142012c05d00722f3c0ff802480bb00e402e8bfc80e70e6c3e68072807300e437f4067887e230c8e08db480ab005461c8c0c8073000c01c8da301f2251c46885f30e261d8c2cd8eff222249c436782e71b9207440d485b28073000c01c80f8807b132407740399b4600f401c8003170a301402a89f70e2623443b180670686166c2f98bc10b6602bc1ad811f0d9253740cc932680cf000c01e8039180a0154389876301722a74468859b0be630145e885b30cda010405780a504ce40ec32a92ee80ab00640018b8517820f5456a8693151a001471384951f9a3f5c5d78bff0f5e1f0c3178055064a260c091805b00e605140a990df0742086c03089b306b622648bc938f173501560018b8517822b545e88019151a12547e687c31f1a25b44cb89d307aa46d405c85a1145a0bdc389870306523a9c05d4051a746285c2cc826b25d635ba01ecda3000623440ff85b2807300540019444806b17fc466947721bd008e4a990df10d221ac2c9821c80071bfc0118003118200d437788230e2623443b185f3095205243ab853f0082134c4674035802a00640118bfb0006230401a85c50172070c0a78bf7007200f44ee871311a21d8c2f98bcf012201442d08041016e2efc9e2817d25ea036402a8a91152602d44ea898f14c60c8436986e500ce0524706875909a6135410889cf03a1019e2e2872f0fea20b441781d1035208ac069834f22d20704103878b137a144c037403d951a15940be403991a205e4254402398721bfc00a80230006230401a85c501721c4c3b18039007a2f542d0806704fa1bbc41181590a7e03d43ab911100fe061c269816707622c1a033c0150032301c36b805900d215945cf8bc505e2465c630405997660284104403d802a23042e287af029e29b413e86ef1046056429f969701ea1d5c888818709a6059c1d84039802a000c3898763103200dc4a388d10be61b042cd8179040608fc43882e70fe1008e00a8003181a008c4cf4033903225249fa4023802a005c46885f902f22dca00bc01517ad000e011828d00465e2c0198039004620f4001803d00b21c4c3b18017175a00140428a9d00cd005e00a801d0bfe1bbc1a18325024602347f7853f2cc222241e583d9254a2c1c150826505360a7c00b833111c90216011883d0e26)) (q (ReplayFast.packedGroup 6 0x18045e88ad50d262ffca1982ed14de2a74423821b010a05f40928677136d0016005800117ea1ef401e8063170a0dfc5b68601002a305c0238bd103661a4c05c8455175e06f41798005245e29bc54e8a911516086c896808b149627544f3897b00de25f44bf8fe72602271c50c89c5141a034c05a832703ca078c036884b108e161c3fc804b0296451c15c809f2a52002448b8170800300f4000802b002a0086051816e8003002c0318047007a0dfc0008093004201345ec85a1010607f45fe40838ed202e436a87bd04722a440248319063e0462026d29d00d1008601e80a300161da4031837f0002024c22c87fb008e10a401e869301720054b3581a115a23a2c33685a1153e2a745508d8b151a29cc7f38041010608dc06985f1098e132c010804d25d60b4455a409380c60dfc023803d0126025c04e81fc812f00f40058063008e024c00080b9002a025c2d0809b013b252c4618435020e47a467b82df0311026e5db80e517fa1b543de81150411025e0e3844712960fca049c00100c6002c023803d0126029c54e907d0139024e48a8047068a005404b400180c60dfc023803d0b8a00045ba840f0b8a000401e8063008e024c1bf8b750852002c3b4836d002a268419283430daa1ef40b58a6f0346008c21d80b3108e170416883cb25d62ad2011c343064a01640e69189079605fa000c063008e024c1bf800b06da000422c8023002a026a011c03d16d62fdc1928343036601640ad91890796008a049c5c500c60dfc0058769008e0d1405c80ab176e0394572800514a64d0c5ec809313421b543de8da915222a4c52581170eca2bbc2ef85a30b4a078c0878d4a81571714031800b008e0d1401e80150146025a053c40f0465028e00a8024813b103c22340978ff61da405c95e3038e00145298a9d268604e4210808b0436178439e87370396081202ec05d03e1024e1b88b7480a30144468405d881e16ca02cc123039a0742005c015171200f402c804706fe2dc4207801500165d0202cc00b11a100962ff8120803744444fd400b802a2e2401e80b900ba011c1bf8b71081e2fe45ea800b0b8a4a742d0814d00d20162005c015007a01740238b8906fe2dc42078bd5034606cc2f99301034e3f9c0208c0117f21b544658add0172303c00585a1004a534c214808701fa0c6c18c801a810f168433680d314422a742f88221098e354c010813f2a49006e00a8a49151a53ec0a3800d0926006ca9540258b4219b436a82f3120e3b9c08b880b130e2a446d482370049002e00a8c0f007a2e2402e837f16e206cc02385f3081e2f5498080b50346069c02088cb06e60db40058429010e19840b392eb09fe008a043c05d008e10a42f9801517120dfc5b8803d081e2f541a1863b064a069c6008bf90daa232c05c8093010a2a7c54e8a55010d02161a1832502ae088407a81cd010a1fd4b4081d0810f00545ea86d515ba2e2434982ed01fa301c2ef81cd1a9a021c0e887f52d064fca049c03d06860c947f380d3008206cc02380b9002a22140498a21153a17c40ab84c7039a008411d802281270c6418d8343064a06cc023801514922a340b58709028e1ebc25681cd01fe08ec44580bc801700546078c0117f21b545c4803d017208c40da82f3000a294c54e955d056a022c4be8a030126002c0f1832713ae25d438391050e11024e1a1832518020adc10284c7026a00840e6823b00c1022e33b8423011500f600a803d0126029411581dc8127024c16b803d002a025c37f4093807a00540498b852b1a4afa049c015018a00f4049837f16e259ac5b6809b80a230aa049c093007a31049484093807a00545f78d7d16e1018e468805d80060054028c5f3024100f61b88015005f305c2a74023820a549200ccc41015100561248019008e005418780da8033005412480470abe035a00ac249003202ac0388015003209240b48046802b0924049801500320924023836d129210d4113803700d20bac9a9848f0286058408881d30046409c42b401584920054049402385d625240c084010ade1a2a00ac249008e006401b8069015625241759353028617141b68435091e058400a811111863b4c0a0837f044e093c0cf806316d22db45b78b6b046606dc06387f51a4a294c0c283ac803300640fc802f00462df45ae85f9016100be1248019008e180404e878104ce19540574023803202e4124837f00e200bc5b68b75049201c4017895305d6011c1b6803d0046106c0ba805104662a7476c840b022246ba028c42906f500f6124837f00e200bc5b28953008e2dac36a876700a200f4330866d068647c2028c37f156602ec1b6895305d6028c349823305da05ac2148b6f0f5e437c028403d953a1aa407a402f92a60bac12480471a3e17340d984310b26180450a86d123f64e8a00cc24906da011c05c803d170a029c5c682db1706024c175824d0efa2d745be8b812092032c55b8007114a130c87b8175248641b454f8aa31b1625cc00c830b08520174017820e80bb0924049804708521df45c080d301e6491c7a380c902650066124877d114a130c87b817520da2a7452f8a9f14aa440c00c85a100ba0e1c1cd87eb0252018202ec6dd206a09241b6804705d609343be8c1f0c42438404d805d098e13ac7ab873e81371bac1f283a11aa615d4218924680bb130c9a387af0fd6) (ReplayFast.packedGroup 6 0x17600088a9070a0ac4a80402d800200243fe8001011e000402e807d0002017401680850115023e02e802d01170eec073408780020e14085408580ba00b40408008810740bc3de84a8810300044548303070a1de41128f3922a24c0c109810b0262427cb518191020607d44318698805b0024056802c80fb04ac389402d800200b40278008801b1de4006402d8102011402e80090b5e020c01681b9018500b600088a9118a0c0c1c1903100fa050444e86f102f60ed45ab932307e211cc01686fe8107000400488a9064a1bfc2ff8343202a00541168001071e1de410686168103000445480090ef21bfc2ff8081113622541849015045a134c1228fdd00160fc417287a10545020600085ff0ef20e3c377807b20620f2c32884bf0b2a1c6c005855b041a400c0a4407f864a1bbc02f839b022501f6462827e80bb000400487750dfe166c025805d006e20644a385af057a080c438818b222204b414d8449030e33bc9974071810201f41db40418002166c302860907260104ba8850b0aae01fa037c0010b361dd4302839300823dd4999819509a601bc05f89ce80bb000400486ff0b361dd42ff9033061216bc454804b00ba120c0448063029e01b403880e901061fd401f92a303ee0b9c43682951a3649b497d8076807f00042cd87750bfe40cc18488a9002a1bcc106803f0292224c1e585d10f1a138409b4083829e120c05c81c31e6657ac5db8bd91792302c17c86d70bf2168410881d480e3012c0048775153a2a344688023169e03b2037c81d135e0742036c0010b361dd42ff90330612022445483250686037c2ea9015002a0d7c936800b045a083440e81df05ce0a540e240638002166c3ba85ff20660c24454881100c6005403b92a32bca346c481406380021bbc184820d029207b444983cb03be098c3c6405d8012012c02640518bfe166c8f88d510da206941db404d8002084c1c281ce8097002401e86fe808f0004466841d2ae100f6000804f235d0036000932502610026006800900a100c60008385055d00b60008651115216542ff822d23361b1a006c0f90013011c018802d01b20294006803701de1b7401c8009007a038411782f90176171410e8016808f00c4050802d001202ec6ff80d88013000430480310011011655d800080631bfc0fc8030807b00044a3819b020100c6000800d006e053c0168031128e1c4c3b1859b1e1e444401e8767175e2f045a783c9152e23444bb85f30d9e066423394c903e616ca01ec0010b36251c01b814f175a2efc5a783c9152e23444bb85f30d9e0664233821703e612a2018c0010e2600c43b38beb11a217ec2268b6c80630004468844d1fa900b6125800c80472d842fc8ba680331b04003400d805a029400c8001005a02440118039001a011c0708d790c12054405d81c3153e277c8e88016805b00c49fe80310046003401e8025005900f60008045006300040188023001a00f45db8bc9008e2e8c3048b7504ea07e45f940478a2e000201ec023001a00f40fc802c807b0004011804709060034453804b009a1b8c6b188d10ec600f42f98a8b169e345c3d7862f081a10ac37c404d8002003430480e280970004011800d0c122d8c7538bb8808f000428b800c808b00347e88d62807b339463e81c31db2435c399953702122e72018c00d01321bfa016c0b9175e2f04a568beb0792110408f924a80470004006802311a21c4c55d8fd10b6500ae00081fb1825008e37f81f9001900862ad82a70bb1006e000838f03f60cfc067908302a90036000800d11a212a410a8c14801b368c000800d17a1005600085ff07b500462ff8270801b0eec7538b6c801700040fb81ed25460b2a004c0a51b4601d2002cbc1177e2ef46e68b6280070c5c000c003002a00040318047016e0042001c005000600aa002c005002a0084001c005000201c40518002800b00c4000c0010012001435181830015001600a8001001600140168b8c800b002c023800500022df42af800900021de418785ff008a2d5c99181eb16ba102c06983430bf22b9a002c0050017091c00040098002002402382468013002421a84ef0001002600a80090dfe011c1b6800700024d0c3b186952e35002637f8005802a00b4000c015000202a405280cb000a10bc05d4005802a000405480a5000a0024207803c8013000400a80a9007a032c00180170016011c02681ef0122002403a8395014a1da407b80b9034638cc0068a53153a06ac2f080f4801b1b540238015149203f418d8707029a1efc011800d09920fba005c015000202a4052803d0072002c20780048017000400b8395007a06cc00180470016252c6f8934105ca006a005c0a500ea1b5406582f3002a02a43b480b903de0244004823d2686414c2f08a5315c5002603a80a51c66177c2ee8ae31cc204e2002c0471881000601e801500c60db40238001170a0dfc5b681b3000a30144a5929d086a37c402685c926820b94888935f03b2023a002c001007a018c023801500ba000401e8063008e2e141bf8b6d06da002c05c8015182e2fd43de8005001210a43008bd103662e1456a8693002a3f9c02093010346069c0438a8d05da01245ff83c51bd24c8409f80c0801310a4185860103660d1422a83250686002402c81cd2312397c0ad889111123bc405e4009864a0d0c09183990f7a))) (q (q (ReplayFast.packedGroup 6 0x4ac0004097831e0002049c403000102461588000811b1e7c000408b87b60002044c1b10001021616280008107171c0004081a4da000203fc307000101ee06e800080f30e94000407782620002038c8b5000101be03b800080d705ec000404f809e000202fc07b0001016672d800080af559c000404baaf20002024d1510001011e0788000808b4c0c0004041a612000201ad211000100ce8188000805f35cc000402d819e0002015c335000100a61a08000804f0cf40004025860a0002011c3e7000100861f48000803f0f7c000401d83f6000200dc1ed000100661c78000802b0e14000400f914e0002006c8a90001001600083052ace016c00283510656003c02c832d08f10016000805b0009002600081ed00ad0016136880d0dee48443e6816280070004004836d001a00446bd8003114e07ec23d81d702a605940468299049a0fdc00040038002000c00680150012004400281971af5000e00080030012232c2f9800d002235ec1b682b11152006400a8075000a230c2e280b903160154157854f0116008c041902f0daa0f6c005822d0c5e454413c8159025e01dc5488a93151600a42498a4b0eca27f400d838116ca168409e81ff06020dbc0f3401b802200345b185f917710066008800d001203641c080ba802b0024006801100ea000400a8009002200340028d7b031638cc02a4015800217cc004800d002235ec1b682b111520014003808b128e166c11f800b045a360c89d400d8002003400d879b00a50036006800500120054019804518ba501c2b2811c802b00340048019182e00740498089004a3174a0386d5023a00549989342802b000c3de80050b8a002405c837905f22d942d08115023204f4545862f0c6e18d41e78015037e009a00ec019001a00ac0038c17202500660068005001200640228096801b000406e8001000a0c0c022800906da40c41588001060647540ed807b00be22a4116802e800b0004004800d002235ec06e8009001a00446bd8005010201c40e4838103d100461dd8000801b00040048011001a00ac044800518ba008414294070f7a36fc1b6801f15163394904801d2661007e0008ef5009218bc1e2801519a6007c0c9401d80120044006802b1b7e009420f83790042001462e80fb01d20074802402580960022010c011001a0014004802b004a0082015c001115209ca008c00100120034181836d11520ac4818826900f50036000801108c60004003800d000a2aec0dd401d8002013c00e807f076900360088005018a0004984840b00f214c41098087001a1de426a8007029a0f143ad87f501f65a140ce4011800a0314004836d017201140088089005a008400081fb0efe06343808ed1112e1ba494684c1286600ac3d7854d0ab20a2c1f2402182e60de40f44011800203740228005182e057c1a381e8800b00240108011000a00d46bd80010eee57040378dcb008100d600880210002002430f8d7a804300440028009004201146df8089000202140868047235e23341e28ed10ab21fd440e80490832364c0d4402180020014008800906da02e455d8dbf011200b4000803505d602143bb804f0452053c0108ed100f60ed40bd82c5112a134c21684b510b21d742828277044601ac7d38338804300040a088a90b2e12fc43687f505160e6c010408f90361634436408981c20de405d4035800208349c54011800a01340028491000100160048011000a0a5c0004005800200140088009006a03641c081f3017500d600080050606004400480890a2e015401a876700eb2dac1c08bbe806b0004004801106060014044805526860004004836d0a2e0ac41818089115202e42f984a9011600d400587810b3608b4317938502a60b9c1e281ad10da531c10087f51d3101c62aa8bc880ab2db41c08bc0802f000415888a90bfe0f6c80a820b03da005c116403580020ac445485f301160f6c116800b0416005e17381ac800b000400380110012145c9a1861f000a0e040b68b6c8023005c004804501760de407080110002005c05280450f3601d43b3822b2685005e00b8055011e0bac4a9859b119a1e042ff8035012257f448486c700e220ea047c08f002d025e0498e33280d024e5b68379173502460008ed12af655c493f82cd11d9023e1a18325000222a42ff91af002a16e400f83b480cb02e4b434055802e00460088000802f000400b80070f362aec01c404b96c20de45c740178002001c3cd835300021e6c00b800709c5005e000830300f600241b6903100961e6c022800701720efc318934300aa1d8c2d08597002e39640a78207027a0a2c19d8a8b2a6e2a744fe824306cd005e000863105d602e46e58017086221b43fa80cd1d1a2a8c1e289731ae606647a3404b80120db4025405597a22f3c6e68b6480970004181807b07360ac445482eb097e176402a8337035a082c025807680ab000415888a9060601ec1cd84bf0bb2064c025c36b07c900e60328000805b2e5c1bc8b68802f164440a886c8013012c016807500aa00b4004803911a2005c0e085f902f202ea01cc0090b5e00b40938039009716bc0044039812600b4048804b028a00e4004808f009a038417c80171dce018c0d74093805a012c004806d011f0704468408b800217cc80a8006810b00043b786e70e0100ce000804f006501f600088c529b1) (ReplayFast.packedGroup 4 0x4c00780090ec6000c0128071004200b40464013802600442df80130072002460b8003002a012c00b86fe8073002400880750ece0152009c00d0022000c0128059010600640a08033045a001c009803880131c4c0048011011201ec6bd401d801e00743be80930e761fac01680468063007c00680250032025c0358c30804f1bbc012801b041a571a004c03b00120044013808901cd009e00680110006009400a88c5008a0104018843d250601bc024802700424d0c2f9800b000d010e192800d002a010c628806b073600d2021c325001a231403e807f01021bc409d8042807b01441d5802927ee213c016822d00c216ec2ad403b80760024008804d278500ee004803d0a9d00be001801f002200943bb805f05d6013c04780850872254c01783bc8013015c0448011000601cc02b80890022000c01b80e7006e009400a800900ba10fc46180670dea0d940ae803b23d5015e04480110132015c0f483d1038d026600893c280af000c00a804b00ad0226001801f0032025c012803300b20034116854e8027000c0128019006601e400f801108524c846f98013043e12242438f510d8a002a039c0692785016e006808880af153c00bd2a3002d00be7a8802e800b0c940018011004a001402b807300b600d402f8061077a00b41c396008003)) (q (ReplayFast.packedGroup 3 0xaca005c00f000a021c00880e70006003c0138141004a017c02d84bf00de148404a40078b5e003a002c003001e00149948011006e01a46bd82dd0dfd00160028013001a003c00487630022000c012804d1af6005c46885f3000e166c819801d00361954951800b00520204037820d27ed006e00e80090ec6003c2cd9033002600340088003004a022c01f86f30036083440d803c803b004c006800f0022000c01a8023004212fc11f86510016174c120803f0056083442d9776802f004c008800f009a35ec03186fe800b000c00780050086004c0088d7b001e01b437f4013805e003e009800f00a6004c00e8002801f) (q (ReplayFast.packedGroup 2 0x5da000c007000a00240058001001e000c008803101cd002e00785af000a004400980e7001a002c0a780050012003c3b18003002a010404880770096102c1e28021045a0c7403280c480270034004800f0ec6000c012801f00b2020c00c807900be00cc02d814100d608b403780eb09a6091499a8519046a) (ReplayFast.packedGroup 0 0x12003c00080050b5e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438093 : (runProg 6 (evenMask 217) (s2438093,get4 s2438093 0) p2438093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h58 h60 h64 h84 h100 h106 h107 h125 h188
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438093 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2815,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z898,Z3633,Z898,Z898⟩,⟨Z1529,Z4154,Z1529,Z1529⟩,(R u106 Z2262 106)⟩,⟨⟨(R u71 Z313 71),(R u57 Z2926 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1067 6),Z3841,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1629,Z2416⟩,⟨⟨Z558,Z3199,Z558,Z558⟩,⟨(R u57 Z1235 57),(R Z3959 u107 107),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u100 Z1846 100),Z2548⟩,⟨⟨Z709,Z3376,Z709,Z709⟩,⟨(R u60 Z1394 60),Z4055,(R u60 Z1394 60),(R u60 Z1394 60)⟩,Z2011,(R u100 (R u84 Z2692 84) 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2841,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z979 84),Z3718,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1549,Z2317⟩,⟨⟨(R u65 Z396 65),(R u121 (R u106 Z2978 106) 121),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1103 70),Z3884,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1676 65),(R Z2456 u64 64)⟩,⟨⟨Z590,(R Z3236 u64 64),Z590,Z590⟩,⟨(R Z1291 u58 58),Z3977,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1884,Z2587⟩,⟨⟨Z761,Z3443,Z761,Z761⟩,⟨Z1450,Z4075,Z1450,Z1450⟩,(R u57 Z2076 57),Z2742⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z2865,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z995 84),Z3761,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1575,Z2357⟩,⟨⟨(R u106 Z451 106),(R u121 Z3036 121),(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u71 Z1146 71),Z3913,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1731 100),Z2477⟩,⟨⟨(R Z631 u69 69),Z3292,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1320,Z3999,Z1320,Z1320⟩,(R u6 Z1921 6),Z2623⟩,⟨⟨(R u1 Z795 1),Z3519,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1479 u125 125),Z4096,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u106 Z2156 106),Z2768⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2899,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,Z3805,Z1035,Z1035⟩,Z1604,Z2382⟩,⟨⟨Z503,(R u57 Z3117 57),Z503,Z503⟩,⟨(R u84 Z1196 84),Z3935,(R u84 Z1196 84),(R u84 Z1196 84)⟩,(R u100 Z1829 100),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z673 70),Z3318,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1369,Z4018,Z1369,Z1369⟩,(R u7 Z1965 7),Z2646⟩,⟨⟨Z845,Z3577,Z845,Z845⟩,⟨Z1509,Z4135,Z1509,Z1509⟩,Z2175,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2821,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z925 84),Z3642,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1533,Z4160,Z1533,Z1533⟩,Z2278⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z2930 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1074 6),Z3868,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1635,(R Z2429 u107 107)⟩,⟨⟨Z564,Z3204,Z564,Z564⟩,⟨(R u121 Z1252 121),Z3963,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u100 Z1850 100),(R Z2565 u58 58)⟩,⟨⟨(R u71 Z721 71),Z3384,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u84 Z1406 84),Z4059,(R u84 Z1406 84),(R u84 Z1406 84)⟩,(R Z2034 u36 36),Z2722⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2846,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z983 84),Z3725,(R u84 Z983 84),(R u84 Z983 84)⟩,Z1561,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z405 65),(R u121 (R u106 Z2982 106) 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1116 7),Z3897,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1685 65),(R Z2461 u64 64)⟩,⟨⟨Z607,Z3245,Z607,Z607⟩,⟨(R Z1295 u58 58),Z3983,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1892,Z2591⟩,⟨⟨Z772,Z3469,Z772,Z772⟩,⟨Z1456,Z4081,Z1456,Z1456⟩,(R u57 Z2083 57),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z2884 u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u84 Z1001 84),Z3776,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1581,(R u106 Z2361 106)⟩,⟨⟨Z459,(R u60 Z3060 60),Z459,Z459⟩,⟨(R u71 Z1153 71),Z3921,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1760,Z2483⟩,⟨⟨(R u6 Z638 6),Z3299,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1330,Z4003,Z1330,Z1330⟩,(R u70 Z1938 70),Z2627⟩,⟨⟨(R u1 Z806 1),Z3546,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1485,Z4101,Z1485,Z1485⟩,(R u106 Z2160 106),Z2780⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2906,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1043,Z3824,Z1043,Z1043⟩,(R Z1611 u64 64),Z2388⟩,⟨⟨(R Z524 u107 107),(R u57 Z3124 57),(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1204,Z3939,Z1204,Z1204⟩,(R u100 Z1833 100),(R u121 Z2519 121)⟩,⟨⟨(R u70 Z679 70),Z3323,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1373,Z4024,Z1373,Z1373⟩,(R u7 Z1978 7),(R u60 Z2652 60)⟩,⟨⟨(R Z868 u20 20),Z3591,(R Z868 u20 20),(R Z868 u20 20)⟩,⟨Z1513,Z4140,Z1513,Z1513⟩,Z2191,Z2800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z931 84),Z3661,(R u84 Z931 84),(R u84 Z931 84)⟩,⟨Z1538,Z4167,Z1538,Z1538⟩,Z2299⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z2936 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z3876,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1639,(R Z2434 u107 107)⟩,⟨⟨Z572,(R Z3208 u125 125),Z572,Z572⟩,⟨(R u121 Z1260 121),Z3967,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1860,Z2570⟩,⟨⟨(R u71 Z729 71),Z3390,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1413,Z4064,Z1413,Z1413⟩,(R u100 Z2043 100),Z2726⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2853,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z987 84),Z3739,(R u84 Z987 84),(R u84 Z987 84)⟩,Z1565,Z2332⟩,⟨⟨(R u65 Z412 65),(R u60 (R u57 Z3002 57) 60),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1124 7),Z3902,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1715 u36 36) u42 42),Z2466⟩,⟨⟨Z613,Z3255,Z613,Z613⟩,⟨Z1301,Z3987,Z1301,Z1301⟩,(R Z1902 u69 69),Z2600⟩,⟨⟨Z781,Z3489,Z781,Z781⟩,⟨Z1462,Z4085,Z1462,Z1462⟩,(R u121 Z2107 121),Z2754⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2888,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1013,Z3784,Z1013,Z1013⟩,Z1585,(R u106 Z2366 106)⟩,⟨⟨Z468,(R (R (R u60 (R Z3075 u58 58) 60) u64 64) u188 188),Z468,Z468⟩,⟨Z1163,Z3925,Z1163,Z1163⟩,(R u100 Z1773 100),Z2487⟩,⟨⟨(R u6 Z648 6),Z3306,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1347,Z4007,Z1347,Z1347⟩,(R u70 Z1946 70),Z2638⟩,⟨⟨(R u65 Z826 65),Z3563,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1491,(R Z4126 u107 107),Z1491,Z1491⟩,(R u106 Z2164 106),Z2784⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2910,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1053 u69 69),Z3828,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1616,Z2396⟩,⟨⟨Z531,(R (R Z3180 u58 58) u64 64),Z531,Z531⟩,⟨(R u57 Z1220 57),Z3947,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u100 Z1837 100),(R u121 Z2528 121)⟩,⟨⟨(R u7 Z691 7),Z3331,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1378,Z4028,Z1378,Z1378⟩,(R u71 Z1994 71),(R u100 Z2676 100)⟩,⟨⟨Z876,Z3611,Z876,Z876⟩,⟨Z1518,Z4145,Z1518,Z1518⟩,Z2196,Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2837,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z939,Z3689,Z939,Z939⟩,Z1544,Z2306⟩,⟨⟨(R u1 Z377 1),(R u121 Z2943 121),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1097 70),Z3880,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1653 1),Z2440⟩,⟨⟨Z577,(R Z3232 u64 64),Z577,Z577⟩,⟨Z1270,Z3971,Z1270,Z1270⟩,Z1879,Z2579⟩,⟨⟨Z739,Z3425,Z739,Z739⟩,⟨Z1428,Z4070,Z1428,Z1428⟩,Z2051,Z2733⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2857,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z991 84),Z3757,(R u84 Z991 84),(R u84 Z991 84)⟩,Z1570,Z2343⟩,⟨⟨Z433,(R u57 Z3012 57),Z433,Z433⟩,⟨(R u7 Z1130 7),Z3908,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u106 Z1724 106),Z2470⟩,⟨⟨Z622,(R Z3259 u125 125),Z622,Z622⟩,⟨Z1316,(R Z3995 u107 107),Z1316,Z1316⟩,(R u6 Z1914 6),Z2616⟩,⟨⟨Z789,Z3500,Z789,Z789⟩,⟨Z1475,(R Z4092 u107 107),Z1475,Z1475⟩,(R u106 Z2150 106),Z2761⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2893,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1027 u5 5),Z3791,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1589,Z2371⟩,⟨⟨Z493,(R u57 Z3110 57),Z493,Z493⟩,⟨(R u84 Z1190 84),Z3929,(R u84 Z1190 84),(R u84 Z1190 84)⟩,(R Z1798 u107 107),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z664 70),(R Z3313 u124 124),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1360,Z4013,Z1360,Z1360⟩,(R u70 Z1951 70),Z2642⟩,⟨⟨(R u65 Z834 65),Z3570,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1497,(R Z4131 u107 107),Z1497,Z1497⟩,(R u106 Z2168 106),Z2788⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u57 Z2922 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1057,Z3835,Z1057,Z1057⟩,Z1622,Z2404⟩,⟨⟨Z550,Z3195,Z550,Z550⟩,⟨(R u57 Z1229 57),Z3951,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z1841 100),Z2537⟩,⟨⟨(R u7 Z700 7),Z3341,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u60 Z1385 60),Z4049,(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R u71 Z2002 71),(R u100 (R u84 Z2683 84) 100)⟩,⟨⟨(R u84 Z884 84),Z3616,(R u84 Z884 84),(R u84 Z884 84)⟩,⟨Z1523,Z4149,Z1523,Z1523⟩,(R u60 Z2233 60),Z2808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2817,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z913,Z3635,Z913,Z913⟩,⟨Z1530,Z4156,Z1530,Z1530⟩,(R u106 (R u100 Z2264 100) 106)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z2927 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1069 6),Z3854,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1632,Z2418⟩,⟨⟨Z559,Z3200,Z559,Z559⟩,⟨(R u121 Z1246 121),(R Z3960 u107 107),(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u100 Z1847 100),Z2554⟩,⟨⟨(R u71 Z714 71),Z3378,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1402,Z4056,Z1402,Z1402⟩,Z2019,Z2700⟩⟩,⟨⟨⟨Z35,Z2843,Z35,Z35⟩,⟨(R u84 Z980 84),Z3719,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1550,Z2320⟩,⟨⟨(R u65 Z399 65),(R u121 Z2979 121),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1105,Z3885,Z1105,Z1105⟩,(R u65 Z1679 65),(R Z2458 u64 64)⟩,⟨⟨Z596,Z3242,Z596,Z596⟩,⟨(R Z1292 u58 58),Z3978,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1886,Z2588⟩,⟨⟨Z766,Z3445,Z766,Z766⟩,⟨Z1451,Z4076,Z1451,Z1451⟩,(R u57 Z2078 57),Z2745⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2872,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z998 84),Z3762,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1576,Z2358⟩,⟨⟨Z453,(R u121 Z3038 121),Z453,Z453⟩,⟨(R u71 Z1148 71),Z3914,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u106 (R u100 Z1733 100) 106),Z2478⟩,⟨⟨(R Z632 u69 69),Z3293,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1321,Z4000,Z1321,Z1321⟩,(R u6 Z1923 6),Z2624⟩,⟨⟨(R u1 Z798 1),Z3521,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1480 u125 125),Z4097,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u106 Z2157 106),Z2770⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2900,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1037,Z3806,Z1037,Z1037⟩,Z1608,Z2383⟩,⟨⟨Z506,(R u57 Z3118 57),Z506,Z506⟩,⟨Z1198,Z3936,Z1198,Z1198⟩,(R u100 Z1830 100),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z674 70),Z3319,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1370,Z4019,Z1370,Z1370⟩,(R u7 Z1967 7),Z2647⟩,⟨⟨Z854,Z3578,Z854,Z854⟩,⟨Z1510,Z4136,Z1510,Z1510⟩,Z2177,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2823,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z926 84),Z3644,(R u84 Z926 84),(R u84 Z926 84)⟩,⟨Z1534,Z4161,Z1534,Z1534⟩,Z2283⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z2932 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1076 6),Z3873,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1636,(R Z2430 u107 107)⟩,⟨⟨Z565,(R Z3205 u125 125),Z565,Z565⟩,⟨(R u121 Z1255 121),Z3964,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u100 Z1851 100),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z723 71),Z3385,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1407,Z4061,Z1407,Z1407⟩,(R u100 Z2038 100),Z2723⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2847,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z984 84),Z3733,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1562,(R Z2327 u125 125)⟩,⟨⟨(R u65 Z408 65),Z2999,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1118 7),Z3898,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1687,Z2462⟩,⟨⟨Z609,Z3246,Z609,Z609⟩,⟨Z1296,Z3984,Z1296,Z1296⟩,Z1895,Z2592⟩,⟨⟨Z775,Z3470,Z775,Z775⟩,⟨Z1457,Z4082,Z1457,Z1457⟩,(R u121 (R u106 Z2096 106) 121),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z2885 u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u84 Z1002 84),Z3778,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1582,(R u106 Z2362 106)⟩,⟨⟨(R u106 Z460 106),(R u60 Z3072 60),(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u71 Z1155 71),Z3922,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1763,Z2484⟩,⟨⟨(R u6 Z642 6),Z3300,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1344,Z4004,Z1344,Z1344⟩,(R u70 Z1940 70),Z2632⟩,⟨⟨(R u1 Z808 1),Z3547,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1487,(R Z4123 u107 107),Z1487,Z1487⟩,(R u106 Z2161 106),Z2781⟩⟩,⟨⟨⟨(R u7 Z293 7),Z2907,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1045,Z3825,Z1045,Z1045⟩,(R Z1612 u64 64),Z2393⟩,⟨⟨(R Z525 u107 107),Z3158,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u84 Z1207 84),Z3942,(R u84 Z1207 84),(R u84 Z1207 84)⟩,(R u100 Z1834 100),(R u121 Z2522 121)⟩,⟨⟨Z682,Z3325,Z682,Z682⟩,⟨Z1374,Z4025,Z1374,Z1374⟩,(R u71 Z1988 71),(R u60 Z2658 60)⟩,⟨⟨(R u84 Z872 84),Z3593,(R u84 Z872 84),(R u84 Z872 84)⟩,⟨Z1514,Z4141,Z1514,Z1514⟩,Z2193,Z2801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2834,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z933 84),Z3665,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1540,Z2302⟩,⟨⟨Z368,(R u121 Z2937 121),Z368,Z368⟩,⟨(R u70 Z1091 70),Z3877,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1640,Z2435⟩,⟨⟨Z574,(R Z3209 u125 125),Z574,Z574⟩,⟨(R u121 Z1261 121),Z3968,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1866,Z2573⟩,⟨⟨(R u71 Z730 71),Z3412,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u84 Z1415 84),(R Z4067 u107 107),(R u84 Z1415 84),(R u84 Z1415 84)⟩,Z2045,Z2729⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z988 84),Z3746,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1566,Z2333⟩,⟨⟨Z417,(R u60 (R u57 Z3003 57) 60),Z417,Z417⟩,⟨(R u7 Z1126 7),Z3903,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1720 100),Z2467⟩,⟨⟨Z616,Z3256,Z616,Z616⟩,⟨Z1303,Z3988,Z1303,Z1303⟩,(R Z1904 u69 69),Z2601⟩,⟨⟨Z784,Z3491,Z784,Z784⟩,⟨Z1465,Z4086,Z1465,Z1465⟩,(R u121 Z2109 121),Z2755⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2889,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1019,Z3786,Z1019,Z1019⟩,Z1586,(R u106 Z2367 106)⟩,⟨⟨Z474,(R (R u60 (R Z3076 u58 58) 60) u188 188),Z474,Z474⟩,⟨(R Z1184 u20 20),Z3926,(R Z1184 u20 20),(R Z1184 u20 20)⟩,(R u100 Z1775 100),Z2488⟩,⟨⟨(R u6 Z651 6),Z3310,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1348,Z4008,Z1348,Z1348⟩,(R u70 Z1947 70),Z2639⟩,⟨⟨(R u65 Z828 65),Z3564,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1492,(R Z4127 u107 107),Z1492,Z1492⟩,(R u106 Z2165 106),Z2785⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2911,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1054 u69 69),Z3829,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1617,Z2398⟩,⟨⟨Z533,(R (R Z3181 u58 58) u64 64),Z533,Z533⟩,⟨(R u57 Z1223 57),Z3948,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z1838 100),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z694 7),Z3333,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u60 Z1379 60),Z4030,(R u60 Z1379 60),(R u60 Z1379 60)⟩,(R u71 Z1997 71),(R u84 Z2677 84)⟩,⟨⟨Z878,Z3613,Z878,Z878⟩,⟨Z1519,Z4146,Z1519,Z1519⟩,Z2223,Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2838,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z3690,Z942,Z942⟩,Z1545,Z2309⟩,⟨⟨(R u1 Z382 1),(R u121 Z2944 121),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1099 70),Z3881,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1658 1),Z2442⟩,⟨⟨Z578,(R Z3233 u64 64),Z578,Z578⟩,⟨Z1271,Z3972,Z1271,Z1271⟩,Z1880,Z2583⟩,⟨⟨Z745,Z3428,Z745,Z745⟩,⟨Z1434,Z4071,Z1434,Z1434⟩,(R u100 Z2054 100),Z2736⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2858,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z992 84),Z3758,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1571,Z2345⟩,⟨⟨(R Z443 u42 42),(R u57 Z3013 57),(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u71 Z1139 71),Z3910,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1725,Z2471⟩,⟨⟨Z625,(R Z3260 u125 125),Z625,Z625⟩,⟨Z1317,(R Z3996 u107 107),Z1317,Z1317⟩,(R u6 Z1915 6),Z2618⟩,⟨⟨Z790,Z3501,Z790,Z790⟩,⟨(R Z1476 u125 125),Z4093,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u106 Z2152 106),Z2762⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2894,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1031,Z3794,Z1031,Z1031⟩,Z1592,(R u106 Z2372 106)⟩,⟨⟨Z495,(R u57 Z3111 57),Z495,Z495⟩,⟨Z1191,Z3930,Z1191,Z1191⟩,(R u100 Z1826 100),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z667 70),(R Z3315 u124 124),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1365,Z4014,Z1365,Z1365⟩,Z1952,Z2643⟩,⟨⟨(R u65 Z835 65),Z3572,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1499,Z4132,Z1499,Z1499⟩,(R u106 Z2169 106),Z2790⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u57 Z2923 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1060 6),Z3837,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1623,Z2410⟩,⟨⟨Z554,Z3196,Z554,Z554⟩,⟨(R u57 Z1231 57),Z3952,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u100 Z1842 100),Z2541⟩,⟨⟨(R u7 Z701 7),Z3372,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1387,Z4050,Z1387,Z1387⟩,(R u71 Z2003 71),(R u100 Z2685 100)⟩,⟨⟨(R u84 Z886 84),Z3619,(R u84 Z886 84),(R u84 Z886 84)⟩,⟨Z1525,Z4151,Z1525,Z1525⟩,(R u60 Z2242 60),Z2811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2819,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z919 u20 20),Z3639,(R Z919 u20 20),(R Z919 u20 20)⟩,⟨Z1531,Z4157,Z1531,Z1531⟩,(R u100 Z2267 100)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z2928 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1071 6),Z3861,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1633,Z2422⟩,⟨⟨Z562,Z3201,Z562,Z562⟩,⟨(R u121 Z1249 121),Z3961,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u100 Z1848 100),(R Z2562 u58 58)⟩,⟨⟨(R u71 Z717 71),Z3380,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u84 Z1403 84),Z4057,(R u84 Z1403 84),(R u84 Z1403 84)⟩,Z2025,Z2707⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2844,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z981 84),Z3721,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1552,(R Z2323 u125 125)⟩,⟨⟨(R u65 Z402 65),(R u121 (R u106 Z2980 106) 121),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1110,Z3886,Z1110,Z1110⟩,(R u65 Z1681 65),(R Z2459 u64 64)⟩,⟨⟨Z599,Z3243,Z599,Z599⟩,⟨(R Z1293 u58 58),Z3979,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1889,Z2589⟩,⟨⟨Z769,Z3446,Z769,Z769⟩,⟨Z1453,Z4077,Z1453,Z1453⟩,(R u57 Z2080 57),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2880 u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z999 84),Z3763,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1578,Z2359⟩,⟨⟨(R u106 Z454 106),(R u121 Z3040 121),(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u71 Z1150 71),(R Z3919 u107 107),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u106 Z1736 106),Z2480⟩,⟨⟨Z633,Z3294,Z633,Z633⟩,⟨Z1322,Z4001,Z1322,Z1322⟩,(R u6 Z1925 6),Z2625⟩,⟨⟨(R u1 Z802 1),Z3524,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1481,Z4098,Z1481,Z1481⟩,(R u106 Z2158 106),Z2771⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2901,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1039,Z3817,Z1039,Z1039⟩,(R Z1609 u64 64),Z2385⟩,⟨⟨Z512,(R u57 Z3122 57),Z512,Z512⟩,⟨(R u84 Z1200 84),Z3937,(R u84 Z1200 84),(R u84 Z1200 84)⟩,(R u100 Z1831 100),(R u57 Z2506 57)⟩,⟨⟨(R u70 Z676 70),Z3320,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1371,(R Z4022 u107 107),Z1371,Z1371⟩,(R u7 Z1971 7),Z2648⟩,⟨⟨Z863,Z3579,Z863,Z863⟩,⟨Z1511,Z4138,Z1511,Z1511⟩,Z2179,Z2796⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2824,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z928 84),Z3645,(R u84 Z928 84),(R u84 Z928 84)⟩,⟨Z1535,Z4163,Z1535,Z1535⟩,Z2289⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z2933 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1077 6),Z3874,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1637,(R Z2431 u107 107)⟩,⟨⟨Z567,(R Z3206 u125 125),Z567,Z567⟩,⟨(R u121 Z1257 121),Z3965,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1852,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z726 71),Z3386,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u84 Z1409 84),Z4062,(R u84 Z1409 84),(R u84 Z1409 84)⟩,Z2040,Z2724⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2849,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z985 84),Z3735,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1563,(R Z2328 u125 125)⟩,⟨⟨(R u65 Z409 65),(R u60 (R u57 Z3000 57) 60),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1120 7),Z3899,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1693,Z2463⟩,⟨⟨Z610,Z3247,Z610,Z610⟩,⟨Z1298,Z3985,Z1298,Z1298⟩,(R Z1900 u69 69),Z2593⟩,⟨⟨Z777,Z3472,Z777,Z777⟩,⟨Z1459,Z4083,Z1459,Z1459⟩,(R u121 (R u106 Z2098 106) 121),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2886,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z1003 84),Z3780,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1583,Z2363⟩,⟨⟨(R u106 Z463 106),(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188),(R u106 Z463 106),(R u106 Z463 106)⟩,⟨(R u71 Z1156 71),Z3923,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1768 u36 36),Z2485⟩,⟨⟨(R u6 Z644 6),Z3304,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1345,Z4005,Z1345,Z1345⟩,(R u70 Z1941 70),Z2633⟩,⟨⟨(R u65 Z821 65),Z3550,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1488,(R Z4124 u107 107),Z1488,Z1488⟩,(R u106 Z2162 106),Z2782⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2908,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1048,Z3826,Z1048,Z1048⟩,(R Z1613 u64 64),Z2394⟩,⟨⟨(R Z526 u107 107),Z3178,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1213,Z3943,Z1213,Z1213⟩,(R u100 Z1835 100),(R u121 Z2523 121)⟩,⟨⟨Z686,Z3327,Z686,Z686⟩,⟨Z1375,Z4026,Z1375,Z1375⟩,(R u71 Z1991 71),(R (R Z2670 u20 20) u36 36)⟩,⟨⟨(R u84 Z873 84),Z3596,(R u84 Z873 84),(R u84 Z873 84)⟩,⟨Z1516,Z4142,Z1516,Z1516⟩,Z2194,Z2802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2835,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z3668,Z935,Z935⟩,Z1541,Z2303⟩,⟨⟨(R u1 Z370 1),(R u121 Z2938 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),Z3878,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1644 1),Z2436⟩,⟨⟨Z575,Z3211,Z575,Z575⟩,⟨Z1263,Z3969,Z1263,Z1263⟩,Z1869,Z2574⟩,⟨⟨(R u71 Z732 71),Z3415,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u84 Z1418 84),Z4068,(R u84 Z1418 84),(R u84 Z1418 84)⟩,(R u100 Z2048 100),Z2730⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2855,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z989 84),Z3749,(R u84 Z989 84),(R u84 Z989 84)⟩,Z1567,Z2337⟩,⟨⟨Z421,(R u57 Z3010 57),Z421,Z421⟩,⟨(R u7 Z1127 7),Z3904,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u106 (R u100 Z1721 100) 106),Z2468⟩,⟨⟨Z618,Z3257,Z618,Z618⟩,⟨Z1307,Z3989,Z1307,Z1307⟩,Z1905,Z2604⟩,⟨⟨Z786,Z3495,Z786,Z786⟩,⟨Z1468,Z4088,Z1468,Z1468⟩,(R u106 Z2144 106),Z2758⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2890,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1022,Z3787,Z1022,Z1022⟩,Z1587,(R u106 Z2368 106)⟩,⟨⟨Z481,(R (R (R u60 (R Z3078 u58 58) 60) u64 64) u188 188),Z481,Z481⟩,⟨(R Z1186 u20 20),Z3927,(R Z1186 u20 20),(R Z1186 u20 20)⟩,(R u100 Z1778 100),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z653 6),(R Z3311 u124 124),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1349,Z4011,Z1349,Z1349⟩,(R u70 Z1949 70),Z2640⟩,⟨⟨(R u65 Z830 65),Z3566,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1494,(R Z4128 u107 107),Z1494,Z1494⟩,(R u106 Z2166 106),Z2786⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u57 Z2919 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1055 u69 69),Z3830,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1619,Z2399⟩,⟨⟨Z534,(R Z3183 u58 58),Z534,Z534⟩,⟨(R u57 Z1225 57),Z3949,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1839 100),(R u121 Z2531 121)⟩,⟨⟨(R u7 Z695 7),Z3335,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1381,Z4031,Z1381,Z1381⟩,(R u71 Z1999 71),(R u100 Z2679 100)⟩,⟨⟨Z880,Z3614,Z880,Z880⟩,⟨Z1520,Z4147,Z1520,Z1520⟩,(R u60 Z2229 60),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2839,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z950,Z3696,Z950,Z950⟩,Z1546,Z2311⟩,⟨⟨(R u1 Z383 1),(R (R u121 Z2945 121) u125 125),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1100 70),Z3882,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1670 65),Z2446⟩,⟨⟨Z579,(R Z3234 u64 64),Z579,Z579⟩,⟨Z1274,Z3975,Z1274,Z1274⟩,Z1881,Z2584⟩,⟨⟨Z751,Z3432,Z751,Z751⟩,⟨Z1440,Z4072,Z1440,Z1440⟩,Z2061,Z2738⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2859,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z993 84),Z3759,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1572,(R Z2351 u42 42)⟩,⟨⟨Z448,(R u57 Z3014 57),Z448,Z448⟩,⟨(R u71 Z1142 71),Z3911,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u106 Z1727 106),Z2473⟩,⟨⟨(R Z627 u69 69),(R Z3261 u125 125),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1318,Z3997,Z1318,Z1318⟩,(R u6 Z1918 6),Z2619⟩,⟨⟨Z791,Z3505,Z791,Z791⟩,⟨(R Z1477 u125 125),Z4094,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u106 Z2154 106),Z2764⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2895,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1032,Z3801,Z1032,Z1032⟩,Z1593,(R u106 Z2374 106)⟩,⟨⟨Z496,(R u57 Z3112 57),Z496,Z496⟩,⟨Z1193,Z3931,Z1193,Z1193⟩,(R u100 Z1827 100),(R u57 Z2499 57)⟩,⟨⟨(R u70 Z668 70),(R Z3316 u124 124),(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1367,Z4016,Z1367,Z1367⟩,Z1958,Z2644⟩,⟨⟨(R u65 Z837 65),Z3574,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1500,Z4133,Z1500,Z1500⟩,Z2171,Z2791⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z2924 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1063 6),Z3839,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1626,Z2411⟩,⟨⟨Z556,Z3197,Z556,Z556⟩,⟨(R u57 Z1232 57),Z3953,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u100 Z1843 100),Z2542⟩,⟨⟨(R u7 Z704 7),Z3373,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u60 Z1388 60),(R Z4053 u107 107),(R u60 Z1388 60),(R u60 Z1388 60)⟩,(R u71 Z2004 71),(R u84 Z2686 84)⟩,⟨⟨Z889,Z3620,Z889,Z889⟩,⟨Z1526,Z4152,Z1526,Z1526⟩,(R (R Z2245 u36 36) u42 42),Z2813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2820,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z921 u20 20),Z3641,(R Z921 u20 20),(R Z921 u20 20)⟩,⟨Z1532,Z4158,Z1532,Z1532⟩,Z2276⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R u57 Z2929 57) u58 58),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1073 6),Z3866,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1634,Z2424⟩,⟨⟨Z563,Z3202,Z563,Z563⟩,⟨(R u121 Z1251 121),Z3962,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u100 Z1849 100),(R Z2563 u58 58)⟩,⟨⟨(R u71 Z720 71),Z3382,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1404,Z4058,Z1404,Z1404⟩,(R Z2033 u36 36),Z2721⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2845,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z982 84),Z3722,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1555,(R Z2325 u125 125)⟩,⟨⟨(R u65 Z403 65),(R u121 Z2981 121),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1113 7),Z3895,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1682 65),(R Z2460 u64 64)⟩,⟨⟨(R Z602 u5 5),Z3244,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1294 u58 58),Z3980,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1890,Z2590⟩,⟨⟨Z771,Z3467,Z771,Z771⟩,⟨Z1454,(R Z4080 u107 107),Z1454,Z1454⟩,(R u57 Z2081 57),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z2881 u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z1000 84),Z3775,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1579,(R u106 Z2360 106)⟩,⟨⟨(R u106 Z457 106),(R (R Z3050 u107 107) u124 124),(R u106 Z457 106),(R u106 Z457 106)⟩,⟨(R u71 Z1152 71),(R Z3920 u107 107),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1746,Z2482⟩,⟨⟨(R u6 Z635 6),Z3298,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1327,Z4002,Z1327,Z1327⟩,(R u70 Z1935 70),Z2626⟩,⟨⟨(R u1 Z804 1),Z3545,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1482,Z4100,Z1482,Z1482⟩,(R u106 Z2159 106),Z2776⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2905,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1041,Z3823,Z1041,Z1041⟩,(R Z1610 u64 64),Z2386⟩,⟨⟨(R Z522 u107 107),(R u57 Z3123 57),(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u84 Z1202 84),Z3938,(R u84 Z1202 84),(R u84 Z1202 84)⟩,(R u100 Z1832 100),(R u121 Z2516 121)⟩,⟨⟨(R u70 Z677 70),Z3321,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1372,Z4023,Z1372,Z1372⟩,(R u7 Z1976 7),(R u60 Z2649 60)⟩,⟨⟨(R Z866 u20 20),Z3589,(R Z866 u20 20),(R Z866 u20 20)⟩,⟨Z1512,Z4139,Z1512,Z1512⟩,Z2185,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z929 84),Z3651,(R u84 Z929 84),(R u84 Z929 84)⟩,⟨Z1537,Z4164,Z1537,Z1537⟩,Z2297⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z2934 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),Z3875,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1638,(R Z2433 u107 107)⟩,⟨⟨Z569,(R Z3207 u125 125),Z569,Z569⟩,⟨(R u121 Z1258 121),Z3966,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1854,Z2568⟩,⟨⟨(R u71 Z727 71),Z3388,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u84 Z1412 84),Z4063,(R u84 Z1412 84),(R u84 Z1412 84)⟩,(R u100 Z2042 100),Z2725⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2850,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z986 84),Z3737,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1564,Z2329⟩,⟨⟨(R u65 Z411 65),(R u60 (R u57 Z3001 57) 60),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1122 7),Z3901,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1699,Z2464⟩,⟨⟨Z612,Z3254,Z612,Z612⟩,⟨Z1300,Z3986,Z1300,Z1300⟩,(R Z1901 u69 69),Z2594⟩,⟨⟨Z778,Z3488,Z778,Z778⟩,⟨Z1460,Z4084,Z1460,Z1460⟩,(R u121 (R u106 Z2100 106) 121),Z2753⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2887,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1004,Z3783,Z1004,Z1004⟩,Z1584,Z2365⟩,⟨⟨(R u106 Z466 106),(R (R (R u60 (R Z3074 u58 58) 60) u64 64) u188 188),(R u106 Z466 106),(R u106 Z466 106)⟩,⟨Z1158,Z3924,Z1158,Z1158⟩,(R Z1769 u36 36),Z2486⟩,⟨⟨(R u6 Z647 6),Z3305,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1346,Z4006,Z1346,Z1346⟩,(R u70 Z1944 70),Z2637⟩,⟨⟨(R u65 Z824 65),Z3551,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1490,(R Z4125 u107 107),Z1490,Z1490⟩,(R u106 Z2163 106),Z2783⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2909,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1051 u69 69),Z3827,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1614,Z2395⟩,⟨⟨Z527,(R (R Z3179 u58 58) u64 64),Z527,Z527⟩,⟨Z1216,Z3944,Z1216,Z1216⟩,(R u100 Z1836 100),(R u121 Z2525 121)⟩,⟨⟨(R u7 Z688 7),Z3328,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1376,Z4027,Z1376,Z1376⟩,(R u71 Z1993 71),Z2674⟩,⟨⟨(R u84 Z875 84),Z3610,(R u84 Z875 84),(R u84 Z875 84)⟩,⟨Z1517,Z4143,Z1517,Z1517⟩,Z2195,Z2803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2836,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,Z3670,Z937,Z937⟩,Z1543,Z2304⟩,⟨⟨(R u1 Z373 1),(R u121 Z2942 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z3879,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1647 1),Z2437⟩,⟨⟨Z576,Z3231,Z576,Z576⟩,⟨Z1269,Z3970,Z1269,Z1269⟩,(R Z1874 u5 5),Z2577⟩,⟨⟨Z735,Z3417,Z735,Z735⟩,⟨(R Z1424 u124 124),Z4069,(R Z1424 u124 124),(R Z1424 u124 124)⟩,(R u100 Z2049 100),Z2732⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2856,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z990 84),Z3756,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1569,Z2339⟩,⟨⟨Z424,(R u57 Z3011 57),Z424,Z424⟩,⟨(R u7 Z1129 7),Z3907,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1722 100),Z2469⟩,⟨⟨Z619,(R Z3258 u125 125),Z619,Z619⟩,⟨Z1312,Z3990,Z1312,Z1312⟩,(R u6 Z1912 6),Z2615⟩,⟨⟨Z787,Z3498,Z787,Z787⟩,⟨Z1471,Z4089,Z1471,Z1471⟩,(R u106 Z2148 106),Z2760⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2891,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1025 u5 5),Z3789,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1588,Z2369⟩,⟨⟨Z484,(R u57 Z3106 57),Z484,Z484⟩,⟨(R Z1189 u20 20),Z3928,(R Z1189 u20 20),(R Z1189 u20 20)⟩,Z1784,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z661 70),(R Z3312 u124 124),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1354,Z4012,Z1354,Z1354⟩,(R u70 Z1950 70),Z2641⟩,⟨⟨(R u65 Z832 65),Z3568,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1496,(R Z4130 u107 107),Z1496,Z1496⟩,(R u106 Z2167 106),Z2787⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u57 Z2920 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1056 u69 69),Z3833,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1620,Z2401⟩,⟨⟨Z540,(R (R Z3184 u58 58) u64 64),Z540,Z540⟩,⟨(R u57 Z1226 57),Z3950,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1840 100),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z697 7),Z3339,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u60 Z1382 60),Z4048,(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R u71 Z2000 71),(R u84 Z2680 84)⟩,⟨⟨(R u84 Z882 84),Z3615,(R u84 Z882 84),(R u84 Z882 84)⟩,⟨Z1522,Z4148,Z1522,Z1522⟩,Z2230,Z2807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2840,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z978 84),Z3716,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1547,Z2313⟩,⟨⟨(R u1 Z386 1),(R u121 Z2977 121),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1102 70),Z3883,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1673 65),Z2448⟩,⟨⟨Z580,(R Z3235 u64 64),Z580,Z580⟩,⟨Z1280,Z3976,Z1280,Z1280⟩,Z1883,Z2586⟩,⟨⟨Z758,Z3441,Z758,Z758⟩,⟨Z1445,Z4073,Z1445,Z1445⟩,Z2064,Z2739⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2860,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z994 84),Z3760,(R u84 Z994 84),(R u84 Z994 84)⟩,Z1573,(R u106 Z2356 106)⟩,⟨⟨Z450,(R u57 Z3015 57),Z450,Z450⟩,⟨(R u71 Z1144 71),Z3912,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u106 (R u100 Z1730 100) 106),Z2475⟩,⟨⟨(R Z628 u69 69),(R Z3263 u125 125),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1319,Z3998,Z1319,Z1319⟩,(R u6 Z1920 6),Z2620⟩,⟨⟨Z792,Z3517,Z792,Z792⟩,⟨(R Z1478 u125 125),Z4095,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u106 Z2155 106),Z2765⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2896,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,Z3803,Z1034,Z1034⟩,Z1598,Z2379⟩,⟨⟨Z501,(R u57 Z3116 57),Z501,Z501⟩,⟨(R u84 Z1194 84),Z3932,(R u84 Z1194 84),(R u84 Z1194 84)⟩,(R u100 Z1828 100),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z670 70),Z3317,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1368,Z4017,Z1368,Z1368⟩,(R u7 Z1962 7),Z2645⟩,⟨⟨Z840,Z3575,Z840,Z840⟩,⟨Z1508,Z4134,Z1508,Z1508⟩,Z2172,Z2792⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u57 Z2925 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1065 6),Z3840,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1628,Z2412⟩,⟨⟨Z557,Z3198,Z557,Z557⟩,⟨(R u57 Z1234 57),Z3954,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u100 Z1845 100),Z2545⟩,⟨⟨(R u7 Z706 7),Z3375,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u60 Z1391 60),Z4054,(R u60 Z1391 60),(R u60 Z1391 60)⟩,Z2005,(R u100 (R u84 Z2689 84) 100)⟩,⟨⟨Z896,Z3632,Z896,Z896⟩,⟨Z1528,Z4153,Z1528,Z1528⟩,(R u106 (R u100 Z2260 100) 106),Z2814⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438093 ok2438093)
