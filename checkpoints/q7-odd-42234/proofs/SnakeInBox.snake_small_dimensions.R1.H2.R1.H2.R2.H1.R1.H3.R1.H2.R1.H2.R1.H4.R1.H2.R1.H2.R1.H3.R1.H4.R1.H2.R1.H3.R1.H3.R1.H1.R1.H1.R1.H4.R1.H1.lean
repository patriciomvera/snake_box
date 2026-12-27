import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2474025 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (lf 89464347826477860678565896) (lf 128107132035269) (lf 62129722662957)) (node (node (lf 46732801155093) (lf 12080701492) (lf 46732801155093) (lf 46732801155093)) (lf 7449468967) (lf 1777753) (lf 8892402629997261095088)) (node (node (lf 87421711769747) (lf 11274813480) (lf 87421711769747) (lf 87421711769747)) (lf 101717107859607) (lf 139103053766869) (lf 3416479)) (node (node (lf 123705863954585) (lf 16644636792) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860061) (lf 129757943210180) (lf 3424565))) (node (node (node (lf 7379382255801213173892) (lf 3506547) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118009301034123400) (lf 7315628109) (lf 139104396091597)) (node (node (lf 7822230220957683957892) (lf 11274616849) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 62126769446959) (lf 136903762026649) (lf 140754200363224)) (node (node (lf 4093878293) (lf 119858847760436) (lf 4093878293) (lf 4093878293)) (lf 66524279136297) (lf 794719) (lf 3244303)) (node (node (lf 1315106070263595045) (lf 138553095848026) (lf 1315106070263595045) (lf 1315106070263595045)) (lf 851282596235411612) (lf 1621361844068098148) (lf 3350935))) (node (node (node (lf 1679517) (lf 3473789) (lf 1679517) (lf 1679517)) (lf 1053944578930204834) (lf 62128917192781) (lf 132507192058031)) (node (node (lf 31337759301653) (lf 15033171985) (lf 31337759301653) (lf 31337759301653)) (lf 3959873587) (lf 190221820583962) (lf 208915598639164)) (node (node (lf 2214846487) (lf 128655075131446) (lf 2214846487) (lf 2214846487)) (lf 136901614297257) (lf 53332555800609) (lf 3162395)) (node (node (lf 30239724216359) (lf 131957099724906) (lf 30239724216359) (lf 30239724216359)) (lf 4228341791) (lf 136904835899561) (lf 3359063))) (node (node (node (lf 927837191354318982) (lf 12214902838) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906218155) (lf 1531274456747122708) (lf 111225344864161882050265136)) (node (node (lf 101715094446217) (lf 100065759117336) (lf 101715094446217) (lf 101715094446217)) (lf 101167217803412) (lf 68725718605853) (lf 25636487230)) (node (node (lf 14966579355) (lf 14227767360) (lf 14966579355) (lf 14966579355)) (lf 11584834534455804051498) (lf 8302034753247350751392) (lf 3375401)) (node (lf 1384489) (lf 96716463925156082222497824) (lf 199018853261354) (lf 3440993)))) (node (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (lf 128104447402149) (lf 1044953874766045380) (lf 68726792429613)) (node (node (lf 86321931657363) (lf 1638535) (lf 86321931657363) (lf 86321931657363)) (lf 12819243183) (lf 8120967257) (lf 3031090)) (node (node (lf 120407060603027) (lf 123156577386536) (lf 120407060603027) (lf 120407060603027)) (lf 101167352037526) (lf 123709890928797) (lf 3547567)) (node (node (lf 1008894837687255184) (lf 125358553464916) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 68723839311917) (lf 129757741613220) (lf 3359031))) (node (node (node (lf 630801) (lf 3408249) (lf 630801) (lf 630801)) (lf 58827831894059) (lf 15906513101) (lf 8855504637150434525356)) (node (node (lf 3691192343) (lf 12214255633) (lf 3691192343) (lf 3691192343)) (lf 62126769446953) (lf 136903761928345) (lf 1153058409375531192)) (node (node (lf 10537361557) (lf 128654940913716) (lf 10537361557) (lf 10537361557)) (lf 66524816023605) (lf 6376087583) (lf 3178773)) (node (node (lf 99517413499043) (lf 131956428636256) (lf 99517413499043) (lf 99517413499043)) (lf 1135011022027194524) (lf 128108608659657) (lf 3473729))) (node (node (node (lf 385041) (lf 3383707) (lf 385041) (lf 385041)) (lf 3020251173) (lf 132505178595529) (lf 1080995317913796782)) (node (node (lf 84626873552489231146975240) (lf 1884177) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 29140480991253) (lf 14967070875) (lf 17249050861)) (node (node (lf 4228112411) (lf 12482773050) (lf 4228112411) (lf 4228112411)) (lf 136901614280857) (lf 12986944728738600452128) (lf 3522847)) (node (node (lf 127004935774371) (lf 138554572243056) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309487) (lf 132506789159081) (lf 3539287))) (node (node (node (lf 401425) (lf 14228168788) (lf 401425) (lf 401425)) (lf 12684992677) (lf 121510599237781) (lf 132507192107241)) (node (node (lf 119309428072601) (lf 116558433779736) (lf 119309428072601) (lf 119309428072601)) (lf 34638441930803) (lf 68725987057741) (lf 210014103650366)) (node (node (lf 8191210140627843104918) (lf 1884224) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834533905444192282) (lf 9445746396616225063072) (lf 3506473)) (node (lf 57727649128487) (lf 11806208975238511067168) (lf 1941613) (lf 3539297)))) (node (node (node (node (lf 1351813) (lf 3441009) (lf 1351813) (lf 1351813)) (lf 128105521160359) (lf 1044953874766045320) (lf 132507057873101)) (node (node (lf 117108525670547) (lf 15301927012) (lf 117108525670547) (lf 117108525670547)) (lf 16040452267) (lf 53332287332377) (lf 206716307046456)) (node (node (lf 981871590655615122) (lf 131952670539816) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558581) (lf 139103053717661) (lf 3178765)) (node (node (lf 93469629776035) (lf 136353669906516) (lf 93469629776035) (lf 93469629776035)) (lf 95507501207548606221221916) (lf 130857454854310) (lf 3522871))) (node (node (node (lf 1207006484530167824) (lf 3506553) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 102815948431523) (lf 8707854109071898132676) (lf 7584211051)) (node (node (lf 100615582834835) (lf 524305) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849705) (lf 1117012018828214424) (lf 1925339)) (node (node (lf 12684894365) (lf 102266795671606) (lf 12684894365) (lf 12684894365)) (lf 35737953443865) (lf 123710025195679) (lf 3162391)) (node (node (lf 125905692598437) (lf 128658162139236) (lf 125905692598437) (lf 125905692598437)) (lf 4362592315) (lf 132506789404841) (lf 3211601))) (node (node (node (lf 1433745) (lf 3506559) (lf 1433745) (lf 1433745)) (lf 7315267629) (lf 8265082710607389065360) (lf 1974385)) (node (node (lf 88520954929301) (lf 16107044881) (lf 88520954929301) (lf 88520954929301)) (lf 11363464594523139899412) (lf 53332555817045) (lf 16980484285)) (node (node (lf 6375858207) (lf 123157785346106) (lf 6375858207) (lf 6375858207)) (lf 1116994424628641944) (lf 123710025179345) (lf 3178789)) (node (lf 100617059360931) (lf 105015844126878) (lf 8855486620552901755048) (lf 3490139))) (node (node (node (lf 1450129) (lf 1884293) (lf 1450129) (lf 1450129)) (lf 3288719403) (lf 990910679573102740) (lf 141303419363537)) (node (node (lf 7969822186296669536392) (lf 15436283928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638307680279) (lf 105180088500219139439820828) (lf 141303956250849)) (node (node (lf 53330676293663) (lf 16912449600) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026805) (lf 1603340847951945764) (lf 3309867)) (node (lf 57727649128485) (lf 125908377215173) (lf 62129722712109) (lf 3457381)))) (node (node (node (node (lf 1368199) (lf 3539313) (lf 1368199) (lf 1368199)) (lf 6789194545579406164104) (lf 128657491869899) (lf 130307900350637)) (node (node (lf 117110136316053) (lf 16644104312) (lf 117110136316053) (lf 117110136316053)) (lf 8781505959783715651750) (lf 136904298930389) (lf 141303956185305)) (node (node (lf 6241361947) (lf 102266661453876) (lf 6241361947) (lf 6241361947)) (lf 35737953558569) (lf 9298167940976408625308) (lf 3293453)) (node (node (lf 55528894308389) (lf 15436824666) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021045) (lf 66528037642341) (lf 3522875))) (node (node (node (lf 1286277) (lf 3375485) (lf 1286277) (lf 1286277)) (lf 129205167022243) (lf 16040714443) (lf 1648379043718709294)) (node (node (lf 819738705199775878) (lf 14227767313) (lf 819738705199775878) (lf 819738705199775878)) (lf 1080961229026295952) (lf 190221820592219) (lf 2072701)) (node (node (lf 14832607389) (lf 119858981978166) (lf 14832607389) (lf 14832607389)) (lf 101717107974313) (lf 53332690051161) (lf 3408153)) (node (node (lf 8412490009117514285188) (lf 15705358442) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4362592303) (lf 136905372803301) (lf 3424597))) (node (node (node (lf 1695879) (lf 1187973) (lf 1695879) (lf 1695879)) (lf 90673421238059478307651620) (lf 1744981) (lf 62129856716849)) (node (node (lf 119309428007063) (lf 16912449553) (lf 119309428007063) (lf 119309428007063)) (lf 101716973625493) (lf 51133398294605) (lf 141304224522429)) (node (node (lf 12819112095) (lf 131953878499386) (lf 12819112095) (lf 12819112095)) (lf 34638710399003) (lf 123709890961569) (lf 3162407)) (node (lf 6715398561535624495238) (lf 35738356260897) (lf 1925227) (lf 3342685))) (node (node (node (lf 10403111059) (lf 16912523388) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 990910679573102740) (lf 141303419347121)) (node (node (lf 50031738724379) (lf 138548666662936) (lf 50031738724379) (lf 50031738724379)) (lf 11437260579666835849238) (lf 123709890977997) (lf 141303889133792)) (node (node (lf 53330676293657) (lf 15302459492) (lf 53330676293657) (lf 53330676293657)) (lf 33539064504365) (lf 130307766132933) (lf 3162419)) (node (lf 89464347826477860678582308) (lf 1026937276696404100) (lf 68726792478797) (lf 3309929))))) (node (node (node (node (node (lf 1335429) (lf 3342701) (lf 1335429) (lf 1335429)) (lf 97318121824421) (lf 128107668906181) (lf 68727060930637)) (node (node (lf 46732801187861) (lf 12214919222) (lf 46732801187861) (lf 46732801187861)) (lf 7449600047) (lf 6510288981) (lf 9445818464107209818288)) (node (node (lf 102815008792731) (lf 13423149096) (lf 102815008792731) (lf 102815008792731)) (lf 105015642742935) (lf 121510733455517) (lf 3449251)) (node (node (lf 123705863938201) (lf 16913072252) (lf 123705863938201) (lf 123705863938201)) (lf 35738221977645) (lf 129757943210148) (lf 3473717))) (node (node (node (lf 7379454313395251101828) (lf 3539315) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034107016) (lf 13758980293) (lf 139104396091565)) (node (node (lf 1237015) (lf 11275477032) (lf 1237015) (lf 1237015)) (lf 35737416605737) (lf 136904298930377) (lf 140754200363192)) (node (node (lf 6241361941) (lf 123157382692916) (lf 6241361941) (lf 6241361941)) (lf 66524279136281) (lf 6510338079) (lf 3260687)) (node (node (lf 95119098552483) (lf 125359358771296) (lf 95119098552483) (lf 95119098552483)) (lf 1135011022429913260) (lf 1621361844068098088) (lf 3375425))) (node (node (node (lf 1679533) (lf 3506557) (lf 1679533) (lf 1679533)) (lf 1053944579064422562) (lf 1513262256791060496) (lf 131407411994831)) (node (node (lf 18143619768329) (lf 15033573472) (lf 18143619768329) (lf 18143619768329)) (lf 1378133375436881971) (lf 14967087323) (lf 1711436585126035516)) (node (node (lf 4228128799) (lf 131953610063926) (lf 4228128799) (lf 4228128799)) (lf 136901614297241) (lf 53332555735073) (lf 3195163)) (node (node (lf 161631296618535) (lf 136355146301546) (lf 161631296618535) (lf 161631296618535)) (lf 4228309039) (lf 128108474212521) (lf 3408215))) (node (node (node (lf 1187857) (lf 12483338298) (lf 1187857) (lf 1187857)) (lf 11879686309) (lf 186922882998292) (lf 13577312605488510795824)) (node (node (lf 119307280490633) (lf 102264782405656) (lf 119307280490633) (lf 119307280490633)) (lf 103366241058964) (lf 53332555767885) (lf 25636356158)) (node (node (lf 12819095703) (lf 14630469696) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051482) (lf 9445746397716005191840) (lf 3408169)) (node (lf 26940786663461) (lf 11806208975238779568176) (lf 199018987479082) (lf 3473761)))) (node (node (node (node (lf 89070240841860) (lf 3342703) (lf 89070240841860) (lf 89070240841860)) (lf 101716705222823) (lf 972891882211803272) (lf 110016382146554406048989228)) (node (node (lf 99516071190675) (lf 14228185172) (lf 99516071190675) (lf 99516071190675)) (lf 16040468655) (lf 6510288921) (lf 2039929)) (node (node (lf 102815008776339) (lf 125355600674856) (lf 102815008776339) (lf 102815008776339)) (lf 855785096552431766) (lf 139103322218701) (lf 3383707)) (node (node (lf 11208532131) (lf 15436775508) (lf 11208532131) (lf 11208532131)) (lf 68723839311901) (lf 131407277777063) (lf 3408183))) (node (node (node (lf 368669) (lf 3424633) (lf 368669) (lf 368669)) (lf 1342104577880981547) (lf 14832738501) (lf 9298240007368015970476)) (node (node (lf 3691241495) (lf 12215001142) (lf 3691241495) (lf 3691241495)) (lf 91880723694654925561987088) (lf 1117015867454554312) (lf 2072811)) (node (node (lf 12684861595) (lf 131953475846196) (lf 12684861595) (lf 12684861595)) (lf 31339638497305) (lf 6376087583) (lf 3195157)) (node (node (lf 125905692565667) (lf 136354475212896) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 128108608659625) (lf 3522881))) (node (node (node (lf 385055) (lf 3408255) (lf 385055) (lf 385055)) (lf 7315234859) (lf 132506252353743) (lf 1080995317913600174)) (node (node (lf 84628054252200188107210772) (lf 1884305) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11363464596172608782372) (lf 14698504347) (lf 17249050845)) (node (node (lf 6375596059) (lf 13423296570) (lf 6375596059) (lf 6375596059)) (lf 136901614182553) (lf 12986944728738332016672) (lf 3178785)) (node (node (lf 100617059377319) (lf 138555109113976) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309471) (lf 136904835670185) (lf 3359067))) (node (node (node (lf 663569) (lf 14630821978) (lf 663569) (lf 663569)) (lf 15906218149) (lf 119311307415701) (lf 141303419363565)) (node (node (lf 6789122479188201341064) (lf 119856968712216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772796951) (lf 68725987057693) (lf 141304224751857)) (node (node (lf 1318945) (lf 15704342592) (lf 1318945) (lf 1318945)) (lf 12819341499) (lf 1876069) (lf 3522857)) (node (lf 57728185999399) (lf 11806208974138999439392) (lf 62129722712165) (lf 3375461)))) (node (node (node (node (lf 1613957) (lf 3457393) (lf 1613957) (lf 1613957)) (lf 101716705222821) (lf 8560262142083443753096) (lf 132507057873069)) (node (node (lf 117110136283283) (lf 1884295) (lf 117110136283283) (lf 117110136283283)) (lf 12819226791) (lf 66526426865689) (lf 206716306915384)) (node (node (lf 1286173) (lf 136350717116456) (lf 1286173) (lf 1286173)) (lf 31339772813353) (lf 8265136760400524181660) (lf 3195149)) (node (node (lf 1351717) (lf 138552693194836) (lf 1351717) (lf 1351717)) (lf 95509714816837451367415836) (lf 15571148966) (lf 3359035))) (node (node (node (lf 1286289) (lf 3539321) (lf 1286289) (lf 1286289)) (lf 129204227498147) (lf 14027448523) (lf 62129856929839)) (node (node (lf 100615985504407) (lf 1187904) (lf 100615985504407) (lf 100615985504407)) (lf 132503030833321) (lf 1117015867454455960) (lf 1925307)) (node (node (lf 14832378013) (lf 12214337590) (lf 14832378013) (lf 14832378013)) (lf 66524816023593) (lf 123160269275294) (lf 3227927)) (node (node (lf 125906229469349) (lf 131956697071716) (lf 125906229469349) (lf 125906229469349)) (lf 35738356211759) (lf 136904835915977) (lf 3342673))) (node (node (node (lf 1695889) (lf 3539327) (lf 1695889) (lf 1695889)) (lf 4094009381) (lf 8855378520966094717072) (lf 62129856946281)) (node (node (lf 101715094462613) (lf 16107315312) (lf 101715094462613) (lf 101715094462613)) (lf 11363464596172608667668) (lf 53332555817037) (lf 16980353213)) (node (node (lf 86441664369572614550798358) (lf 125356808634426) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1116994424494424216) (lf 141302345490649) (lf 3195173)) (node (lf 127005338427555) (lf 105015575691422) (lf 9150634525732254580904) (lf 3539291))) (node (node (node (lf 1712273) (lf 15704563818) (lf 1712273) (lf 1712273)) (lf 3288719399) (lf 120960776315028) (lf 141303419363505)) (node (node (lf 7969822190145161576584) (lf 128653061865496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11437260579666835947558) (lf 105181121531399715726917660) (lf 141304157634800)) (node (node (lf 35736342732825) (lf 14228717652) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026797) (lf 1603340847951945764) (lf 3457325)) (node (lf 57727112224777) (lf 125908377247941) (lf 68726792478821) (lf 3506533)))) (node (node (node (node (lf 145137145610249) (lf 3359091) (lf 145137145610249) (lf 145137145610249)) (lf 8560118009301034123428) (lf 1679437) (lf 139104396091621)) (node (node (lf 117110136348821) (lf 16912539772) (lf 117110136348821) (lf 117110136348821)) (lf 1450033) (lf 123709622493337) (lf 141303956185273)) (node (node (lf 2214830101) (lf 12080119860) (lf 2214830101) (lf 2214830101)) (lf 35737953558553) (lf 1826911) (lf 3326221)) (node (node (lf 55528894341157) (lf 128657491050586) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 62129454227497) (lf 3178813))) (node (node (node (lf 1417349) (lf 3391869) (lf 1417349) (lf 1417349)) (lf 837765199746654370) (lf 16040845519) (lf 132507192090855)) (node (node (lf 819742003734659206) (lf 14228267092) (lf 819742003734659206) (lf 819742003734659206)) (lf 1080961228892078224) (lf 1558297154291458074) (lf 68726792364093)) (node (node (lf 8117414157133615939732) (lf 123157516910646) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974297) (lf 53332690051153) (lf 3424537)) (node (node (lf 8412526037914533249156) (lf 16108011632) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4362592287) (lf 132506789388489) (lf 3473749))) (node (node (node (lf 1433759) (lf 10201636888) (lf 1433759) (lf 1433759)) (lf 11879686315) (lf 51133264076821) (lf 62129722695729)) (node (node (lf 88520954912905) (lf 16912621692) (lf 88520954912905) (lf 88520954912905)) (lf 103915996881045) (lf 68725718605909) (lf 1153060608667254972)) (node (node (lf 14966595743) (lf 136351925076026) (lf 14966595743) (lf 14966595743)) (lf 33539064487979) (lf 141302345474257) (lf 3211559)) (node (lf 8486285992611741450374) (lf 35738356228129) (lf 61030211084331) (lf 3318163))) (node (node (node (lf 84672462880915) (lf 1187975) (lf 84672462880915) (lf 84672462880915)) (lf 4228243499) (lf 778329) (lf 141303419314353)) (node (node (lf 50031738740763) (lf 98967321215016) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579116744491030) (lf 139103322218715) (lf 3219847)) (node (node (lf 87045020344130017658339344) (lf 1884360) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 33539064504349) (lf 130307766132901) (lf 3309875)) (node (lf 89464347790445215167578120) (lf 1026937276964839556) (lf 68726792478765) (lf 3359083))))) (node (node (node (node (node (lf 1204359) (lf 3162479) (lf 1204359) (lf 1204359)) (lf 101716168335525) (lf 119310502109321) (lf 68727060930605)) (node (node (lf 1243022086335823893) (lf 12483354682) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 11879702699) (lf 8120901717) (lf 9445818464106941382832)) (node (node (lf 120407194837147) (lf 116559507521576) (lf 120407194837147) (lf 120407194837147)) (lf 104465954168998) (lf 123709890928845) (lf 3482023)) (node (node (lf 725166411895472272) (lf 119860995244116) (lf 725166411895472272) (lf 725166411895472272)) (lf 35738221977629) (lf 1062977070777794724) (lf 3506485))) (node (node (node (lf 237585) (lf 3252619) (lf 237585) (lf 237585)) (lf 1400875) (lf 15906480331) (lf 139104127590605)) (node (node (lf 30238650343447) (lf 12080021521) (lf 30238650343447) (lf 30238650343447)) (lf 62125695672361) (lf 123709622395033) (lf 140754200232120)) (node (node (lf 6241624093) (lf 125356405981236) (lf 6241624093) (lf 6241624093)) (lf 35737953542185) (lf 6510338079) (lf 3293455)) (node (node (lf 99517145063587) (lf 15436873824) (lf 99517145063587) (lf 99517145063587)) (lf 1135011022429913244) (lf 132506789404901) (lf 3408193))) (node (node (node (lf 918828892453732484) (lf 3539325) (lf 918828892453732484) (lf 918828892453732484)) (lf 1417261) (lf 1513271052884082704) (lf 131407411994799)) (node (node (lf 18143619751945) (lf 15301640209) (lf 18143619751945) (lf 18143619751945)) (lf 1482805) (lf 14832853147) (lf 1711436585126035516)) (node (node (lf 6375612447) (lf 136351656640566) (lf 6375612447) (lf 6375612447)) (lf 101716973658265) (lf 12986944728738600517712) (lf 3244315)) (node (node (lf 161631833538599) (lf 138554169589866) (lf 161631833538599) (lf 161631833538599)) (lf 4228309023) (lf 136905372803273) (lf 3424599))) (node (node (node (lf 139273) (lf 1089600) (lf 139273) (lf 139273)) (lf 12685025453) (lf 186923151433748) (lf 13577312605488242360368)) (node (node (lf 119309428007061) (lf 10201071640) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163456660) (lf 68725987057749) (lf 210014103650366)) (node (node (lf 14966579351) (lf 15033172032) (lf 14966579351) (lf 14966579351)) (lf 11584834534455803985946) (lf 9445746397716005126304) (lf 3424553)) (node (lf 57727112241189) (lf 11806208975238779568160) (lf 16040960235) (lf 3490145)))) (node (node (node (node (lf 1122437) (lf 3375473) (lf 1122437) (lf 1122437)) (lf 128104984289447) (lf 1044949476249731208) (lf 132507057873125)) (node (node (lf 117108257235091) (lf 14630838362) (lf 117108257235091) (lf 117108257235091)) (lf 11745452199) (lf 8120901657) (lf 66527500640313)) (node (node (lf 120407194820755) (lf 15436415016) (lf 120407194820755) (lf 120407194820755)) (lf 104465886920854) (lf 139103322218653) (lf 3211529)) (node (node (lf 11476967587) (lf 128657088397396) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 15973810407) (lf 3424567))) (node (node (node (lf 630813) (lf 3449251) (lf 630813) (lf 630813)) (lf 1342130966160048171) (lf 15906480325) (lf 9298226494919463764140)) (node (node (lf 1252030385236410391) (lf 12482723857) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 91882494582086001678942224) (lf 1008925627771322520) (lf 2072795)) (node (node (lf 14832345243) (lf 136351522422836) (lf 14832345243) (lf 14832345243)) (lf 66524279119913) (lf 778271) (lf 3227925)) (node (node (lf 125906229436579) (lf 138553498501216) (lf 125906229436579) (lf 125906229436579)) (lf 35738356244535) (lf 136905372803303) (lf 3547567))) (node (node (node (lf 148437157003280) (lf 3441023) (lf 148437157003280) (lf 148437157003280)) (lf 3288703013) (lf 132506252353741) (lf 1080995317645164718)) (node (node (lf 84628054252200188107210760) (lf 15704342545) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11363464596172608782356) (lf 999920078253801626) (lf 17249050813)) (node (node (lf 4228112407) (lf 116560715481146) (lf 4228112407) (lf 4228112407)) (lf 833265998702641304) (lf 12986944727638820388896) (lf 3211553)) (node (lf 127005338443943) (lf 105015844192430) (lf 9150666052579048063176) (lf 3391835))) (node (node (node (lf 1187977) (lf 15033475168) (lf 1187977) (lf 1187977)) (lf 15906349229) (lf 121510330671253) (lf 132507192107217)) (node (node (lf 7969714099905612644488) (lf 123155503644696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638441930775) (lf 68725718556749) (lf 141304224751841)) (node (node (lf 35736342749209) (lf 16107044928) (lf 35736342749209) (lf 35736342749209)) (lf 855787295844155546) (lf 59930430971941) (lf 3162411)) (node (lf 31339370061861) (lf 117111747322053) (lf 68727060930667) (lf 3391845)))) (node (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (lf 128104984289445) (lf 119860593524939) (lf 139104127639781)) (node (node (lf 99516339658901) (lf 15704580202) (lf 99516339658901) (lf 99516339658901)) (lf 16040452263) (lf 66526963769369) (lf 1693419987324829752)) (node (node (lf 2214830107) (lf 138549740404776) (lf 2214830107) (lf 2214830107)) (lf 31339772813337) (lf 9298167940976811278492) (lf 3244301)) (node (node (lf 29140078370853) (lf 123159932829786) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 15973802150) (lf 3391803))) (node (node (node (lf 1417361) (lf 3187075) (lf 1417361) (lf 1417361)) (lf 102816082649251) (lf 14966989007) (lf 7584210991)) (node (node (lf 100615985488019) (lf 1638417) (lf 100615985488019) (lf 100615985488019)) (lf 797232803100295312) (lf 1794139) (lf 1794235)) (node (node (lf 12684861589) (lf 13423263798) (lf 12684861589) (lf 12684861589)) (lf 66524816023577) (lf 122610177917086) (lf 3277079)) (node (node (lf 125906229502117) (lf 136354743648356) (lf 125906229502117) (lf 125906229502117)) (lf 35738356211743) (lf 136904835915945) (lf 3375445))) (node (node (node (lf 1302663) (lf 1106053) (lf 1302663) (lf 1302663)) (lf 7315234853) (lf 8855446076609906966672) (lf 62129856946257)) (node (node (lf 119307280507029) (lf 16643981329) (lf 119307280507029) (lf 119307280507029)) (lf 103916265447589) (lf 68725987057755) (lf 141304224653533)) (node (node (lf 10805829787) (lf 15436562490) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 141302345490641) (lf 3227941)) (node (lf 127005875298467) (lf 35738356260921) (lf 9150666052579047833768) (lf 3178845))) (node (node (node (lf 10134659219) (lf 16107217008) (lf 10134659219) (lf 10134659219)) (lf 4228259887) (lf 118761551593620) (lf 141303419347177)) (node (node (lf 7969822190145161560200) (lf 131951596797976) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11437260579666835947542) (lf 105181121517887267174711324) (lf 141304157634784)) (node (node (lf 53328528777241) (lf 14631370842) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026781) (lf 195720049893412) (lf 3178801)) (node (lf 57727649128457) (lf 954875284611965060) (lf 59930565189709) (lf 3539301)))) (node (node (node (node (lf 110512261243017) (lf 3391859) (lf 110512261243017) (lf 110512261243017)) (lf 8560081976655523119240) (lf 6241787981) (lf 132507057823949)) (node (node (lf 6641530511650192507012) (lf 10200743953) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737416622121) (lf 136903762026697) (lf 141303956054201)) (node (node (lf 4093911069) (lf 13423247412) (lf 4093911069) (lf 4093911069)) (lf 66524816023607) (lf 6510338139) (lf 3162383)) (node (node (lf 1315079681447624741) (lf 131956025983066) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 139100905971885) (lf 66527500738601) (lf 3277117))) (node (node (node (lf 1679493) (lf 3416479) (lf 1679493) (lf 1679493)) (lf 1053937981860438178) (lf 1071978771065200842) (lf 132507192090799)) (node (node (lf 1253401) (lf 14630469649) (lf 1253401) (lf 1253401)) (lf 3691421747) (lf 1558297154291458074) (lf 208915598770268)) (node (node (lf 1302559) (lf 125356540198966) (lf 1302559) (lf 1302559)) (lf 136901614297269) (lf 53332690051105) (lf 3490073)) (node (node (lf 8412526040113556504708) (lf 16644882552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228341815) (lf 132506789388457) (lf 3490133))) (node (node (node (lf 1695903) (lf 11275378728) (lf 1695903) (lf 1695903)) (lf 11611234469) (lf 186923151458389) (lf 13577312605488510992464)) (node (node (lf 101715631349909) (lf 92369177608216) (lf 101715631349909) (lf 101715631349909)) (lf 103366442524836) (lf 51133398294557) (lf 7449862207)) (node (node (lf 10671579287) (lf 138550948364346) (lf 10671579287) (lf 10671579287)) (lf 34638576115755) (lf 141302345474209) (lf 3227943)) (node (lf 8486322021408760414342) (lf 35738222010401) (lf 199018987487339) (lf 3375457))) (node (node (node (lf 1220629) (lf 10201653272) (lf 1220629) (lf 1220629)) (lf 7449468971) (lf 6376071191) (lf 9445818464107210014928)) (node (node (lf 1270046982769180699) (lf 100066832859176) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 105015777091751) (lf 123709890977949) (lf 3285391)) (node (node (lf 87046200935750735069642768) (lf 15705112682) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570860085) (lf 128108474179749) (lf 3375413)) (node (lf 89464347826474012186542088) (lf 8412670172896167501956) (lf 68727060930661) (lf 3391851))))) (node (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (lf 92919941079177) (lf 128106595131529) (lf 68726792429645)) (node (node (lf 1243039678521868309) (lf 1105984) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 11879702695) (lf 5973385241) (lf 9445818463007429755056)) (node (node (lf 102814874558611) (lf 119858042454056) (lf 102814874558611) (lf 102814874558611)) (lf 104465954168982) (lf 139103322218709) (lf 3514795)) (node (node (lf 1008894837821505680) (lf 123159530176596) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 68723839311925) (lf 127558718357668) (lf 3522869))) (node (node (node (lf 368657) (lf 3375481) (lf 368657) (lf 368657)) (lf 58827831877675) (lf 14027432133) (lf 139104127590573)) (node (node (lf 2080579607) (lf 12080783412) (lf 2080579607) (lf 2080579607)) (lf 62126769446957) (lf 136904298930329) (lf 136904768684216)) (node (node (lf 10805813403) (lf 15436513332) (lf 10805813403) (lf 10805813403)) (lf 35737953542169) (lf 778331) (lf 3326223)) (node (node (lf 125905424130211) (lf 128657893703776) (lf 125905424130211) (lf 125905424130211)) (lf 1135011022429847708) (lf 136904835916005) (lf 3440961))) (node (node (node (lf 253969) (lf 3359103) (lf 253969) (lf 253969)) (lf 3288703019) (lf 123709085573321) (lf 1080995317913796814)) (node (node (lf 48930482233365) (lf 15302008932) (lf 48930482233365) (lf 48930482233365)) (lf 33538661834789) (lf 14967070923) (lf 1711436585126035516)) (node (node (lf 2080595991) (lf 138550679928886) (lf 2080595991) (lf 2080595991)) (lf 136901614280873) (lf 12986944728738600517664) (lf 3277083)) (node (node (lf 100616656707747) (lf 136355548954736) (lf 100616656707747) (lf 100616656707747)) (lf 96111964126363120197550110) (lf 136905372803241) (lf 3490135))) (node (node (node (lf 270353) (lf 1638533) (lf 270353) (lf 270353)) (lf 15906250925) (lf 121510599237829) (lf 13577312604388730732592)) (node (node (lf 101715631349897) (lf 13423018008) (lf 101715631349897) (lf 101715631349897)) (lf 1499191) (lf 53332555767837) (lf 210014103650366)) (node (node (lf 14966841503) (lf 15301640256) (lf 14966841503) (lf 14966841503)) (lf 11584825526706189451290) (lf 9445746397715736690848) (lf 3457321)) (node (lf 26940786663433) (lf 11806208975238779502624) (lf 1071986469458493610) (lf 3514795)))) (node (node (node (node (lf 1220741) (lf 3408241) (lf 1220741) (lf 1220741)) (lf 101716168335497) (lf 1044953874296242312) (lf 139104396091627)) (node (node (lf 99516339626131) (lf 15033491552) (lf 99516339626131) (lf 99516339626131)) (lf 12819226795) (lf 66526963769429) (lf 206716307046488)) (node (node (lf 837756402579759250) (lf 128654135607336) (lf 837756402579759250) (lf 837756402579759250)) (lf 1515577) (lf 139103053717709) (lf 3227913)) (node (node (lf 11476983971) (lf 131955623329876) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 130857454854310) (lf 3506487))) (node (node (node (lf 630829) (lf 3473785) (lf 630829) (lf 630829)) (lf 96218878664867) (lf 15906611405) (lf 1957999)) (node (node (lf 87421443301523) (lf 12483436602) (lf 87421443301523) (lf 87421443301523)) (lf 91882494649641645491191824) (lf 1117015867454554264) (lf 2072763)) (node (node (lf 10805813397) (lf 138550545711156) (lf 10805813397) (lf 10805813397)) (lf 66524279119897) (lf 123710025195727) (lf 3277077)) (node (node (lf 99517413531813) (lf 15436906596) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244511) (lf 132506789404873) (lf 3178833))) (node (node (node (lf 1302673) (lf 3473791) (lf 1302673) (lf 1302673)) (lf 4094042157) (lf 132506252353737) (lf 1076488969238724782)) (node (node (lf 84628054252200188107194376) (lf 15704662122) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 11363446580124630417428) (lf 1810525) (lf 16980484317)) (node (node (lf 6375596055) (lf 119859250413626) (lf 6375596055) (lf 6375596055)) (lf 1116994424628740264) (lf 141302345490653) (lf 3277089)) (node (lf 127005875314855) (lf 105015844192414) (lf 9150666052579048063144) (lf 3440987))) (node (node (node (lf 1319057) (lf 15301910628) (lf 1319057) (lf 1319057)) (lf 8707709976289488486564) (lf 120960776315076) (lf 141303419363561)) (node (node (lf 7969822190145161576596) (lf 125354526933016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638307680295) (lf 68725718556701) (lf 141304224686305)) (node (node (lf 53328528793625) (lf 16643981376) (lf 53328528793625) (lf 53328528793625)) (lf 1548349) (lf 195720318353509) (lf 3195179)) (node (lf 26940786647049) (lf 125907840344261) (lf 62129722712141) (lf 3424613)))) (node (node (node (node (lf 1237127) (lf 3506545) (lf 1237127) (lf 1237127)) (lf 128105521160357) (lf 128656686547147) (lf 130307900350669)) (node (node (lf 117108525703317) (lf 16107233392) (lf 117108525703317) (lf 117108525703317)) (lf 16040583343) (lf 123709622493385) (lf 1693419987324829752)) (node (node (lf 1946378261) (lf 100067638165556) (lf 1946378261) (lf 1946378261)) (lf 66524279136309) (lf 9298154428528259072156) (lf 3260685)) (node (node (lf 55528357437477) (lf 125358956118106) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665309) (lf 1908841) (lf 3440955))) (node (node (node (lf 1679505) (lf 3219847) (lf 1679505) (lf 1679505)) (lf 129204361715875) (lf 16040730831) (lf 7449960495)) (node (node (lf 711652314142883974) (lf 1638545) (lf 711652314142883974) (lf 711652314142883974)) (lf 1080961229026328720) (lf 52233044189211) (lf 138554170359994)) (node (node (lf 14832345237) (lf 116560447045686) (lf 14832345237) (lf 14832345237)) (lf 66524279021593) (lf 1843297) (lf 3375385)) (node (node (lf 6641602578041397330052) (lf 138553766936676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4362592311) (lf 128108608430249) (lf 3391829))) (node (node (node (lf 1433735) (lf 1089553) (lf 1433735) (lf 1433735)) (lf 7315365933) (lf 8855446076609772716176) (lf 62129856913457)) (node (node (lf 119307817394327) (lf 16644186232) (lf 119307817394327) (lf 119307817394327)) (lf 103916265447573) (lf 53332555816989) (lf 141304224653501)) (node (node (lf 10805829783) (lf 128655343566906) (lf 10805829783) (lf 10805829783)) (lf 34638710399019) (lf 141302345474265) (lf 3309861)) (node (lf 127005875364007) (lf 35738356260913) (lf 9150666052578913616040) (lf 3277149))) (node (node (node (lf 10403094675) (lf 16644087928) (lf 10403094675) (lf 10403094675)) (lf 7449485359) (lf 120960574849172) (lf 141303419347153)) (node (node (lf 1269787) (lf 136349643374616) (lf 1269787) (lf 1269787)) (lf 11437233557518980268054) (lf 123709890978005) (lf 141304157569248)) (node (node (lf 53330676293661) (lf 15034024032) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311931) (lf 195720318328868) (lf 3309873)) (node (lf 89462576903014139050622984) (lf 1026932878649892996) (lf 59930565189677) (lf 3178857)))) (node (node (node (node (lf 6198790635083801870468) (lf 3424627) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118005452542083208) (lf 7315529805) (lf 132507057823917)) (node (node (lf 7822122132367603810436) (lf 10201735192) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 62125695688745) (lf 119311307448473) (lf 136904835801273)) (node (node (lf 6241394717) (lf 116560312827956) (lf 6241394717) (lf 6241394717)) (lf 31339772715033) (lf 6510338139) (lf 3211535)) (node (node (lf 1315106069726691365) (lf 136354072559706) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 139100905971869) (lf 66528037642281) (lf 3277119))) (node (node (node (lf 1417373) (lf 3441021) (lf 1417373) (lf 1417373)) (lf 1053944579064430763) (lf 1712209) (lf 132507192058063)) (node (node (lf 18143619768341) (lf 14630920282) (lf 18143619768341) (lf 18143619768341)) (lf 3959857203) (lf 190221686366234) (lf 208915598770236)) (node (node (lf 2214846491) (lf 15436529718) (lf 2214846491) (lf 2214846491)) (lf 101717107875993) (lf 53332690018337) (lf 3522841)) (node (node (lf 1368103) (lf 16913318012) (lf 1368103) (lf 1368103)) (lf 4228341807) (lf 136904835899593) (lf 3539285))) (node (node (node (lf 1695919) (lf 12080685108) (lf 1695919) (lf 1695919)) (lf 12684992683) (lf 1531274456747122708) (lf 13577312605488510992432)) (node (node (lf 119307817394325) (lf 98966247473176) (lf 119307817394325) (lf 119307817394325)) (lf 103366442524820) (lf 68725718605901) (lf 25636487262)) (node (node (lf 12819095707) (lf 1638464) (lf 12819095707) (lf 12819095707)) (lf 34638576115739) (lf 9445746397716005191888) (lf 3309863)) (node (lf 8486322024707295297670) (lf 35738221944865) (lf 1630363545496281130) (lf 3408225))) (node (node (node (lf 29139004497941) (lf 11275395112) (lf 29139004497941) (lf 29139004497941)) (lf 4228243495) (lf 188022797303830) (lf 9445818464107210014896)) (node (node (lf 1270064574955225115) (lf 102265856147496) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 105015777091735) (lf 121510733455565) (lf 3350935)) (node (node (lf 123705863954589) (lf 16107765872) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860077) (lf 130307497435301) (lf 3391797)) (node (lf 89464347826477860678582280) (lf 119311039013061) (lf 62129722662989) (lf 3457387))))))
set_option maxRecDepth 524288 in
private def p2474025 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x107401887170dfa1e743eb839309ea0d642604b89890222dc24b88c31707148423f4b81969e228c0cc88a703260b745bc8b7111ae2d3c45184810b3a064c0cc88a71706227c5c08b87964a230a5c0c19316ee2e025c2c6ad0a692e0e04c82e096f32d3c4518199114e1edc0c9848111762de446781930f6e1fb45a788a30332229c5b888d70b3a20745c18b3311b62dac25888c300e601c4029805116ce15bc46985e90dde2c6c34185af0c9d2e0e45d8193090214dc257845d0902139446d8b7916d7039419d82e316d622aa5c0c36f16fa22ca5bfc5f50add2df619b81790d2e20ac41887030e0e1e9c39e83eb03de033a5b8cb4f11460664453883b103a1edc0c98b7109022de45ba4b7b8b5a1bac35147898f12212439b4b7988c62dde03e82e0963701cc03885e90bd62c6a5b8c33d11562dc45bac8bb16e7127445b4b71919e1204231807d05c60dbc5b488af07322dbe46d8b6d8be61afa5b5c399115e2da61608688969f064c038806d11962d3c46b85b504460d1c1a588a7113e1edc24088b7093a2cbc45d4b4f91961fb40c988cf00e201b45a7821d037e073c11188cf0ad61fb45a78b6711a60c3c455848100e601c401b80350d26209c3858789108e22cc1db82f30dc20b0431788af0d021abc3164b678bd616642b74b4f8b2e16c45a74b6582e601fc0654b6382f20faa505ca0b00992d86129824d07d52d7e05482f696bb0af417a4b5b82e20ed41f44b59868e088a5abc37107c92d5619482bf06e20b2a5a9c5210dbd2d46268845c969f234c5a6c5eb0add2d2e0e7830c96931a545a3c827168b1c2c40d868896871c440184b418b5e22da576caed104d2cfe1948b3b162d2cf64148692967729bc34949f593ea20aa59cc221039e22aa59bc08108c12cd619786928ff71a4c413870b0ff6289a599c5f30add2cc641487010f6e2cbe0408462965b2c2446b4b2b90522ca638087b708c52c9e45d8b25892e22da591c89f1643129445b4b1f8be61af258ec45d0f6e1c04414868e96332c644184b1b8d0e234a58cca5b08c12c5e1c386c0962b02041664b138bda2c4635e8b0f907e2c3638187b908b92c2e28c8b09894622da583c04d0c721c943ed8808960b0ec437243a588460fea1d1c3a5007e0e8a581c18b06020b82580c1cf04412bfe21484270b012bf632081d30b1d2bee21583f495f310ac1fd4af792fe240c2cd897895eb19043424af3806a00dc039862d0d0d2bc62c3886e95df1ab428f899e95db1c2c3fd85dc8f0f12942b347278f0e1c9c3484aeb86521a4a574ca230d1d2b9e4268a8d0d1d2b960df859495c7141c570c3f108f12b7e0df82f295bb0ef45564adb876e1b8256cc1bf0b1d2b5e1a486a495ab0d243514ad38d7a2b465278838959f1c2c4238aac959b1484565c3b70dc51f1641687c48f3f21243e043c7809a0f1c39188070f3d2b260d985bd0c1a160a398c731106a1d2a563c37706c51c9e38488328dff013437f8726958b1b9c1f486590a952b0e1d58a7895831edc41e87de957f0cf43534abd8c3a01123b5c7090ed52aee30686808ecb20b43b24ab9949e1faa55bcab30d812ad61f88580952f188454b4ab393e61e02558c9f30f712abe0e7858e955b14843714aab95321d8a554ca4f0fb92a9e1498060954b1ee42a68aa38e061f82506ca0d108d2a862d686a0953f0cf43524a9d8f4a2a6e41e877e953320f43f64a978c46011254ac7e70e792a4e1f8858695230fb42374a8f8f1221243d14a8d8e0620aa545c7750e8320d43a04a89905620b43d34a878b96294a542c16707a52a0e02680ff0e3e1d0e41b8742950329443714a7f8e16211c3714a7d85b6162253dc3f3008929e619e830694ef0ddc36047678e0a1d9a53ac6890efa212440d4a738c4e0112538c6c114df20a4536c83d107529ae527877c94d3281c3be4a678a3e1b8a524ca490ecd2996317858e94c71c243c34a6194a21a4a52fc829107a1dfc1674a5d86720c2252dc7070f7929663de8a578fce1e1252ac83d0f6d294e1a386a694a3209c527c849108d2936415882d1021292e26a86c0949320544174a47904a1d72522c3610f271c2c3c94a4387e2104a520c5a70d4128fe24e86a0947b1f14416884c947716a42c94a2194421dfa51cc33d061128de37886a0946b0afc1be82ca94670af4423884d0e161c0c3be87a30f1a0b341f280bf05e928c6138822a945f161c2c1842d0c3e0112516c5870b0610b41fa4a2b8bd6177a514c5b50b25289e2f985dc944b21243fd4a238fda288641e8828943f23b40408922943b01f42304a1b899e117250cc7050fe1285e05482f4942b28343e04a138d2228464148a0f8e021edc22e4a0d8e161ed2505c71f0df700c437d8712941307244d24a0790921e22502c5990ae1280e4148a018e021fb42b749ff8e3a20d43d749fd877a1b824fdc5fd13f30e1c35f49f78e3e01324fac6bd13e71c0c41f49f1839e164a4f7c5990d2127b61f8897693d7026423a49e9939a1a4a4f3c9690d26279618e893e93c706cc2c349d793ae27524eec3291265275e4eb89dd0366278649989df866623f24eec9d706420c740d9890093b712044e6846f07e22766244897693af0c3c16e89d593a624cc194891693a70c5c18e891a93a326f44d785991375273e24489a2939b27342428489130d27364c884831355) (q (ReplayFast.packedGroup 6 0x2f6e03980710dd616b43424bd98c5e1b7a5dbc491176d2f5e04082ce97ab0edc56582f317a721343c6c82d0f192f464288bcf94b6117258cc49301022c6434a4bcd80fa11925e5c493066a1a4a5e2cbc50d252f263e387e70f1d2f1e3e1883d10392de645188ab16f208825e2c48314212f0e50886929783014c02784c30a692efe037806d061e0cd4079889e977b1a3c34985970e030cdc451870111952a8e19a81790d26151c551882a97770dbc3604bb98b7e22da3e0cb8b0d411c2e3e0870b0fba151a5dbc1790a8d21ee037806d009e21ec05b80bb067603d25dac79f104d2cf623087b7967a1eda5d9c7c10e161ed422e4bb1815211fa5d7c411116d2eb63da80a90e161f0423f47bb8f760b325d5c2a90cbd2e9e31786809747230c5cec4e50d792dd62e288b68e0b120422e43e183de233c45b84a311862dd438285c511a617ac2b887eb0e16211c1f04b758b2e1c12595c07100da1fc61a08b008f771e7c3be4705916e128c461849d11761204467852116361c14469877f8c621b7a382c8b703de233c3bf8b2b0f761c143f885769657120424e846311752c6e423870b15d31ed423149f3839e0d04184477f8be62c6c37588da88d311a444f8b5f11ae11a444f8b8700fa03942b5848100e201b443d803510b21dfc2cb859d13e6228c110818b037a022c005477f91761c1e595868e88d307bc240877f08d2236c3838ae911ad2dc61a386a295d307bc58488c315d21af459cc83f0e071c0c3f7857695d313945ba481b82de152a383c8db006e00d42b5862d119e1c1c3fdcae90ae11c1e03980710b2e16642ce88d31146232c340862f0ff61c06038806d061e0c8c59c46fd944615c2334cb7311ad11a624081ef00fa1dfc3808ba30dfa11a446186ad117e147c38386af115e2e7445d86db16e21fac385881b10f621643448b69057e22ac453809300162e9c33488cb175307542ca4ba780e601c402980510d0a193c5d2c1d50b251c1e01b80330e0d11a623486ad117d11a6039806f00a6013c25a8ba508d214d42b24ba5896a01f42b5848100e601bc0368053009e00dc42c88bb07f622dc29a8565099e11843dd87050fe215c42cb840c97471c0437e807d0ad6120401b80350c521b6c35684cf08d222fc45d84610f6a2e8638587cb0a4e12e2380c8cf0efe01f40f786af0d5a22bc45f870111861bb437788d711a622cc2cc863107622e7e2b88ab90dc11c06240851f0e02234c3188b9d11761b7c423870b0fd62dcc50288d6973b13445cdc46117331ed439ec70b0f9612e2383c4690a251c0637588d711660cd40bc8693104e20a4418870b0e021c1c42387ed0e7a1b8c565857101960eac455859d0146232c5a588a296e307bc2bb477f8902233c2f985eb11b6234c3bf86eb0dde235c45988c3066a1a4c413870b108e2dae35786ad115e22fc579c3b114cd1dfe37e85e9119e17cc46d85eb11a602f4039807100a6014458d86830db6193c23485af0b5a12c237ec8cf09020dbc37e88d716e217a42f985eb11b6234c3bf82db05ae0e644f988af11662bcc413882b0e161c0c42387a7066a01cc03883b10dc20f9431781790d061bbc461477f8dfa235c1b780bd00fa07bc2b58481006a00cc42c88a7013a0cbc00482d3037a1dfc380882916d52dc637e88d706de01f40f7848116e2229c1978b9385a62e3e3bf8b3d8e022cf25b8c2db05ae27cc2b887ed0e0220a4579c8b3066a1a524f9c07100da165c2ce822311451eae1f287098e121eaa37ecb8b0ad601cc036803710b222dc24e83fb08190f865cb88d283df233c2b5848100e601c401b803503261bf438087390f4a212c5b888d7116627cc5c788a30332229c1f082e105ba01f41b783990c5a2d7c44f833115e6028c05488ab060e0eac0f781790dc2230c317863111a61bc434143e183262e3c4518199114e0f8444f8b5f895222da1f0c8b311462d7c03e8051009e0cc457980a3015222ac1e8830683df0cc406781ef07c12d7e0c982e093e722cc5b888d70dfa1c043c5830f16be229c19e83491156227c4f988af075a2e4a4f9cb7111ae1bf4380878b11662d7c4538349113e0cf4455834711461a7c34e830f0e72064c0548af300fa27cc1714af38902032c0bc88b70946230a4f9c8cf163615ac038836f0732236c57988d30b3615bc4f98b6c96bf1a7c187819300e201b40cc88a306820d2c10e88ab113e06fc15e8b5e972f18c45a94b958b6622da5c9c0a917230b0417a4b8f80e201b411185b5119527ce4f987ee971b0cf416e4b8b916e2e262d988ca970301c4036834104452dc624086fd0e0220a45b84b7d8b2e1a3a5bcc1cf11952dc60c98b6b80e201b45a788a30d1e165c111830f0d252d3e2ce868e8dfb22cc467881d10762d3c4518b7111ae2de45c086fd16d6227c0cc88a706de12042ce830f0d2a20ac38187a716da236c1cc88af16fa2dbe1d883e496d70dbc0cc88a716de064c5b546fd96f21bf444f8b87893e22da37ecb4f11460664453819305c62dc446b8481169e228c2ce8b81061e1a5441887070e7a2de403e88b30dfa033c5bec179170d1bf65a788a303322e044678b7111ae2de4240859d061e1a54413870b0f8201f45c488b310561c0c3f087a7032e1fb43e681ef018622dc24b88c316fa0fa437e8b3311b51bf622c80630d7214842a3854b024a) (ReplayFast.packedGroup 6 0x1bc0c341dd803207720efc01903bd076e00c81da87f7004c1fd43f780260fda1fec01307f906e600881b8837700440dd41b7802206da66cc423082d0e9600983a499af17043534cd595b20be2669c48d176133460ce8570999f096c15b4ccd8c2e160a665c179064e0f92664c0430751331e00e80f2998b149c3714cc3908e1b82660c3ab155932fe33f84370d0d32f65308aac99770bcc5e986e0997314843734cb7803a1042554caa90a951ffe40a87fe996b184c3494cb3840e1032658c3c30dc132be5468692995b2ec44744cab803a03d2654c1bf0b25329e5308b5299370b2c3c0c82d0f01299629389848ffb20f43fe471f837e2992389cc9f009a1c7c41b8713193617ec2fc8030994b0fbc2c24613907620a2308c6110c260112651c1230d813286130823c993f13ac64ec38f0d81326e35f86bd071e0e34274803099330a0c14082f2992f0f1464ac5250dc5324e03f838f05991f6e09182cc8e3300c43ed8718992317b435f4c8f89aa2612646c77f19172b446094c8989aa304a643c07d05991d76412875d038532162e586a2990717ac4c64c818e961c7641a871d009906f60c681bc8e4b1f6c392804c98ff10fc2084c7d89aa1af263dc0a911d131e63478c7790521fb641e87ed0ae931d6321858c98e728f45d84c7195a21afa41dc83d10761afa637c4a90d4d31b6317858c93ff27fc0264c338a3e30ca635c5c10d4531a61b786be98cf197c35f8a6d101d31961f7858098c717a43334abd8c3e2af2630c1cf0609317e2cd8baa98bb0b041de836298b727f43708c59876224ca314c1d506190f3e020803f0c510f361e7805b0799315e41f87e109d61b0408e854698ab0f14629c52d0dc5314648489a912a2313e15483b107c53136065817912ed312e1b686b3052208f2624c5110a1e0112285c50b0a1a0112623c16707a13116241845c98870b8416e8135013d31064ab837712d528b651680130b0d30fe2e38b70903b20743444c3d834e160a553c019154d308e007801308e92f1e15f82bd12612da65b48bc717612fd64cf849d12e92f76007801308ed20ae2428b1c8e23232c5ee88db1616235c463840b099e1c4446184f71176121458e85970b32234c61c8b108e232f7446d8b0b11ae231c03184cf0a6e12242908bf50d1e20a4415883d105a20ec3f0884d0d821af42a38b53155a047412b85fd0be6181c14180310c721c44402c83510092fd646d88d70b2e166446986f517e92f7658588d7118e102c26784fb0a02230c4e688bb1846165c2cc88d317ba30ee317852117a21b7a611cb0b11ae102c27d8501117627342678b1c8e6b01340568723100e1cd2610c2bf05952e5615e8a1696f30aa43334b0b9616232a55dc07300e218ec55d4a43893a290a5b9c4a308211ee641687b896172e545d78b79006600dc5b98b0a8fdf20b43f74b798d5a102a39dc82d0e751e461db82bd162e0c4433446cb8d62233a334c83f0f1a0bd228bc09305bd144e3d6879088172f04039806f006600dc26788bf0cd2102c45d85130a2e159c3778c2311a6235c5bc88b28817308446388bf099e102c28388c30d96235c61d88d30b32122428f8c1b0d1d30ee4658b4118752ebe0398bae986f01cc036841098671a3c614ca510dbd21ee61486e28f83204c3d446cb8d9619a43e046cb8d96102e6108669117e2f04039806f006600dc26785150ace102c61988d6881730844638669006600dc28a8bc100e601bc2b38c3710f6234c2cc88db099e17f435e883f105a20ac187806d0d1e123445b889f081603d243dc6f1116621ec46b4c37986e165c61dc0730cd22ebe0368bae987301cc03885e90be61a0431d88ce986f2f04039866900de00cc01b85150ace22fc61084cf1866235c61acc270d2130ce46d88c70de2234c2fe852718632ffc35e4c2f8392163a616ca6f0d2121ee194887a948716fc5214c2b9832212a614ca510d212de6038806d090a309c34786930b2e167c187831d16f1309e2938c1a984b16a44654a4380e601b45214813902a204a611c6ed0acd3086334807300da232c5d785a9116d21ee43d88a6983f1bbc2b34b2d8c3601cc03886eb0b721a1a52bc1b30b56161a3dec7bd14ae0b32591c3b10dc119a63348b2316593076054831b17620edc5e482f4964719a42678c1d11762c8c2408bc28e431c840264c1d964a19a260bc9f50d1d2e1e2d2858096472c8c5bec335116519a645f8033006e144c5c3866908ce133c461868b113e12042598b7d105a1f8460b4b7d80e601b44158b7d0819305e28f8c16983720a460cc83d0f9a12e260bc54702f222ca60acaa90a8d1f963f387e4982717b435e4c1189121a4a607c5eb0ae1303605480ca981701bc036834909422fe25c5c07300da2e2c45b849d082130260c985708e1705e43858bb0980f17a42c14bbf86fa1b0243dc31d066a2efc455889f0162026443d4c05814611fa601c48911853006538869297ff1cf441c4bf580e601c45fa4bfd93de17f44fa4bfb8d8206644228a630595211e423884910192fe604c80f497ef2b443604bf58d0e1a142f4862f17e71af45f8cad10dbd2fbe2a386c117db29b43ef440b88da102a5f5c2bd05952fa61a882e097cf0f642a34aa3892a2a8a5f2c34f01320d425f1c1990ae92f86247868e97bf18ec4654bdd80e601c434286d50d01))) (q (q (ReplayFast.packedGroup 6 0x34e42408d3f130635844df4d3f890234fc48e8d61124d35ce1608d1e9a7f120415f8d3f09161f1c42586e318b20ec46b7c6a50686239269fc2bf0d56269c3e3884b0efe26a455089a49a7334e46b78d3e9ae30afc6b44d6f9ade249c6b1891c84b3065c1b982a3044e09626b7c3ab1aa135b62508d6b86861a9269fcd3f11f622946a28aad109a214442987c50e461f94384847f0582028c48b8307061e222448d80a702f2152c1f283e906e60a7438e8547083a04945a14d6781460c1a69fc2bf1a7e359c6a84d699a3e2ab26b3c199057e11645a287490fba1df43b9877910f211fc1acc14d1abe0efc026871d0e5e1d3c6b384bb0a8e03e41ac4d67857e135c2698b4306f20b44610832b010d35962108b4286b30d640bd832b1841358e24e8d618b661a826afc06b00ce152a69cc9091a72248a6aec49d12ed356e1a184a90d4922fe45f8005000e1e826acc32d1a51355e68e8828979f2f3c3a44d1d8f5a34726aacd1f0dc5354e2688bd09aa31b8c698c2bf1a3d2c366898d3112a225344a784d10906283c5864d4f9a4203f2586c94d12a2120c4a784d1115a1f0c3ef884b08fe151c37186df02820a0c02687471a9e12ec58687ce9a9f050408a80fc9a9b2e6422e42598bee09626a5c3430d4534c66898d311a93247c491892109a2120c507884b1a8f1b8c6a2c3b1123534c66898d311312241453589609a630afc6898d311a831f1c6a04d43877e1cd26a0c84b0dc634de1d889669a630afc6898d311a6e34fe3e3884b0dc634f61d889009a77347c6744d379a2634dc69cca6b12c934de2688d348e63050407c817b0e6202b269ac2bf1a671c8c3e784b89a63344c4838d2f94d6258a696c659088934ae271845c9a532d1c3494d27930e14744c24d2589a22c72691c4d10a8e01343a7817b022a046c25d84610f721f3a535c3b110f229ac3714d218e8627da68fc7231099347626884b89a3720a468cc2bf0f8d345e68b8333065223ea68bc901065a246a68acd1506420cb448b4d1591f60c5c47e487986e221e2689c5210a4e2652577caef1355344616082f299d731646754d0f935613544cf4d0d886a1042685c3ad06ee0f8a684c9010b3625b2683c6930d22273c2ce8489121134162208a0a9a0729bc5b64d019a0223f419b88e09a030c8c19088dc99ff25042f9893c99fb24d4674894a99f72af402283f30b1133e61488295032133de0e9859499eb16bc2c6403d807a00e428a8bdc99e733ac674893e99e30ec41de893298b31b8c6748c5899df33a44a1877f128133b623488c699d72524565893099a333444e085f3136533a61de86e299cf016c2994ce58022003c1704ce380b201542994ce182ca02da44bc98112ee12544734891912e224266fc59b0b3e26d2011c06d0045337666e88fd0636237266ec33106322382668c5ed0bfa26c2667c9a309aa265a44dc93d110e245a44cc8eb015224e244bc489091a23b244ac475026e11ba449c489104522160048884912326ac24588f6911f248c244892c911b0df42fe888715661afa12ec0190b2906360c6825c9117167c348488991be0d0c48b4887833228d2442c09311070b8416f888184d206e243fc49d10fb16cc3534879857e0c940cc82ca90d70eb418c83e290b3127442ac5bf0d4d21260bc833107d5097612e81b6907b0af4668400b90ea002a41bc869106d20d64328834905b2184416482590f22092411c86d1045208643b8820903f21cc40f481d90ce207240ac85f1029201e42d88068fcf21c43f347d190de1f423e6c85d0f991f2e43187ca8f4321ac3d0406190b2018200ac00d002906f600881bc850b0a146674023801a008a00fc00d003d008600680208037019400d406190aa0182003c00700c1001600280608017225c00548379116002a41ac887001520b6441800a904b226c0054823911e002a410c8990015207e44a800a903b222400548159102002a403c87d00151f9e449800a8fa3224400547cd90fe002a3e5c88500151e86446800a80af015c005405580aa002a00cc0190015005600a800a80b301640054017802e002a018c7a100610136403804c8e2f201c38b4755904a1d52399c8250e651cb6412872c8e1f2094387476f906e1dba3a9c8370ea51cae41b872a858720d4161476d906a1db23acc8350eb11c8e41687228f8f20f440e47ad907a1f323cac83d0f291e6642487ca82a71eb40a9477b8f5a1e6239fc7ad0e7d1de63f387d08ee71f9c3e34259902a0962344c8230d111d2641086888e47207c34442c38ef20b0a38dc77b058509663b9825882a71d240a9404d8e460132018c71b00611c5638a80308e2f1c5c0184a33862a28ca4f4c9e913552c661978b1893b71a2c4ed4b65864e2d92575c48915d5336e18e8692855f01a415742ad80d20ab20bdc06702f505f6033817c855701a4155444380d6110a222c06b088906f612e81bc999f01c46674abb8b4a2aea57dc01315f52cae2da8b2a95f3004c57c43f980260fe2011c0150045115e039845688a301cc228445580e61152229c07308a50276007809c813f003c04f40a1801e028215ac07105690ae603882b8857701c415d418580de061200fc015003d06260378188804300540104a31848e28c205bc017016d02e600b80b883b300640ec40bb802e02ea1fac01307e90ade03882b6830f) (ReplayFast.packedGroup 6 0x7e26dec3790e2e1d1c07f4b8f971e36f26ffc2bf06b237fc70f8e210a5a3552712c14708fd388671082bf1c4a38443178635135226942d6858c9c5b0afc1be863504fa26a44d283610b5a1e5c3bd8781108a308444386bf0326301c4d14e25921212d44608e1b1c470c944b24e1b857e0df4026871d0e8e386c5df86bf09da13bc5a18a4586f2092c522877c9c370afc41f88390f021e4c70d83629c43242415f837d13560cb47108829104e29b43ca8a4f0d7e0d8437085db0d62269a710c45913d1387e2728bbf159f2b3c41c4e1b9bba03fa6ffc35907820efc6ff8e1b1212389419588ed057e0df471089a31c3e13b42778e291182388c35f4e2b977e38a6391883e9c4b0afc1be8e2511da0204713ca750599389648488c106fa38844d1888714c621145df86bf09da13bc711c609141538866f589769c3f2efc70ecdf31071386e2728bbf107e38663dc8c449bff0ec448084591bfe26ac1968d1b13d1385e11683669bff13945df883f0f7237fc22e4e05891e1a4a1acc3591c0a1ab44974e15925218c44954e138a42248a702c3591c0a1ab44d64e119a3e1b82707c32506e20ec415f877d15361e4c52787a506c60d8437086e307ca052c13e8115150538363a180fe9c0f26a431889a69c0b38147034e0b930616cc4df4e09831e08ea6a1c3c11a85381e4b88d71876235c2702c6ad06b137961b88de49bd712a46f54e03968a1fac2b84e0188fe1f1c3e14dff88b227326fec06500d208026dfc277050207e222fc9f71b7e117a6fdca8d0f2d37e65a287ea9bef12a44334df58efa37ce15f8b449be30b343c28a5b1b7137be4d98631136137b64b5863112d937ae2df86a09bd312a46b0429f8cbe197414f8d049bcf06642cd85709bcb02046658a9d0599378e3b6822c9bc302ac17a4ddf9a621b7a6eec2bf06f6376e04182cc9bb3001400c4dd7859a045c1b14dab8b0e16040c58daa9bab1d0c3b7822d1ba703fc1b34dd186ce08b43b789f69b9f16942c14727833216743938c209b9b06642b94dcb8f022a34166869300fa1204239474590a61c244258795109a1e0415f83b106e21d126e4c27d150537066e083629b8f10b41fb4dc58c7616326e1c63113f937063bd88529b7f139c27186fa9b7b0cb41bcc2bf06f136ee4b385a712d136e62488b369b6f020446e4db587620ccc43d4db39192282a614cc290d2136c65aa81f107c536be19686929b5b161c2c08dab84d606da6d4caff08a1369e4898d8f138d35de15483e286f30de46a4c19505952c360e281fe8e630aa442443599a262c341ac8731125e0afc68f86e31a470ec44b847319a9227346898d23123e23ec491892d124213446a3884d109621443e28a8d0f5a1f9423f86930976151c19b832106661cc2691cd131a92273469186ab1b5235dc48489ab065a27a46d389a49b53241c4cf832d0d2626646d3c8271b43293c6d14d77857e347c36f862f1aee1dfc6d18da09b4b2b0422e4da398da1b7a6d0c9bd131624344dd832d09a2186c33e8693087e20c43f285449aef1b7c317858d1371348e6918923125a24846bb8d9d8d5624a2691c597057e36746918d9b135536762cb899f1b372d1c3474d23857e347c2cb86e30dbe0f041df83b10d56366c2d28d9d1a4616a46cfc63112f9348e26889c711a2348c3474d9d931a1dfc4c74d9b937a262c464868f09a2348e4188b190fca348a6a4cd131a92344c6ca82bf1b0618bc68f86de9b3307646cbc18b1459365615f8d1f0dc6364e1d889689abb25dc2418972986728f436f4359961a30cc1ac89ad125e3574350897109420ec41b888f9155a332c6c8c70910a535762d389be86b30d646ae86a11b17127448e4d5d8b4e249a1acc359134a169c6ae86a086b30d642408d8a9b1f0aa419283e29b1b257c6b089689b171a846c4c5a70b7e25ea1accd13057e11641ac890712c60ec41928371155a213442588530f021e543848745859a0d8c66583e5022a04fc07f80870e5a1d126b4c3bd05e90d6615f83591ad224026c3c84b0dbd0d6615f83591ad30ec46b44d819762250a1acc2bf08b21f1c5a287490f861f7c425877d0ef211fc37186df06b218bc0c98d831b02361635589b89b031dfc6c089ba9b07169c2c64d818c3635062dc858298672c3461989ad125e272c48a8d39857e3502619cd3911f6248c4968921111e1aac4948d811256167c3188c329b031aac4948d770c3635fe2c083f1123935de2cb8c330c6224ac2d289269a830cb42448d289a73344c15f8d391212244c24487c71052212c34786df0b2e18bc2c6890c9a730afc3e38829109634e419686930d22222c24489d90b2e26a41f8861b0b0134e636f862f1aea1dfc4e389bd1a5f16942c64b0d9a262c3449282bf1a81341e14f8664961b0d5458684591a2634bc69c89a1135a24bc4e589150912341c0cc8a6b1aed34e66898d3911f624b4490888f0b3a1a3c41488270f5a1f1c52786e31af30d7c2604d399a2635e469c4d7d87820efc5054d79857e1f1c4258b45104e1b7c3178d7912261224347890d1af7165c2c64d79857e1f1c42586df168a209c68389810c5e35d43bf89c719ea26f2683c32d1a0d35de414882710622a6c3d6879f149e1f9423f83590dc535d635589c29a730afc48489ab065a2d1c6834d2f9a2634e44838d2f124134fe2d686a29a73)) (q (ReplayFast.packedGroup 6 0x13a42758d8b122e0b041de824b0df6051c18f82f51a220294563c1c113ed051e16083bd0496237c250814684970dfc35f824b06c1051e1de84eb09d222945a187410d4a0b0418782f51236051c5634d8b8e12247c6b688df1cb2362a683c6351a0d39661878e4d1235362e6c586a49ad30b046b44e4d8762391a6bfc04d06b2386448f892311f624b46a2884d10962a345368d7f099e393446f83371caf12543494e4d925a23ec72b859d1c9935fe49688fb0d7a17a46bf8e57911e1a3a6a2c04d1a89395637183bf07821b0435e854506fe394e20f8a0a9ca303fc1b24e4f8a42351a726c925123a127c7104e498d6224a26bfc5970b3a35fc4924d459a8a3922725c84b1c8329b47204e49955a248a723c3771c8b05e41f24e43817e1182720ca77123538ae4538005000e205270cc92309ca35145568dd39c3221326a1c7c51a8611fa6b7c9231c0a20a452a848f1a43139422e404d809a0d6469089091ba6241a690cd2106560cb4189804d057e0d647158995127626ac4768d6d1add38ae690832b0626013415f83591c56390c72089391ada23aa721cd21065a0d6402682bf1c8538ae15f8e2b191f13946474e439a1e38aa690c04d057e0d646908909120e390626a8e2a9c7f151c05f847e9a43013469087f91aab0afc6898d549c7b344c3714e239052209c3ca8a4f06c612dc3714d6f930e136c7154d21809a0d6471e8e23117a348415f8d6f1aa938f66e983b112c5374e26a8bbf1ba620e271cc13301e938de5468c109c47135428f8bbf1bff2b443714dd38f32372e28f84b8828f051c07f4cfd82a227da541c1491b7901366ff84b506b2013448487f91c461d1646082bf06fa1d144d58c21107e20e43c08793149e0b341b186e10dc6045c716814b1505308615f837d177e1afc2108a450fae04640918363059a27b63c087968e8b261c46082bf06fa1d144f688390f26293c1b1814b0dc527b615f837d177e1afc2678421148a372c3eb879702320d8a3fcc3b112c91f5e27887170fad1d164c382bf06fa1c9c4d18745107e1e0454682cd0d2601f424089ed08e91d164c3837d0e4e268c46082bf177e1afc2678dcb0f2e1d1409182cd14c620cc34984811c4225da3a2c421057e0df427887d50fb21d046e98030809b37fc25a82bf06b20df40268745120a2284610830f0a421b8c426884b0f022a345368795177e327c35f836109d2092c38a872d0eaa33f43fc891299fb0cbc67e8e3189121a3a70fc0070f9933f6125808705a215b40cf4c2191420afc1be8d210a421b8c426884b0f0229b43ca8c21177e0d8c1b0824909d21c5438c87170eaa1dc43a3819f01fe2db4025822c8e8b0afc1be87451c3e0c3c196832b0a421b8c426884b10a21e043e287950fca0d8c1b08a6d096a0afc1be8bbf193e1afc26784e9049633f435284811abe1c5c3a38dd699fb12d446a87150e2e1cb43a38dd70902260471089b5033233f2717c0071041387e3a284b5159e348415f837d177e1afc26784e9148a1484371884d109621443c087950fca0b341b1836100fa11cc2408d5f0df61c646de87b10ee2012c09f822d0bda387a690c2bf06fa3482712c4951669387e222854a8e8b1d1419289609baf389407f4d21993e20fc41c87810f26375a3a2c8b9096a0afc6908e1f1ade1b8c3a289609c3f327c5598c929adf149415f837d1ade20e43c98a4f06c60d846e486e09adf149415f837d177e1afc2748a450df61c644fb88011ade1b84426884b0f021e546de83629adf0afc1be863704fa18d41b0860b0f2e1e044434a45857e2912690c8b9057e0df4556884d10961e045368e30809b0ec402689008ff31a9424e89028b431f942a3404d9bfe0d6402685a10ff20cac67883b11ade128424e88e699fb021c16847f987622582394c71d0e5116861ac8dff009a0cb41d8896e818b06642bb404d876222c470f804d1a42122c1be82bf0f020b3403e848107620ef41aa8521018a20e452785a108ea35bc44d83f119f916866b78936818b1e04717404d876222c425a8d21009a0df415f8781059a324c44383790eca1a2c1df83c11c6e210441c88430ffe1e4c3f28e3914160ec41df83bd078213a42a385450e4a0314682875f0eee1fe42d04e39877e0f0415f837d0dba27dc37d8dd50bf2177271bc2bf0f02324c1bc83bf07822efc71ac4e9141501363c0837d057e0b3471b88430fca38d41df83c106fa1e0415f804d059938de1be8781057e38c61668379177e327c27487171c6d348641f8d209c3f38c441f8a8d1c3e304446a4e1f86fa0afc718883f0f020b3403e888710861f9441c8a4f0f262a343b28e1f091238e271dc3f10b0938e62408991136a11d41f88980809b013471bc72f010d387e1be82bf059a387c71ac4eb023614842a34e1f8d260df444382bf059a0de425a8e35099e13a470f4e35877a0ec41df83c1057e0df4026872513ee1d3c3af87770ff2375429085470efe05ec06285a1855e16845864e31977e327c26784e91c6234843c08e1f9c62387a719c3bf078227da718c2bf06fa235445c8727118a38c42408e21116938c6349882915360b3403e847707e222d2717cbbf09d2327c70fc3bf0782387a690cbbf09d20df435f8c9f096a3482710c3f108dd34863cb83bf07820afc69089f70df6374e1258dd29c3f0de450541c5838a) (ReplayFast.packedGroup 6 0x34e626f84b895c72b8c7594b15864e2c52571c2bf15c63b0446c89c912e20ec41b883251a713b4621984529d833b043568ed09d630ec47584ed1857e14b42938963117a0ec41b883251d621e9c3d287a30f021e5452782cd06f20d8c76386e1022e27dc3188dd49d9f13dc2394e498b36303a6c6c52713392b8e571804d1b1a27246d389709b1b39246d38d8d1cf7128c4af4d8d9c92369c3768d8c9b4f0c946d34e498dda0afc4b683b106e20c9453586e3136621343c082cd1cf6129c24c8e489cf739ec3504c0f8332303a766c77f13712b8e5718eb3922a3acc48a85270d5a241a759ceb312213b2e5b38ab90efd3ace15f8eb29d7701f42314eb38d563aec4874d399d663ac2571cae31a7225fa764c06b00d21992763c3bf0c6a1b82539c62514e53b166fe8199118934e669c89809d8704bc2b44bc197823b0a732c00f002621a42838478978301bc0398bc10ad1392647a8081131d2b8e0268d1b15c627244b88e4907622a247584ae39a362b8c68d8e65138e369c4b74e659a3636c46d3888b104e293c7324db19a3625b41d88db50dc6213442987811b613b0e03780730acd0806283847283fb006c10081fd04e60aba760c5270d5a267275fc44300621eca75ec43f0ad13aee3e3884b0efd3ae6040848708c53ade242898e9d6b136422e4da787623ac46c886e29a370cb4192896e95c72b8c75a8d1b0dc221344298a8d0e12222c6d34d1b95c618c468d888b1ae93ad61d885270d5a258a759c7a70f4a1e8c3c0879506b3293c1bc836306b20d82758c3711aed2b8e15f8537138e23444b6832d07620dc457188f51d621a44414882710662a6c3ca8a4f0e120b341b183610dc20f9408d814b04fa3202758c4a5138e0cb44b683710e4e26cc1d88eb11b5e3ab62938485133a3ab44c74ae3938e0cb44b683710e4e26cc15f8eb30d2220a454d82cd1d0e01f44c7849715c53ace4e38eb1091a36ba758c9c7065a20a44198a9b1b631c246d84eaf892e3ab627b8e209b4f25bc1b88da69b63271c6d8896c9c93272c4e4832d111532be2d4858c809b1d14491804d195e148448d83b112461b8c724891c9d5716b43534ea986623932724c91b109629b453b84d51242139448f84cf06ee399c4928b6d1c913a9e27583810d813a9635c86f69d470dfc750c6050d7d3a7e17a80a911bd390e3e287b91c8611fa74ec4e518893a6e42688511c7f1ee43e287e51c7e118274cc277050207fa6cec5fb0d7d01363a28923009a24bc65786eb1256148447d891b1246367448d830f12460ec415486e310a61c2439988df1d3624726cec3b10dc6214c38488fb05520fa40b883e306e60dd439988df109e204c4268765114a24746ce8e990cca110468286fb0e1a006c0ff81c111123a6e43e89269d33237c2cb892710fa22241608ca917a91cce198817907d102b63908733015a11fa6cec6311b393a5e21183f69d2b1bec749c1970ae1393e2908db4995f1d144968d170e8a24b44918e4f109a223c6574e4587623912746c5a9156939ce2cd85fd0d7e20fc716c7ef1b992a4e2df8a929c1f1bec67e4d55968a1e8a69cc59f18a30cb468d86908e8b0afc0268d391ce623044848c51135a0df4746896507620c943a289871aaa1b8c3708e2d1d26383c41f8839108a1e043c987091bba0d8c1f2814b190332040be4e0f91820c941be8bbf0d7e136c2f48e0f10f228d44d181931a813556192837d057e213442588530f0229b43ca87091bba2efc1b183e509b613b409f8dbc8e8b0c941d884590e8a116419283b111821b8c4258a6d184212d46aa4e9386fa0afc1958e870efa298c3c9884506c62efc0a584db1c351d163a284b51a253a463c082cc9d1f12a442a4a838e321dc41be82bf15053a161be8a63108a2efc35f84ed09de3a12746cd39009a39cc37b8c519212230415f83550dd625944d483b106e20c9462887a70f4a1e8c3c08795149e0de41b183610dc60d66370814b04fa27dc31883589d1729b43c54e898b0616242df83f49d0f0cac58a4ab395660b32742c6051af92a0e5418e169d070fc423a42a5854a181432f4e818b2e1a9a73fc635045a1dc438c86b1119939f60358d049cf7169c4dd4e798fde15c2125c327049539ce7398d389cef02d41834e739a6239ca43ec4a910f939ce7398aad1ceb0ec44af4e73955a0ec429086df0c5e25a4738c5b30b1939be3cc87dc9cdb0ec46c7c3711b1d38f61d88e3c9cd70ec43714e6987e2103a733c49d1c4139963bf86ab12d5398e1f885bb0c1a1602730c72d010d34e60268d390d721bd271bce371099397e040849108c534e66988d389cbb169430d85829c83135c7204e5b87620dc46654db186e236c272cc3bd142d34e669c87f91afe26b23fcc7f90dc5392e5a386909c8303e425d4d398a421b8c1d88d3912dd35163d684c09a73148436f862f057e34e448684891a8905ee640817a9c33152c20e85469bcb075c2ca4dc9825201dc04e4d8b8f2a1e926bfc6ad1a250dee15f837a9ab30afc2428d589af70afc1b18361029637226a2cb471af61a3a3edca5b08c50dee1bd87da971f108437d43598ede08b2125c2bf1bc9051e35889c2814b0cb45c7404d86b2013449180a51242135472589231242147c6a340a5809a0d6470c891f114a248c47d84b51afe3514426884b10a61e3453687951c82)))) (q (q (ReplayFast.packedGroup 6 0x20923edc7db0e913cb6009800f1e591e7638b879c9e9f12046114e658002000c41b849b1cc92f762838bdc9e9b37dc42d4f4b8f8e1e2c50b4f498006000441b84991cc93d1e27686bc94d329a41664f45892e219a1c8c7170f3a0e42578c597002600442cc8af09bf3166c6fc4f4386de32d27a0cce510bd3cfe1f4811d07c53cf620e845c9e773ce41f2811f0236118279cc1250242118279bc51d0a893cd6054817c9e6712944334efd8026004477e4f319052295450d4c99878632643704f2f8006000426784e517ba20da796c50108ed3cae0768f298152201a793c3b705e5380e0cc8e029e4b16740cc86fd8dfa1a42791c48510413c86051816b01d53c7e2c7828705693c762c68f1b8b2619040ec4f19807600340088f17843e088c14382b69e2b0d2c3524f138b2e000c00086f110ca002c2fe89f910e220fc2da8f119c5a1f32787c2a910d51eee24380810f762ec2786c34910b53c2e77b86a49e1303d40788157030d3c1e00180010b2e169c2d685b510de002c6fc87cc9e0b004c006840e9e07120c0bc8b371582151a780c49d10cd3bfe2e586a69dfb17a42fe858910dd28562418bb1142a36e277dcd1f15993be605482f50f1e1dcc5d84ef78946219a77acdf70d493bce2908cea9de30cdc3494eef8c120e2436346198c32185c0224eed86923bae04c82de9dd3010401f862c9dcf0e741cf80449dcb144c3444ee3889e1042770c62f0cfd3b7e32e8a4d0d213b760d985829db70aa42cf86648cd30edc15e866913f13afe2cd85fd0552212c4278a6d10263afc3334ed98b3618c42b78ed798be2a644074df99bf2303a74ac4431d2a1ec2760c2f51c2e0ed438e4ebf8bfa3ac635f86bd07160e2420e8ebe9d5b2c144238c5e9d0b056c0c24e7f867a28e41828075079602da739c33d06762242711c8c3000e00144114e1d871a182435f4e1b867a0c1270bc2f504fe0bda6f3c1cf0682087a53dc47308ea04e453d4dd7803a103a6eac59d0d21370600380168e4f0cb43934db18c76163a6c6c48d0d253566007801308f1350e53a8e869a7b0fcc5c34d398a4e265a610c0750139301e29389a095c71fb44148690948b351442541478a0e13dc4d040a5814a244469e81468e8f124c0408b3506f728841664379890a11fa0a3cd310dc61b84318890f0a4e051a1b3c59912150d6654682d1890a1a4a0f6c4850d1d051e3588906814b2b8c02680a506ce051c0f682d1094e12642518db1116a25cc70e8bbf0e8e136c27684ef1b810b461688325061e0df47398d3885a30de41be82bf05a20d643a3877d06f51d1e5df84db1ab10dee1ac8bbf09de13b426d8d8c86b30d641bcc88d06fa231446485a711623ac43d387a50f0229b451a86bf0326301a1acc37d057e14dc3a382d1907e20e43c0879306b107b60a381ed094e12642518db1090222d44b98e8506f23b5c5878ed883db051c0f68e1d076222c476c41ed8762051c1b3837b11620ec418786dd06fa0afc4b08e81184220fc3c0852712c63b3c03e82d103da319c2f68a4498430ec41be8bbf0d7e3a8c30185ed1afa13844b18a4587621ac44b5437b86ce0ec40a3837d057e25841bd883f0f020b3403e8ecf1003149c4b1437b876222c41bd414786ce051c4688c211a860afc714837d057e2efc35f84ed09de291438c86fb1002375430588870efa1e4c527836106c61b840a5827d13ed375615f87231b7b1e5c4268eac984330846a1c32512d9308615f85371c5223443a3c52718410d9e1be82bf06ce12042538499094625fc45a8d430dc6213442587810f8a29b43ca8bbf0d7e3a8c1b083630c0617b408c87170e8e36f419588e909b6375a6dec1190e321dc4116804b1b7a36ee26d89729b630cac4734d43857e0df445a8da71b6220fc3c089611d0e350a6d8ced912e5354639f87c886cf0d9c6a844b78bfa199a1b3c4b71b760d9c6d38db11ba317f441f87ef1bcd36ee1be86bf0bfa0d9c6d38db1861e34e66dd86a686cf0efc1e08da706fa0afc458837b107e20e43c087930f32293c16683790efe27dc3b7822d06ce045c37d8d391ba90dee1be86bf0bda180c5df8ea31afa0efc1e082bf06f604643be87931ba112de6a88147876225b2052cae3009a36c429380a5096e38744cf837d028d37063be8d8d8a5a0df415f8e1b1b7a37047634d5986fa0afc3c98a4f06c63b1c0a58e1a950717f432e44b786fa0afc196859f111620a4417882714da2a6c3ca8813149e2efc35f8ea31d8e0dec30185ed096e0d841b186e11c46052c6de8e7f117912de1bd82bf06fa1b747648b4315061db425b8e16814b0df415f89c711a20cb43938d59090236bc0528829104e29b454d8795149e2efc35f837b08421c64400860b1b1a3ab61b085db0dc136364148a6d177e0df435f842115360cb41bd8d7c9ab3271c196837d0e4e26cc6ac8a63106636bc756897e9ab336346ac898e9b1b0cb415f837d059a01f47678d8c9b6336c45714d43877a3b646a1883e9b63346c6d88da71d8225bc458888b104e293c76d86e29b6336c44e34edb86f20df4445882914da2efc35f837b0c0635f276ccbbf1d463b5e27784ed1af93b5626f84e11af9051e35f85ed028d3b4e3bd88449d830df43be8a63149e211441986e30efe2efc35f8ea31116270c30188d51afa1384358899e9d67167c4458a4903fd) (q (ReplayFast.packedGroup 6 0x442e4821c9e53218400180011aaa20841e284811ef21a4c4138a071efa00f442f8d110f9632d47c188249e1b00f477ec85f001e004477b4af1800600046aa8821078a120457888251ef200f442f800f00220b8c77e8f4295e3000c0008d55104221947be8861078a12047bc803d10be003c0088f8315e20b8417188630d2e0dbc16088271066281c38482f507c60aa442e83451e513bde1b782e29aab3bdc1e285211aa93bde43288610002000c01e885f001e00441708349100e0f142408c731595355677b886c99ab1e3466a43c58002000c01e885f10c2355416087cb1f0620947bc8865001e00441db8f7710da0b841718f5306de1b0441f8845151a1c241e283e510ee05e47864f778002000c01e885f10c2355416087cb1f062094007801105c20b8c1b78f7700163e1477e86be9f0b219443083b71ef200f442f883f108a2a3438483c507c621dc154834710b93dde01e885f001e0044171836f10c200040018d5505821f2c7c188251ef23e14360883f151a0f147bb4f85807a217c007801105c60dbc00080031f0a3dde7bb88769f0b0004001803d10be21846aa82c10f963e0c41284cf1ab221a427684ef10ca0edc7bc8857078a20a4413883314da293c38486bf0dc21b8c1f283e304ee05141288a0a9f07003c008839905c53e064038f7f81520be26aacd551efb21841db88649aab3de46aa4f7b890e2ec27bcc03d10be0c3c6724d55807a217c432800f000600040088d550f1a144c3d38833078a21dc17082e3068e0d241b787cd100e0f941f182a902f221d44368f778de22a843f343c5801e004401e885f05c2000c00086930d220f1442e83451ee312344034d5590c2000c00082f51aaa1e9c5468f71104200f442f800f0006000400882e11eee216c1a287cd0d220f162ce83c510dd3dde05488609ee3218417a803d10be003c001800100220b841a48f289e9b136c3604f2b8dd62a826aac86105ea028c01e885f10ca003c006800300020044171836f07ca05ac7954b5789b611823a3c6f1154100f64328861001e0034001800106220af43a3885b1aaa0edc7a68f7105ea028c076816b1eee214c3848b57007a1f2a7bbc86110ca3554566886c9ee3355443688651eea21827a6c4811aaa21b443288610622000c0008f710e8e3d327bac78d1ee721345664f7190421a4c7b7c827149e2b3201ec00300021abc35a8825007a1e847b188689a930e0c6a44f6d87060b2c126c24d07c53d762728bbe9e0f139458b4df194da2c5a6aac00300021d1c42d8df1094e218415e8f07104a3b943a3885b10c221941db8387057a0c44007800d1eba03b40b58d5507c93dae1c383b7057a0c4442688531ecf1e043c6870905960bcc0f18ef89ec7136c2938dff162d3c1e430800300021d1c42d8df1094e0af437687e7000600043508f071e671aac40f4ef9870e0f8a6f8c74710b63ccc6f84de1857a0c441da8de09bb70e146ed41e9853606fc00680110b2e07a410e885c9c2f1a4c54483e49be30b143a3885b1be20d3c00180011042078477c8869090a21843a3885b057a21941888857001e00340008693104e20cc50387091ece3d8c07680a30176385c17b813d0ebb1d743904f6390ca2184001800102d63d8c5abc311075a2d5a7b4c6310dc13d9e432886106223be443484850d2620cc3848827140e1d1c42d800f001a000c0008825070e3d74076816b076e0f927aec861057a219418880a31ed13d1650186929df31d1c42d80030002116424d8e65104a3564267886510c21eee15e87ba9be3003c006800101e203d4649c15701752d862da86a68f7738a458b474790c22d844368c930002000c4328311057a1eec4108747104a37c441b8e35899e38d23a3c0010006219443083110f7620845b0886d1926133c3a38e5386e23d8a3a3c2bd000600043a388371c6b3d146ac4c93800600043dd882110c221941888c9310d202042498b3c9be30e1c3a34c9396c221b400180010026003c64987a109ee3d142384c9390ca21841db8861000600043dd8821057a21941888527091a3be25b0c00100062d8441288610f76208424a8b35104e1e7c6498f6710d1324e00180011e5a1e8428e8cd296c3000c00087bb104212544308865166a20cc38488310fca20a454d8a6d02f20af41888857070e324c1658ccb16c20ecc1da8e3502f2125442b86c71ca615323ddc861057a2194188800300021eec4368f6b104a3d741c3808109ca37c27b5c8650f7621b443082bd000600042458f67106e3cb43d0851d18393d9e43080a9091621940bc82bd0622215c04080cb0e721cdc52a8a9b140e1e7c59b82cd05ea385c23f84e309ce0e0c70747bb90c20af44328311000600040548f6b0dda3d2404084871ece1eec3de82cd0a36133c3c2881d152a128c065816b0ac53d9e7b388649ed73bdc4328001000620941c38861057a0c44009800f1ed6133c3de8475106d1ef604084870f7a2cda7b5c865070e218405482bd0622004c007847910d20204166877d140e3da61db82f49ecf000c00083871ecb0dc44128f638d5e1f2a7b0c5fd0d8d3d7e2438b370a4e2eb27aec83718473c046114f5b95661afa7acc63114553d5e31785949eab004c00888710b0e16a443343c5802600442cb8586829f0f1417a814f0dc53a861c68ea09ea73cbc4364f518d5e) (ReplayFast.packedGroup 6 0x3442f8001000600e401e8877067a20847aa886f06721f342ce8f448077000400188251eaa21bc2f9881f103a21c401e8039001a217c19c8f5510de00ec2f485fd10ea18ec2d78f1f0f9521ce2ce885d98ee1a5a3e5c8770006000401c803d001a217c19e88211eaa21bc19c87cd0b3a1a5c41887e510ca21c42d78681087e113c43681791e5e1532007c8770006000401c803d001a217c19e88211eaa21bc19c87cd0b3a1a5c4148a99032e003c41286090ae1003e0018001007a00e4006885f06721f344328877067a20847aa886f0b3a1a5c4178f8310c60964799400d8002000c3e5887110ee00345468f2d0002000c41b881d093a16cc782400d90ba003400080030f9620dc05e8c230d562092006c00100061f2c41b80bd10ba308c4128e531eaa21bc43987a70002000c3e58837017a2174611882510e221dc006800b001e208479087319052004e54c8b668023149c3bf400f800600046f38f490f9a1cc4436400d8002000c3e58837017a2174611882510e200347808f2a801b20fc3d3800100061f2c41b80bd058a00f4438803910ee004c007800d00220d4c0e785b1043a0a6c1f5817910da37c423b4c23858a21c401c8f1118463d4641f89f8984721dc0018001151a308c796c69310413c862cc86969e233d54437803d000600042fe85f310ea207c31d8f111e3316c45574f1186a63c2e2d68dc490bb000c00088348f97000c000883501023d5443788770006000442e8199165e1efc531887905a61f2c1c38f509dfb1bb4598c4a30d41217642e8b310006000401e80390682208443b82d09deb0e0c0cd82d29be3000c00084cf0a0e3d4a1d7c0a71be1054e07d83af02a537c6294847e981f0a8c0cb81f890d303340f383e890cf0dc477e47a1816e0c1a030c43f05361a0201cc86710ca000c0008039104201843d0800b1e321f3443b8f5510de166434b882f1026004c006840d087e3b6c317858d10e11e8643387a110d2000c0008039104221dc16888270f3e0184009800f001a1034207844f095e37c44368c0f01d53396293847e981f028c5c140618022003c7bb806110ea000c000881d0b5e1f9a030c8770006000401c88210b2e1a5c417876710522a6c54c8f5510de219401e865119ca1f342e781990552303c43c81f9103e1f2c0df830507960f2403086430b293396328800300021f9c01e803b001a004479440398006000401c886d19ca20943768f0a99cb00e443680030002339440a88651eaa21bc78886f11e26002c78c8ef50b361f32788c0391e1621b277acf5510de000c00085fd13f621c441f8de71e2137de25686a488bf13946dc4039800600046728815007a1e84434886500721a8c22f88071bee0c1c184881d0b9616cc6aa4df782f2020443b80a31e59117e77a80398a6e117c42d8df70072003c0068f0888bf1484432817908be3c842a54f2d819635445c14f218002000c40e843f0026003443885b30819117e3d0886900060004672881510ca05e40408f21104a1bac005803d10ee215c3f087e90f721cec38480cb0146029c18383ab19960fa41c182a108bd3c86001800119ca20543d0886910ca139458b883f10861ee43e287e5001e00342908b371706151c790885a97db151c5f68b169c6b11fc6628bdd81463df23d0cc230f420004001886517ba20940018001104221dc349882914da000c0008ce5102a38d458b4d598776282a5eecbdd0f43000400188211ab2201c672881510ca004c007886d02f23de47c088251e5a1e8428e8aa31f0b133c23b4f8190ee00f41c38e171efb0eac1834f7990da33940518f5510de000c000881510ca21dc3498829104e29b43cf8f789ab33d5443780030002339440a8865001e00346ac849b10da2bac414882714da1e7c6f880eb01463de673287a11e5a20941c38b6d0d62207a732c51d08fd37c601e803901ae061c0ac83069ab3000c0008ce5102a116443288770072003c00680f501e235640ab84cf030e1a4c73288291be220927a9cb17104921de0018001061e3d4c43b8ce5102a2194192885d0002000c3f38de7807a003400885b51bcd3dde170885e9ea7000c0008f5310ea1f9c187803d001a0044432833310ba16c40e7821e9ea71944438830f007a00ec006801110ca0ccc42e8f29839e31846b282189e1b050c0a286e29acb0a2415b4d558526076a578c2a9070e319a430c3e3078b1afc139ca6d0f4907a613f827307c500f600080030fce00f44378af110ea004c00885a50b0d00f600180011aaa208457888751efa21841e284811ef200f442f8865001a004434988271066281c3848f0d07c60a6c40e81e90b923d4c11181bf068a3e020f4c8651ef23df400180011aaa20841e284810d2620cc3848f0d07ca20741f181e904a220a452a88570f9a3ddc14e88691e52359442d84a510da05c439080030002355441083c509023de4349882914aa21947be88330e123c341f281e907c6094440e87cd053a3ddc4348f291aca00f4396808508c535961e2848110ca215c0b6871d1aca1172794c0030002355441083c509023de434988330e1220a452a8f7d1e7621920f4c001000620747bc88651efa355441083c509021a4c41987091e1a0f8c14d882915322bc443a8f29037e07a47a987cd03c615c27bbcd55078a00f442f800f0022127c5f44f53801a))) (q (q (ReplayFast.packedGroup 6 0x38ac0198343069622ac4518f6b159500ce037806d006603d4079807501412aee1a186a694370d2443e88b68e370c7417c42a18542310a380c70117821164039807100de1c6c4698a1b0aca146c55d86df0c5e1a145848f9309612aee039806f0e02286c2b2851b1782227c243884d0f721f14546847f1612227c24388d70d2603042314a1b9616227c2438f3111ae227c5e588b290d318bc370471b8e02227c243807300de21a446b8bbd1052209c52a8a4f0f3e2aec4598a1b1f7a018c3718bb107620ee4392871b0f8d2aee44f8487164e236c43488d7177a209c3cf8fbd149e20a45368a550e0201cc0378063166e3a8426784ef09da1bec2b289f70a3618d436f4a1b8a36286c2b248699f121c0644f8487164e236c028804f00a61c0427784db09da22fc55d88d70de222cc4698e0f11563f144538fc3076e0c6c054806310d229b435f85e90bfa181446386fb17723b7445182a907c61e9c3c687c505f23ef45634869876e0c6c05487390f161e943e182f907c62ec40f482a710d13f1618d8081070e0af45348fa89c1f2aec46b804f00a2014c59388db0e02136c45f88cb16563f14378805300a2013c71580a51c1d3f1655d88d70de2234c45988cb1656228c1548b2711b6013c02880530e02136c45f833d1f863f1446385fd0b36319c31886ca9f8b169c58486a69f870ddc707c6b5115d2df659588ca9577227c5be8aba90d3018c38c875f0df6383c4fb82f902da21a40e14cb18c6a32c25c4c3890c0a32d255dcb27113e121c34988b3104e293c34584590de61c442588abb17121b844658fc18c5e33d255dc68b113e121c59388db0de622cc38084ed09de018c37d8389196a18242fd88c7119e2aec4654fbf81020b4a7dec0a70a5a11fa5c4c06307720eec4fb4b73835a0b8a380cfbd113e121c45b87010b2e1a3c5c488d68e03227c243807300da1c045b988d68e031c043494fbd913e121c5084c178bfa166460b4fbb89b611727dcc3770d7d2e161c483e2964f2e1437688d7164e014402780530a4e3ede35688be9f530edc50b4b8580e601bc7d4856500a6013c5c24fb5904e1a4a7d9c5ab13e13ec615483ea9f5f29443704fad8e9605f2593c8b3164e0ec47d5c6af115d3ea627d840a9f4f2abc4514b27964e227c5908710964f22cc3888a8117962c9a7d2c5990bd61fea7d1c2e100ea21d27d0c25107c53e7e1868211060d3e76280840a9f3701cc03683f108193e662f985709f2f123c5e14ca3953629b41c78ca305a53e563d884449f1b17f47c6856e9f2716bc4654f918b6610427c7c27307c93e3650c88410d793e2e3e18bb09f132c245e04f879a3e33127c1c06f00da013c7bc4f8180e201b40e7833f04411c4638888b69ef303d40798075017530de2f486808e233e0461b85971ef2209c52788291532232c3888f83118e16bc469877f119e165c2b785fd0d56236a7c1c07300de146c290856111853e06465807300da16a42084f7d813211ca7bcc06f00da014402780530d221a3c1878485091a22ec44f80f5013238ac19488b29eef0ddc4984f718b8e3d561a086a29ea717ac2ee4f4f8e120f8a6aac3091aaa0c1a6c5c3ad058221ac6c583609e5f0b8416e81351e5d3d2616e8f41872a0e5c0224f3385c20b742c18587026a10b4797c26d00893cb62cc868e9e4716d452943818d7a1b04301838116853c861a38349003d3c7e2438b369e2710bc09c80449a9f133435a8155024e043a0a4c4c10972052408c8d4e9e231b6c23b857f05c53c1622784970abd3c060e6858e9dcf22ac00380051059394e72986c10a7314f429c8e169ca720fc4228a8d0e121a4c29f83e49be31b84786827713ed200e2d78dc48c1700c4401860a8e631cc44f74ae5877a27f4179862f15c9379e049809b0221376644f8007000a201a6e0c2bd06220bca271c44109c600ea67dc17709ce151a671c2f5015223c2624c40315f5310e1538a0a98470dbc1f5400180023b9a5b7c0011b8129ce0008a728c33000430c4a7b800229ea55ec0011bb12a5e0008cfa80af000402b40558002015200bc001002d016600080588033000400c425d80020972517c001189121de0008abc8a17000428546118002184243ac001188521ce0008a9690df0004517404580020112436c0810f6f1edc231486787ee11da432c5270dbd218e501868e90bf127c07644158846105242dc265056d215e0008ce2807b000401e481f85821f1a40ac1b905c51f365308ce88f972134363c7ef0add00f6317825d0fcd00ee290854480730e1c363400f8b8a2cc2006c44f0b5e1032001c4a31ac1000601e800300020034007885f00720cf419d8f71104100e67a0800f801a000c000800f1e46003c006848310da003424080391eaa21bc00180010d4e1a943768f13104900e6007800d007a000c0008343090e201a007c001000620dc7a7800d8006000401e8039001a216c1a188211eaa21bc19d8815067e1f340cc887710e500363e58039007a003442f8865103e05cc0b6803b1f06218c433800f10ee000c000833d10423d5443783390f9a167434b88330e12209c527885707621b841f18277055227dc37f86fb101617d431c48718a4e36d240fc039007a003442f886500763e0c431886710ee000c000833d10423d5443783390f9a167434b88330e122dba01dc03b0f97) (ReplayFast.packedGroup 6 0x38fa04ec009013939c601a88c70bd2186c71fc40b11b52e8e41f8e3f1085102e73887b9107e102c45d803317453dce019848311853d461be8f5a9e63020418a82cc9cff0ddc7874e71881622ec71bc0331d3a230a639c3b714662b2a5acc035118e1704038806d16b130e604c8c0f868a0b825acc1b316b12e2e1be86be881700d4463840b0b2e3e6c45b49db876e3702205cb8b11ae102c45787110d1e20a45368fb91165102e01988c3006a231c028804f00a61ad445f840b09aa1af441f8a8d13b61a3a605c5a70d4d1e763ce8392980700cc46184cf09ca22ec5efc09908ed2f6e04c82e2972338b47a84b41875a2e42595c345093e02646554b2587ca0fac13a82ac95470af417b48a7893a3e4201ac03511651c460198c028cb317cc500460f87ee11e201bcbf70dc100d601a80370c5e232c73888b689c712847554037806e232a234c25104ae0faa1f0c421083e15320f7c24f055900de01988c311ae00dc01a862f07c211a4419870910621f944148a9900c6148424481ef11a618d42718179066a2a8c2a586590caa0fac1f4812507762dd468244e3916e1c4401988c30912148401b80350c5e0f8423488310fca20bc3b38063113e127c45d8cfb09c616342ca85b7037e228c19982a9181e07fc37d870d003507be46b87110066230c2448037006a18bc1f08b4111ae01cc03886810c1e17a40f787fa87c3165c2ce8fa6806b00dc01a859707c2235c2ce88a313e2232a1f0c037006a00cc46185210b2e0144027805311962cac451859b116e234c4538e2b07c222ec24e86df1e56212c46d8a6d187227e21f0c037006a165c4658b2b114622dc2cd88d300a6014402788a71c562c941a1889f0066230c2908f030102139446d8bdb1e5618ec1f04b258066230c290887f11761a8c43e86eb113e236c2728f02914f00cc4618521067a1a9c351887d10fe1204375889f1176236c0bc84e5182a2d4a01ac035076222bc01988c300a2013c02986af0d6a236c45f8c730a3e2fc201ac8cb006e00cc461803511462cac46b846917be209a234c0331c62230a01ac0370066230c2b5803503c22c94426884b151a29b436588d708d2236c61c86bd13f21afc27288a706de0ddc45d833d05ba0b7c4578c0b0372062c73f4c398bfa234c2d68c389707120c5c14ced8be62db42b88cb986de064c16e4c738066230c028804f00a61acc35a88cf117e304626a8b1e96bf062c0dc44698ad600dc0f08b25109a2a3436588d700a2013c01a86ab0d5e22bc1e88469067a0c140ea81b911060b7467686cd0d491b2e1998dd488d300cc0264037915611a445183190d96232c01b88d71baa209c5278b5e973f18045a14037806e1b2c455846911460edc5cf80331186166c45b88d31e5612042548521113e31cc3734b9f8d9600dc23488a311560edc5cf88d30d5630442f588ce973f01cc0388bdb0b5a1bac795863b0d0e07bc2f48b9e97bf293c65c46cb806e22ac23488a3063218bc365884d151a375446b88cb17b6234c31886ab119d2dd612985708d9700cc4618b6b006f00cc039807111b600dc36585fd0be6234c5ba88ce8d9700dc46d8469114622ac1db8051009e00cc46180531c1e22fc5ef88cf1986234c36586e1109629b47e186be8d9700cc03980710c5e1b2a661c63118212f7e01988c31156236c23488a306320edc5ef88d30b362b34154884b109e214c53688130e121af45bc854307d130466618c5e97bf00cc01b807300e22dd65ef86cb8d021a0c5ba86f4806f236c2b58035006e18b4455804f00a2014c01988c30bd238da234c8ab0ad600cc461807300e20144027803500a600dc36588d308d218bc60888d70b8e1a1434086eb0bd218b446d8e379c1e1ac445f4e0f89aa2b4c6214c11915600cc461831d1ede3042621c51f1595183e019807300e21a14340860f0de930460198c11118511a64558033118611a446b831d1c6e2d7e45583b7164b00cc65c88c288d322ac1db86e10d96234c2e388ab076e01c40368051109a1f145be8b5f114e0d1c1118221034a077c592846911752d7e3c68b5e96fb00cc29088c296bf01c40368311057a370450b81bf113e0d2c1104b259816294c44f8481176111a63e285c70066230c037806d09062c945d8847f114e227c0518a53068e371423480ea964b1e343c0807100da0c4415e8dc1037e0874110819306962f5c44f46cb91561b2c46b831d13de209c5278033159a230a562c3b70f921f1438487e1109a2b12365c6cb117622ac01988c30a42120c592889f166f2ec4593c7c51ee52c961a58b5f1f051b2e45b807300da12742e58410806701cc03780630a6e2c9c46d803311762cdc59288b7092e158428d8c4311ae1bc452188b311a6231c36588ab1596212c75f8a6d114627ec54388a68d9700cc45d806f166e01cc45b84970ac22c9462188d700a6013c59388db1486231c37888d30a6a17f44598b7d11463b643654c43806622ec45b84970e212f0608f83e4977b0e1c15e82cc9773138426f86fa964b00cc45d8b2517812cde01988bb09ee102a590c6e31617053423f4b0987561b82380c7b514aa1ee45278829107e1b7c34786530d7900ce4598701164200ca563c38b143713bc360403380661c4446b403380de1c042538b2711b6116458580730ac2146c0198a1b119500ce028804f00a6)) (q (ReplayFast.packedGroup 6 0x3cde09781849e4b33d448e4ef18bda24a276cc5a50b1d3a5626d86bc9ce316a42c74e5f85121a02721c323122d38fe41c8e37949e33123acc3771e991d463ac87509c130e2415383e29bc720cc3848827140e20a43ca8a6d06ee0b0453b8fb91d4634441b18361084204642f68b4303d2378a6d7c4e51a93123c58e44bf897e12e40a580fc9a7b17243434d0585822d1a17dc3bd05820bea67ec0af00a93096409865e98071af45688aca975f0a5c1824bad82ca059c1834b958e72151a5c0c1711cf92df65918ad11f712d660e4821e965b293c5914ae983ae163a572c3bd0f8e212c3744abd97e22c7a553cfb914d32b447354a4392320b0448b4a1389063cda46dce290d79235e4a9819911fd226e44d88fc91a725642fe8952919f01e408748cb86360eb472348c7806600145b748c3991e261c26d89949177072c18248b794d2285a459c033000e001441248af881e104421383fa91570a54028c03300a1228e1608ae4913f17ac76c4745858a1d1241ac31b1f51192618a8b948c8f191c02f86488fcf01ac74a47858bfa319a39cc4871c85029616280a48cd30c443344711865a3c920bdc06702f50ebe24383ae8d8f187469e4633891a3bc2257c06b19f9102e1468e08853f00cc00380050fcd07ce363883e80e700cc0038005106901be0198005000e0972036c1650619018e48981cf1379014e0198aa680a3001c55e404f891e139450940359706264a019c8b7006a231c61288b300a60144027806f1c5601b40198329064e235c5be889e806701cc01a88c7116e018c46b8a431176014c028804f00de38ac0368b7d113e020401988c309222ba2039c8b3081601cc46d406380a60144027806f1c56102c46d8063057e3eaa031c033118622cc0298051009e01bc715806303e60b2c54d882915d507ce20588db1166014c028804f00de38ac1b88faa80c701b40298051009e01bc71588b7006a231c0c985830b0e39c41f888d311760a7c03182c9058e07cc01988c311662df45c0889f114612441548b290f4a212214fc05300a2013c0378e2b006a231c45b858707e222ec036803311861e1454d8a5b10520a7c46b8b7d1cbe227a14fc05300a2013c0378e2b0066230c57588b280c701b401a88c7116e064c2c383f11176160c71f88cf1ce2234c2f4806303e712bc46b406380a60144027806f1c5622cc6ed80331186064c0318b7d1702227c451849102f202046a482a916521ce43d2880f0196033c399814d03e60a7c5bc86331a0912be01a88c70326161c45b83f1117600cc46188b3091e1a4c20584af11b501b620588db1166014c028804f00de38ac455831100da235c5d784810d2612be4138073949e12ba036c8b700e601b438888af113d1c4601a88c711561c440298051009e01bc71588b7148622ec45983110066230c04081790152118c065873f0f7d22be25484108e2300cc4618035118e22bc45b440b9166014c028804f00de38ac01a88c70066230c20583870bd21c442c188bb0326139446588ab17d61e1452d8f7308b9232e20585e90e2222ec01a88c70b06064c5ac889f16fa235c59688a31f02232a5bec8b7006a231c5b5c3431d1d2d66459805300a2013c0378e2b070e00cc461832701020b4c52c845e965b00cc461840b0bd21c4445d848f165a20a452a8b7c965b014c028804f00de36bc7154711916e00d455a88c680e30fc423b406f80de1c4446b807111460ccc459407180de0c3c45b8035118e01c403681b30b86088a388c8b316b2228c03787111f920c64455406f80de22ca562c3bd1a2101be5d688d70e223f24037884d151a2dac3dc8035118e22dc5968b7d1d1e236c562889e975b1c44530806e96d722dc01a88c70b2e16fc34b88d6895f00cc5b588c280df01bc3888bad11b6300c25788ba980700cc461806f11ae1c44349882914aa2eb446d8051009e014c62284d11f6d2eb603788d70e2200d446388b70d2620a452a8c2516fb102c2f488b7006a231c2c08e3707e222ea037c06f11561c4401a88c7116e290c45d8b2d1d1e227c56288db16fa2eb471b4b2d8066230c1a4889f02f200d446388b7148622ec3888ac511b638dc52a87df1f852b1601a88c7116e290c45d88ab0e2200cc4618b2d11a602a40bc8521158a2e0a388c8b7006a231c01988c30e22235c457ca43090622ea037c8b7006a231c03784810e22235c19e885480df00d446388b70066230c7e488d700de0fc425788db081617a42c085970b8616ec34b88a311a620a441982a91f2229b438488cf0d6622bc1bb8a771092300c44f44af806a231c45b83f10066230c46b8f9d095e16042cb85c30b762f7c34b88a311a6227c41982a902f21c241f5836f0df21b6a257c033118639c471f88d3172e233a037c035118e22dc6128fc9006622dc039806d00de0cec257841080df22ec46b869310522954413879f00de01b47e58b7d06f2028c75d80ea9f97235c45d803311861a4c41887e5113e05e47e14fc9806a231c45b80331186290c5ac833d1176228c747889f02f23f0c3f087e90f721f143848e3711b62cb446982a917062f743994fc7801206b443a4fc38066230c028804f00a62df42a384e509a23edc46d4fa7870e2fae1888bea9f3707642c94f938b7a3b727c8c5ed08153e2628f84d50a893e0e0c585929c7f00d446385e90c2a) (ReplayFast.packedGroup 6 0x11ee2cb89bd214e15d463c87eb149e11ec37150d3a172434c2be90cf21bb1ac466c50d7809a42c44ad50d3a172434c1fd83a521a201048678009021e133435890d6a1b30eac86c50db86ee324286bc007052e33dc1d586ad0a36064c2cb90d70b8a436686a857512a626c44db8967136617b455350d78a36165c85390d50ae9429e4c490a7090a26f286aca7f0fd5434e1fc83f50afa108c867d0cf21a3059c0af84cca19f001c029828f032143363a2895d11fe254c8568956a19704a408750c98b8242fa863c9d913013f860268954847f017c02e80090d6207540c88fe1047e00fc08784cd08722ea2862c9b713922d9c4e250c385ba0b8c19d8f36a18301f44c589bd090a1c1a050c0f101e604bc05050bf809a252a85ec463131542ee1fa8ff90322010c11f50b98d6a42de02f805d07a141de83b8988a15342dc3f790a8a16b42d485bc84d0dc542d63f789af216715d459989290332243a858cd150d2142be4e189b51666272a856c5f30e2142ae4148a8d153226fc4d78b33119a25ac5c78928a15315d44d750a7935e31e44de50a59a2e1a5a851c2b50dea1a0a58cc3d516313b561a38ed4a14333444dd90931d99427e1a382dca13b14844d6509b8a42269284cc5211351425e6c88ffca12b27244e289b7135a17ac2b78ab9172d424e42690918fde15bc4d74b139626271a847c9bf139a26ec589908d8d1e422e4139089949e421e55689a49627270c4c88b131355421629089aaa107209c5278ecca103273c4da507f95ce1b8a83ec7eb1432293c417868f1ed2270a83dc4e5134941e629089a2a0ef13944d150759392272c4e28ecb136d41ce4c4898d131e3b2c4c850719346269c39889aaa0df41b4474848b130d41b6241848711d92c4e2728b12a0d727e435e896120d313944b24b0987fe109c1fa4823802e0064186805700b2015471590691046209c5278b090c5e01bc14f4823802a1a4c34884810b2e41ac41b848f10463b8c40e506b8b2e120400a8e69103941a6187831706123b9a833c6bd0cba419620e87d6a0c713dc24b844f1d9e418679b8560a0bf057403c80baa0bb26fc26d8998a0b716ec55a4b59834a2d6282cc329185a27ea3c3c44f0f0d415e2de8fdca0ab125c8235053834e28b2828c1af05c92e065c083e8a09f16ac2c7504d85260762825c0b106a541262f68af0a08f16a47c04ed79c9217ac76b50459212167c4d4504386fa2e2c769ced306c541062688db8a07f0df4648503d81660c2a81dc49311cd40e61c383e4a06f0cfc01180eca06b22ac2c950338b56164a818c5fd0d7940be0e785b10b2540b63228643118d40ae31f8641118d40a6342867d04ce0ad2813c7550e29409643b86809e9f3d3c422502386723182633c2a918cd408619c8750984b17b4612501f8b3e243280ec3771c8e1e945368a4a856f088410f8263056d406e02283f308dd40664bc898316da25f243ac875013e00fc0dc5017896611ca80ac49b1f3a11ca31ec1ad05c109e65378a76849318f41588680833f09e4124819ea02718dc38e5011812a0b7a3a8c1cf06110f56244852109ca1d4436083d505a2209c4188a4f0fca0f765f38aac87ab14841ea83dd182a2ab23a8c4e50a4220fc41c8843151a293c3f282d1155a0f6c2a346758cf619d413741e3870e07a41f182cb1eda078c0cfc1c30ea2067a5c7c3870f4e20fc4268ef907ca27e458b82511be2047c5c7500f866a05e470b500d95aa2b5c25485d0a0170f8c54e82caa0130d0c1a0801ea00f172c24e83410d4d401619c8f2ea007400c472831d11c1400e19a832312654006479833512d53a162b48e850abd3ffe0d385869ffb0aa43994ed5834a0b721adc84d10961ff4391835b0bbd2ee6414882714da293c7638bb907823a8c76a871d07012ee64138a4f1d8e20a45368ea30dc614ac38e89f717720e026f1c3ad1bc508de11b80069ff733e42ca4ff983aa071c2ea4fa185ba2f941714b07960e1b82595c927131624344788b2b12f5095e12b8fa0849b094c1264ff794a22c8a7fac30f05c234527f9c9af0b3a2432789c9b70b3a2452019c0331e253c860198f209e5f00cc7974f4980663d22799c0331e650006019800096df00cc5b74a73806629ca30cc0330c3129ee0198a7a952f00cc54b40078066001a002c033000928be0198a2e90ef00cc43b450b8066142a308c0330c2121ce019887290df00cc437401f8066007a010c0330041011601980449fe3095c1c84fef968e0b427f6c5af0c7e16427f5ccc513413fa6019850309fe01127f3c1311dd53f9601984a5068a2cac04c847503060b84239842b035e01127ebc33b01323f5a7f1c26b05c538be0198e2e9fc310ec5d44fdf806628bc3154fdd806606cc76e8587085a3cba7edc3b712d9378e18e8de30d213f66662848d14c13d060198f409faf3bac1708fd584d204e41d34fd384da09ac1724fd19c9a3f3e1398fb88e571cac3a64b1997c220c43f28827149e20a45368521091213945a98c9f0a8e2c643718f0d050605ea7e6c4e5163d3f2e66d8fc9875a378a70fc0331c3d3f0e0d982e09f6f0edc4b84fab852a07627d4c47308ee125c1fb4f9d8066141428480448dcf0edc3734f918b321bf211dc28f04753e0601983f11c4216042c38895085e09ac0224f738b6a163a467c15d119d19de2b186770ac1))))) (q (q (q (ReplayFast.packedGroup 6 0x451e8719146a01f1a3c4148a6d0d8226b44b8900f11f1453e4da89cb1f1a271a8a6caf9021d452e4c48b1d136945263f98a1914b620bc347845d1321424635e9091107d451e54c8a6d0d7a4432087c6b1021d45162d4829ea2873d041715141928624444b68f6b125544fe18e8690903b001440e513d9d222132087c6b5021d40fe4ad89c31396271c81f892ca11b431c846513ba152431c026868f12ae256489cc6311f5d44de4c0868f10522a34536892712fa26fc89ac955057e0df46de8b8aa267249c0528954a0870afc8215131a16242a2897c317126944b62428836a253192c0375123890a25ca88dc42307e942a64ad8d8f814a24b22a8ca4f0dc1043e356911b22460f4402f90a905120a3c1498297079a043c2be8d8f07e20fcc02b8fa308e6132403d82ff0162165429980210aa2086424c85d49f47024c04883a304de01126c7d11b0a360f34087857d07563e8c2dc85a70b8216fc8948d8ea2572574052892e9b1f1b8c42987091376257c4a5891d1b1e240a894c33d05ba0dbc4c186e3109629b435f89bb0bda25f27d1d11b0a36448c1e88293052e0eac2cb8fa30b2a26f4371884d151a1a4449381ed065225827d1d11b2152448c1e883cd021e15f47d1833b05c2022c02b511d8a3607b44a689611b6a24127d1d12307a20a4c02f8533079a13242be83ab0b2e3e8c18782ff223a100c20085bb0de6015c7429127811e01ea88ec51b10f626027d1cfa30611446e89183d100be33648548289051e0a4c14b83cd021e15f41d58597096a13343568b13223a11cc22c83f107e6120488d805700f204241848045061e091413783a3067612cc2ca8537130226fc1b78697196a20a44198a6d0e122eec45a84210fae047c1f28968a24b0ddc4af512380ba3364868511d879a043c2be90a907560f4402f82970526336426680f71626447403c81090612165489185bf1d1228e4864869f0d36109c2af5123861e15f42cb912105c60cec879818507ea100c20085bb0ac2423a890c9bd0d2220a4546879512d2249c88f88ad171e257288fc2bf06e20d8a88ec05707a1043e35a86ad021d235e46b8918a207165c53590ef218e224476585b71efa0132877c9bd210e21343f78a8d221a1a3c668856f139d3b2e4ab895312b625444ac85211d9542be2668b1308e542b62f98cb494d71b8c23dc84d0fde2a3434790ae821f11ec85690a90756165c1e883cd052e0a4c087851b14d6440c88e8499223e435687790d52219447e2398a391efa024c05b511d8b2e41d42ca85cd21de100c239809300ad42d63188c4094d742b41e8810f0a360a2414b805f079a0eac2cb85330aa244742e385ad0de22a7c85a895d136e25c44978a6b1229447623d90ad07a20a5c08783ab079a146c14990a9223915462a885530d0544762cb8595137a4364371830f109a4474546847309021a3a88ec30900ea015a876c95312ce242c4d188ef219f43b473550ad80ba433a087c47b00be016c14b829319b213345898473021e100c1e690ad2237128434f8309223301e405b50ad8b2a1732855c82f10821a3c7dc896e8d3301344ab895312ba256c47f90ad1231043e23d805b162611cc240828905260a5c02f90a90756165c1e686990932043c02b80790b2a0c244de830f21561a3a087c05b1626015c7d48109008643cc0874699a2261a0c34c86f4a22f255c4a9895b0e62256288ac34505bd444e200842708a144461d1826e837706ec137510f8b660a7a23dc6b508f527764ee8945062225ba4eec9d313b9436686a86e3109a2a3434890ae88f711ec86c910982be0f4286cc47b074a311c26650cb93862d344e34b1380ee432a40ac9cd1626272a23dc47b102a0f3414982970b2a1ab41fe83a50756165c1fc84030b96442428d90d50dc6212c536910d21de442c86c836f03262e32886c9b7138a2d344e4510b99a21afa884c4cd220e157c2b0869b1a9e01e418451078dee2a7c7f0510580b6440e02f8532902b11ec2e283f888f70a4c14b859507fa20542e68403080e0a4c14b85950b9e1ab414483ab0b2e0f3423d91030a3643bc83a5103937a1bcc2af89cd211911ee19c8219032611ea40ac293052e165440a90f6a203264c5f089aca1ef165c35690f7216726f468b869110522a6454d89af216643fe4ae892f12e221e448a43fd8802109c1fe4815902a0f3287bc5c907f1205614982970b2a1ab402d83a521520eac1fd8041008643cc08790f70999043e08788cf00ee297440a50fd9a9e158287bc5970d5a26f428d90d50dc621344258a8d14da1a4418790f921ee43ee0f68992a1f307b44c450f799da43d60f6898ca1e7010402183a6a1531ad485450ef99a21b8c426884b0fde29b42b786bf21d7259c1c38924a1bb06a413750d3884e0fda85cca8d0d2142a685c90cf000e0a3c02990a90afa0642867c16702be437426650a98d620a3c149805b21a642e4004859719b243ac867840321de06440c9851b075642a2878c2a912cd43be26690cb08e5433e87590b919b2016c00483f70082043c26690cf0326146c1d58597215143b66c88ea8a1d70a5c67b50e399a2438c4db50e9936e271476589c8a1cf33442b986bf12a60df449250d38d6a434a11ac2350321439628d89af0dc621343f7856f19a2438e4e285eb139143868018690a1bf2134853ca8d03d9) (q (ReplayFast.packedGroup 6 0x432e5ec8d011efa34525ecd0d90d2237ec414867b9532226a120c52f0a6219ec2e9851b0b2e3e7c46382b103960c14187833f19c226f400486910482209c14c8a4f17b119ee33d8b6f800a2dbc028830c8cf719046f2466f88f6146c0878597098619bc20185af0b9219ec86589bd14d6435c3478f7d13992cce34c8b330642243a865c9bd14d63404348467b8986432c33d8f7d067627341838305016200644c58b0300fa1c1c4de50cb8a3622444de868f1052209c54c8a4f0dc6452469b8857966626fa337c59710ae16c433750b393a6277448b4a6b9052209c54c8a4f137e226c371466fa18e19bc4c048578b2e0fe4261851b0ba6215c85990bf1efa12045358dfb11362864417868f12b60ef44a250b3912e42ac4ad8913128a23dc1de831f21b142ae3478d011052436454c889b1bf725741de894691371a641de889a90af0fe442b848108d612cc889833b22ce0c140c5888290af130c23990c722263df40498ce10c52215a649c0f5110a324c0784be5880610042af489b9136254a34cc6991279273e451895b1356251429083bd14d5228e3478d011052209c54c8a4f140e2f944e7895d1146251a5f2c953114624f24e7c6991146226e59989568d3333fc2b7467ba2be0134866895a8cdf1a3c4148a99137e452c4dc447b821e11ec8888597139e1a6420184010b5e17242b0855f0cde19ec5f281dd87f60e9402184cd1a9e10f40aa8009000a077412082988d3344442cb8e9707ee0fe4266842721e603dc744848108d6126c44d85b1137a1a3c4148a9914da1e544d78699137d226e1a882df229a226c414868f1301226e54c906319e2226c6fd90a3922a2f8c497506392a6235c2ba489b8f2a2a6c44d915d18b93a26266856102aa42ba4e7c5970422100c20085af0b9215844e78be597ca42ca69bcd3712a52f9623980931efa353c8839062939f08442d783fb074a010426688cf02aa0c1c0c2833b21ed084674b83f7099a010421388cf061a0c1c10885d30c52162c0eb8019087a0434002447b8b2e3a2423d8403080e16bc2e489bd137e43348af90a317ca133c4e78af897cb3df45f250a3a1c2417e4138a4f1faf426c6794be587f60e9485590f3099a0c3c801905f05be022c6a780f288f73a242cb8e9707ee0fe48638043084e10ac87984cd01ee11ec2d889bd0d1e20a44138a9914da1e5452789af0d323bcc4d646998ade33fc8648b330d7631744ab447b9d2e431c2cb86990ba62f9423582e3032606e40c585951fae11ea5f2c699215e11cc02d8be521460b7423d81931faf33c44ad8c7912a53a260878fd71d120104211842b211713344678f9e9faf165c37a810f2276100c20085af137a43348af908b099e2be42368fe91fae22443479157105229b48648d239a462572845c9bd21963df4448868f137e20a48458a992292452e59989aea293255c1d8896aa1970fec1d28041099a233c8658306a277043c74b83f70ba60104021842708561334467830d0b16075c8515137833224ba888c4f715f1273e23690c9107e1fbc5469111136a273c3475111966615d44e1890f03263fd46ea510780ba33626fdc953136a259c492911f1bf61a3a865c30f137e42ae4e6804f215626d44c490771055013e4e1898d009e269a855c5f31666286441790ab0d1e256a864d0910d822c7c620508d937618c44dc50718b7217141fb500fa292403c4c48991131e2d9c4c6500fa292452c41590ca9d1316f42e483f698931484838485f925e251c32488f8821f1ad408748219056262a2b3c163118d15464a085ed1285043e358810e84df29c4347410f84de130c0874519a2d607b485442938aa220e2147c1ed131509be42f810f04de13dc233850105260a3c1f8910721910a3e27b83f10756165c147908d13010bfe19c82e0851f0f342d584f708da0fc42be83ab0b2e44ec7f4850109ee0b847eb84c505c60bf417f889700f6097c0c8828f10410a4e087826f10be15f42cb85a50b720f3427b850107e211b41d590c7130244dc147c50109ee133c1d58fd705c60dbc80742898152238a137c85f0afa043c215859715f6312474484010b5216ec35683cd0856444409b8519008a1bcc2b381591e6e0f44149828f051209bc1d1808b0322015a888c42b0756423c27e9111008945ae4a680a5123d4446379856702b206141e89167051e0a248885169891a121447450499226271c496904912dd459e19d82e0a2cb0ddc4b0485f8d62217a8b0c52117e5209641087d1104a4584005516382c6057c03d8054a2c3224c60b515d86fa0ddc48d514d9a2e33744b7509192a629dc4b3485f821e4534280846709ee133c2cb885f22ba17142e585b32122441e1e686f7153d4246026895712a625742f9909090bf043c8a6850109ee133c2cb9153229a45742008407021e165c28084f7220e3fa4236885ea2bf223c889485f87560f4437a816302b2217c4489156a2bb043c8adc42b07ed455e23d868304c6099415982e3222511ee317847b0dc1444e026895712a625744ad88d70be61fea883c10f229a13dc02f91130856119c28084cf07ee455c2e285cb0b66441c1e65159832615d28abc59705120a5c37a868322a5455687186bd228e20fc3d287ef0ade254c49e8967136639fc4855153a1c6453c8a388290d1e273c2b78a1910821af48a8c4891359) (ReplayFast.packedGroup 6 0xfd421390e6a11f423484789cd102a1a3c49a8827077a293c865415d82ba1332599d0bb00ba336459983f5084e165c873c6f321e63d0c813c9cd102a1a3c4eb8827204e293c84c90c588f618c48664f438a6243142664b338b52165c37989bd16663d0a85dc05b0afa439c2e190bb00aa02d47cf50e780ba336402d857d0b2e439c85d8055021a02d426683070a3614c418789cd102a1a5c414882714aa293c765847b1cd643be3bf8958a1cf1bcc2cb85a9166643667a18814a19b215c59190cb96a62542862c1550ac942ae04b8472a12b025c80a4f43939a3d0a841c3b120fb14844a8507592d20ec44aa507388e615a479b80dd011a03441858ff90031412e19c82dca04f1a5c7fac827149e33aa7d8d01506a13d0e347882914aa3b2c4138a4f1e86421c19983b111fd3d0e34b8829104e295452790871d960ec44ae895107aa2532765c96112e234844b24daf976223c26c9cbb111cd33de8b48991090e23da673c9691f622432670c387129131266af88c0809f1ab40274bd9a04e067244dc89b126d2dbe383812316392ae62b9865f139f43c4485425d85822512037c06f19ee09721bdc37b0d21228e03a801691370eb44b04699858224fa027c6b1009d175e18b832f11c1173e4c9892f165e23e2261c1a303210e960868054848317f45c542179446222a0e6cb6f03960c14186833f2231013e120810f0b2e013c82583a508b2438c2cb84b5098614dc0e685b72156146c83a908d0dbe2134425884f0fde29b48a388130ade1afc4628953136604941bf9066842306bc16e41cd8a6e11648718597096a0fdc0208427039a12042358211042e256c4da89c7128a15bc1de907c842f106c87185970d1e20a454c8a6d116a431410b86bd0d7e439c09282530fad08462e690e318c20844187851b222e41d455385d6839b173474b85971d12146c298852f20ea44a40e685950c5e173c86686df109a1fbc5468699227e257a2e7cc610de60cfc74244c3898616dc2cb90ef1b263b2a261c3a50b9a130c28d889b0902173c630833f0965173e83a8597219a173c347489b8a3641d42cb85cd21c6431c7659103154e175c677867b9572226a2ebcc61204645744b7830f1969173e414867b1501130e1fb85970b9a3a5c1d28211098612042358ecb042e173c34788a28b9f438c414882714da293c6778521135a2e2c4914217a1e60b7c10b82e28987133423990af00ee017402d80550c9607242ca43a587f216dc1fd8041074a438c2cb84c32156146c839908d0dbe21343f78a8d0ade07b44da44c5890a262a261c5970986146c4e688151376420c34744c38b2e13348779095102a3b2c46783bd1f3e24dc6d7893a809f0904087804f0bae100420185cf0b2e130c8888ecf098a16544128e890a36432c186830500ea034c67044c58b9e175c2cb90ab0a3614c4297912903ae432a261cf430bae013c1f684010806173c26191111d9e026c0498045098a162c4128e890a5e192c148805703520642412c43919b1131620084031a9e131c85544c3809e175c20185cf0b2e131426184731efa024c4e78b1b0b1610ec18683050c96005c16c8cf8898b013c2eb84030b9e165c67384cf08da3fa4262914f104a18bc2c58bd911060c3c6248c2897b306a40c8825f05c520968a78595104a221403d830f06022f62412d14f104a2c6c0d48ff517b32f64624cc492131339e2cb84731efa026c04989cf1636162c18688cf016e441c2664b1b975209724e7c891139d228e84290cc809f2be42cb8b1b0c5e013c7a190a922d643dc28d90df0dbd013e58d862f15f2175c8718597009e42ac28d907520e61b7c426884b151a29b488581ed12b60d6c4e1404f8b9e2c6c2c583fb15f2013c21d8ce70c95013e02083a50bae173c2cb84cd119e273440a830d1146013c004807721b12c6e57c85cf0b2e165458d8f4321ee146c298852f00de075c8548d1517b143de2eb90ab8de62f927a1c04d1d952c6e1fd80430b9e175c2ca8b5f074a2be420084030b2e2c6c86b8d4f00ee022c266851b0a6214bc839912903ae433424290aa9a9f097467b90fd0a6214bc0034b1b874a2be42eb85cf21c6165c7a18b1b00ee13344e690950a363b2c553900f20d241ca58dc59507f601041d28af9080e100c2cb825d013e075458d804f0a3605940ad80f3102a0c3c5ec404f874a101c2018597099a353c46780f3139a205484a830f201e2f6402790770e62426258dc07d1626133428d89cd20e63b2c58d8cee9e87173c1fd859721b200247a150d9808606e486bd0f305c53d0e2ca90e304ba062c17082e3139a205484a830f1e85412e267911122a5090635882409b6b25241db8930966714c45f24a6b8a4224ea521c30d060a412c00b49d39a3e33aa42bcb5312c91e865e38a428cdf24344aa909b1b6a25a223dc9a722922ab2120c6ad021e165c23d851b0cde444412084030b5e17243d089bd14d6432c5ec8cf3137e21343f78b3321f11e864de91110a62146c4e98857061e345c4428f7d0f41274e28d83fb008643cc42b830f1a2e0c145af82dc90af436434891491a6e20a454c8856848311ec33791110a36043c2cb83f707f2010c12090d70b6226f45358bd90d1e120449a832311ce3df44e950d78a36165c865d0cd17b2432c24d8d00a19b256c4da89c3139625142f987cb19d1))) (q (q (ReplayFast.packedGroup 6 0x7760278a6907f216cc2e585c50806165c0ee86f7153e1ac44df898b02ba45520eec04f14d20fe42d985cb0b8a100c1fe810f0b2e0fec690804305761ac432389bf03ba146c872867b01d1077657c81dd0ac13486021833d1c3634065af90f305b9131e66c84c700ba10cc8304ce3814a249a5f4c2c119c52c4e34d83431d092bee4d7890d12d221e4493488d861e2232534cd89009d208e4b483ad127d20864c5815da0f626fa03cc2e305ba0d2404f404f809e01e40ae850115f616a42cb89bd0a02133c410415d809e05742d48981009e057403c85a915f613dc2d585a90b4a133c2cb90c710461a3c4148a6d0d622072415ca6914ed208e4ae891512e2393c4d6415d82ba26f213cca7715a22c8a0aec079099e013c2be859702ba2bec23684f7218e1a3c4148a6d137e2eec1718a4282bb133c2cb83f10b86208c4158b1304f20572415c82b12990576348833302b92c4e415896094871b048ae8919162e25224f3d15d19c224624ebc0b3118d208e4158992903b1b0435e8c410bda19d64ac8a7712d90736199896882bb07b448240798d5a013c2cb86b100f216ec2d285bd02ba073433a90c71302417c3474675930219d426590b110522a345368955137e26e449f8927077a44d233ac8151a021a3c4138a0712aa19be49f88f10a3302a46b441d192ae27144d3896b121e3aa4479415d809e01e42d285bd0b760574358810f0b2e07340e8866f130107462dd89810b2e16ec2d285bd096a207429b84590b7a16942dd8597096a0e8c28c857d093611cc04b808d152e208c06981d1031e014433a844b0a5e157a069c30501a60c3240ec53708b2260426585198a32205624688e68a331a3c414883314da1c2445a851912f914ce73a894a8a332554486896920ea23c419989bf06ee3ee453b83e504ae17e40b987d68997126c7be44c9823e0faa22bc9c5134e34844c641cd809e01e42dd83f5223616942de815d0afa165c0e684568963001c40e4457a236165c4c08d170d22209c52784570a36037a22bc597099a03dc4f341cda1ae2c4c266851b130244744138a4f01bf41d4371407982ba1ac4027807901bd03a667790ef12ad037e0e6857d0b2e037c2d5898101d20fcc7a190c7130242343798f43090211cc22b851b1852400c04c90b288af157c76890ae81d3260484686f307ea423c7a1842721e612042af851b13ae30a206fc0df07e6115c07490ba88af256c4e189131396271c4b789450c622c8c6c88e7e81d303a428d8ceb109a2a34898868f21c212047be40e98de612c42af80e908ad12c621f8453086642bc24090c50d1d03a6379855f08d6126c5f440df87ea109c8798981204e1bcc074855f01be115e2409131225608fc15c88291de217b4536894913f22462074c51b1fea447206fc55f0aca12c406f80e905c107362d483f10b8615f42cb86f321b22f940e69133061e4304170443d9e6e158a0e6c51b211a30a44de407982ba1ac4027857d021e146403c85ab087a42342cb86f313023e7c0e68457218e2b9c86644578a5e115c85784cd0936446222bd08d0b2e10cc83984810d1e209c52790750dc1073666c88c7039a072c26683050a360c3c614443da2360fd4020908d0b2e43cc8258927130210f428d908a887b30a436f8329109a429c4b042b992b20294495423f92ae02944944079809e043c2be86b102ba146440a83f30baa290c22b82b900f208fc02c88a30162405a03cccd90a6644a426681d71ff601e400b42b98c52436c15c9129048601641868fa30b1601ec26584c90879290e379804f021e15f4358815d0a3220541f984590baa165c25a853721ce290c297823f00b2228c03c80b108e613342408825086616542b28301030a0b84089912b21524294414882f218a29b4409806b1de2255c4ac89191d4218c42f690669de3345c8ae80a5196a313e778892a94871bcc40a85d50b2e3364894845303ae41cc2ca848108d6126c3179119016e1334004851b14860c14171830f06de1b7c4268853151a1c2434b895b1226271c627896ea1cf013c087857d0d62057428c881507e617542cb862921b60ae489482430a5e0164183830d1f460c3c2c5847300f61204265843d087e431434b8980a18b20bc4138813149e25f44bf86310dc219742f68d22902b0fd42cb86f321e6439c86388150d1e20a48628a551392263c69089a8a1cf0fd421380412236175487388cf099a14bc89481d70b2a0a440c888a305c6290a873d0db225214bc2af8565060e03a425850db83ae0c3228cc15d0d62013c2be810f0b2e100c20083f10b52170c28c50c3809a254228cc6f321b2157c2b4851b0a5e423436f884d151a146486181311d0a459c068833b01160c2c00c81d100a10576027815d0b4a2cce2dd897a963725744a884e51299279e83a912082bb1ac402e8cd902ba013c0878b3307e60fc42298b1b0b563e7c4f34f43a11a24d43478827149e27f44a549e78de63d0c4f3908d2199279e863884d151a279c4c0415d82ca057258dc04f021e1ac459983f10baa017466c83f308a6016c325857d0b2e1bcc15c8f43163642ea865c3b7129142ee86390bb2132421434790c5904e293c86250bba18e33ac426884b151a29b4347895b1386272c4e390db12dd2c6e02d8ba91636090c08680b51f4601ea599c05d19b2165c85d8b330b86) (ReplayFast.packedGroup 6 0x2894406517389ca236a769c2c106ee3ee41d68ed2a2e3189c0d5858897af258448d8bd711c945be0d982fe8d331a643e3516d92d60c744a05169866a237a095c269025601128afc3ad142d455e0d7904a9bc723144d9895312ce378c49e5155a122454e35e86c111a617f41bb896c903f207c4a1514f92b245367dc896ca2970b045a25147890a264a0eec1dd138944ce4b889ad128e44cc47c4afb95f6255289dc2c106c544de4b38fb912a544d68648b1b20ee07742f98fb912c23f344b2513382f23032898d15d0d7d2a2e07f8a8b0559418601f9060a25f259453b8950a25305040be51218f1a20d288ec3b91cf943163fe8a2aa0b325a419489269fa71ff47a9427f8d5a09fa3ecc4a5068a02540c18caa87af3f4c7f443bf8d624232147c0310fb213ca11cc239032109fe13f83bf137a0a3c1eb89ae9c6313a435e43d78b2e26ec4df8969134a426c71885fd1052209c5368a4f21b61af436f86e309d213ac31a83bb1b650a3e13f86f3077e26f42e68597051e0f5c24b84f721163b3c237809b08023a121ebc9bb135e26fc493905912d10a3e29b827f077e26f42cb89bb135e26fc4c58969223a13b42fe898b11920a3c414882f104e29545368813149e436c35f8eb10cba199c31a83d7218a1b8a88ec485182d4466097813105bd444e24f8f7ca2230dc419483e2a20f254415f8922a20701ac033854c9a8f351c48c50fd89d2181c35e4211872a084287cc60906fe1afa87bca6d163e25f2878c951177e248a877c95514ee25a213fc27f0b9225ea13fc27f137943b61988e44a1cf20fc5c78d598772356240dc0310df61ecc4fb8445103543761e583c91c5d08ce11990dca1cb019c03483e89c3f001470f46598f5e111213fc6b10cb109d66df86e104ea09fc0fc50db8c1243661c486bea1af14944fb86fb09d60e2c36050d5884215ba5e0c8330e1220a4536838b17821b025c2c2a31709286e1c78a1a9ab32b1c6ac46598cb226e2862c52d090a27dc37d90a789de3ce43604659877e165c48689af0cb220a436589688cb31964852c6ad137d417e37786da824f05540938184a07713dc7824c2583323e621dfc3bf13790d6e425835b20bd2cce59182a9184a213a1dfd0a7077d14ee81d8972877f1ab435a8b330d6244cc2cb907b0baa0efc852868e877f42344138a4f20e62ae40a88955077e26ec29d89bea00b4014879904aa1830ccc19a88dca17725345918960a16741c442550b18ffe213a857c4ef09da2d0a633c37718cd429e2e1897aa14b429c85240b18162005a853ceaf051d429624089cd13d6224229dc53b13ff17b44dc453b905229b441788131d921af432e841d0a7627fc221457b8af6185c79742e5812a0b92850d12f1239418604d9060a1270df415f8360a11f0cb419b88dea11713dc265507b8af2013a839d08d0dc141c63fe85dca0cf29b44fc506387960f240034ad395a61b82830cfe908ed417e5368c909c5f0014717502788de11dc04c84b2a02f23345c789c49ff709a41d44ff59ed62b327f0c96f070e24b27ebc929162e25aa7d1c5f312cd3e7e4b9848f12ed3d0e21d864a9de324ec272893683bb07744d34ed5890e239a768c33905bd3aa648f819912093a5e15d86e29d131b8c690877f07f139d64a283b712dd393e4b38acb127937e61c3896893c32784190c31d064224026a7c43508761a0a690c96b1596250267cc2b50d052c4e2f989b89573423436f4a6992820edc4b5488d8be625e234fc43b0b2908c611881908cf70af44a18e4911f919d689b89148c8f0af46fc45738c6227221fccfdb12850aee4b483b7127d08fe1c38c90809f1ad4027423592ce17cc4b541dd89ca2632087c235000d013e3568a69009e077415d810f0b5a16d41fc86b1009a08fc15c895311fe24644a486311dad0fe62d983f7085616b42da859707f21a7c2b943f98d623df41fc43fd8c62255a1fcd0e30dee2a7c1fc89b7139224544b88dfb198627121fcc3f9213214844d1890912ca227c4d343f9a1c603a43e590ec821f0aec02781dd14d2043c1fe85c71fc241c42e3804321e60fe4235869f05bd0fe63588eed0b2e191c54f83f88c8f1ac477685970d360b745af8e1b07f30fe47eb43fd857629a41fe85970d62260c84d90a08ae743cc37b82df08d61a921fec04f0b96100c15d8a690dee0ff44df86a512aa26ec4d7890d111a249a1fec2bb009e29a41fe84cf0b96100c37b8a9f137e165c84d8ceb109629b437b900d21da3e3433a43fd8576013c2e5840303ba29a42cb8f7d0d62423486683f9937e213442987ef0e12452c0e842bb809e0774534810f0b2e444424c82bb0b6616b42da8e9707ee010421386b11d12146c297853122520fe42d686b121c616d42cb83fd19d621343f790630ade131e052892487fb2c4c1fdc1d706090fe624c8ecf0d623a2429785312252146c8718d210126353c02b862f19f2064c675884d109e1fbc4098573157226ca15dc04f03ba12647678a6922220aec83886f10082109c2b486a501ba3a1215dc04f03ba12647678a692222165c1fc8e9707ee17442138e890a3614bc298829f07f61ac415d43fb8126015c8798ed487f3013c2e59133009e077424c8ecf14d244447be84010b2e1ac4871908d098e3a2428d90930dbd07760ee804f14d20fe42d985cb0b8a44ca15dd07521a9)) (q (ReplayFast.packedGroup 6 0x18c4858464b852e192a922c6310bd642c62ee90b10dc145864c38961159a24da0eec9a7138a07748b0524392ee25fc5cb897ca47b46ec91e51f9931247e44d15241924a0af449e50358b26163414a864a80df40d4037523f8c62263291ec3b7197548ee1a08c60a473164c455858ca46f10e42c651df8032164a770d1bb23bd365637885c71dc10f261a083c881cf1a6434586b51b2a039a56dcadb12d148d64db89c912e2245466189c4a46721343e28f7aa46329542e7522f9d7223d2916c9331ef623921d4d1fb075148ae63886e29f4733fc53483b71f450bde79382f701522392914c77d17d5489e9118581084a0112798c2bd1e61489678683e4a447161c135858095b7423456d52218696335a466c8cd1415487e4628a0aa43b0ac40e582209f9b13947e6521b8d0e19f414582b4a33713948cd4fd78be624a27e6cfd71f9a486c4b3519ba3362c5a90dc6bd162e3f5c2f98924a34b0af48d252198ce60882865c411081e109c22a42f585ea35a486552178b820d1c8f552159472014c53c521386823bfa635c34118d522ee4e2892f12e2272476b891487930f2445d5211909e204c4dc920f937624342f58c5ea41b0c4418c88faa32b46544954b5d86222d72905c3c90796014418443a984da0ea2904c01700320c22903cab30d8120864c589a5090626bc4dd89bf104217f42308ab11739481615e8d1ea407139429086e3141a11828fcc48312ce24f44db907923f223ba900c3cb016a29e2057c08b015e01ea8ffc3470b960ada8fec61d18c947ee020803f0c5547e6272870aa3ef00fc0da886ea38f17048e351f59e823d2416f81b5012a01128f9cad1162d47c64a38b6b1305470615e8722a23b0eec88e44e789ce05d60ba8546a34312a4852c5cb23411a6634586b50d3131be15e83b7234d19be2e28c6e81cf255449380e70d5a25a44df91c10d5a26fc37885b9238a19ba42ac4a310a9039e4b490a5135e039c28d8aa70be61ac44dc46998d3226f269dc2c11a7547be52a8e9ca3db170c7ee51eb836646fc0efc223043e0a1c0ef478982f20c6c3c3878918191a66073851b1b2a26944c5895512d2249c8828c471cd6213442587c51706028c53c8698a3d321343e28b82990b0d1c64251e791de24f48f2cbb117921e1a5ddca5514da2eec8cf51e389ca29dc41f91d78f723a72834cfb920d21af26cad1d70a3636544aa51bd8b8e46f28f0c967162a23ba8efc32711c147761a58c6a9eab172c7aa51db86e20afc58a887911b946c637585c7236147662148454a3af039c4de51d5894a113c65b51a5870e4692389c6370e250d6e2f6835a87033a8c1c04b338c622cca661c5eb198522de15e88b6a3a714dc3a24e559abe395240dcd5f10353ac60358eb0a06f16745c84df180d237c27e5c31d1f953f7e81b80ee942713445094f51857e3d42779c3551de510be2178fde93bb0b144ee403384da00ca8e8c06700d20faa291c52302e2151a36bc6d7194a00026c0d06f11ea42646c04daf9b5e24fa8e7c96111d21e1c49b51cd8d0e32fc22840e78d5a039a8e5cdf50599393653b82731c9947260d9904aa37f06b47994b958a422e528dccb6b12f546665588f1e916f020418a88b681cf039c4df4ee1894e46f2073c95512d2039c8cc91bf2382319c37891b9238a252c337c9691a86471c66e8ee10f1a19ba8e3c1b3068e3cca770c3b106ee1e9c41f884d07c63ee4370829b0bd23b828e2c4a706921aa28dfd1bf12a92cbe24387b9165d46fe4b491bf23831ac48e051c3894e2aea8e0c9b9137642342f68b7ca37f466463386f1237e352c4aa88c9131625a44938a1711e146fe3d08955119225a4493893f075a469e18891a6a37b0d2c3544a178762285a8ddd1ab0636237a8dcc6f1166146de1318686a36b1dac40c51b3835a28b28d8c34b0d4546be4c38961123e23a41d891ad9cb63644556515f86923a3a723c34b1d1d226e44d893712c223a418d898712c224dc4748e47151f2a3c3c340e7937e26bc07389549a870cf435143bf85821c8a073c0e7137625a42fe83770d7e20e452783bf1645285e1bb82bf23491e1e160831b22bd039e8cc86f118ce039c598894a81cf46bc073834306820cf44c5915d124e243447882bf1a85039e4aa9199235e0c3c6338969127e0eb416091ad1dca285c478897b0de2113c3c380e7082146be8cc8c670de21aa48d6c4a312f546ae188831511c946a615f91729bbf42746ef51a78e462e3a8d2c32701023a467488b8ea3470b043e3878b106946664109198825701dc16f82e121e604aa094c269008901de03b8129013d46861a586a6a33f287416f519d9486466e558845ea33325544df909b105625a2633c6ad18cd465e4a988ff1232252476b8956a32b24942f58928a327249447d8c5f1235092e4b38953124a26244d188ef0762092a8bdcd911cb541de376907698cf09fc8c8895522f626ec4df86b1137242342f68597121a319c4b451918b9625ea050c8c7000a02828c7c95d132626b447c8971125e4636691824aa31713dc24c846ea313228c441518784c60994171507789462a7a5bbc19316ed322e4d989b1134641dc6458b96992702641a484a1192546165e982f89ad7129c6b55183831600628c0ca9914da33b28bfc1931f3145f641f86bea2f709fc8bcc5c512f545de189892ca2eb) (ReplayFast.packedGroup 6 0x266428f89a4a6d702a42458e6487af12841eb4039862200e25cfc5ff173d4da624c9272a6cf06d402253658c36416a9b1c1990b3617f473c417589ae05d29b0c8c3134226b42688992a6bf13447814e91870e3a429aec5b50d454d6e5ff86c0a6b3118403e88828db33bb404c86d900024d5e1f68478a6ab16d44f84b0381aa386c5818882a6a746844bf4b7796ee118a9a8d237082d31960228a7318c94d3e2a389a4a69b2ed41bc534b834a071c10f42c795323e645368b6d058e1f1a9a4c5a90b014d1e92a8680a68b2acc0118fe781360d242508fe701e90ffe6d4858100be0a2c1ff867c9b53160465f868707ff0ffc6d4534384d6011299cc4d10e154cde6758ad114853d9e1c383b7162e2e3c7b38844a6670b145214835864e0edc41a91018f1a2e3a5c5c9311716245a874c6ef1e0942861db8faf227d27ae4f586ad139527ae99c90e90a3627ac85086ad138a251c4c991470efe293c42688270f8a1a3c3498f7b0b3e26fc18b88f9122a4ccc49750a19d5e1ab44c149eba1d2146c4f586ad138a251c4d689930efe123c4268a8d22021a4c2cb859f062e0c8c48a892f255a23e24f5d0e90a361ab44e2877f109a2a344a389eb0b3e26fc48a898307e24cdc52b90a093d718c4614868f13060c5c191848107e224bc4f588f8a6830c8c34950a1862e0c8c85088df093e411a874d0e91386271c31889b50a361dfc99fcfd3109543a628d86ad21d10bc61788b44a67b08ac2f0533b85a2262a99cc6ad13914cde34886930b2e12047c08982a66b0d148f653338b564ab2998c48512c10d661ac884ca65f497481a532d8bd61f2c3bf532b92662394994c2c11e954c9e251894aa64b16cc4c15323863623da990c1b50b052976463805114b94c7e2d58edc990304fc08a8c80962b0afc58a481f9052207c4ac531d92020cdc472531b8e62259a758ceb10cc53d1e3018f46a63313b422e53179d622de298ac17d07d14c4e242898ca623289c4d9530f9c523ee2986c4811ac23572985c8e524d2257a984d26912fd4c1e9348976a60b37a44bf53039d3a2542980c5b516e14a8695088f8a2e725844b29173129142be49d8965234623b2751c61f0d01305e4c9898f182e26221c0cea3215e0e0297fc18f03b14bde18b92f6a5fb3ecc48252fb995e25ca97cd2ad12092e0679f8b808be306cc1a282dc854f0a9c2f8865ea5ef0af47f752f59be623fa979c1cf209d4ade05992b6a5e3167c48152c982f2239a961d2c311d1337e1b389c7259226ca1b3ccdf06ce244a977c97f25db4bb44c0517392e224cc1609172a5db16644bc51eb803a47aa975c31d12cd4ba643781b10089277e18e89dea5cf439415086fb06e60f8a972c3730df54b8e2d3923894bb38ac52e8e1ea5c316cc4a5414189ca20a44138831151a29543cf87e518ae11841bc81410a8d4b7e5468cdaa5bb251c7788a768283050405f817a9137253444d8992a15b26444c68989215a264a96dc8dd23ca23f2943d287135934266848966a5b3120c4a852d79c92259a96ac2c11fdd4b4e2308986a5a33fcc3484449889210426ebc49f1bad09fe2d7827ea59f345c34952cd90ee416a965c8a51d8a2282964c59d12214b1e48a85fd12212d8e4a888e316c625227f1c0331fc53ffe4ee89d51259390e2e18ffe8baf175c72188de8f131e244b352c58b52488a961c17906363032780c5b71e014b062cc8a0313dd4afe495859912494af600f840ca57724a44958c91125d4ae62db821a9f9726ec4aa8fcb127d09ce75182731c114ade19d8306a56b0acc0d78222a5670cd447852b192be0ca448e52af8356160a956c3451fb93f2e46489691f9626fa955c9b7125e1c4448a52a9a46e33642c091fb244d4a9e8018692a54b27242cc89b6a547272448a8bab12e14a863c38946a53f2db44ab5137a1c629b43fe929f221631045139136a53f27244e28f53136d43fe54d8a6d219243fc4db529d92be24d47878902a537270c4da85f313954a662ce8902a52f0e1c1bd5295938e26cc4958711122149fe0298590a2eb2eac8ba8f52951f0eb45478ffc8487272493f896c80730af41c380388377090c0dd5293839e0ada948c971122a26dc4ae892f05524a3e0cc8371057e402a946c49d081d4a2e1f89009081d39de73b8054a5130c9446e4ab38942488201ccab300713e362cd8f8c87af023423a404f89423df404c834907ae12841a489eb009e1a9a7c5ca6d1f154a1e49d895111da1e1c942c377250720ec3c55281893a2a1a93fc8f5128626a44ac88cb951e232a93ec4a11e291e264d188ef127a1e244a9527b893a172c3504a3f8b7e28fa93cc49d12f549de3228f00a4eb28b46d681b700860fd2939c6ed0d4149462c9844724a149c648c894d129224c47e288e290eb21d4441526f929a24c47bd88e2a45b48b44b0526d8d46154c353526b8bd216048715269869221f2933c9cf07c549963c68b5ca4c72bf40034bf797ee1b7a930c971076e251a92fd23924bb10ec2c6525b8d8217f487552598a6248e292bc4a72441495614582870b1d0a4614682910b1d22ee45d89b6a4a70edc4af523fa47e263a928c4a30822083c353524f8fde15dc1648722a49b15bc6f75235a46a251a6cfcd9f12fd48d64b883b72469492e7c185829993010466452499ed61b82921ca4f2485491e902891ca163)))) (q (q (ReplayFast.packedGroup 6 0x477a0e8ceab06920c3c3688079021a16b457e8593037e25e42378dc707ee010c21382b50d0218bc31d86b519e24dd4426884b10a61e3453687092402074405c8b6c90cf24e447589630916219a0e8c1d10d6a266a3c4c5ad021a4dfa34ec079099e027c368810d093a1a743c48983182a1274250848105c601f46264c1589aa128460a88e5126624044b1831f0152148435a8ceb12923546426878d1ad1305626a84a1182a23f447089390a42433c35a8930982b1274250848110cf2b34290884d0f8a364a3c4c5ad0b26062c78e469d821a16b434e826916be164a34ec079099e027c36884810942219c34e810d05c201f460a836f093a313426a85210f1131364b2893b11da337494380a9132a33946a88c4c8f131284240868b17ea1ad43588cf10f121b8c91588530be61c240e84c1591f225c44a3831b1f6d219e04f849d00f204342d686a305ae30546e388670086461c8e64c159f0a027a433d0d324351b4608685ad16f63cac375849d10ce0e7416b86d10002486c213847690cf1bac36d88730c42026c433413791f225c44a38993134205e4248851f182a310a04fc079021a16b404f86b51a261abc9b0813712ca24ec4c3937f159612045e84137813e1ad403c8d130d5e04dc9858f7711c249a449a4f7780f24d84566884d0f723ddc837845d11d13dde42887e5109629b442687c50f7201e49b0810d0b5a0d249348d5d004611fc2a380a302d63714075807d08c6264c777c989163e263209bc09f0d6a0434357807926c2344c05e81370ab225c44b1922d11571f149bd455982f202f483785470fba293c3ef8a6d0fc21ee48fc870b115224dc4a38d2b1dde3564556413780f202f4837809f0d6a344c2d68965127633741db80a917621f243e28513109a0be438f86e8813f01e404f926920de04dc3568b7b1a260c3c2ac88ab1b6b259449d91e512a122ae2ac8d1320de33c4455894d1262252499c894e915741bc9958d1323ca24dc0bc91e512723bcc2688c148ab333c447088e311d6063e1608f86826f01e404f92691136063c09b88e311ca478c47c418f80f2027c93490af12a104de678889b0a422ab4426884b0f8a29b4937922d1ef64b7204fc079021a16b404f834916f625dc6788521155a212c5368dc5126a44d469d895c813f01e408685ad095a4dfc755830f19e224d42908aad109a1f1404f926e817324cc7bb894680f316b403c8f830b5a1bc46a18b711e3901e62d686f116e2350c03c8f1c813f33c416086890e46144c4269201037e1644317937480f316b46e286f10d460c3c350849916e2350c8e2810d001202e42c685930c5e18fc45581bf031e01e409b91270a621ad41e6809f05c60dbc87993510ab203dc89d8cf199e236d289dd2e3227624cc4a38b7d126144ee900878b14da1e5489d929f92a64a7c4ae52e3a58648043c6884d26e9156629884cd0ab205a2961ccff128d4806688828905f1027e03b809f025e05a2893c5ad0de21a8424c91c516e21a8c00481371a860c3c25184810d6e449c03e8077013e458c1d59200a4ab265c4d085f3133548064ba85270dd221343dc878d08c644ce49b8c7b05f1449e1719143072a3c6a09bc13705c60e740008f1b889a486a09bc2d7013e04dc36d40798c5e16b437886a3061e1a8424c84a31a86043433680790d5e21cc286817f0aca146c4a58cf10dd221343c68f1b126901e62f480091dd201e41b7826d074e1ad44c186bf1072293c868c6e10dbe28b6293842392720edc4b1410d8b5a04340d68dcf1a5e19ac35084230946126451644239a5e16b408691bf067a06b46e7866b0d42120430d860d0c5e18742f48349061e161c8e390d1084611ac8a193751096214c3fe87090bba0742211c42300fa3edc29086df109a212c39d87c514da48b45ce92c3126d3ede4a38fb7213a44cc53f873688470b8c8a1836f11364dd4425885314da1c245ce8422a1db25c426d89609e3733c4688410d8b5a471c0868d431e352bd692a8af49e373c6c6974f9b92c205e4474442391f224544b890ed12b904362d691df238e461402d810d224e02d47cd410da30a016c37585ad23be471c8fb8877008a16042118dc50b260764900810d0d6d482602f82b4a30b34bc31f92e2a2c70e5c1b651278202449a868cd2f0c7e16b42c988ab0c5e37149c1918512760cf46a181d516f619ac2c08825135a0cf42409209016a480453c90cd109a1ee48b1898708ba133c86888c2a2c711ac8b1410d816a043453c807b21a2023c2158044a30b34bc2d69385121225942c981bf0c8218bc17383b7063207648df834911da02a48c286e0a70b30fc3358edca7071a843788abf12761a9c1a488ed015225941db830f0c5e1b84426878d19520be29bfc6a10de23cac4d68abf12761a9c1a488ed015225941db8a5312120c3c4d1937f0d421bc479586a712ca2afc1a4830f127623b405483b70b1e06fc17c878d109a2b2c9c0cd13250f268c4d686b10d6a269c2f99286a6ff18bc31d86e1134e21342f9937d8fde1e342b7857703ca0be2670c91d1ea2252a0aacf5119c23d6a098c13102aa061a9bdc7cf26f3135425c53779276147c49c5373a6e624ea17ac7a105e94dd662d8db50dc10bd69b782f526e7245c47089331cb624c29b7c92312ca4dbc49d537187f225b44958b5d12854dbe1db8b5ca6db) (q (ReplayFast.packedGroup 6 0x2a645368be308ab001c00284551c4222cc2678b1697c72f8c3e8430b9c5e12346ec8007000a121441b8dc700de120400a88c700a203cc078830b02d602641d58e2b0d2220cc38483e520723d926e3c481000e001400a88c7061e01cc19483351c56376407880992259368e71784811b460a7a037c29f0b2e00140374a5d94ba01ca6d1c007000a00542588893089e16bc2084a5d800e00143498cdb06660ca452e882c88ab0fc402a805900ae005422a8497228a103a22ad36500b2015402b84550c4a3a3414f445580b2015402b83f1002a11548a2840c9a43125c2838e20989b3134352409f813e34061a380ae819b03344d64137935a4d8409b4c4d8d4e171c37b4c1589424292066c53711f2122c0664285a69a0b420dec1bd050a08625cdc31d1c092dee9028aca966f147c7814b1f86de3d32581c0af067a027a57ecfcf1a152b3e6c18a7f9f56164a538c48723c90ece5a18ec107660af417c81c117b122ae1a08cd6913729c43484885a0f6462a440ce7922f921d624c8ece90cf164481482870d091b462458b368ce302bc19e8347013e1b4424e86708f1333ac3598d208da301e44bb810d003202bc19e86d10d6a1acc49a897912ea1e243e4cc4312bd1e2687b884a8da302bc19e8349003201e43c487c9003204342d686d08f9333c45674789a25e20fc3c681d0823b0dd497240af96f601e408e80191d5602bc3c48521090226b44c38b0f225d1e2608e80790d3b1ad468945598a3e268208ecb7b023a49a44c1810d00f200647558481015e04742ac869d107e20e43dc8a4f155a0eac74e916114f23184581469d8b5a043400c869d0da33714864469d8b5a00640868b7b015e1b041b78eab09021af435a82df00fa371492a8b9b1ddd15664b28987105611744a887b50d6a1e6425c8994823b04345bd80af0b5a3aac240801900f212b408e869d0ab224ec5d286d1107e1ee43e292d308fe01f4051902111051b4603c810d1346006458f8803134d15662d6810d00f200645bd8eab090202bc08e869d058a156445888e512ce24cc4b086d10a8e139c39c883f109a1af43608e550c0e3fc22acc10d00f200645bd8eab090202bc08e87890ab223823c4c5ad021a01e400c8b7b1d561204057811d0d3a12b43c4854702f223a441588e3174a1f2481181cf0ea20f241e588079fda231a3e4c075110629e403e83ab24051e26057810d00321b463ee8a4f0fbe29b43608aad06de0eac16e8c611c3629e40c580748d3b23e44d68971128e264c0bc85470fc21ee43e28461006a01f405182e105be40845d28880823b047447c89ad10ce25c208ec2e7023a1a74916878912c61f1435a884d19d51a761738875166e1ee474e88e8823b2594476898724662b2a057c5ad16f6006403c810d09c61a7405789651276268c47689ad076e02a418d811d18062b2c2f9884d134e18ec66a411da7022592057c5210d3a3aac271848116f601e405780cd819a23e2057c5ad00f200645bd8eab09021a8c271869d10fe00840578b59058a221462485470a8a1f244258a6d0d821af41b7811d083e201c3688932900f05e416f8093100d1b4636883551fe11f266758aad0f921ad421147c98f12310c3e44885803204342d687df0fba29b45278e4f155a2c7c6e28a688d3b02bc271887f004216b435181cf0d3902be34585ad00f2006475580af17ea344c6158da290eb1f844268547159a1f260bc88e08f1325c4472893311562ec20e8c965127623b43c38950815f16b45bd8019021a163431780ae819b25c44338946815f21fc44291df0b2607547c186b513060b74678836f006d0066066833d021a02bc0e888850b5a164c0ea801883a3033419e85ad2046073c06ac75102c640ac2c840af819a0cf45bd85ad00f204340e889f126c21ad419e8abf0f1203541848a79015e075c8844789867a0b847c18882815f4d8435a833d061229e40eb81d507a202bc00c41d180f2033419e8b7b26c21ad42d6810d13e207442d68079099e033419e8b7b26c21ad409589f1021a133435892370f120c249a880431a011e2619e810d0b5a01d493181d502c6386a03ac88300ea21d20e8c33d220a311c70d8a7903aa4622066c0cd068e2dec2d68a5300f2074425093610d6a2c6c3c487c9213a34ea3e4c5ad019a294c0e884a1021a01e41a38b7b26c21ad458d878905823c2c71491348f133bc44a341d1819a0d1c5bd8079021a16b40e887891266251c29084d512721ad44988aa71e164b0a3c4c5ad021a01e4066834716f607443e48a530902226c3c4897109aa1ad44b1489b91f2135435a88ea90cf427459b47c98b5a043403c80cd068e2dec0e88a5309021f2444d8b1b09ca23e44b8909d23c91f262d68a53090230fc1a38b7b021a4a0401086d10f1223bc47c88e30a42135455388eb0be61ac447947898a422cda368c8e5129202a456e884d0f1a0bec0df869da43216420e8ca530902259449d88ed03a224ec47680a919ca4a1c4ca41d181520c6c1db87c90f8a144c42682f90e3e1b82066c4cf013e1b4403c869d1d560c3c1a4878903a223e448a8971019a251a0f3ca4f188503360bc83b7213a29fc24580a9155a1e8c39b884d07d203343c681e705f10746267809f0d3a1e2426a81d10ce33aac7908aa10b5a1634338841083a31e2475583490b5a219c23981d10126) (ReplayFast.packedGroup 6 0x11bc66c84cca5c7059400240d5839e16c406a8c60a07b0cfc81e52dd893a3e022e2c6a70d4a171437b51838012460c2c58582a5a71bb46b5529782b2055c18652878b6e0d0435186a724df128c37b48938f4e20fc7048ac7112548ee47a8943246702a42438e1e97c701745f152199242246c48b891f0a4e136c60152159132258c33489389a230b047728d10a40b1b845689130a407059c0024fbf870e3efa8ffc2a90b3607e28fcc4a10692026407851e78b96408481181cf02c60f4414b8590a3c716d44bd51df875648ea68ecd1d109547164908963132a3c0c4754bf38a3e2fca8c4c499203611cc048c09100a9076e19e91bf0366076c05b8d54a2fb2ac45ab41db867a355402d816303b6386a721c4d517fe31f212dc3f11c85068e0d1825b09850a664e5896f04f2256a11bc48d11e9074e00281d3046e191414c4815902a26028a2d14519ee12048b9d0471301406e7ce901aa2c3055c2b0514599ee12048238814a277160c2c081b507e60112897c09b0a1211ca896c63111e5449e47a8493131d1a7e00281d90d3d443e13581b8a21316ac7ee453b8a7626027e7cfcf132d44160b28f78a1ef07240c850d38c86191400250afa5de1a3a815c4b1133d3fa649c84d112753f964778f7b12793f3e2cc899c81d318c44e34057932e266c7d2899c80ab015402b4059904e293c074405780b2015c0024b6991ee267c4a2895b0a4e2da27dbc8150d1d3ebe414882714da293c35e8fea9f5720a47c2c4db141d3dde2d88dc48fa3073c3e84f65894e1d1a795c99109b6267a320c6410c7e0012713c41d16f12f1e5e3893712662384498832701020dc47134f1d9a26274e5e389d29de325544b4893f0f0e23c2777cbf713953b9e4d1859b12113b8e4cb859b120d3b064db859b12292fb64ce892b11ea26a44e4848b0a3a05e426a8bec9c5f26242cc898e99a711bc23983ed13ab026c0224321864227544b6895f19a6252435986af0d6a25ac4b18ec11c5e4c6a760ccd312921ad44b186b312d627544b68e9d90723a4652780109c5f25c42f68c1318fa133c87689651a0b125c7104cd393aa25b41908cd313de1a4c4b38e2f12d1334e682893293ab24cc66989630d6a252416087c713a938be2409331208e257a669c9d50f5a22c42938e2f06aa334c4268cc51b8e0522669c32112661f145468cd305a21a4434988e512c2165c240848912be25947c089671baa24043e38fe5057a246a717c527126634ec4a449d5864220a416889610d221a4c2cb8481091a1224472895f12ca3e044b38dd523aa240241bc4a5003a20da346cec31d09145630d8f928857062c0ec432188562754801868d12660c8461c81af0a2a257a346c93306422754801830f1c5e25c4346842b0d621ad46788e9126621a3a748c96b1052209c8c08a4f12ce3da44b492ad0b6225b2717c6ad085710ac4af4e2b8132236e24d82008857258c499842b12e21abc67886af031e2522215c9d512660c84801933512ce258c34688db12d61acc678842b1c471a3c6ecce37104d10ae499900313aa0c8435c830f090210ac99848db92c60c841878dd90d72258c2f9918110521a3c240842b21da236a215cfe508563baa6ecc30f05820ba44a486b312d646044258cc48d1b24cc19089d52006165c34692ad12ce16644af896d1bb20b0417482eb12921ad44b18e1f998a28f46724dd9861e007495a89331bb21ad44b18f870e920bb43b9c77319c9376695689670d7233c47c389630d6225ac2f9851523aa45ca28acfe9222510ae04c8f7d08ea10ac09c85149b8f1b7c14186e29b4716b42da80a49ac3170c55a47898a4e00443c44c838b7e21641f88a3f1e42104c2ad8e6697af243c1a0894094eb0b144b3819914ea2f5a612c96723ce254a5f1c05f07a52c9e19e82de88ab261422a893894e323c44c5893f08aa2692463c84d0f8a4daa039c94b11ce25cc538893480a317f463e400b92f217ac4be400799062622002c007000a231c028800b00e529762ce8c24917f13b4459c5f90d79224e7a386fa853f125c771400b853e002a278c7d508422d0c27882551f7d00f629381488017001c002803d001520b61948b8e853f0eac1db830d1059096e12d821c80170a7c717800b1f5e29720bdc17b0a8d20de22785c908211f462d88db0896333942938c32853f12c40038005053e16cc8ef46d189b62f4222ac0a9164e2e0a1bdc2bd10690c2e29086d081432f44621406f89460c2a005c00b096100561db8311057a3a42005c06f000e001400580150d36477c14f401580de12046b0829e801701bc005887f053d002e0378481000e001400a88c700a220dc24184871c4612c46ec830b00160dec07980a102d648548ff926900e63b9c0738e1f055222fc18c8527076e2b2c6c883e886f701bc258910f00de001c0028837090e37641a1834b002a120425888af159e0a7a185c5c51dc503b604b818301d901be7178dc7000e00146d1800b090212c44498485091a20dc6ec830b00de38aa185c007000a444c04c84cf0a0e11d445983f117fa1f42037c30b1dce01cc7178007000a121441b88930962371c6d1800b00de120415e8691105229b422a87d106f608044fd88b286f701f41bd92971ec90c2e0398e2f091a37640038005090a20dc2588dc700de1204185833f0676387c71586911052))) (q (q (ReplayFast.packedGroup 6 0x1ab41ff8aa3068224fc1a38927069623c487180cd015219a44b44aa384960ffc93c86a694534a044bd40938126015228bc2bb1bf248aa1ffc24b0d5a16d46ef83ff093a12640108a291a020d1c5ac90e30a2e0dbc4c186bf248620e228bc51700a928a65518a28971719042c84aa387fe092c6ef81bf039e126424e893517161ab424c80cd090212744638ee1126a405c458896b11ca259429080a91f162a8c389878d109a315280bc4990d5a44dc3c5878d14da21341c386bf15960edc80b85f320f144de15e8f26918f231c4708917064e24ca770c6ad09323b844a392c3122e24cc5358bf113f13b8624c8ee1225a0af491e88e512ca02a45a98bd3154544b61db891a9dc332ec15e8b8b9236237c412c30b12450ffe5b8862f049616d43508b6106820c3c7918ddf0d5a209406686f70c7e164c0df83ff0a362fc435a8cf10f4232ec9618b8a87ff06fc77084cf0d6a0ffc5214ee188e63724972482596e2092c2da8f231bbe21d48c584f71b92209477043ff99e220fc422878d0e120ffa770c4cd24ba49626efc4a119ff0d2c5b04ce18696129c5b0424b81ce092c5b8c5b50b19092e12580e70d6a1ab43178b711b2a34043208ce126ea212c53691351bbd33861a580b30ea12dc6125834b01ce16d43568b7126ba470c37b4b718d6a1ab49ba9137109520d602e903484972dc407385b50d6a1ab412589f1106a246c48c88df2346245a41accf10f4244b46708961117223a441a893699c31e846708ee111ce02047e28cff02a9338649991ab2655092e3568b7119c2039c35a824b09461d1a896d1db11f1082e2c7820b0d09092e125918f226a20fc41c8a4f08f617cc89691a9235e25328d4ca4f0f721c8c883845f0a42351a896c8e911c623b48d488de99c32dc407386b50d5a338494390e3225a476c8dd9204a3b725744b891a3128d46ee3d091db237602046f6832702a944b647a912d11f1338635690e316e21ad44c191db240a338489688f4a40b25844a6923f07624812896d12d11c62df44724ce18102257c1938ce0a3b7246c70a8b7d123146ee678920524e1377e4ae8ddf125d2dc61a380e71e4616d45b88d010d6a1ab48dd85530aae04ac2669237206946ee35680e71a0246c62da86f716e1465e2518020a2fb169c9905179a366284a85fcf6908f53d9e7b3896ca0a70d045b04f6792b223d48d18942874304d413482db0741023604680549e973b5c4d74f1d97ea26121fec3fd232d396e15e8e59864a3d9a6e8c2bd076e402a6dccdd113f536d62e09052983b230c8be8b16978f246c495909112492b363d28e6c94e30cac472928911bd0cae538832b064e2402538c91b066223ea4e9c96112ca36e447248c7a37646ac48d46eb91e226644d29041124d0bd629389068427084c2d6917884271bac35686af0d461a841878213093212844638f71187e1e8467882f51f0e24e217accf10f420bd47a588e485eb33c43d082f5159a23b4538895085eb1e8442688530f1a1c2417a8f871131231e35686eb0d42084c24c8d130942127424086a30d5e1a2c4e9833d17ea231c54ecdb511d9231e9c48935153a252447188c718852a765d888e693a71bac35082130932127435790be84271bac35086a30d5e1ab410984a706920d0c8d8804d123224c44e9894894eb21e454e8e5a93a725444a7851f16f5084e53a86ad0dd61a8424086a3061e1abc1098f710f4233c49cf932b13a639642938c1d178d396649c8a71129d274e35786ad11d6149c4e94a719dca3962109c2130d5e29c453a894b12f224744b991db12bd29d653886eb0d4212b4351830f0d5e0cf403c893f19e24cac47391a3129529c637586a3061e1abc0078a75067a30fc5818cf114e24caa53ac6eb001e1a8c35786ad042629d400786a109023dc478e4a75861e29d40268d13123225344a8894f26be238a53ac91b1202252415f8a74a747017402d864ea3b737d48ed53a192c60ec44a75373a4f211ca03dc07b00a94cae99589489e3b3c749cf40b592d23c0c4784017816a005a584c52713310ffe9009372842716e437586a116124e842dc861b0b061bac351821307fd2c269d085b90c36160c13185810dd6126435182131612486a9d0c61b0b721bac34385810d4236a424c8b08a73f237c48d89211232245c8bac52723c90ffe6d483ff0b0542462cd85eb22e93d3e4b389531a6e42441bb8f4ea3fb16ec8fe539d921e17cc485539b9ace39929ccc36f1e9a4e5e41f87c519c94e561d58e1ea727149c7355391922223fc48786311645417e4bf897d0a663da26c8cc4707a2158402e845294ff141c82f4a1394fe16323b0c3b115e61c2e6c887328a47147438542e5868a0b92220c319075a0aa43ee87610f46284c291844125ce1c344fb801b038207da083c10700a92f263d88442976302a418f8bb1179235a28f4d1e9172d4e3e05484b09e2f0d1c0d9931f0446099c78b4e39812a38e278bc1b31e2d4b26964895e8117022c02a538d909a1e34778538b8c5e360a9c4c8ff1202241c28e92daa70f17045b85385815e26ba1ffc3ff2707098c15a537f812a4dfa9c0c6ef0a16486c36d844d00014dfe19d82dea6cf023c02a53218c4e4c8257fcaff243510ae2158592a4eb164c0ea9274a69b0d242538c0aa6734d9c16e4d418c1a350298dc51d23c94c2e2df8c64a5cb) (ReplayFast.packedGroup 6 0x3a744e389c30c6217b48384d8f9b1e3a728b9c9bd0b2e3a742c68fb30c5e35ce4a28d7313f90bee17d898098eb080404b8a7320362da6957808c85f70bec4e186b10b2e3a741aa91731f02120424f8b69137a2ad42f286191f02125c9798e7115d201340ea8c75013649c600b805500f545ce17d89c30d62267c29386ab13963a744e389b50bfa2a9c4b742fb8b2e3a744e385d90c620bec8428527092e267c7c086ad1396438c838cb7d12dd0bee4e386310b2e1dfc42582fb128a45cc55a85e920e145ce2cb89c724f2274217dc9c70efe212c3fe8a6d109a1e3431885d90b2e3a741aa9173133e1ab44e5903f24ee165c7c083f1093e161c47b81b30152146448981eb05f545ce173877f10961ff41aa84b51ea626d47c08481093e2da27a9c6311ea53a764e3895b0d5e1acc35a89cb1386267c3188e9d0022212c3fe91730b2e26049388f8124ef289c4da525989360234239517392b61acc4e189c70d6a267c008884b1d3a1abc4e59277137a256c35989c3138e1ad44cf85271d3a45cc92c527993e20d9a93bc98124e329b42f6899f092e31f44d55259a65a26d274ec95b0d6a267c35989c30d5e272c4e38f2b1bbb3a746094d7b9bba35ea89ac52126f533fe1888cfea0d31ae483450e98d7244d26e8c3111ba142be34590ae9f7f0c9c7df4b03a61a2732273c49109cd044628390e882033404581405582020152085c10b00a9022604480548013002408840b7801202da921c8e911d63d3447c523d920e48ee26d8904a45343b44b1520582d61582570c0970a122b828dccb2f107d1bae8dc883f0f721baa5f6c88117d931c60478c7112f547e690a892098e3170496e408f8c2a26fc30686b10d66023c2f48c710a4e476e49080a5129d31c64f38c7101bd1e3e44088f48ee726844a3899310be23e43c780a9090e1dca8e3c8430fca4d3a8d2d12d122d3f6e46889c9110224ac47a89431fb625b48d2898ea37726b44b8817911f146be5d5895ea35316fc24e83f1003e103a291c97712ea239c49a895f09aa122c29151898a12462266eccdd11ca240418f89328ec34a744a5457b922a241474a8906811f1acc04786b10c321854306857b0dee4e1c51f9345137625544cc890d11e225a44d2861785521d822bdc49903b7320c4bd408f8c2a1ac430c86170c1a17a48e391af0af63cbc4df91c7235e1a8c37b88550d4e129c24091bf2352076c6aa808f01460b7c1b786bf107e1f146728974a35f0cf44df91a9a35246ae82e898aa3531af442289690e1226ec4aa893f1cfe24328d1c98f24762672834cb1b1f7241a44b051918dee37a28c7d27718e9454e8d0891ca283269471288f08213042402a5101a37e3dd69b382de9927133c5e144f189da0e1c419870910522a6c54690e70e3a11a43a584f102f92f0e2428bc298eb31d40024b498b3a2d220a0c489104e05045278dc687af025c281847282533f9c02240bb81320d240118fe70176324c1f98eeb02520b8205dd1f9069212845fc815707ae02ea6e0c09922cd2fce26a8bf2910322044dd4bfb86322fea67fd1011b812d4618c82bd231d22069828b51090222044e486ed1352120c4bf898f10fe33fc1a18943232226cc36ace8d07e21b54539809708f122064408b5112fe33fc1628f750f1a16cc98286b90dee46848e183f922824dc489bc47d0dc533fe934892a91034c1435c86f716a212046ef8cff00462204495834917f215747be4cff9bbe4c1435c86f70b6649a48e182b907f2468a5a8d30519fe1bdc67f909916a21ed4527896d1cd61abc4ac4cff96a21ee43da9305017a14dc25386ed139233fc4c78f75269a3c8c48891370d6a267429384db0e7944de3dc883f12da26cc86d8ac70f7e1c243da8a4f11a225648a983b106ee39ac276852d16861bec38e874d053a05f41f34f75931e25b441f892b13f20e1c7a6899d23521ac46684cffa60a1bb44e484a719fe24ac440c8811eea26ca67fcddf16a21ed43cf92690692013c04c8023133a03c40518ce496a344dc162896d19fe26cc2d38f75131e46a44ce8b51094e49cc8e189c907f23d8a5a8c99d131e2d444d451a9a60a1ad415c834b19ae129c35686f69eeb169c4b682c50942377c605834312860fe415e82b91eea26a493989c92347450435a8cc513393dd6605830f234606fc7ba8f26a347169c2c94cff858a33fc4c78ddf0572220435789c8a323263c44089c9057a3f6c3568f87133922064b68ddf1222066498282c505721ae41c386f70d6a267429388811286450456548818ad6470c2cb88810d66334267fc2c5260a117467f89c90dda26a4268899d0d6a4d4c15c4cff858a4c1435c84db0dee267425386b519fe0ae28c7c199193505ee29087b514aa1ee452787df18ae31546e3817a9c070af40cc8b45245137ae15e8e029b2f169c6a58a4123ba169c6f584a1159e365c2c946a9895216cc3544bfb870e0af45fd5137a61224aa55bcab70595326e5c783871935405e0b3923897db2fb44b64f8b81323c22770c49d0b8937e61258499154630562e38a3696b32a8c2e383ff04961ab44df88c916b2269424c88750de201f47b886a912d224fc1a38015124d2d661ff896907fe092c4bd9007127e305418588f095470ffc8c886ad0496438c1ff8aa3061e0d1c1a08927127e0af45ac887500fa26fc35a815496b3)) (q (ReplayFast.packedGroup 6 0xe448c9269129500e60e0894d0072257429e92d91292254400c80a1268914f62539272807313d44ac80190a7a254c469894913f6205c01c453d858a07044a6801913ce1b0441f87b90e0a2524910887511fd13d600c8955115a084c4ae853d12921b140868a37123213d4471876b2442396c47f46c5842625744aa86c50ce22462362c6c511c61dac4a98949042625740e0894d00322fec58b88ff107e36543dc93028ed714f44aa85ad157624c2362c53d12aa1d1c27a453d929612a447184a309eb2544109895d0382253400c89550ce2467448c44d389321d1a0e0c9550382169c7468f81129507064a481c111c6134c48c8955115a13d429e895d0d8a1264829837b12611b16269853d12ba279c27a89190382238c4a4801912a24ccc42287091996252c8038cf08a7b255427a85b512920704471936912a20c2c498834109ea25547468b6089eb1b144a784f5108a1ab455b44f58d8a253c26988ff0a7a1ac427a46c589a6235c0e088ff1232254c4718949064e255436281bf17021dac29e91ff156e20e4424879912b200643788dcb12a12e0626988ff1232254c3fa8845156e084c4ac8e490d56255a362c6c510a625544a585b30b1e2d8e3178864956f134c48c801926662572362c4d3123207044718949064e00644aa8a630a7a257455b89e712b20b4c2d68db112ae17cc3628817a49e20fa29ec7090382238c269891912920c9c4aa821312b20aa44a585b3093a49cc5b183850a7907064aa81c10686205a55bcdb912b907064aa8ddf11fe134c48c801912621e84189894b129207044ae8bfb13ce254c55b8a9383262a4a0e0c955129625246b186ed12a2070436acd6309421b520e0c931076e25546ef88ff0426256415484d312320c4c3d088ad12a6235c6e883830d5a253c621851f109e214c5ea88130e1207045c04875803222b472d44d392aa134c43a8b1b9bbe229e93480ba90eb2c6c4aa88a700f2256424c887512920d1c47f86ed0d5629044ab889f12a52c6e43a8347114e255403c895d16361264641894a97f3126416c81b50afe3e7423c4b5b8b0644ec0da81ad23112c6e47f895912a600647c643b5876a05b41f448a79292134c49888e30616254243ac81712a9061e19e887f1bbe12846b680991b823bb401180f104d23f9c5fc80b3008a061c37690f289a7255419e881687fb0cf40ea8305147202de0b180b68033255458d894d0032126426983fd25c22afa1fec9551636253400c849909a6414c47f887512aa2c6c4a680190932134c829874712b21bb452086ab07f921d658d894d003225744aa84990e8e24644a489591b72229c4a944d380322c6c4a68955115a24c426986ed12ba33c44a48b5b12320054188807d171e21d43c6894f16ba33141448f6b1bbe23fa5adc9551636253400c84991e4623fc269894919e21bb44ae874712b214dc456894b1906254c6618ebf12ae1e24358894e89a725549728019963625347468b5b1262134c4ac821312ba2c6c4a689550032246426788ad08e601f400a89489d1b12744a54b5b92aa134c4ac85ad00322544109895d09aa253c4f886b109ea229e58d894d099e399c4a544f592ae25744f38953253e235c2f98b3889a725445ad84f509d2134c4534b5b89d6135c453d34512b913d627a89489093358c4a5481790fe252a27ac65112a22c6c4a68955129616cc24e86a10dee13d4471853d11fe401c18589308a7b254447189550b6621fc0f082a9003e122c290830b12620cf448c8817109210fc636853c9093229c4aa4817855205e440b88190fca1c242a588491ffa0e0c88e44f592aa2c6c4a6887f061e377c934834311fe24643d0893119e20aa45ad84f48a7b1994331859b0bd23a344a944f592aa2c6c4a68ddf11fe0aa435c88ad09ea0fa41f1853d07061bec4fb81c117a913d63d387a30f1a293c7938c43038213d25adcb5b0f4e1e346f051a7831606da58dc459234e14dc2688b1b268b1ab44a751a792aa25448d3807912b2252c2d99269094649cc55f8f2312ba24c466e8cf10512224c426878d19524802449c931129225544568c5324f24dd44fb862f19aa224a996c89313ed2b5e2538ad6a34f25549708951129625244aa84a324e625742768919115a469c8e188e3064e000c3788959261a20fc5c78ea11ab14c365978918a34f2464456893119e21e848d34a378b7228da984d16f237e024a229c341189910f625086a6886b114c02e843508794c160ac8c1ea5cb000c4a552dda1aa2c7227ac71d0faa13d294ec2770e394a262768bc2a50f2b1c45f8b431ab2404c3704c538776314a93cc63524ef0ee437051d7865245ce4f78a6f13f541c68eb884ca05701444ac4f2b860e028c5c191ef0f8514962928f0d0a8d3a7679c8ff09703166c1548b5b1e7e2e0438e8b9f16f1363e49e8599128535ce30c913a96d3025c539858107e62da402243bd80fa022c67b8b5686b7024c23b42fb8b2e3a744e382fb13a20d9c1ad89f112890d6e16083bd1f0e267c35886ad1386272c318835b0dc10bee17d89910b2e3a744e39173137a363c79586ab138618c46b98981264231941cf86ad138e1aac4e1863112263a749bf88f7228a25bc59183b105520cc442688530f721c241f4902b017e118a795c597137a0bec4e590710d62267c7958c6d0a4e30ac43250719396) (ReplayFast.packedGroup 6 0x16b42f487bc827b286c59b82350d7201bc961831d19a217a47d1813d1782336c89f8597111a113c0a28875090a2aec0dd862f0d020a6c79f87a70f461e345278acb198a11f492a8b5d2116224a0ddc38b0dc200dc429811f0f55051611a806f1f461ae4961831d027a2f046c6413d80de3e8c11a86b925860c745b2884d10a62a34384913f0b2e223409e8d8d0096286c59b8cd1046a1ae403792c3063a43940dd82570df61d3443a817d07d20a748ea939c827b33445c0813d0c8208d40378fa30d724b0c18e8b6510a61c24872884d151a44fc2cb884b0f5a286c59b85e9089e1a0414d83b507d2342c1f1814519020ef435d84bb0d6a49525c0c1bb17f52d960dd8b65008e01245fd4b6580de3e8c11a86b925860c745b28cdb170220cc384825696cb08d40dd8b6500de3e8c37082350d724b0c50d8b37050233fc4498485091a331455d8875211649525c0c1bb046a286c37d874d0d7201bc9618fa30dc20c7466d88271066281c3848b8100960a0413b871b1e6a0fa25c0c23503762d966298bfa943708d435c806f258612247b78cda8f7b36f433e44f589b62c721dec9570be6254a0ddc6070bf226c2037ccd1111a01bc0b7c63f19e903962448ca680df334444685af00de1904574800480df2d94072801f10ea1ae450d939d19a216bc0dd8893077a01bc94d848d02de0a7c55d808108c6295441486950b3a1ef44a9416f8d722d9450d939d166e38944148a9b02de17cc443895682df2cdc246852102dd01be668806f09ea2e0459b43bd99a216bc35c8b6514361ad42c692550c5e149c1de929b00de2cdc11a84d50d530e1c5fb43bd9b1a0e8e52888648377039443a8cd10b5e2e9478086b916ca286c746929b1b1a20a452a81bb02161ad492a807b01260ef455d41bb827a1ae45b28a1b273a20a453690c908421aec4198709046a1ae494f83b117820f8c14e8bfa81cb33442d78ba516ca0394045833b110503966688f0101ca16bc5d286b916ca286c9ce85e911261aa4183830d0686075c1d1929b000a2e2c22784a50302102420880e11e4e20a41688dd515760fb403d816100aa158402284cf03760a6c7a74f278d7243fc267856102c201ea5c5c2350d722cdc575848910522cfc53684d521d2495404683a500f51aa65b286b907561aa44f38b37155a01344258a6d253d22be320927e81cb0394905830681cb16bc5d28b8b061a075c002810b00f60394070808d115d2e2e17e83cb1715397e085836c8d531ae466886a9253612942278b650b5e17a472f83cb1e4d397e3208e5f00093c9e1d5823511260e1c35c8a1b273a06040b38561099e290c44d8037107216743c989b112a6176c84946a98de20d0c3544f0199a216bc5d2801719a2190467a4b6599a23c9c35c862f0bd23c0409e8eed046a0d0494d833911260cfc43a830f091a363459f8827106210845278a950dc20eac1dc8b4b17f6028c5b24f279e323342780ceed0682073c7f685af000a190415886810cfe113c37a4eed839e3fb4630875102c600143208f00997f19fc65f864e9703474c29b86b917023bb469d92c29ddb3bb42728abb0d72135492a83ff19a2171c1aa8341087a21d411a917b01bd3bb641582349d1b0cf40574e8797a62b72719c0e702021ad41258dd1809a00620b7c693151a2cdc41887e5104e293c4d885f90bf62314668865118ae00c45a187b3088a23144d8854b02de404c5a94dbd99a2113c44647bda73a1ae450d89b10bf217ec462837d057e3a1c3de878109de1bec7198dbc983b19043404b37966e268a5fdcb95136218244664b958bf617cc90f4b818a4241e459bc5f3134d2c862968b20957726342f98988911b22344be4ab783aa02c250dc30f21c6286c48a897106660c9494d892f015e26fa50dc30f21c64e7450d896706660c9494d93851125286e9ce830f21c617cc4b58333064a4a6c44980af1371235e04c84a11ada3f9c3788f0891273f5c492487591e617cc4774849907e20e45468a4f0d261b8c4cf851f1355205e3478a6f1435053e18b82bd029d12461db882c851314ac1dd86e283830e1c7a640a18032256c18e8948807319042c6401983820a244ae8019014213d446986bd107e255401c893112960f1c47185b3129a12442518abf261912460e0828912ba006405084f511a61af442187e5107e255401c893112960f1c471894d12a212445ca428992aa252c3b5828926891dae37680028513254425a8955007224c44a583c711c625246898288878f0d0c43e4289814225544a585b3007224c40e0894d003202f424881791e06151c48c87e1067a0ff43dc89f126b102864a58039126207044a6801912aa2dac47180a1078e1bb44a88289129224643b58b37129d1dae35680a0878f02844a5803912622dac47189550b66252435683c7129d1c160408c1c8d8b47bc3ef40a192ba252c01c893116d6238c0e0894d003222b43628951092247bc2908bd10f861f7c2a38aad1b8e3ef405046c592ba252c01c893116d6238c4aa85b30382253400c84a3157e24648cc8a42878f00e449881c1129a00644aa8d430006246459b89508513169c8be833d261646fc1cf8f74814305e41e3403992aa4b840e0894d0072238c243828905ce13d4050895d12920c6c4ac801919e22f4444940a1929200e4471830b12a24c9c939403992aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x266c26d898c88231af42a883b72346304c4c68f7b11e5102e6719361026e344c744884d10961ee43e28a6d153a360460989a6811f16fc220823b1662023a16cc2d926ce18642c1423b9a8649bc55f408f8d660cac220808f0b7e160c2c081b5035a102c073801f003208ec4df8969082a179c21984110946230c689882a882b18bc21b82790822128c461440b81ce105435980190476179c31789bf12d246ac13c423b80320894205823b1c3626fc4b489bb06ee24341548d8b127d0cae8af8b1316d6110419585bf16632b3c2c98d830bca460a589c44106561acc58944418d5e110254ed06f0dbe21443f2854708ba3e6a220c441003201342df8efc88831ab42df86af0d5600648af932126160e7c2208b8d0b060b8c03e8cf10d922cc43508481234642fc42687b90f1a118c8e744418d5e16fc99086ab035a4c2c1cf915f26ce2c9c77e8cf10326044c00c91a320de344c85f8a9d109a2144527878d0f8a1f948e7922d088213444838939176223aa220cd131abe151c0bc92db11c211044754fbd8356011253dc09914f5329e7a68ca716ad3e8e605810d06993e3e2268f8e993b32743604f8f8a0a3a127c6c6b3003135de1d88b23014a214c47d87091aed3e2e4b6898f133a0e1c26d852717ed3dbe59b89ae96671bc400749ff80be016c29a432b865611644ff8f6f065627fc6718b6b1666154449c89330d6a2df400c4b3391020cac22c89ff19c62dac7238b3324d23e2c2f68f8d0d6a00645be88469f1b17b44b1829324312cce0738b329edf12a44d080e70d6a49a4852912a865712a41958993208e26fa195cf6f06553e2e4a0896b14d224a4924890e9edf12a42df8f8085270edc149823e865722046718b6b126e26344b085ed076e2df43708019109629b44fc915f065527fe4ff85370a3e46444df9071157127fe44089ff1ede3dd626d8ddc9edf457c6718b6b23e224bc15e92611c2127fe4408ce316d6269c4e284db12d629a401b838712524d344ff4f4f868e335a79fc6f7147d3cd68e0883e9e4f12748234f01868610f273dd1a112f536f62a38d9f98321f7a671cce318da42326ccc093110534f66298a3d1f791ce605f90388077148401d85470caa1ce441f8b9c9a17028c9ca4b77953229545bb857499c742342d98d9e801725fc4818979001624d46f5891c82a7029c0a94cdb869212847f38f8a99a325a4464893f05762d42653c07d193b0dbc5934c958b6e2c025fdc2890e3929ee17081b514f60b7a5cfc3f10b7e4a325c5c5b7155d1d1e4268b8b12c6149c67586af12e244d44b287470d663a225c5cb8b0a420efc3a389649717213462c87aa877f25b445885210a5a259435689710d6a25241df883f109a3b1c38e838112c2126455f93750d6237b21dfc52112ca0efc73d8abe877f1ad44a483bf12652e06517839d145e06d41718a2f08da45c40494825924e09fe412892d11be245c13f8b81104e1e7c289c48d0152339213fc825125a237c48b891b241a23ec490830b124609fc28988330d962f2c492891f1d5e247213fc91711be02a44968b8b0c5e246c8d288a505f206fc1408b811052209c4198a99149e1c2462a871d0b22165c48e827f0b5224ac49282a90ade3cfc5cf4825869a249c48b891b11be24742d986a7094620925c5d1a50dc221345468b8191be12349534b658362087259bcdb912192cce8d589ff857642344ff8ad29627338c00c467b8fde1c8c33d82bd1281159e14b856695ab17f47dc4aa195422aee02f805b24712a866cc859294374c048bc44c791d602044c2432b8d6a247c74a8920845b0ae400c912b098e17f402691310a6e006415c84c7014a23ec2cd88a51072211452787930e123b1c42389e707620aa462983e307ce1c744fb832b19022ccc3a5876f06ca05f4015822c91af16d45574847814a246a3fbcbab108e21922d1c4e30fee235c3fb85a3126624f40378347122e07cc4fc45a38b461fde49a887f127d168e49a84e311ae0d1c48b893300de12744fc8839149e168c5508e970a36149c535903b2429168e0378347122e24cc4fc88450e120e1c47086510de224ec66583b907760784454868b0b461c743fb48d7869a19c449f44e380de02f446b893d1266138c1a5834911fa22244fc81991671138e271893e91af128403783430d4e19bc2cb85c70046235c449c9791206257c5c8891c911b0d147c5487587763252078c0b101e11ef635d845c8f770eec91243b586763baa11acf8f0d81079e2278d3c828b138464e413d899e226a037c13d00de26ba09ecb1300df08d40a286b9027a4a6c1da83ff273a01bc96181e71ed6224a0a2c3b50d7201bc96181450c5e04f494d89fd0f571ad400c43b58d72495411a86b900de4b0c0a2862f027a4a6c1db86e1109629b40f38893070e3dac7a68a33273a2aec6ef887483cf1ae4668813d0ce24a6a0a2ccd10d7204f494d81450de22cdc11a806f2586079c185887483cf1ae409e929b03ce33440a286f1166e01bc11a92c30b5a377c21e939d06923fd444941e78d7204f494d8cd1028a1bc459b823500de4b0c55d81011c663f3492a81e71071051635c8cd1027a4a6c0a283b5077a38cc9b08cd10d7204f494d85ad15aa224c03792c30f7608d21dec4a115410ed635c8b3700de4b0c43a830b04690a761a68d3e828b1ae409e929b19a2) (q (ReplayFast.packedGroup 6 0x340c03e8a89004e00a40248025008e023c466806500ce29f4799830f0d261b1441888d1152a21bc0678095113929f6034806b0b2e169446885ed14f90bbe2ce869483ff3604681807d1512009c0148049004a011c034806500ce356c90f859d169e20bc41888330ece2a5438481ff019e22746bb82dd067622c445490e505de366a6bbc36f23a222c26adc07d00ca019c3498831152a033c44e809514e635442c14d03951222c4199869310661c2477b91d098c7340c3474a8995120c3c6ad82e09513356c34580691512165c2cf859d11a2231445a91451e66160c8fe833b0bd2186c8a188b11152236457e88ac95130b8c1b788b123a242e43d34a4980de15ba25bc48111821484624408f95121aac46c88b1011e235419984b7118a1b14468860d116a416c45c8d771785203e52486908d8b01a4035859f1e22222c0c9882f0b06204c63144b7811e235445886ab11b201a403586cb0b3a20bc40986c5096e2342362c0691162023c46a833300ca16745448eb10d95023e45886ab1f3623640348049008e00a4012806b004e023c460867111a23bf4362921f0bfa199c4078a6d15aa01444568fe58d6a22f2362c08f0d5623647cd88b50d8a230277ec6ab11b23e6c33888d11182166c46288b50d8b49a444e848b1e4e22e427286c52205023e7cd88b11512078403c88d11f163bf42cd88c5116a023c2518c829f170c3c19886a7094e227277ecf9b00f2234445886ab11b23bf48e883771f153f5e65481fa949b29344454eb3865a167c4458eb3105e06fc409858f0c5e3b22759c06900ca0cb47594f9b9f3622940f086b3014a22b27e6c32d1ba93e6e5448dc49f171acc4564f7b833201a403281f7064a22c27b3ce2d10213c462cf888b149329246fe4efd951201a403287a70f521d9440981ff0e3e3b22758c82f0ece07fc6dbc1bf1b61362e4178dd495132a246af88d51b030ccc4584d7789b61ac445e4a89951223546afc5b311692a266af882f0ece2a226afc0270052011c02480251aa2375490f4a89804e00a40238049004a354490f859703c201a403292cb03fe37f40df81931abe35dc46882e306de2a226bbc63b0b292a2645889ef151247426afc07d0b2e01946a881e12596019c6ad8695105220c452a8a95019e227404c84631171356e24684851172026444e4d518b5222d269cc595205a0c2266ac32f1b19327664e84e109be1c6264ec6c10d7a0e2c3038718991701147ce8a90990f1bb43514c7f8b02160c1f981a7036246240224c5b8fd620e42b886bf03260dbc84f4c4f820246c2616c8770c3e4252609c0eb01de12940114bdf931e17f44c44bb19312136c4cb4b319f662692597cfb31331221e92e9016862b0c546a88ce886fb0df415f82cd146a0b144438db71d512c4e3538473061e321a568cc2d0d792a761bb889a94fb1a3c526ca4d0ccd28362c092230c55275e5c08bde908f1b6c788809b14e5208603e8b3c8e8f0fc45c08477013629cc53e86da8af717f481b43fb87f6275c183424384d204d402241378af6090c9b086f70656344c09b823b153e356c2d9848111e225a44d2882102f201f48e38c9d137d04de121857b1a264d8409b898b134a07766e98e96826f090c2bd8d1326c20cac9348137077e1acc67190e319162af40ee43bfa2aa2b4467542438af60cac07386b50b6649a411d8243077e1aa63588ce28af71aa42d99269047615ec20ac4150d6a3d9a2bdc84719c61ac442386350c5e1aa419592690b6608ec2518537153a1d1c2bd88f924c2251c91989a08e8f1d1c3e288008af72a74589884d1096213c3e28a6d102628342fe8e950af63b8c98b4b1399ba314c5978527162617f47274b2f884624e444c8cd5117a4cb2589c52709b630c254ec961132622e44828985131224dc75f8a2d876e3312423c6a9065649a42d9823b0a6e211c1df90d1109a1f144008a2d1172241475f8988900320049164a2d909a212c42787c514da204c50685fd18be15ea506cd391fc90efe4238cdd0d6a00646789375109a212c42987c514da1c241df8ad506ee499a423c99312e223e493089470dc202a4243884d09621e344d087870f551aa619580e7086e26ec4c589bf20ba26644d785cf8bfa30c221bc0e7161110ce3588d128817263c646898c86570cac0478a71088210cc67184370d6a173c205892b123e248462789290022179e5688e948b9f26844e4899311f227140088487109a1ee42e7440b88163e2a2a8c5270d51102e205922912c62584472896b1e3e2834008440b870e15444c689850bda102c00845518aa220fc41c8a4f165e21944754551870e08fc7a6899a886f338c00c912b0572211c8ae8d7688671ac404784410d660064895884722d6029449084db0a4e20aa205c84d109629b435f9243165e264a047c32b088216fc11d8cdd011e338c20586b5003233c462d884d1096214c3c687c514da1c2420883bf25420ddc64883e30552243a1dfc3bf2459104647a896d0f0e250a205c08f19c616fc220823b0656102c4d08947132623e4243938e8817110419585bf04761054047840b0a6e338c2088a2d0dc2212c4278a6d1026149c483899b0bda258c1548eb0882b0fe48d14411811e110419585bf04763a2442687c5109629b49168411082a48f44278813003e102c2518ce3055217b463f8662882b) (ReplayFast.packedGroup 6 0x435a583c025160d2e3e0128b8e99a300948094bb9804a2ee263ac0251f91318e0128ff08f3b00943ce4149804a0522624c0251d7d30ee0128d7a987300946be47d7804a1f5a4fbc02513ed1c8601287208e3b009438e46ff804a1bfa392c0250e491c5e01287168e33009438c4031804a00c238ac0250e291bee01286fa968700945a14713804a1c4a5d8c26b1e5d2e5618588de955718bc3724aa98a42259254ac95f0616239a544c3ed086129f62dc8a7190ee44ea526c43b0a69282e0128925127a49044b3890b1cb226da4eac927121a33444df48d9a0d21af246ad29912f1234625292bc816f0c2405b8304919b0c844b748c99f3a27547d448c59f3a125c66948c18f1e4c6c4d4425d84ba256a45ec5b7231d22e60b0836c916b404402248b18d161a4c6ea9080915b01bc35e4729804a1ca2454c99d09b6263a452c025090a3a72450c52705e1227626d8bc290331ad44ae480f85a21a44406c9050b3e263a2e7c4db0b9d1fb667282ed19891ea60488055027512de71d81b1145d0de6242893685e31e7c1bc8a4f05e21b8a15bd1c5130907fe1e882971bc907de084807a81e3165c2c089d080d72674109899e80d327f453586de80cf01244258a6d1a321eac032c051245227ec5d84051a4b61af2024d0d10d6a4dd2023c05112f100a62fe89a2804f282c012c027004a00a402380491b66019445080f111aa16d403388a514a601a446084b70a4236843ee406981e2235403288a100ce22942da8a53094622d2033c065114203c446a85b500ce22a41a09053039e4d7403484a709461bc401087f103ee0ada034c0f111aa019445080671152414c24088c123be01aa033c8b100d2236403383b7062240e43d287a31a32293c4568cc51fc901a603288a101e223542da8069190e2d8446088b109021abc45683b100d7019c035852115522ab20fbc28b11ad01a603288a101e223540348067061e0d1c1a58341114a227445888a9076e0af41f491210f4d03c645881f7037e07fc45480f10f520edc3d387a30f1a2a3452782f90d261f8e23e8aca83ef07dc45a47a983fe22a4078806900ce0edc1f44769893631d2362cb8108ee0fcc00082e283ef019445081f7119119860c08568878b06cc16e41ff916a01240238029004a009c6d98065114207ee0e781f78b6e164a0f5c3390b864c22078c0f111821224458831d1152019445081eb11a240bc46441eb91620ca4452831d115203c4460830f00ca2284033806b0a42152c3f181eb0b3222d48f688c481e303c4454831d116103c6078889d066a22c20f5c8131d9218bc03288a11192073c2ca40f1861e03c44528329116103c603288a10092011c0148025004e03c445a81eb0b6e36ca0f5c01d2696022a078c065114222d48b381a5094a007407840c9813230e40d7901480cb011c0248027004a00a40328db2811f008c66d406583ee019446a80c90326009c01480470092009490f859d1b02203a032c08f004e00a40238049004a07dc90f80c90326233403281eb0b36234410988d9172a084c46c867111620f1445241eb804e00a40248025008e2334034806b1bfa1d8c3b28a9910223e6446c821311a2338c2f5866080cb357c18780270052011c024802503ee487c0648193011e233435381fb0902230403287630ed22a643f28c4903d63e6446c86ad0a3e22f20f5c30f03c2166c46888b5015e19bc5384065861e009c0148047009200940fb921f00ca166c0f588d11ef602bc45240658192064c03480651fad07de0fb88b483f73e2c45841f7819207ec0ff85a90b2633d431781bf11aa064c3628527117a1ad445681f7164622c20fbc19300d201940fb46c580d2019436f81f7909a1d946c081f683ff2ccc1098f271b06230446c81ff117107ee0c981e103f62354793832a83f723442d4859f00d201942c9858d037e18bc0fd91b51d9107fe272848318750326013802900920094023808f119a032445281ff11aa1b1446c87ed0f5223123f6c32d0332167452e8aab1bf91ea6013802900920094023808f119a07fc46a80c9114a0cb436288d90f5223442d28dcf0b0e17a445a83f111720b444148a6d1a3222b435e84db1fc91ea6034806b0b3e17b452646c5819222940ff88d5065a009c0148049004a011c04788cd0fda165c3d488d11aa21b123f6ceb311a21ea619680270052012401280471cba487c0cc859d1bfa1fb43b146c58092011c0148025004e487c7628aab1c9107fe0ff88d90426234404786ad117a009c0148049004a011c4668a7d1d2220320ffc0c9011e229401380290092009402388cd03fe22c41e2c387064a0f148e841ff8092011c01480250bd22e542d385828193023c0ff88d501920b84171830f06920dbc458889d23a22a243d488d9102619c453e88d0819307fc46a807d0d8a2274544808f11b219c44688a7d10321c24408873b00ca019c4588331019247441b78b8d015222a2544c1ff11aa023c10986af11a222b44588a7d0662206438490e51aee0eb45c688a894fb009c0148049004a011c466865119c601a403586631d9217a42f585970b062312362c1ff11aa0d2443e88b483ff009c014804700920094362921f0b3a023c0ff88d91a062a244668b4f18c620c4419836f152a1c2416e807d00ca019c18780cf11622274872833b076e22a2362c1ff11b2))) (q (q (ReplayFast.packedGroup 6 0x24e40ef89970006241c4d0809f133a117c2fe8ee31bd6248204fc4830a6e344c22c89a126c20a1c49c8003120e027c4908d5f142a05ea04fc459050e027c4cc445f88b2000c09b8974850f0a1c4ba42b79ece2de2143c999090614dc689845903be265c00189070d1616cc1e388eb09ce0c3c19e896312420adc22f84c703324d84051806b050e0eac18681bf23fe2ca43b142878006241c7fe82870f45139e1e388eb0b6614dc68984590d161a8c273806b0d5e258c001890700324e8484b8e6a89cf344c9b086f702020ada22fc8eb090614dc689845917061f0c3e28a5514da1f844268d2b09ce1b544d09361173a117c72a8bb718c61b0236ac68b00d647a422ac6ab1335000e4cc935512ea46844758003132a258c36a8454850f293c63686e48007266414386ed00050a1e36a828726c2266437389211e46128c4ba46e792c61b541439361133216d4373834b094e1a9a373c6e7133a077c4cb89a10daa27ec41f87b9130a3ae447546e7933216d436a828726c226844c28d011b2a248447589f112723f144b146d594c626649aa86d50f7e258a36ac0bd03be265c4ca84990dce1bc4376899d134217f44cc8f2320a647e2143c6d5130a0a1c373d27b12e90a1e37389210daa261414382130b8e1bc44d08963132a0e1c58b8843108a1f94384873911d605e4665842308a6120468985468e730d2c21e42878daa261414389a10dda26544b1873914c723ac1a58a628e731b544c2830b12720d045314287933a077c37389210daa26144cb85fd1332377c4758287108a1c2456f89950932258c82983271272108c00a87390cd12b7e29b8ea494c71a2c4ba8bf51dfd1b9e36a8985250225d236ac6d511d646844ba46d58daa24841a386e71342298c4ca86ed190e32148f14a638daa248437389a10d5e26644b1897523ce1efe18589388e7f2c3c45646e78daa24844ba8a870946265437381df132e344c4cc8d01133a17f45d186bc8dcf120454389748dab121c4ba86d513420b1405e89631e3e1ed43df8a070e7e298c37389391eaa1bb468991c48dcf0c9c0408c0d0c920f6479846d59e3e1ee441f8b1712c50a1e0ef8997206226720efc28712c5038e6da81b31e9e077c01080e3181d0a1e63586d513421b9c483828715be26742dc86f1132a2e7c4cc810d1242397c49c8b6b12e9397e7b58cff0dc206fc3178ed8973f0eac21183431e023cac4c24adf8daa31ac32886f7173e2b7c4cc4b9f98d61b5432886f7050e268431789990b4e4d342c791c3124206fc49c842319fd2b7e14386e7120e1b544d085a7269a470c490893908464922143c28713312a4e3788b9f06550a1e3738c6b050e1bc4549832b12e92a4e14384990b4e3e044ba4287850e26647938974836f16e472086b7249604346e7818d036e09a48c283cb1cbd0a1e63586d50dee23ac4ca89a1130a466c49081011331077e0d985c1068e087c11182871e2e216c5c681de8dcf25d436a89a1234223ac3738921064e2b7c49c8423057a005464d8a93098d2b7e3738921234223ac36a89a10682401c42a898523362652373d1a111d61b544d083471e9e4a0442a83c5090226549b08d1306de05e45f746d598d61b9c36a85c1068e06cc4ba86d707891b9e4cc85a718da266463586ed1a26248436a8fb31272108c15e83110dce21343c68adf20651b564cc821312ea0cac5cf86d5003d31ae4cc909f11d631ac4b1830b132a000e001897498d724e46358f1d1cde268278ec93918d63c7484a89749e3b16e46a58d4311d6248478e90bf932a42e659989749e3b16e435089630d16466c78e509f9b2e266284aca3f065539be1098975147e110269acd35125939062d28dc4813b027423b431f863e14645e98dc282eb39047378174a12735dc5a1508b8c4629fa840c93511ce25dc465895e9e6f3cdc0ac8157060d41a64df89a511e224348678968a0cb146c2668d12a0bb1e3428c50518d62250281dc4990de22a7a81bc4a1069229ea094c349087a0fb42038128a05b17ac4b35017a502127410986d9201912de2e1851114e612da809c34520a1404604984729feb4b9c4fb4b95972a246a7f8c2db08ed2e565ca89169fcf23b449d80a926dd3f964dd859b12193f5e04c83451f85114690d91cd241211422c2c3f30b093f2631792f29f53126451b4b658d421bc4066426784ce2d927cdc30100f53e2e01f8ea304c621ba7bdc1b31e460d1c52b846b05c13c462de8efd86724c22764c03308ed3b161d085889c7716ec71d4ebf812e04ea759c49f08e13ac6357894e9d3b1ac4074cce301d1161630e85849d2312344784e5b891a23ba72cc1250fad03a607489c29bfb17ec2fc8b429a2b34544899177128905ee0bd845c9b433c7c4734d81876e02a47e28e1f124135f60b583e893ab27544d74c9d857625a448689991ed63312012c0251939182e012860a892300942484d7b804a41925fdc02517f513c601284f09aef009494e4b51804a2d4267fc02519fd326e0128c9a9abf009472d4d5b804a4a1a08ec025023920b6012882c807b009401e40ad804a02b21d9c02507651d76012875c802b009400a437b804a0dea640c02519012f660128bd8870300941c04735804a1cd2637c02518dd0a8601282a0942f009450b428f804a0a3a1c8c0250721356601290e69aa300946ac4d03804a) (ReplayFast.packedGroup 6 0x4e2c432470d92e21c344c947398ed21ce42518a368e7326fc3b4810d0e7226b44a3892f057a3bec4b847698ed21ce44df832b1c8e23e44c9894712e24984200892f0ee622dc35a876f86e200623b4cf27137d1ce64df8f270e720cf4497834112e22dac47c899306562ccc4d6909d1e06013440c93608e7326fc4b88b6b11f216fc43f86a310aa264c37b89ad213a04344978f0326c21c3635a918d00311a6652d8c44851b0a3497f45c799c622ea2bcc9e1101d01a60348d1288671dbc4fb4405880e11c2200c1b30b6a294c78b85871ef61014071406988022aa435c86f70d6a00642198a6b0af2171c34c86711c2634643c5884b13b601a40df862f1b62413c5ac469988021ae437b85790b8e10cc35a801901ce1ce434c8e131a321e2c38646998af2100435c86f70b8e039c39c84332502008490b86b116b115e635a801908021ae437b8791009910ce84d84330d6a006420086b90dee3a343a28e128867100435c86f70b8e10cc4f886988867100435c86f70b8e1ce4803802121360d042e38b010ce6235a200c401086615e2200cd1308021da470987918ce2426a3b4c769058a1ad46e8476988023dc45548d130d3a00641d88401187e17643c886991c6647743b486e10f7f18bc69747919a262aa434e80190762100461f85d924fa1da4370862f16b234bc84d4769909a1e34386c5211fcd144626a89768803148434e8511155200645be862f134a10042c645798a42269a288c521135217b421989a68803148434e8d1318ce16cc4bb432da35e240a06ec96d063a250a068c5d7172501660fe807d0d16034402c8815012e1aac439897d12f21cc44bf40d182661a2c53f86ad0d561abc24491171c5603444b6892b133a036e1d882bf1f0d034606889251362265c4b382bf00220dc489e40d18e6227bc4cd91491bb1016636485e903fa04cc28384810d161ab435586af08de0cb402c8401088e40d44e886911052209c54c8a4f0ade34dc8394059891204cc24085690abe056c28d89ff000a037406d80d1188e3434183859700b21a42244ce5b046e1cc424688f2865b113c761887283fb04cc28384810d1607f409a8d2108de406c40a839b0ed2165c83d8691104e293c4ba821792be4e4c4a541fd8266141c35584810d16348423788150ed2165c2bc869114fe209c3578139949e417a099c68b139a276424481331346120482389a4826712240fe813303c204e4345888f065a085c0cc90450ae9085e10b89a883fb1a2c4e687910e1a144426789d9090207f41f8889510ed144628888728e1b1a2c09c888f02660cb424489cd13b2416c4d1859d033231dc45841fd82661a2c09c888f0912268c0cc859d0ca20cb444880bd22a2226c56888b1071e0e341c38607105e1c6437d87670eee1c340fe47918d1622444e68791011a1a2c44889cd012e01f40998139111e12244ec87bf12760af443092cd13452186196819914be37523dfc68b027204cc0f08489112227644d281d501a63fb483190c28f2304cc3458139111e12244e689d9090211c41f889a3034706642ce832d02f715d450c8d8a8267120434589cd091224240998891034627643c8848913b21a2c4e68909112205ec6eb479187da42ac022440f867e02c418441a38902276434589cd091224240998891003a11cc04689091412068c0bdc7bf121104ce244868b139a2244099833f1276103c2808139111e05ec4b2440f89122594267868b0272223c8a88b1710720edc3c88a4f226d04ce345889113b2007424089cd02663c242368489081e1efe2db89a48267025c0998caa827312243458891139a2764240813912121d8e00e83450ec6444a09cc68b139a22444ec81e102721a2c4e6889113b2444c3458891139a02642408475099e1224345889113b207844f089cd01320fc41f689a30b3a1efc8a8800105c6064c57147bf93461674458889b10520dbc54c915905c51d8e71c888c827312047be8e7314f602647759167110611d409c81a907da0112110c21f04c60882373c003133e0ccc3498827149e314a278cd7707d1131e1c484691969117e1688827149e314c4148a6d158e12145468b3f105a27e41dc84f083bf17f496040038006267403590be8007117c3b188eb098e0064001890703be265c4b193a10662330c4cd86ab0dcd1d8e32884c70006476c4cc926909cd117e32884c70006476c4ba8651098e000c48381df132e04dc4b193a108bd1b9e4d083770dab17f41548860898f1acc4b184c71242077c4cb899b00d626540018907133201e444f899c898f266c0358995098e42e44ce44c783be265c00189071c921fac5128f5280d714dc001806b00321b54026406b8d16131c03589a103be265c001890712c61b544908199070e1acc4cd925516722db236ac68b098e01ac4d0899d0ce22662263c09f130a14dc32884c713321bdc6b1897489cf061c05d44c7813e261429b8963098e24e436a86af09cd1b6667190908dab000c4838331064a23ac49084a11ada1b6404744e7898e24e44cc93a10032000c48389630552077c4cb84e7251e2482273c09f130a0cf443f8974898f000c483896303be265c1db845f99861152143cd1f1ed1027e1438939013e117c357801908b214dc4cc897524d2258c475906f1a26479222fc003013e084c35791da82f7344c5bd409f850e)) (q (ReplayFast.packedGroup 6 0xb7c03e8461090217144af434385d6139422c87b5007607744e983430cde257a03ac51f09ca011e5ff8b1680770bac2728dd305d607740348075007611a455c8927008e116407386ea88d31164073800305ce139449385cb090641c46e38047107e1ee43e29041164202b2023cf5d1f1900ee23482eb0b66169c034845903ba1ae4272807526aa08b435a8003008e35741738bed00a21b7c6e3883f10861f143f28b21007602b2234c45905d613940ee807526aa1ae437b86a11a962c0c256832b08d22fb4587805080eb0774324935503ba0bac35c845909ca04dc6ae8075109a212c3dc8a6d0d820dbc50e8b2680eb116435c81370c92077403482eb00ea1b8c1d58a79156e386a03ac33d07fa12b46058075198229e2324c6b908b2192409b897a8c9301a417584e5090625ec8d088f11d360bac24181dd09ca421c1d58a790c03028c5d98b8283bb11641758601013e1ad407384e503ba0404034933683bb01a422c81dd05d6180404f86b10d6a00646ae84e517a233ba300c2eb03ba1394300845d08b23572323c11701f9180628f84e51731011e4258a6d008e25fa2e5cce317e222b207fc0ff0e8627da2e3c7c912691566272884b0f5a372a2a4c6590a910e1635988ac83bb0bac1c2845901ce000c28f84e503b912a648b8b1712650e162d982eb09ca01a41c2443580de390a175c45912ee0bac21a84a912460cac7238a1f0ab224ec00a89648ab310d44bb82eb08b22cc419544a9886a25dc17584590d7204dc37b9386886b10d400182eb1352268c03485ce886b0bac35c845908d225da175c9a512ee10d400182eb20da49a449189651ec60edc1e3893a85d7259421a800308b20404491870505d510d622c80690d6a040400c89231a32212c3fc44279e16039a175c0031ec63e141dd83b707721f0c39a8ce480e701fc10986ed05d612a42ac85a10b96171c0398507093211bc239868d084e10d2039c91d12f61bb435586ad000625f425493011206227c4bc85a71a86149c03945cb8ab2168403f8019057e0ec435687728b8f01fc175821312fd1686357807e8ab30bac4af453d9a86286a254c21309521bb425392d30a7a165c78a8ad70d56002a254c6ed094e084c78a888115ae1abc3568a410032000c49389690a4e369c48142eb80fe1bb43b584a324e616fc2e582eb15ae4b4c10984a885d701fc25192730b961dac486807f0ed6084c4dd86ab05d61dac4dc84a320ee49cc2df82130ab218c45e345598c62128c93985bf0ed63d2c4b444a98d5624fc4d7890d1376249c32389b885d71dac356800304261abc3558cf119c6149c9c686e880ff260c1758b3312e20bac03f89bf020224bc4c1855911f212a484e85a10ab226b44b882eb00fe26fc080892f13261d144ae86b526c2120c5d98dd31b8e2c8456580ac8ab326b44b882eb00fe26fc080892f13261c349b085591e050bae03f82eb13061ce4234c6b5014e04dc116438598da374c36f42eb937e301c4b88385109a01fc4c982eb090e23e42408765130649a449784690b43414c5bd894688d3260c934892f0b6625c44e48739136e245433a8325195247fa1c2c003130621944df85b318d90bae39c89b700fe264c001884d0f723ad4603838513920bac37d86010f721fbc03f898313261ce423489b685d71ce44db807f1326000c42687b91d6a301c1c287ef1392260c175860108d3118c22e856f249e4d84760892f09462a1a1c2c84b0f5a21343dc84dd08c2045c25d42eb800621343e28ce510a61c244b88c0700fe27244c980c111f20e144a3926101560a8469d872316f61e7417583e281831ee469e82a113ee0ee423180c1017e0fa21c2c7ef1392260c39c89b7095226fc82992690cea3b042ba41f58512371c4fb40cf838e08e2053c6b1049501fe4df85c70f2223e439c89b70b5a134c4d68649122a1dbc4c1849d10fe2d944b891bb061e0cf44978675213a122c053807d08e601fc26785a10fe501fe3c886490e7226dc48a876f1306171c2d6849d16ca23e426989ad12e246ec43f830f067a24bc33a909d14ea2574053807d00fe122c23984cf0aee151c3ee87e90d66293c38489c518a61b7c23485f5019733445a140a78ca2122c39b8983019e07d40538e190fba293c7e086de814f122c39b80cb014e1cec426885110a61e043f2870905a63bd439983850772206a39dcdc70cb2152c3f0878105a63bd41c280268e6f1cdc39d8a4f0fc222c2324d3550c911dbe2e3879111f2134c4d689712376194484e848b0ede1fac3f98a4f0fca22c66e3887511611dbe39c89b70b8e07843b789471d1a428a458c54b1c32196638e86588edf0b9c324c5c709a61e4406645c78e7219244df87910ede171c44ac3fd067a36623b7c6490e7248d43599261128e25c43c888f900321e1c3c6884d0d623faa324c895093226fc3c888f90e7216d47919053125e251c9308971057a19243c5878d153621346628feb028e2a8c58986b30edd218635986b519c6218244ac9bf0dee358c4c1488d9d0e35a2430c4b10005215622180310f65206624e8efe8f231e448d089828b8f1ce411686b30b8d1e463c88e0b1e011e464df9325087a0d2425089470d420c3c3c889c90de201344ae9261125e0af47c386b513411e4639c92610ca24a4435992348ee73e1c00147398e72260a3b4c7dd149e) (ReplayFast.packedGroup 6 0x26ec03e85fd1d9e2c2428b42f3825626bc071849912f6484c59b8b33137509e66fc8b09157104ae1c380e309323ea409581e1156622ac66b82f319c609e44dd8293127d0bce2e08c7118fd09e65eb8a6911e628cc839412b8256038c7d484991376243415482eb003209e426786b3162e338c4dc88410bda204c57886630b2e25ec740843f07e24024209427984f2038a175cd19159909e6733897a8257038c7d480a500321ad42ac40e38076262a053c3b719fd01e61db893680933ee44af403b80f209e44bf80e304f200ec02480030d6a14ca024c2790a4e173c4bc403b81c609e44bc80e308b217f403280030d6a029c071827900f22bdc01d80190d620122032c5e719890126032833d00f2338c3708b7d109646044b5403b81c6019413c8459007604ac17584a706920bcc0738b61126a1ad400c807904f21a2c1ec8967121639fc3d18a4f1d3a01221ecc95f06ee2b5442287090ec10bce00184db00f2149c2e586b3077d0bae13c8ed505d6000c26d89350a4e494c5e886e285d700ec07180790d6a006467886b100de338c6fc8b7d19ba4caa095c07908b2220420a40e380f2019413c845901c604ac17985a723662b3a095c03b025636248e1412b80ca0cf417586b908b201e401d82f30b4e302c936855702560f64001412b8b4e0cf435a86b102564aa426643d980ca0cf4605848109b60f642938bd10f8638d2200cbdd19c90f660328a5514da329a175c06504f2116403c80e300762b5c17585a701ce000c1ec833d153e3f1c2408d550146228c9cc8b2687b31164073800304f23b542938daf147a3a5a175c06504f211643508d43090214f422c80e70006136c5e882ea86fb149c74b424b80863c6a03cc065007601e417941c1830202cc07940678e8212fa032c4a300ca000c26d8067038209e4243800309b622b45df8f8c80cb092c032803b0de23dc403381c104f2116407386b50b5a34fc00c830f1b8a279c0379131107e1e0448e8459057e0df48f0424b838209e41258af712fe25e42fe889285e709e44bd424b84f201940aad35512f5019e03282790076129c033905312f5019e01d80651ad61bc444081c10d721004116406588b2019c032815508d2109c00141558076019437881c10d72129c7b291bd13a9019625181c10d72116401d8fdb02aa129c12586b5000601941ec88390696293c5b082eb96123a5a125c03b0382128c0aa84a708b200641e38d190696212c5b0843719e5055635c84591fb6231c17580e70d6a00643d08cf11a321e2c425815505e627f412580a482ab24f447085fd01020552175c4690005092e31781bf1ee5019e25181c10d7211641258fdb19c6019a125c03b049609e47b2897a8497070422c803b08d2000c07386b504960064412834d014a368c37886a2838307041758003090600ec92b846889070704175827908b2120c13c891d0ab3327449f41c19b1200ec8e181c0894709e448e41c185d609e40e0891c81fb07d425d874301f9070600184db04f20704472852717323c7a0e0c4db0382121e41f87b91b410bae13c845901ce169c175927504f2116407382eb0907169c55042eb8076116435a801901ce0bac3788f651ee2360c317848685d7116435a89e700321ac40738ce305d6212c7d9937485d71ae45368d19257509e635c84590076128c13c8a370656484c8d082eb0906000c35a80190d52121e024884d10961e3468c891b11be1e1c48b44838d7200ec2518279146e1164175832b24264684234c4b508d2246c46f8917090e3602234c46911ca23841db8f6288d3136c2349199038111a67af893284f300ec59986b908b200ec25182eb04f200644f38469124e2494495891b0b6617f41d886a7154e0c3c29386d50006029c47d44698d72116401d84a305d609e44f38019078e42942348d1910961e9401d8537090623c447788e520a617f41d888c711c23b1c7698c812071120e23482bf0102285c4b4896720a617f44638f5a88d3220447a8a1712d90f1e052801884f31ae422c803b09462ccc17586b50006136c13c83c700a220fc41c87b90f8a293c2ac90a50006116423484828ab3000c26d83c708b2249c49290530bfa4862241c80120a625a2234c4db0a4e3c7c56588f126aa23821e3c92b110223d44b68f1f15622c5a13cc03b0d72116459984a305d61ad400184db078e249c4b48f6f110209e21e3c03b0d72116459984a305d61ad400184db078e100413cc92b04f225b2200c6b50006136c0288ba110710f1e01d86b908b22ccc25182eb0d6a000c44083c707b3136c35c8a0b0a4e173a175ca87026d09e658b883f0f723c7c3c788dd26c623ba0eec01f1e423f0a04fc10d080101d63c78bb712d900ee0ee86b908b20bac04f803b000601d419e8279090217146ae4279858a147c27286d10dc6371c14484690fbe151c1ec827888d313945dd42799e9a1ca441f88430f721f942308bb719f6021203ac279124e0bac04f803b00ea000a13cc2eb013e00ec001851f0ab21b8c1d5807503ba0bac272803b0006147c13c83439b3e2eda13cc2e708b2237c44483c7060e3574300403b8076077417584e508b2039c35a81010032013413c8fc9014d027e01d81dd05d611641a1809f01ce1ad40808019009a3ecc053434385d6147c0ee86b909ca1cf43da88390d820dbc1a1891b067a)))) (q (q (ReplayFast.packedGroup 6 0x1e84167409d8b523e0424f801f093a0fc42c38ab5013a06b41ad8d73013611dc019812d05be01ec206830106a10d6e2d483f10b0e06b49628ab5085e0d6a04ec5a91f02127c00f83f1258a161c55a91a71b5a103421791fb013910362d4905507e22ad42c8864323b2103220ac95b123225744ab88e3082a2542167c07d21520b3c0fe8a21259d11ae2d4859307e24b142d48587156a073c0ea91a70126119e76482de86070c0c2c944418c5e32ba1ebc63b0d010bae0b29160841f11bc23983ed01220112081c6c508d61622060c93f018201cc01d893709a612a2060c20f128e040c535893b018223f417588e10d5e24cc678909719d5083e081865107ad040e17588e11276122c535820f00b603044a182130b5a251c338803b126e013400c86b5127213542208fa31b061da42c9862f0a8e36ac0ec818b17ee05ac233846b10de0dbc081813a8883250c1098947007624dc78585a2841f083c22084a9926a01cc01d8937093214dc499894305d6030447e887f069a320c49e8c490f12000c44f90508883083c4a180c111fa24cc15482eb11c224ec1eb89470d5e24c4678870b1de50f9e02f923887af00ec49b86b9126a1bdc6b1420f842616b43208947007624dc6c18dc50b45030617588e1127e0d2c49d8a6b091603044a182131a02251c48b8933070e05e45f784d500061ad41eb40c1869624fc2da8651126a030440c849d07ce22f402e90cb041e164a1f3c935018224fc1a5849d208e24f43288a6b1282338c99f8e8887af24cc4988cf1235903061a5893b05d623841eb8947126605e42458a6b126e1abc4988cf11de634f4426885110a61f143f287091706386467d82a107ce047406043d78ca224d401d89370d720d2c37b927a869701cc49f803b126e134c4a184991e46245c2da8933069624f44fd8839149e31b486893750d660ffa1a5c93f00e600ec49b8499208e24d2175c3d70696128417586a687af24d41eb869b10fa24fa1ebc3d712690d2e49f834b10fa24d21ebcde9127d0d2e1a48917069623f449b803b128e084c1eb8935088224f40cc89430b3615d449b803b00e63fa449d86990fe50f5e49b803b069601cc1a4868d122d0bae1a588fd12660d2448b84a10d4213644a384a905d61bdc1eb85c512690f5e25083d710ee416c49a42eb8de2250c17587aa89530d2c47e8349122e24cc26c89470952250c6dc893d126a3c9c49f44d98d5a13643458349122e24cc1a588fd042624f43558943128203a476b44d98942192426c83f112691926254834b0c9224d2354cb6908e51a3635a87451261192655a832a8953084c4a3803b126e128449c843d0d420d24378893b26ee13545ff84a88b8b1ae401d89371266127485288fd017a24f42e28349111236e44a184e310062752300c7e1107e213462b85450d7a1b0472a841f18c5179e4e58947268223e22e7c3f313ad15ee11480268ab3186c72e85a5036a4e022abc1b314e600041724549861e3f742a1d0c12639117e22f84df0df5117e4c284ed0df50e0e35c91ab130a000c4cf8383120e323c2fe89970bd216ac76e89210006117c4cf414387c6050c1f5454190661c244138a4f105229b46a88b430df61b846bb874d26290e0e1998c8f0b3e222c154882f1066204c384854309920e0c1f18e090d761bec5e48b7887070ccc154888b10661c24264859f105e204c2a18c8f07060a9442a8eda89930e2c26443838b3e0ccc445882f1026150c15488330e1220a45368c8f0a82050c1c183ea8a87180c713454185060ccc445882f1026167c64786ff0e3a1ecc5a1860508862de21c1c6bb262d0c9638e838916850ade18e83b702f614e4565417b909a214c54687090d2615041f2415d82f605744de417b83c23fcc4d78199064a05ea0aec2b70256084c4d289bf09aa000c0ae8781107e27e4358806e82bb26bc15b8213137e04ac0ae898b070e066419284cf05a601f49b942b7935e0c940f082c513763f9415b8383137a1a442bd8829137e2a6c3578afa870726ec0f08fe5025626941c185fd0bd636144df43838a860aa40cc832503c2152409283831c5a1e9c40883e918be0a0c1dd8e7c8a93339c73c87a6856f26ec4d781e11fca15244dd89af03c23f941628afb056e17f42ab45498f0628644098e4916f226e42fe85488aaf1abc4df45498d5626fa29ec6b3137104ae09580728a4b01a42a345178b760fc424b844f097e104c0d8801e89b329cc04b8474897f125c251cf9d1c411056712832f105220c465a80e514da328c3f2838d0c6e18c420a881a890f02544374483979620cc3848827149e20a45368a5509260cd4629845d1aa21aec3708d7707c511a626c84b888a720c43f28827149e149221bc9a51a92262a07ec44f0dde12942b4816b030621cc34186db0536308a035c6e320ea04ac4d280fd09aa1ad403540fd82562694735843701fa000a21bc6e30d6a41d2213c96907b20b14213804d0032000c35989a501fb2c5c42187e50dc60eec6e38ecd01fa00b40bb854881fb2c5c41c87990dc60eec07e442787b21ae46268453061e01a401d83d912d20e1c2138e97109a212c3c08a6d162e133c239807d177a24fa213c0e711d224dc6938c72882b13a445943d9825625a2179c4991156216451f9009152504ae0718499058a1ae409589af05e6275449f8c15002a) (q (ReplayFast.packedGroup 6 0x258c11286df109a2a343c6894f0296248413e89392046266213ec003133e258c0a589210a360b9c18e8d690f9a44fc05184811f9e26644ba86411132056c1a28cc6844b18bc28d827d1272108c372884d151a1c1411286490b2e146c31789630006267c37288530e1221345468781063a1a4c4cc863b0e163f3a112c27d1272146c31789630006267c21186e5109a2a34382859710a61c2442587fd14da1e0418e899b13321abc4d086930e16265c92a8fcf16da177c320836f044a22e2385c003133e0c742b581e312424ab48a241e399fe0af40f147058006267c89f896284fb09f43268999039e01b4320427d84fa2662326c9ff1e85154e317851b0dbe21344258a8d0ffa154c37789a10c9a265c4cc863b144e266a326c11712c5154e3178003133e146c36f884d151a153c2a9843b12c627fc526864d12ea1c1461482d11f9e38844c247058006267c18e8333066a1c1214bc29724051c1649c890711d6073c81e46ed8d6601ba375c2bd19311aee22785bb0cf91a6e3fe8a4f0f3e2d0c37d8b2119a227dc370827b0bbd1a6697989988d1b02744ba466d8d66253a324c6ab134119164138643949e3da422a412d83d604b43de856e8c33000c4cf859d12ea266404e89968c2b181c37d45e7834a241a243c18b19820c12167c11f0fad07ae24381eb059e261426c89628bcb0b6c23944d98006267c1998335120e032447542cf8006267c16784d912710e06763871d0701175e0018485133d1716763838116421c72167c1eb090e0c3c001899f12c60ccc19a890711d612142d682cf132d16b68b7807d1fba165c38342cf859e26742d1c83712e907ae001899f03d6241c199896283d707ac2d1893883d707ac597899683d70c3c001899f0ad607ac7e789751332168c77689388b47000c4cf84d9863a258a0f5c995000607ac4c2899f091e1a3c41486b926c2283a0f5c975090e000c187899f094623ac191893903d62674776899883d7000c4cf8487094623ac191893903d6265c4ca84950ca23f3c34785fd10522a6453686bf06de12a6604904a8947127c3b144879242000c4cf832912c5045e001899f090e241c19982d1022d121e001899f0952121c16884a3130a187c26c44878006267c194831d066a248449c88eb0366121c8b744a38006267c34982d1090204cc4c284a312e914fe8fb921a89b3416c4ba44a98b7625d213fc003133e1664417868f0d96241c13f827083bf000c4cf831d0006077c4cf442f868a170c8f544158b863e0213ec43b039e1914971830c82970afc5a3814a84e3000c099899e829709c4001899f065227bc0a5427186aa1054001899f06aa4e8409f8b2306e20ca473580ff07ca1a4c138872702970b444cb8117933225d404e898481ff0dc415f87a70f4a1e043ca82cd06c2447c13e814b022e03fa138c003133e0d549d0813f16460dc41948f0d085e09c43d283e31aee09dc3a58775055a1234015817c84e30dc415f8a9b0f2a0b341b0911f018e09f4640413f86e20afc194884d1096214c3c08a8d0f2a1c245aa82cd0d220d8488f83e51eda0f8c0f8811b04e204fc545442f8a7e10ba20ac46b0829120e3ba82ac88d7000c4cf8329129e0afc1b8882915360b344198709104e293c3ca93a10a5a0f8c1f2911f023638346f84415882a253a217c94f0006267c5758415904e293c73541a18006267c2ce89070fa22662096c003133e32d412a87170e5e2d0c349882914aa06842b6812d0906258a0d0c2550e321d5c0d0440d89da0ca45e1435b940607b2167c003133e16640f6882914da295424282cf26320d6c5a18003133e07b44138a4f24f2314c38e435b8006267c0f6882914da436a167c4ef1e723d8213fc003133e1a3c3488329066a248447580c9090a2612096c46316de0212068d289004d027606885a9156a00cc04e86190c2a3e0424f849d090241542f4825b012201c413f86b319e1034604e80330b522ad42f292f2813b00cc12d83f114ae16a47c0849f093a120482a858703264b1455a85e9013a10bc038807d1b920b3c04888a3244e3194832812d169608f41b7835b13960344497435b8d7e20e452786df01d2175c65a423d847a0db2096c5a91f0212741f8803314ae4b1455a809d085e01c412d809118ca0b3c91386b520aa127c6e49065090217a41d586e3109a212c3c68a8d14da0d6c32592f310be1af40968d0e86b700cc7d98be2859f00cc2d48ab507e24b1404e842f00e2096c04882cf0b52221c7c0849f07e200cc52b8ab5258a027421780711b92489c63284cd0d6d0b3e01985a9156a0fc4962809d085e01c412d80910b523e0424f83f10066295c55a92c5013a10bc0388dc9093a120482a85870bd2489c6328c211696064c35b9065099a10544f58aa7119909fe26785031a263ebc2f38dff0d7904b62eb8692813b00cc2d483f10b0e2ad469790330cda32ca019c5a907e2161c019818b147500ce096809d0b523e0424e849f07e236b455a8877013611dc019835105bd04b62d48ab5013a183443b861b07e24b14235827f1b5a026c83084770d6e04b411e916305fa0f2c148c6411db108f6148823c84ff16a47c0849f093a0fc42c381ad06a502762d483f1258a2ad404e8a73145e11dc0488ba50b523e0424e8ab5013a29cc1f892c5145e11dc04d8d15093e161c0c9827f0d5e) (ReplayFast.packedGroup 6 0x265c1c1859f120e266402b8627263d015e1c18597044a24840a389a104fa106c00081170006267c4cc859f120e27c414089970366015c0618485025a1aac172899b22724a9a1c1c1471342015c001899f0186121408b86450d1d0a0613e8003133e030c24281170b3217fc431427d8006267c0618485022e194413e8fcf0d1e20a44cb822512420a041878b768503258c001899f0186121408b865104fa3f3c34788330e12015c4148a551e76209c527814713421abc4a78ec718a63fd213ec2251242000c4cf80c3090a258c13e830f063a0ccc49c85ad120d09f60a389a100ae000c4cf80c3022e1914168422584fa051e08b805703d6258c001899f0186121434988330e1238244138a4f105229b46299279028d04b62cb8c6512e9015e08b8651025a015c9d0412d825a111c4d0412d8186000c4cf896305a220a4536812d071208942768d50844b030c0018bc3133d04b60618003133e0b444148a6d1786045c061896308b20e0c35f4117844a266c0968997133a0a040618963022e20a44138a6d149e314c13fcd5b07123672112c12d132e26747208998825b267414081eb000609fc49c899f0186258c11286931052209c5368a4f21b6314c6ad899913361f4409641a180de3ee2096c003133e241c2ce8281044a07ac06186931052295498c896314da2b1c4138a4f105e1d9c54c81a10dce436c0a3812d04e9068600180c3133e12144b18281070e15ac4ce81eb000609fc49c899f01861a4c65a882900de2a640d08d9b0e0e0b242ba428193420a04001899d133e258c1998335120e168c47542818766209c5278281088f1abc9d043b38006267c16880c285031b84140863708a90a064b180c30006267c4ce827f12721214168882914aa20cc3848f3b153220bc3778c530dc218bc38e82810d5e1aac4a7899b13323c6448385530ab2265c12c8b7f16850a064b180c30006267c16886e312421abc235427f8006267c0618963063a09fc4d086af25aa253a13fc963076e000c4cf831d0186089434988330e12209c5038a4f105229b422c8537158e1b8413f838918aa4a240a3854105023dfa13fc3e50d7e0f8c360825708be37c213ec9a112c6052c75842258bae030e061897483fb3d041f98ff10b11043e24d833b14f503f617182df03663ec2061c9990186043c2d789f101f9077e19f80d481fb043c07e8985022226840f585af000602744cb899f120e18646ea8829153237145248996821f030c4c2809d132e125c4b18003133e2674087850703f6241c1998dd5104e293c0ef86af129e3d5c59141df8006267c199809d132e37544178767037e07548ff901103322482087c003133e258c4ce809d1f9e265c07e84970a6e268437981eb0bfa09fc348917317fa204c4148921099e29b480885630abe2b540ea8447129e4c5c94b85e7021d030e4c2809d132e258c49c80c30b5e26740ef82251341030e001899f12c624e418e8985013a265c29b81fd120e186411289a103be37544ce8829105e209c419844f14da1d9c5278a070e12108c62a86e121b62f04317827d0bd2181c2f986810e2e2c1c14d874f1b7e3a641f4817d01860eca13ec003133e241c4b18939063a26846ea8a8d092224844148a6d1532261430c86bf06de30247d042258006267c4b18939063a02744cb80fd044907f6001899f12c624e418e809d132e03f40fe89a1044b04444ce89ef104e108c32141fd92c624e4001899f084607f44138a8d149e281c24886e1124218bc064889915b21c6a0fec1fd0006267c4b1831d0d26363423e88eb01922484932849083fb258c04e89970006267c18e8acb04fa21344258a8d14da363447580c912420af464d856d13f103f64b18003133e08940fe80fd03d625d44cc85af1a5e265c26c8d8d0d9623ac8ea890689b3258c28d822503fa03f44ba89991a5e20a44138a4f1596136449c464d811a024c1a944d9932e16bc34c8dc5052f01bc500414783d6000c4cf8ac701a103f64b1829701fa1c2c4cc40fd81fa26843268827149e258c28d870481fb26844b18003133e07f4112851b090a12344c2897511d61abc0a3894f1cd6052c42989210e12136407e464d80061a4c4cf41fd9332258c14b870b0c9a26840fe899c8e17000c4cf831d06660ca449c8907204624820fec9630a3607f44138a4f0e0b39ac75841fd8006267c16889ef0d2626144cb848103fa0802326c003133e07ac32682d10d2226144ba8fcf20aa2662326c963133a146c4138a4f1cd61dfc4a786498d66266a2aac67f0aaa1a0214bc167052e017c29a429782ce0eac28d89630006267c62383d3052e267432489970c9a241c1998a811ba91936112864c8d33000c4cf859d120e193678c89988c93258c5408116852f000c4cf82250a36194402b827d0b3e3f3c34c890680af258c001899f061e07ac19983291342241c490839905ba13640c981b3130a1214355805684fb000c43d899e844b10ec14b822504fa241a2a9c9070006267c2cb859d12ea265c4cc844f0c3639748db921a84fb258c001899f066618bc28d86df185221342cf859d151a267408b8996844b258c001899f0aa618bc28d8225129e1b7c9d0884d10a62a34384827d134207ac348837716fa0f8c2f4829b0cb626740f3897484fb258c112894f0296248413e86ab0a2a193213ec62f0a36))) (q (q (ReplayFast.packedGroup 6 0x20fc3e283e112464dac46f43e180d60304357807f0d66000c0378f3504f10f7e1498ddf00d6030404e83a9952a25da149c293072700ec2d042938b421ae44b086b3131a1ad4001806b01820a4c4c393611a4e310c646884b131e29b40808b17123d0a4e03580c112c20edc35986b500060e4c1498101146e247c037838714ca48aa149c06b018225841db83a90d662634671898f0dc217b4149884f123e204c7918bab12090ea64b0806b01820ea4637891e87530ea448289610d66263435a800300d603046808f23131e12041c98987191225cc41f92690f8a01a465643a983c20ea448f8671131e166c4b9832b13110ea60f089610d66263403580c1058a0ea46dc85f31d5225cc4c78fa716661e0441f906a8753258403580c10d66263435a8989076e357c7b58e5f1ed222a21c9c3b700e600ec24084a718f6387a1a0c96109a22592179d1a112bd08ee146904d06d906de24c856081ab0f64493406b8d6a01ac2d040c580fe084c6718ab912d248444d7406b818a08ec35c800301aa01ac9b68969134a1bdc26a8d6d11e205e424585470fc21f7c3ee87c514da293c6728b17210e028c561892680d701ac11d80c501aa0b9c35984e3036d093e3d69378836f01bc35c800300d206dc4258a6d0f5a4de44bb8279067a3b820dbc06900de1ae400186e3134a0eac26a86bd036e20fc05187c5049e0cf4770897a849f000c26a89271cca120421341b780d201bc53c827910720bcc4d2406b8d661ae411d80c501aa01ac79f897a80d708ec06a81b700d625da0dbc5b910b21274945406b81aa16e4035833d237e024c16f839714f901ae06280030a3e1354493896923e601aa062c23b0d72000c06a80c5013a169c4f886b3049e164c0ea81b70bd2187c43b8091020e0bf47cd807b09aa3aac0518303090208f41b793970d850bf604e8976849f1ae400186f71a862fb42888340818b000c11d86ed049e09e441c883f0fde4d5403482f31246268c062890885e7135439e427998fa1afc491838712c9093e11d86b901aa0cf4746887f0dee1a94127848100d21acc6718279014629e41d586e5109625f48c0897884f312c4001423b800603543458499047609e482984d305e6259c376890b13660bf419e8e810fee1acc07442fd92ce1bb4001892513f220e452786b3136600444d842f381aa1ae4269849920a602742d38c0b1e022afc3598ce30b26075c0ea82fd05e611cc267834112da154449543419bba25f2179cdc905e602440c6858285e732841d4836c831b06347fd836c84f309e406a82f312f509e64d7823b81aa1264001856b0d6601bc11d83d907be0d0460a86a7124e165c1c9827887bf1acc06a800304760f641ef903b124d0f7e06a86b304763f941ef423b8ad601bc9aa84d319c608ec1efcce30ad601bc3e5886484771ae42b5859715ee342411d886504fa212c833892a8727293c62d427d90ca212c4278a6d102627e48c940d58d661ad406a86af04fa01fc01d8393123e0b941e4c13712e50e4e35a80030d5e01fc01d8a6504fa0e4c4c683c9131e17b4008884b14da27e487643c98d5e01fc01d82e4872700ec20582e58de2003c4b9427d80fe00ec532800326c2102c13e8047123e19c44c5427d8076258206ac6af068209f406a80e300fd09f603f803b07920d0413e898b20a616d494991c3232d09f603f803b06821bdc9ae898a84e3134422c906f17a22192127c5970d461a841a0849d15ed07ae35a8002829700644ad4057849e1bec7ca40038006015c4cd41478772009a001c0031242052c13e89a0827b0e1c1948b3f0d2632d427584e9104e2a342fd8a4f171e1bec43a80c3877227da02bc1470cd9000e001899f00ae26544b180c311d6125419a8fb512c6015c4ca80c311d605e4001899f066a12545278875027a0ee40a589a10d2620a44188833151a29b43f28709098e1c740f58c571c322d0a09ec057132a258c43a80c311d6051c37186e104e204f44d0427192c6015c4ca81790006267c19a84950d26394c424883110660e243f2870907d209dc0f5cd0307c238c209ec96300ae26540bc8003133e0cd424a82c50d721a4c41888330fca1c241f483e51aee093c3cd87af072600b40928d2d0a99030e0a3894f0d5e04f421180c3134104f60a3894f0006267c4b1833b03d6241c199827123ea052c4d082e5076a026430c83f306de04f423b42e58006267c0a582e5134109c60a3894f0d5e07ac48389630006267c4cb86cb105229b454c859d0676051c4a789a119da19220f5c057029607ac251897482973ac40a3c003133e015c4b1814b1242051c187831d06660cd449c890711d60f7c02b82710006267c3478597255a000c4cf8fcf13323bb44ba43df904e293c71e4247876237c41ef87430df6091c7284447867600049bf9338828f258c001899f00ae0ec40a386e3109a0ece546838382661a4a0bdc3b102f614e473541eb934207ac001899f00ae26544c293611f2d0b9602b8995130a123c0f588c317890a0604c911484fb26642ec8963070e1ae4001899f0652015c13e9255026632d213ec68d0d72000c4cf8057132a258c4c29361091e2cfa112c829104e29b452787130dbd051e02b8d12825b13a42fc8ad0822f17ec1bf8cb4818707ac02b89950006267c0998cbc80af045c001899f028e268411289210502) (ReplayFast.packedGroup 6 0x1ae48c58eaf07e600843588ce3197606fc1e98c7e8017002400c800b014a2474094806b0016240c4bf903700120064039837707621264154816b157e22140018cc510a61c241f1833111cd05ae004801900e60ddc1d8856b01823c3c3d387a30f1a293c3c38dc3198a07740b541298016257a035c00b12be06dc0948009003201cc35c81db00d608b419e818707fa3662035c009003201cc09481b703b60ddc1d8800b0182029403584e703b106de005897e825304a4115896c8253002c4af800b00e61ae400480190d160ec41bb812912164b1c9158b7d1d3a0bd2094c009003201cc1bb83b109320c3c35385d115ee1ae4345831906620aa4060822d030e23bc2fe8785245603a429381dc8017126403986b9001206dc005830f10fe25a44868319066203044788dc1076a02647ea8269025211e2115c78f0662244208fcc671611002e039800b023e21fc4b48009003226ec0edc3770762243436a89ae823f06dc004801900e60cf41a480c1023e076c1bb890111ca0c7c28c896b0f1a21343c481dd8d62000a08fc1b7067a0d24005891100120064039896d06ee030467884110f161e3453687950f4e21347dc915510d60f946298cc50842047c12341db801206dc19e8cf101820d24005801900e607660ed81d911ba242c28c8e8b15a9076e47289670a3217f494141d98daa39fc477905d0f4d06de0058073001200644f382b9009e21fc18783c700d723ec48d892507621b52027c0d500e5002e24c80731906027406a4009801600244b44025893a0caa005c3930016076a007c4330455002e0048025134a002c35989b9001e26ec03580c1076e0c2c66188f11cf62432012c00b0d6600244dc800f137617ac03580c1093201cc1ec8adb124e0edc5278cc3121a316c2cb8a52801f002401286f1001e25ea012c6b3001226e4005821300fe17cc03580c1213626941db8e0f24560c2c001838711e2013c493400b8b4201ac06083b7036e213442987810e120094005831103c5009601281dd0d6601bc81b81d9250246a20ecc06b018200940ee86b300de40dc0ec83a883bb00ec0edc0091315009601d8009131600244d7806b01820edc0db884b14da27e40048025124e076624c800903b5009603580c1076e06dc4258a6d13f21ae4004800b206e009479f81d8804b002403580c1206e00940ee92172352076654a89a4836f00ec004806b0d6641cc4c58e97135e3ea4034416b936240dc4794025813629f2005c927001301ac11e80090bd2002c2d3924b1425002e00486b300de1682004c293004a1acc00586af00fe1ad40048ce3013a000c1f3897680130a4c01285a7047a0024035816b0b262aec0ec924b0cd6360a012c02503d505ae1de829c804b0024012821300fe05ac35e8839149e002c11e806b0182282c0db89650a3e390a0dbc3b71886248c5a8890882d712d4012821300fe002c004823d00d6030466784d51246242415e8199062625941db8c9a804b1abc35a800b00fe01a400486b319c608f403580030b961b7c5f98ccf109a19ec491400b8d6a01ac06086b30526134c67180090016027492390d080171acc14984d3001208f403580250b2e16cc00540258d6a000c03586b30526134c67180730932002411e86a7069a4344440884d04fa1fbc48d890125ae25aa004c2930d661abc03f83e1004a00240f540258bd201bc2d38b5a801312d403580c107c208f414988a719ba1abc26986b319c6126403f82c506aa149c744884d1096213c429878d14da1eb44098709004a12e426784df09c200240db85a718162d6c2c98bf9037e161c1f9862b0d7e09141c883b705f202a43c788dd055205aa0dbc02505260f84269897f00d603041f083550d6608f416286af00fe0a4c2698ce30a4e3a244258a6d109e204c3d684b909be13840db83b7004a2bdc5d590b1121d06de4b58967036e2db2004c6b305260f84269806b1d12212c536800905260f8426986b30b4e4cba004c6af00fe31a403583e10526134c4ff8a850d663d0c24c823d051a058434f8de700120104307428d847a01ac1b6828d0b29009635986af05260f84269806b0a4e3a244278813109629b425a823d19c6126403f82c506aa320c2d985cb0d7e137c270836f036e00944ff888724ba164c002828d117106de480896d1a120a941c840258d5e01fc14983e109a601ac35984991906149c744884b0ffa338c012931113810096357807f0d660a4c1f084d300d603042938e89109629b411e88a719ba126464186bf07120edc2e584cf10a61c2442788130ffa338c1aa816b0552273c4878f59004a1dc4518416b8cc60fa421f816b036d0f9e28f824f1b0d0f860f584b505261abc03f806b0ce21bdc6b1823d114e01ac29143dfa6d6239211ec6b3052608f47bd83ff00061abc03f8f23093201a46808ce30902377c03580c10dbe212c12788ed015221821e9c2670c550bde9648546847b1abc1498ddf00d6231c2da86b301820f7c24c84d319c61ad4868884d0f1a08f404e8c7f004247ec80d8267037e0bdc15e88df225a3dfa11ec06b07be1acc14984d319c61ad4868884b14da1abc03f806f0d7e0dbc45684cf0932377c2da847308de372441a85b507ce16d4359806b0b2600141e981c924a208f402183f687bf1ad41498ddf00d60304357807f0d66000c1ef806f04f2)) (q (ReplayFast.packedGroup 6 0x7a444680ab0eb901a601d8025006602948a98b94807701ac01d80250016002400c8e7b009900ee01d806900d6039c00180a51316134429080b480d74d54019406980160094709803b123e246c0528009003239ac026884d0f8a2e0c05189f3124d00ee019900702a900ce004801900160134012c0690692009404f8e8f0066405c047403380d2009404f91a106923a3c01980a501ce000c035803b0a3e0312034c09f004a01cc03f8075067a2164073806904260caa03fc0730b7e00941a39281190a0f140d980e70dae01a203ac0c100e600940528009003225a4478890d00ea2a3c4dd4075842601fc01d91a9131501ce0128009003225a447880730182208c18d800926520062039c02511e225a4052800b00e64a04073898b2136000c268834280e70cf401289af001601cc03f803b1dc2262a039c025121a00cc4dc8969014a084c67189bb241e1f04039406b804a262a019c025006601d2034c00b00fe4d84005803b001200644b08a7710861f9405288e902f241bc2924033815e009404f803325021aac03f800b00d201aa057c09f00160cf43558ee0813f00944bd406b801233c466e806b17a633ca047c09909420d2421e800b19b600242038eeb05c23f5423c40338066009481b80759316002405280250d62000c28f8d1d01bd00ce0128e7b001600cc3588d130d56002c004801900fe027c9b0803b10562582019c0090032002c1a48025006601fc01d806919e6212c53680750cde02ec073896126c229da03ac02500161bdc80640338012030401280190016023c0738d131a750096019802500fe00ec4b99269017d0096019800b01c6084c03a85a7264204342568c65073e02bc1e2802480eb00cc00580e320de084c06a8003014a14840048019020225b44c788c109a2030403a833d07fa1f843dc846112fe01f48f38882820300cc00580e320de035400180a50a42002400c8101023e23a44b091e50182479c30b8904823f040406a800301c602942d9800b18da09c2086c0af0d4d0406019800b01c641bc06a8003014a14844b984d11b4a0bda071c0a50a42002400c80e304261aac019800b24d235741a4800901aa000c67184b1014628e453c902103aa075c1e8802302b2022c07540d580660294290810101aa1ab4440800b0012006403f86f70076365c4b089890bfa2a9a06ac6ad017f00cc08080af0016313c09b86f71bed02be05285210012006419e80e2806704a401980af0d62002c004801915461ab48718ce300fe1bdc8668d631096213c57b8a6d10260cb48a64033815e002405f800b00323dec08685a700661ab403f86f71a864202057c009017e002c00c80af01aa04a408f8f7b00661aac840807e823f02bc3558003014a01fc26a80d5001214841df40d5815e000c00480a50a42006419e887f0d5601fc26a882b12bd02be00480af017f061c58d40af814a02bc240848b1e46239447988dd11ce04a404e878f017e23ba057c11f015e4d5444a40af823e000c0528521001200640608c2501aa34040578ce302550356004811f014a148461280c1000600640948ce30256239447980d50f1d04ae9b591e50f8625ac7e9896c823f000c05285211ef604340198ce3023e03046c980a50a4230ca08fc10d19c6169c08f8a79014612c208fc009216e40d206ac8dd017f194436c40afa502239a052c0af01aa0cf4060800b014a26a4004801912ca047c48480bf017a07443c687a71cfe01fc4268d7f19d10356005811f01a904a6109867100fd0296005821300fe01a4052884d001600243fc8018814b002c109807f001200644b28377015e02fc08f8909066202f43c0878d03a20cf4883892310f20b3451a89a300fa064c2dc8d41014a164c437830103aa07dc35b40af823e02fc05e800b0012006405789a9042601fc02680690ce241a2057c00b001200644b283b1015e1b8c0348d7f00fd02be08f80af00163b9c4b289090012006415489a3076202fc19880bd109a214c3b287810f1a1c2443c81d107c6248c1b78b27171a064c0fc81bf147202dc45140af80162694005811f0012006409489a9015e0132094cc0b0016047c328802512ed047e00589a50016002400c89650b6a02fc05e935503a21e344268c6d1645038e69d80c0817f002c47680bf234225da05fc00b017e03560048dd0817f002c4769307014b002c4d2408f811e40dc9349016813f3c04250800b0012336c04c8dc100462c9c7ea840480e7002400c83b11ff9013e07d8364801701cc01d80090032002c4b080a5017e247c0278671013e263c4c485fd16fa18bc5b840bf814a01cc01d800b12c204ac05f8ce111d102fe0398009003234643d2878b0b6a0ddc1d880bd064e0f8c1f2829b017e0d2c82991970fe102fe1938d69017e0052052c0730076002c004801912c22414052891f1a321e9473682e5131d0296039803b00161ae4052867107910296005804f81c601ca005c0090032126400584d30de21a84352830f009e40ec1a48cf100d61e34426811f18b101ae004801917d20302027c00b00e6134c06a400b8932002c0278f231451013e005849900120064035804f26aa2d846ef80c119e21e8418780a50d6237e2035c00b0932002400c88ab1566030467887a1118e01ac052c003198a2134425878d1a323a7a035c4991156030455985c100e6) (ReplayFast.packedGroup 6 0x170221fc4d7023e00c4837816b08fe08b411e813702f217a42ea81b500d616942c381b703b2139490d845d087e2a922c3c23d077e161c26885288bab135c08f85e90c4d11fe0188137045a135c08f823d0bd2179c23f816b2336185c0aa447f89ae047c2f385170bd23e4c26b811f0bce145c30f81e1045a00c409b82130bd2055419e83270c32069c0d8847f0baa011223fc5f90bf617b411e813702f2044c38c8777164a024408387a700f61f1405183bf054a11fa313cdcf00d5187e0a5825d057e3c440aa46199c7601d22f3c1b70c32179c0aa461989ae047c2f48617a63e01aa018c075006205ac26b811f0bd2416c28b822b036e1abc6b087470601183e0da8450806311640bb80310b8117fe73585b28b8306dc35781b70b82052a2f3c2bf0b65038e52780e28bc7052c2ebc6af036d00c61df822d047a084c2f685fb0bf202fc01887170f661cbc2eb838701a9175e27280bf017a02142308a550fbe111622285448bab1b1c03545d38b4a01aa2e8c3f31fe22a5a2e6c3bf0dc5172e66886e08b8308b411e829d0a52347473544d78ad60d2426b85288b7f127c54845b987320ed22dac179054a151a26bc56b0692135c2d9c6af029516b60aa832b05e63c6412244d7847a08b426b884b15e50da61b08369023a16b226bc23d0a3e084c2fa85f70b661ff43d685e3097208a426b45b38f5a147c31b84bd09af135c2d944bd8c6e12f407d80f9004d16ce26086fb0b5b03ec4fb404f8bb6013c66840db81b6052a2d3c96d205a25aa2d1c13306da043c89145a1a5e225fa2cdc21303b617ac08f4007800e263a2c3c45d15822eda28bc2130bda076a25fc1550a6e0b92250c4bf09424b3225fc517097e187c71d457589b6306218cc4850d1e136c4fa42e585ca1a4a127c24f10510a464ef81e906320912029c0530521154e15f91ca8aa316bc18483030609107e32f841f0cc9153619c8eec8a8308b4099848d0a7720dc4724539830613f42b044eb88aa366a05fc4eb017d0506290814082db10cc886415382da054a29ac0c9094512d625a8534883312d435b43a5896a1062001c3a500050426084800289ff13fc00145038a06000a082c1050005140628080028a6314c4001452f8a5e000a27ec4fd000513ee27d800289f313e400144f789ee000a294c6ad00050c5e18b86ea841716c41054525893230920a9c52902a5148e0208f8e89cf305c0b544e39f9601aa26cd2ab036d134e6f1811e899b05dc765445782ee115a259c497191512c62de92e88813234420444ada28201aa255d0fb036d11262d78448894f0ce48f6431186222ef2250c49f15c1127619c8fdc81db126c07640c1818205da24cce5b023d037606e81da892b3a44035437986f207a2245cd8f03d111e689381da88eb38bc0b5446ba2a206da22fd2bf02a91156998822c887b41640354433a54a06da213d147036d108e8b682128817411411e4407a002084a202cf13036d0c86190822c87fb345c12241c1803a12940e083fc87ff190478c43fd839e00741fe43d99a2e0f1c18783e106520cbc472896907b2257c110c01d0b6e08821ecc3c71a2e0f8419489691e320f6432043e7899a000a1f0cd17078e0c3c48d833511be0f9c1f0891d003a41641fec5b70ea2088490e880687cf345c1e381cf20b10f8682c83c706520cd446f80b31a2e0c3c3a843d99a2e0f1c1878329065e2394059875112d108860e78c950442359463043d3925e06dc194897087933e7c857406182f20cd42a5806107d50026004864c81fb002407e43c780123ffa1e2c00919bd0efe0049084877b002469a425d80120972078c00901e10bee00482fa8533002414c43a980123bba1c9c00925dd0db6004881486cf002429d4353801245121a8c00925d90d3e00490ac869b00241b3434b80124a521a4c00925350d1e00490dc8687002473a433d80123f82196c009204d0cae00489dc863f0024807431b801240fa18ac00919ed0c4e0048fa08603002485442f78012431a17ac0091ff1018e004806285e7002468d42e58012223a15cc009112d0a960048890853b00245774293801235d2146c009095509f6004835084f300241a9427180121bca122c009122508f600489aa845b00244b7422b80121be2109c009138507de004834e83d300244a241db8012271a0ecc0090de906de00489ca830f00242594177801227320b8c00913d105ae004899082ab00244964137801223da095c0090ba904a600485cc823f00244da410d8012174a080c00913a1039e18e87cc818b00244d589cb1322273484280c503b9038e43a8dc70e39035627286c117de20fc41c817902e21f14527847f1596371c39a40c589ca1b44371873d10721f745f386c08183002444884a3218d02fe1c5817717dd02ee3038e42815f024c05740b588ee444c1fb40afa022456c23a40ab866a395a052c0091356272c4ad901d11ed027e2e48cb6811f03e45a1407f8012400c4a2932312dd01d6004898080e701bc13c406b801226f2034c0092092270a01dc6ff101500ce24f8e68804b1a4c0129169123500961948b3511c900661608ee51681002e5c088468013002400c800b004a00ec060806912362aa401988e501520c52019c06905e600ca034c03b0182029403483110012006401981e1004a1e842908bd515ba214c384831106e2))))) (q (q (q (ReplayFast.packedGroup 6 0xefc3bf408f8c061bea038c0f3220a158a036c827149e20a454c877f169a41e2019c4f71a09006612d8019096e01c46b0809114e5006604e8019006601b40388dc91a0a0a942e183f11ac249ac506842520ca2ae44df884d10962a3453686bd011e08f418d80d789aa07aa036c5c300da3e02047c927166a23c2036c4cf0066027400c849700da20a44138a6d149e2ae484e85210d3a43c2036c4ad124d00ce2e183f113c500662e1801d00650026004859b0032161c0b5405d9a4201d200cc0090b36145c0db8019042617a403a80e900d628ec2d493491f6606fc03183ef0a5216cc432835503b617bc2f4884d0f8a1d942c1819303b60c04990844718ca04dc089805d075e0bec11682a103f10176198822c809f178c58a403f9f26113c2dd853e8063112c02f86ef0db61abc000839d216e00c412582b5021a353c0cf86828063112c02f8339060a0c1c01f8cbf1a9e0824018403f8672112c1068203026a00c617f85650abe035c79b4017889e1a0c33e82650b920ad2004c06b00da0d240dc815f035606c42d291f7007e17a4018801903ce01740db804f170e3364004816b011e17a40188019009e01b41a485a50372079c0af803f23ee06c40d5822d036e01745c38cd9001209140aa82f30326084c0a9814b08320ec451a83e70efa03dc3c9911e8013017400b8167000601ec1f3800908320d1c18340038006042c20c41678a620584443818d0831057e0dc85e90062006403683490b4a079c0b3804f02be1b1c022817f174a1ea20afc5e90062006403683490b4a06e40f3805d045a06dc5c38cd9009e084c5d28153083214c400183e682a705ac0f584db02a5041620c853107ce0414467815f0619023e047853083cf190478c8ae9000a112c9c18680837301b42f48dcf0691059e03683490bd2373c2f48031003201b40b38348811f136c047416784d22e1c13d81670b4a06e48fe8243008a2e9493841b980ba3e0c1fa801721e633241a382d5060d059e2d286c71b9e09a412180451f06164c55d9271039e0ad4002864108961a020abc2e11e6e15945d684b482370e7416a811b0b622d7c05b81b8823727c49c0406d809e17a401886ef0db60064036839b04d20e74132814b1cba055408f811b048a018c0f385b10436087419f8020823708b46fa887880db00c408d85e9009e00c4377801902ae1a0c34386410b164a5c2b2816700d9055e2f480310dde013c36d83c300320dd4158800502ae059c0b28b4a82af15940ab815916950dd62f480310dde0dd490d43c380be112c31f86830cfa09942d882b4877b18fc69743ad867647d21d0c5a5236e373a1bac5af00e9023e109822d02a606da027c04f011e06dc267822d0062084c0a9823506ea29dc1b24375845a084c0db8153107207ac0a5806b1be616948fb815486cb07ac0a541538a4e054c1c58dfd18560d866e38bfa82a7149c9ad408f899e00c427d850b0a1a1abc0a58527077a06d42e9886e809f0d840b584cf045a00c41098349023e13ec2fa85f70a4e34cc357814b0762306415f884b0dd2176c31b84bd0f9e1f4c3dc877b02a60d94027808e82a70dd408e871513ee1cb4232815301090d8e2ad867e86c300c42838349094201d211ac4f909fa01120cfcbe5087210c209ac44b087619f208dc44f00e900de3918b8e803300640f58019006e175a033c3c30e3900de0cf813502d6136c109801906aa08b41a18291006e019c6fe8ac7071620fc11a87b902361192033c63719a22fec2958c2a806f0d0c11684db006e1b841c5884b1bfa1eb4033419f80de04d4035852702d6136c0f485e9263e055415e8d3281f304141f3401984ba052c0f48213045a0eb41d08019078e05540f4814b045a0eb407c83490ad634643d281b7045a07a45c7878103c503e6294836303c2052c116801902aa0dc41e381e9075a09741098df30e4634443be879717d60d8412a819f0bea03e21b1c14b045a00640aa837103d20d8c0358e5d032637d45f54363848a052c116837103d2380c08f401983d2052c11683ad04ba04d40b58031042617a400c8349023e166c37785290bea17dc3918b450f2e1ed407c836f0db6133c285806b06c6098c03a844f0b5e1a1a1b1cbcd05c503e61b1836101f603e42bd40198bd2006431381e9029608b41d6825d0742084a00cc1e9029608b41d6825d042600641d0c28703b50066035822d03660a440d681b503d2052c1d6813502d600c429b82130ab206dc2fd85f906ee01d48fe804502264d9c37d874d0032028c054912900f608d426d8108826b04d403a425f845a29fc35785290296061410083a11cba01aa0adc6af029614a453f81e9045a056c0c2c481093645d409b415b8d5e141c377847300fa056c04c85230001056e0a5836f02aa0f1c2a94135806217a424b847f0692166c08886ef0a0e29fc227846f0ad211cc09a83ed02b612cc121818504be099404681910d0e1a0c2c5806a89af0b7c17181b304f900c601884d702d6179c0bb8bce8bcf08f427284d10a5206da2f1c36f06e247240aa427b8c8234ba007c27b001d17567eb80990b9e275c3628447035a15f450945c1813a01d221fc09d263e10fa018c03109af135c08f858780ea11fe04e806a887f373c36385a50c1d00c6018813708fe05ac21f8155009a08f4116919b0bc510fe0b5843f0a2e) (q (ReplayFast.packedGroup 6 0xf2115c3b112b1074600580010a1e04c41c9805700620db434b8175904e04a6527812882af0a9449989650d262ed41ef405d8d56002c1cc8cf100ae00c402e82a50d26209c5278a07155a074202ec00b073233c4000836f00ae00c40ab805d0dde188422685230642120495388271066293c38483e3053621a43414157873e0e74259405d8016000428781310732015c018852906da0e4c11c400b8d56002a02cc6fd135d002e02e80570062002c04c83b502ea01642808157043f04cc10341578d5e33c202cc00b22260172005c00b0a02017402c817500ae00c41528693104e293c432862f0d5e097c67a811a8017017402c821f02ea002c02b8031054a14a435782df08e611dc171840302ae3b44115825f14a24b42115ccf50c5e0816530886482af0a9413e8693040a209c2c98156843f05d4005822b0db60f3c23b82e307da4d0a0bac507092e11ca02cc05900ba05d4005c00b26ca08aa0bac0590d5e05d4152805d00ae00c410f85290d26209c527825b04bf037c66290831551096e2d78ba50125087e294811b109a2a3434b8597078a27c4080417580b20a9402b92a7104e293c3578cf102533314294405980ba015c0188507092e404435785291a42016410f812902ea0f1411cc6970447209c527811a843f141c02e849719a6422c018805700b21abc294811b109a1e34546810d0a4e3cb42924157940e3bc202ec05d170228bc280850700ae00c40ab8099076a096c46a82f70d2e209c52786af042f33c4662415780ba141c5c08a2f02ae455c28084cf00620ae402b88d50d2e20a43d68dcb12ed055e018805700ba141c28086af02ad085667882079bb21a4a02ec6ab00b9072e4f8897a831325447038b22830f39ac6f686de80bb14a4357805d00ae00c41da818586da298410b415b8b2e0e4c77e85a08237046c4b5801112d9046e2938cc51cd64524008895880bb0174265836d0a52015c018811b0016135c37786c9013644ec2cb815a82370174265836d0a52015c0188185023629fa0c2c39302b71a5c4138a4f01ed0436208895881ef149c74440d9876e3da202ec05700620bdc02e86af0a5233c40ab828111aa376434b405d80ba3df404c85d505be2dcc29480d900f603dc293810c82af0ae44bb8cf114c2299a086ca451d2d017615c805700621abc0058cf10456186c29484d7013644ec2cb85a50d2e209c5278a671349010e04c804280af1aac086822d00ae133c2838501145e08f41ce83b5026e05e41df82a51b79015e02b810d045a056c0ab805c826300041cc862507e63b1423b405d83b6084c02e811f0262125c80886af02960ec4661824502eb06948254131823e03a40ed800904260e4c357814b07622c8c661813082b7015c0948157873a231403a41298dde29fc005811b8c4618844644057821a015c04c811b0769015e11e822d006204dc02b8157073204a20abc05703b60024086822d045603a4005811f0d5e0a7417d814b160a3ab4098c84d048a1fbc254412982960dbc0748e450f46293c2908b0480af194411e822d026e05e401886af029614a414e83b1054a2ab4428885302ea1f943848e190a96391402b83e8821b1aac086411b82360002086c213021a047c0f4822d076e04a492281da825307a411681290d5e14a40a58185225e21cc0ad412983d208b41db81290a023e1c357825c825308f40f4822d061604dc88980748237010c03a410d8d56084c08681db03d208b41db8f6910a61c2402e822d006208f4357822b0296002c1b780011c8a173c09b410d83d2186c12f851500d6174c2ea843f227609f4366910080630c3c11c82670236150c018810d0252055c0208189058a1164098415798c21d442db83028263150c0f08b2b066a25a2094c50f030e02dc808411b806208e41878dc101320ed408d81a5016201ec09880eb040e103a08dc10d0a1e02640218267006208e42e785b911aa257c0998333121223fc081c521076241fa021c3ed1d6500c6715811b0062141c08680430082099c2a184b30206064c0d985e502ae0e4c240833518f2259a081c10d0082010c187823904ce150c2598021023600c479481290c4a040c80d4129804204a4111821f0396216a0abc10d0082010c25988e6823700c4283826704720c3c1da82dd0d56064c203854303660694808848102360cd447a8fa511dd046e4b68fa512cd04361338239061e00041da82df05ba026c02281af0a8500c6283830f0dde00c400082df0db6026c43940318a0e132c35585290dde08e418780410086113431084b30db617440868157078600c2086c6ef0db6046c018810d0c9e0a545d7410d8cfa1a0c10a810c84470084094822284cf08b411c807504ce091419881371b8202641da849f04d20004517935684cf0c3c11c807504ce28bc88982a1016e024a150c2df08ee0fb400040b7838e02da133c39d22ad096e1ce9012849708744af4243877e2aa418e8a6a847301fc10d853512be01d410ec31d1269086e14889e10459030609980c1052208b210cc1511615083628f8c288413259c2d3856e83f307a40a5825d15c906e62ec80090bb906c604d931f0b56295c1f980450126072413341ab8432086c2e48020834f446443b419f834e072411c41679962325c4fb415f998a07720a9c635055504d642687ef16cd03ce0f589188123) (ReplayFast.packedGroup 6 0xd649ba800b19e20a4415c863112824b544ab42b9903e0b42148c98d131e48fc4a689371ed2428442682910b3e1e344829335239d0a4648f8937057a0edc70841ef87d207bc1f2428f80fe1f64148419da2520fa209ac22d064e0cac1798135026d05466ed8a591e7504d60948244800f1aac00340179bb20b42003c6af053a14dc00586b9000e005c11680e902aa052c6988b22802f005c23a845f02020f6409a859912ce37bc4a98359164504d61ec896d051e0b2a00bc01712ce26246f7815112a5005e00b813512d60f643984135826a26344948957229212140f683d906e241fc41488270a4e2a6c3ca8a4f18762c8a09ac0170bd61cc4194835b123d005e4c7892b12b2121400b40078d5e001c035908d0202002c0ce8969026a0ae44d84135a11a0404005813512ae3fdc87a413580160404846819d026a41d483942ab8016262a0cec96d131e25640a8cff703d9001e3578007045a084c0ed811f02960ec492240078d5e0a74005819d0b4e001c0a882f7078a16644d88d3705563da217bc00b000e07b44138a4f023614a217acd371ed105460ce800b000e169c357829d0a6e1ae44e089b312b217dc2fa82f5090a07b44138a4f02a10676357829d00160bdc0ce8475078a16644b38def12a62c8c155c84d151a0b445e5831d11de04a4245419d858a0aac4b5898d1362255c8a490f5090a20a44178827106641fc52a8813149e1c242968ec713ee06742118407066604a4487419d8ea6121479d92e7005e3cf40ce86fc85570aac15cc9891a6e437c7b442ab8c621cc41558961057213ac4a481ed06ba431441442ab86660cd4155835b12090aae15590df26ea2c8c09488e285570aac09488e885ef1abc14e800b12da263c4d9895906b60bd62cb83c505ee0b4417a88270c5e2cb217bc96d061e037419a81c111e90bd64ac800b131e3fbc1608aaf12850a3e00482d1105229544138a4f153612144e089b30bee17d422e828f1e722dbc041856d05a50a3e5a1828f0a4e0d82170c12906290b363dc8723057a07a40948eb9026d0b2e4c7834b125612141ec92f70d26250c414812914aa48ba15ccded12da259c22a86e10563166457342aba47e11d48508936849b0c3c126429d8d560a72150c68f0d26165c2d083291dba24720ffd0232042058c0ff419d96f2067201dc03b0c710a7603a86af053a002c89182a10b2e16844af905f109a2a343498329063a247424e89348543002c89186af02721a3a14ec6af001601d409c9123215d04e609c882682a3263c0ed811b063e2dbc14740318efe3da43188151006103664b389b11366036449e42958c5e3c6212fc3b106e20afc165900b0efa0a6c5278aab0d010816099820484b704a409b412f801215ba00bc2bf1b35002e00580170d5e04ba00bc00b002e0f6435781330d2620a44138a4f0a520804662886504b634644a4425b85061b743d68e6b029108be3d68148840f081c4b2418592ca2b2c49d4111904e293c2e3897681b716c4617406185764222012c3d914c1005e012806101b614a424d86ef0a0e044422785690306060443984b514fe017c21d801681b7002c357852901b6002c1ec802500c2002c357891d11b6025c4398a7f06de01f42a9894a80c3009403081848443209c52782098a4e037a030c6ef0a0e125c03040db845a036c0aa418580161abc0c2812f845a05540a582bf076204ba100c5271a8d061600586af0a520f640c241bd84b62392094c33f0441034e11789ef09321a4a012c25f004a125c0058d2104021abc069814b060208b40aa82bf06e20ec40948097011a007419f84b3038e06f4261412982aa01f409b8327059a04a43be40d38d56009424b820104be348400586af053a0234294811b109a1fbc546829501a6040434883290411034e0ea80d3216e192c5d4429d801614a4355811b109a2a341ec84890d250a56492919508be15ba117c92b11ea08dc59a402580ea0a5412f85070d5e009424d88db0d5211bc04680970afa0fcc17a901b032208bc06983d103023642012c6af0a52002c1b68025104e293c355811a852b002c35785290d560a54426811a852b0e4c54692b10d21099e70a891b122e117c850425f8d5e33c400586af03a31e84097cf870a51021e395808680c3113c7428569025e11ca02ed2a721c212642cc823680af4694662403d878e0db43498827149e20a43d68217198a0d544328283007900c60078a2a8017002c000850f00ba010c4af803100ae002c000850f00ba010c03082f703a21a4c413879f06760e642948dd907564e6c103c3b112a10746005839919e20004287805d0086015c03082f7006204c6103852880c338ac02ec00b0732015c018805d054a14a403088e512922aa43498fd91052209c3d681d080c314a402e800b000204c4152839906de015c0188693104e20c44198dd9149e1f94384825b0d56018211cc1790cb2152a030ca4f00c107466bc8b4480c3219412f83b1023618bc36e85af12a21884030413180ba0ae402b80310a521a4c4af88290f5a08e46ec405d80160e7c1ce84b300ba002c000839d0732015c01881310dde14a4310844d0a46120434988270f3e293c672852710ca028c06f862f2042379467c413180160004287813100ae00c40e8852912be0db41c9869710521eb411c425ba726238a11cc3b90762))) (q (q (ReplayFast.packedGroup 6 0x81c09989a312ca00c400086e1109a2a343658693121225dc1878eed04850006003852d0266002c4c38965006218bc31b8cd10e4a1d7c0518171000220a44198a550e123cea051c9650666090c78c890880031f54003800b130e00c432886b902e220cc38480a300022f0c20d84f281471dd43a58133130e259405185970b3a24244f8893b048605c40f7882702fa281c0e180a90e35028e3ea868f10522a6452a8b7f168613cc2fb919f049a15c2048c13500e900c63558031042603a400490b30062076c1098007012101061a186e0806301044b4800b000e010405189a5006226ec081897b1316167c5cd8e05127e243425383d88207002c0038103014701044b48827149e001c35780e280630104003800b0062028a0dcc961091e2592051c101134a2f844c54031808225a40038041137604044138a4f211a00c45cb89b88063209c5278b23105e204c41487fd134e268c15380308083001c00580a3008225844b2896d091e06e44268a8d17c21a4c4af85970b3e0f642a49335120106e60038024831348fc85d40418312028c3578007001604cc071884d151a1a3c34985970b3e0f6418e854903723b7415080410af106e65398625073e4dfc2ab88fc8313002c4c780a30d5e001c071897f109a2a34168804101b9028e35780070016028a081c1770d1d028e09980a312da259c15880248147028c09980e3109a2a343478693215e2f2c1e2831d091604a4477859911e9038e0c4847b172e42640c38958814704cc4c3896108ea040c4a6407181c62d0a012cded10ad001e355802500d6009400380710d5e14a40a58527205e08b41d882130dde028c42586e90c5e04c667a807481471ff403a81b9089e16bc3178866807f09dc8884025800e028c294820b0d5e085401f8485004a082201fc00700e2028c10586af0c361bbc294803f0262165c2d182210d1d04c628a861b0261085600380a30556082e005820b0a5208741ec8693023b209c52780fb96c634ba051c0a312d21abc29480a3000e002c4c58209109a2a345e581ed1fe625ec41b88f081c31a544138a4f0dc220cc3848829153218dc66889f7023a0f8c5b7856f04a22d0a051c00700e21abc0058215014625844b3891b12920f6422a82bf16921f6c48080810a76257a051c5290d5e03840518d17002e0ec407d40a3839e0f6400b83ab0a4e0a14051830c81c3002c4a683b107b2038210ac00700e214a4357800b205e08544b3894908aa24042938227075608bc187854307f605bc299422f85de2d24414835f1a89089e4b3800700e240bc480859d0a4e002c4b0822f061e2ddc4258226845f149c1778827149e089e374862f19ea257a10ad02f0a521abc00581f9042a34dc4858333002d085629486af205e08541d888ff0a4e16741998c290c5e33d4299421580161abc294902f03f2121429380171c3e41fc18785430146165c46a8307089e05bc25288af110e4c120fcc989129a24142ce887081f70ee429382d1045e20a2070c989198a213454686cb0d262414070912280e31aac03882130686002c0b5822d0d5e097434487490ef61de4294825d0296149c0fc84690c6e0da411384b90982137407d80ca82634c849c040718d56001c0388131078e145410d4131842a001c03886af19e2186c377800b0262113c2dd86bb0d0e18bc9d1829b05164dd4002884d10a610ec54687090d26120422a8d7d183d04c63578cf10016448c0984215800e01c4357800b0b4a14a40e8820b0429087628a85588417186c3778481062a448c22786bb07421904285866083a30c3c1e38fdd043503c64138a4f06f901c603886af19e20742070c837062901c607880070a521abc678807101c23fcc10d82039bb21a42070c00701e21abc67880710642002c07086e1109a2a344c582d1106e01fa070c5c90d5e14a422786ef0c5e19f443987d9062a0872038c07100fe20dc10d407182de113c37785af15ea00140058071205218bc370884d151a1a4c2408315030215a428586d30d9e1a1c131918705ba038457c841280e305bc22786ef0b5e2bd400282030c5e1b844268a8d0d26120418a801d068a060495a850b00e1080e105858f0cfa1a1431082031e5d096e4b0893325ee246a078c00b224614a4357832119e203c410ec93f12aa0c7429387cc81e3448c07885971c4503c6891858d0c5e1b844268a8d043a1a4a027c98b092623c2003c29d000e0a1c357825b0d56010600580f1045a076c0b5800901d2052c591884d109e1e044098041009e01aa020c4a7048a0cc45d581370b2e0102078c3d90522002c2538543088e18941f780f112d20ccc9c890df12090a462d489f11a2e150c020d321088e0104632425b850e001c14e853705221abc355806b045a052c1d881db04263da44298709109e204c42687810f7203a4004800b02d616a402784a72642091463282a902260e7c9bf866307c60c541b982b8809f052c11681550602013c12d42b99e7a2152148c6ab05210a4e4c783a305a10a46143829d0522001c14e82d1104e293c294852710ca110455c4291801626344c7923f131614a42938011185221342cf8a8d120a0b843494287800e0a7414383c700fe4cd410d42878522076c1a186af04ba0a1c14942918d56002c14889611bda0b444138a4f0d5e4dd2148c007053a1abc678800b0522) (ReplayFast.packedGroup 6 0x28a113c3d9000224bc01a892b0bfa2ff44f784db043b20a4536913101e5028e21980a28347121410e41758d2620bc409882914aa0ae468382a0806b000401a81b702d6068c11e84e502aa08b458b883f0f720a2a06ac001047a06dc1df80d4806b00d44b983d9034600d47cf8693105229b4113897709ca22b40ba81dc844f000401a8982826b000484e82f0806b0f640d18177000200d44c981a3130e262448f86931052209c5468a6d149e387487e8c9f0df6258443a80c3105900d60d1817703461a4c4148a6d044e00d417489a51e0e25a201ac1a30d2620a45368227006a0aac83540358002068c11389711a5200044d6869310621f944148a55104e194415e8d2b000226b43cf8a4f213a00d46e381348557200c0374227800235bc49741a3844e068c0354083871e13bc04192068347089c0d1898a814700043488829084e028a0d1c227135e089c4bd82ab05da089c0d184a5089e027c48642ed8556089c18a88f1065e21b210ecd9b043a31e2174c001137d0aae1138926845f00040f482ab036d089e11780751006089a155c34316a208b2113c22f0012055408f822700ea00040db82ab059607a4637822c855709141168001033206dc12dcb3913f108be117825b123e089c89188030002448c4c9898900de1c4448282cb126e31bc22a422f84b6247c1ec82ab045d0b8649b849112c1096e242825a85431a4c413879f149e2c84068425b85420f6412d829d03b90b763cf8a07149e4a2459086fb1ab227dc18b89328543096c00088031305096e24283d904b50a767d5869284b70a84037829d04b626c49448693196a20a4413838d071e1a6a12dc2a100de0a7411382dd05c20ba40378cb5070e096a174c1cf07fe32d481e83cb13cd0b8603788d51e890b76113883700de1a4c65a8829070e2a644b58a5d12010a86113800107a60004150883713050b2e19f81c0854300044db84050cea217214ec485044e0a744928693169e0c3c47d891d03820f1a14ec001125e24a44928829104e29b4527879f1642246c148d0db1ab508be00082a0844f00041178227036e05540b5813703d23f141164227845e0f1c18a8291044e23a449b80a90d26209c3cf8ce503b9089e113822f05390b260008982844f08bc14883c7062a245c3498827044e0772148c00105220a744748993126e0dec12d429d862a0f1c43692f711c108be000822f045a06dc0aa816b026e285c0a5829d05631acc004429da37227e2117c29d045e0aae4018972845f0a7415587d1100608ba155c63b1e490a7600083d9062a0a4414e82a192c2264c1c3834e853b0c541ec8693105229b452a829d00de27e475c88e4853b000418a83d90d2648c441442938002259c4db806f13f10a46000831507b21a4c4138a4f105229b4497891b124a24a448f88df21b634f46ad41318c7604c2117c97900020c544c188d5102e08bc34788270f3e293c4178767105229b452a89031c3a4c640cc8b43164209d438e428b82ee1172143c51f1aae1a4a128c04d1231093642587fd1ea5085624b841282cf123c4138a4f1052147c2688c9702ce1d0c10a423993de20a43fe8f53121d08be84783fc829b149c4c78293002e0a14141814d0075089e450891e84430f144d989110ade288c177421d85921c1a105c83712f5081e19c910883df064c50241b989a22f4428f82891b8e00ec36f41758a3e306a055c827149e28b2003c007063a06e2005c693104e293c10581ef0309001e49b848f127500063558007001605dc0008007047a002c0b5852909a2147c6a64001800e002c0bb86af044214a40008007001602ac0ba84d114221a4c10389690522257a103c4d10a3e08720bac007000208844b281750d1e1a4c2cb83d9066612744844175800e1abc10381748157261c4b0894d0a3e0ec4579907f109a165c546869301560f6419992f911d1085652a82148443001c00581770a52001c00586af19e2039c113822112c9089e6a98a66844324ec18e801681cf261c4b08937129a147c073420b930e258462189368413246c49185211596245a000c0010a52001c11e800b02d6134428f822d185617fa051ca550f8e118c1648c78806317dc7494001800e002c0008529014600c44b0896512ce0d042478b4f12d21a4c48083d904122f4453342098d260eac811893305da0ba47004031814614a40008007001600c44d18221131100c60518007001600c400085290412082c110c4d1091e381410ecc2b09a21b8c1448e6b07b607d42a387430fc21f7c3dc82158f5a118432384ba8417028c003800b00620004294820917961b2c4d2890911da082c49d8177039e0cfc1848d0b0609082e18e817084131b2c4c3898b120a02ac08188e912e624dc19f8eec814714a400080310ca2001c0058829104e20c43d68a4f0fca371c051896112ca0d04234848f0a8a114c32c40a38a52000405141ef89a21cf2051c007104e293c6e388290f5a00c43288bfb0f5e07bc234820901462692104c8310fca134424784448147001c4138a4f1596028c49d41ef904e293c735800b0d5e253209ac87504721cd2081c31d1596213454681770d25028e00389a3001600c405186cb02e224241878eed12ed028e0038827149e39ac35789508003149c2908007134e2694003800b130e1abc00083d9220e3fba000c0070d5e)) (q (ReplayFast.packedGroup 6 0x146c298852f245600142f4824900dd011e27b8561024e0f9c0ee923719b211ba017c4f70002073c7f684970fa22e2c237864119b20412015c057001e00b40f081eb000225c44ae8d23057e0dc409f8b231cd603fc88887bb07ca09dc6bb8775055a00ac0178f6d13da091a016c001001e015c01689b71216259c02389f9107e21143c08a8d0e121a440f5808681970edc0f1408792ce254c69b911103e22d52023c00101e626da016c00f00ae080407981eb13ce1afc41f8839151a3f3497a400f80ae011c007820912ce26cc293802d0d2612644bc8001136e0b2c637893c805b20a44138a6d149e0a4c3e88e4e801f032c349813301961a4c348804700ae003c1c9896d046e149c0948b7b1285003e0658693010e011c02b800f12be0db42938387005a48ac1d583b7126a0cfc630402d80de1f446378934801f14dc0658693010e011c0f08057089e15040e189f9107e20e43f78251028e27e441c8a4f05120e1c42287090f3221043ff82150e961dd408a8b25005a05f451385e1018e18dc7a882ad001e3be20e1c08700ae032c3488597008e1a4c2a08387006a11642f4806f0be61824303856d07ae0a6c0a388390f461df40a283eb05a61c540638e60828f293c1448cc5077200ec43240cb810e011c02b8829104e2a345368a4f0196051a0cac8650266331436e8f890309051e70e814512da27e45c782890c0e051a065c00114da032c4af81c3070e1f4480c40cb9c3a05143cf8a4f03e627e435e854109be06544328cc50432032a0f9c5f30329070e4af84911269065670e8145149e06544fc8541018506563038719101208720a7c36d01871e7c527852710ca2c840f940878002011c4e480870d26260c2358001091a20dc47c4087800227244138001149e2194662862f1e324982039c07314cd011e0008057006a030c4db890b008e43ac65a8133000226dc4b389f9107e2a3441c8a4f0512211438487990f02116429b85270c66021c0a784df1861021e015819505460b4c1f5808702f9053e0008967136e149c0a784e10971053e2938dc70512487a023c001136626dc2f4806f0bb2070c2cb88d50a4e08242278967029e09042108046829f259c485819504be053a120c5270c1605142708bfe8413000429389b7134604cc26a8c1b0d25070e00089b700de242c628814f8d66254a061c0570186053c0e1859d041214dc480838713f220fc41c88450fde2a3452787990e120a24120874b0eea09445928115005a33540be4251833615da120c901100a085410ec52710ca371c31c41158eea2d0c59284e1022a149c25d421585122fec66892768413242463e83b3107d070e348882914da27e43888900829f000426c80c380ae080403780c30b2e37141e240c38c0e18243488829104e2a345368a4f028a1bec0a78b8f0512030a0a7c6090c0e1a444148a6d028a1c643bb875f104e281c527882f0ece24040e18317029d080600084050389053e3048691105229b40a286070e321ddc3af86fb104e281c527882f0ece070c0a789f6838b19d457141c3833209d415781c481ab16bc227821480e7147c0a44057800224bc4928073122e015c0f082010ca203540ee826681ab2ff42fe89ef105229b435f8125104e293c658859909be035437d81c3051227da06ac5fd01a9080602b80731256090448e8201043a08244268a8d05c9087641b88df1b1a000410e892e84830004495805700e6245c497891b234a24741208e0f12463f6441b88de8483000403991a5125e01bc7c386b30f41070e3488827140e293c37d83910eb60b045628c990385015e02b88fb04020944000892f124a37544148a6d0d7e16745688a99006a11641204201800224bc079c1dd00dd015e49288fb1baa209c527805700e70004492892f00e617f45fe89ef105229b435f8125040200044138a4f105229b449784df1236436c079425183d60942120c5370101089e5fe85fd13de20a453686bf024a209c5278bb909be03541c880f3968649e45fd40d593de20a454c859916e901ce0008925125e24ac48d80d50b3a23ec48e87d100e6089c172882914da06840794227800224bc3e8806f0596237c2468cb5040307ac4f34073800224bc3e88201124601cc41f8a8d097d080616588df0a4e12346c68fd9104e0eac3cf8c0516950356000891b12562494497869110522a6453690db01aa07843e88929115a3e645b690d5024a2f6206ac91b124a035412881eb00021a444138a4f124621d44148a6d125e147c1068c1103e7371c01d40d580021a444148a6d1532209c492892f006a116429b80d515a21afc0408001024a24bc48d90db09be1bec527852703e90356000892f0d22209c03781dd149e1acc1004081824a15c486a82530fad00d6040803500d5028e0bb80d4806b00d404081db01460e4c1e2816b02aa047c0f982cd107d07ce00081b713f608b20d1c1f313f5028e0008081023e06dc01a81db0bfa05ac0aa81f3000206dc2fe8e95000206dc1208364810302044c48035131e00044c9891f23ae2582040c035010224941ec82d10002259c4d989b710522a345368b8f1d423d1c6a84081806a020449382e91376475c4b44081806a089c1ec80a303460f141c9859912da0e1c040812912863adc96f84908103166447a8479010232d42b68b928147089c000803507b2) (ReplayFast.packedGroup 6 0x1e94414884b0d26115498983b122220f945918637053632043178c3720850a8e4a6894912ae4a2424282d1196a2a342fd8d58852b448c34941a39a32252a033c1eb00d6068c14a89272246019a14ac1a301ae00dc328844f0b760a540a28147027a00d40fa82d106e204fc4148e6b16462a6c3ca8c3a852b249c4f3803712aa34643d2882910961a4c240831508aa0ec47358b2307c6146c317829b0a724092123c24707c5096e61692590b7a30f20d1c0d7006e05c6250897a80cf019c34940d782e208f40d1851f02a6135401b80d7067a1efc15140a3814605aa0d1c171047a05541168d7106c905c60d1811504b60a544c381771f5605c214ac1a3006e0bf406b42879bfa2d0c26f86bc84b7068c49181330d2620a468c81eb12a108be2478286844b027416441a381ae00dc3df80e4833713544138a4f151a147c36f8dc708a600ec1128600833334644a640d781ae01aa097c92914d220b44b540d7924e0ba40998693105229b468c895512d2269406b8b1680cf20a468c8954806f019c0538597001e055408f8153045a00dc097824503323714004825a806f054c11681e906860af401b412f801e054c08f8155045a194419e819b02961f440f5800913f2149c41c8a4f052a1b7a053c00f02aa047c0a9822d014e076c2fe81a2814f003c0a9822d02aa047c03382b103d20d0c1178b8f048a1fbc2d8812f02a636dc05342b1801e054c08f8155045a0cf4328819b02960b1c12282b117210b1e0078153023e0554116833d0ca2066c0a580670fa2002410989f9058e20e4425879903d6149c17242778bd248aa0cdc2bf1a320ec43d2884b1df21b8464d87bb1aee09dc0cc819b09050b9666281499b8e0522033c00f00d5000e66880670dc10006000800285a7000420c42cd80020f4a062c0010189029600080a4831b00040c642b980023f52157c0010ae5033600080cc855b0004930429980020a62151c00107510a4e00090ec8173000405c428b800211aa13ac00109cd09c600084e284cf0004951425f80024aa2129c001086509460008348849300049354241800247ea11cc001084d08ae00084aa843b0004802421980024272106c00121c5082600084cc840b00046fd42018002115a0fac0011a4507ce00090f283b3000420241c580023ba20e1c00104e106de00089c482db00040ec415d8002251a0a9c001036d051e0008970828b00044974143800223e209ec0011325049e00089c8822b00044d6410580020e9a069c0010c59027e00089b68103000448a403580022572009c6090c29003e0078013135d00b600089b718fa268a015caed0d21004e009802b001e249c4d2909b02661a4c4148827151a29b45278c5721fa38746e3879f149e2c846d9402b801e00d4009802b124e116429b81010d2220a454c8a6d137617f45fe86bf010200b44dd402b801e004c069882912f61a4c015844f0902027c24a40d3801e249c4b4838714da34645b6853d12a9023e3048b750d7d00ae009802b001e4b444148a6d12d224340ae8b1680db2d0c3b6933c8057003c4934013800226fc007c00f00ae00ac047806d03ba194400989a31bde0392009d1d713de20a4009896a80db00ac0ee8537011e00ac0078057006a1164082806d109629b4149406d800200d422c8057001e00ac047806d0a6e04143288def022a0d444d890e315da003c32880d30252036208ac0010ca2438c3488ad11dbe20a420e8a6d1d423964885410580021944871859917fa27bc4148a9914da0204885406d80560774000810500ae003c1a686910ca2438c08a806d1361045634888291532373411c4105811e00ac00780570a6e0774000834d0d2220a45368ea11532194401a845921c6442c456838f1af6493476f408f800200ac00789b7009b27bc4148a9903ba00be000865102d900ae0078057005600bc02689a3040a04cc31a869314c220a45dc87ad00e501368eb8bfd09aa2592017c0010056003c32889b7086626b44f7820d1052209c31786350f5a293c017898300022e2c4a38add00e500be3d6804d000201cc4d6402b805e003c02b802d005625e2028c60309be2b42016c537005900be0008983005714dc0078057005600bc01690eb12ce003c32880570a4e00fc0698129127a393c24883b710a61e0438481e2807f149c414882714da293c0a28ea10d7e023c0fa402d8b3200b2017c0010056003c4db89ef104e293c0008865198a18bc5c59260805714dc0078057069a1a444148827106629b4527870900560514750802d139e01444b390eb0286137c93c921e805b1a444148a6d1d42051441788131532475c2fe8bfd09be1c6437d87770f62110c2b88a830cce06640a9402b800226dc007834d0389003e01580011392015c4b68387001e00b41c98691105229b40ee910a805b003c4b68057005a17640f589590456346409f8b230f4a314c01f803a805b00044e4805712da0e1c01690e3221632d441f8839046e1e3452781291d1211f49b8402b805a003c02b802b005e04cc3498829104e346452781eb026625444a4907d027a33ac3e8847a805f07ac01740c7926a257c4fc86691072021e52787e2805f14dc01a805713ce00bc0ee806f0d7e32d441c8845149e1c244a5895f0a6625f47a89043164640e431b80c7190100be2d88837092e113c0178cf1008e)))) (q (q (q (ReplayFast.packedGroup 6 0x3c01b81db045a05540a981e9068600545c787810f1a078c6f087a50f4629b452789f9162e3a8493c8056807f003c0348255007e00dc359830080d3003c01b82fb014d015e3018123004d00fe0078153006e03a4034400f801e0f8400780371256246c0a280cb00ae247404e891f05a212144148827171229b45278ac7005749e4150400f805600dc09380830b3e020401f813d07b2003c12a8086810700ac01f813d0106021e97b815c81070b9c015803f027a0f6401b82d1104e293c4178767024e051c00780cb18a649e43908a471f6602041548b0d07b200ac01f813d006e0b444138a4f024e051c93c8c530e421c3c4148a551d72006a01fc02b07b2003c11280ca8057021c01f802b07b2068c04180890f4a20a4425869306f20edc37086571df102260418087034600fc01583d914da2a6c58b89f91d42180c32980c7011a136c04440c78106021c0d1802b14da27e432d83d9007e3a8458b8693104e20cc546870905c2132416e408d870e0de41db8311056e06ec22d87d6810f0f6400780cb013a00fc01580830b2e24d415e83b70922326c54681930d26160c2f480c68107020c01f802b07b21a440468829151a29b411f81dd025d020e01f802b07b2003c2b5803707f2021c4a1403f806e020c015811d01be0e1c1ec8257007e203a12bc00f04ab3ecc065411d87b2003c065809d010600dc13c811d011b00ac1c383d90d22226c4148827106613845368a4f0e123a843dd927904b5020e1ec8037010609544078a8d0056068c0468485081a2e246ac425581960f647d9800e811b023404181a30b3e0f6400792fd0195068e015838707b200dc4c78eb705a210341ea8b3f196a20a44138833151a13bc54d8a4f0e122e3c3dd81a2811b020c0f583d90d2220a453682551d4200ac1c3889b13f210845468d590119095601b802b070e0f6444d8691105229b44fc8421153620cc3848827149e2a344c78eb716322e3c3dd84ef034735641dc82548107032c1ec800f006e0274041811d9f661682041c3d903d600ac1c380370d2220a45468d19107625642f68b8f03ba4522015c11d006e00ac1ec800f019625b44af809d12c2020c22a82d11052209c5468a6d1d420b7208ec3d9001e032c01b896d023a0f640d1896104ae0a4c5e1425787b21a444148d1903d625220d1c3d9001e032c04e895e805700dc4b680cb07b2003c15e8933005604762cf8fb3120100ae1ec82bf12921acc01b896d1bda25ac2f6802a81bf263c75b81a28197037c035408789221e043c68a8d01962d7434980870f45037e174843d01be4cec493811d10522a345368ea112d2262c7a38d5884ab131c12a871d1f7e3eb206fc2e9124e116406f853707b2095c4b48387023a07dc414883314da1c247508b1713f21084673803f059d095e1ec800f04ae037e03589a507b200dc0998693104e293c5a98521211a1acc06f42a391ea144c4a1429998fa1af426d898684f70eac83f4279806e25fa12dc051004d095e0cc897a849f15d441441f7911624320ccc4970829063629683c10dc5047601b89ba80c7254c8158950806f00dc1e3818d059a04740aa822d0b5a0bcc193862f0c7619041228063026e002481e83cb16fa052a0c6c06b023b0f6401b40ed89aa261a033c877194a011201ec51d049d00de01b803d00ce03b40a98155045a05ac1a18f6281db00dc01e806701da045e09e82ad002d03b644e8089923e25846378936806f045c01b827b01123ecc13c85a5174a00e41e58e76811309ec08b803d006e019c7d9808900ea00dc891811d259d02262d28fb302de00e405983cb0c520c341fd810b1f3602240c6886e81af07d4662408d8332247a01ec037022e019c06b809d011a095c0fb803d013a008c0764257811a00dc08b809d0d8e019c06b84b10a12096c01ec03d02a60554116813706f607a2076c257030203b212bc6c70b4a190424d8f79030621dc4378045255e098c7c5836324b1023601b81170b4a035c046827b04ae0f2c7d98279174a39da13dc037022e03fc033408d8b4a027424d8c2d1b9e492c05881e7011a06047ef40ff9c820b4a076c05b013a1694011842b0936169443780ff02ca03b212bc03704f6045a07fc5a51b9e03fc33b4117822e01aa0d1c4db167d045e4bd82e901ae00dc03384a1113a262a07fc50910dd025e00b813c80cf07ac04b8155006e019c06b807502a6052c68c87a50b4a113c07f84cf046a08b414c83b11df218bc14d8ea281ff02740b5815301fe04dc50b822c81ff113c0a98d1910961e94252822d076239ac81c851b2409025e0f5806701ae14dc01b856b0ca203fc0a289191236279c1d8811708b2027404b836d0d2632d44148833178229b43848a4304ae054621087d6822f0ec40a2891f251212141688cb51052209c4198bc114aa29b4384811704ae182a08bc79f149e051408b891f2512429c59080d1187204fe31b86e081ff019c06b80370ca2068c0a3803503ea0dc409f8e6b1646314c15f80ff22220f946bb874b02a2050c2468d2882a314dc05e809702fa04f411c81508347035c033803713ce0ac4151836d0d26068c41442a393ce00dc04e83150d2620a468c880305450ac6158809722461a4c4148d1903ba0a8a04bc6c709ee126c61684731b9e496404b8fbc856302f42d28537089e02740ee82a31a32) (ReplayFast.packedGroup 6 0x4c0198005062a1a4c4138a4f0332007413e8003100616bc02a91fd01a246fc6758045046a042428d935107cd00160098003003a200c019819919e2113c2d784a5000a0344104805a81a347dc007405b99e201bc02a845506f2034c03b84cf15fa0a6c5d38ad280ab01bc0684005801e000c2528013003a200c0198199089e16bc0e291fd1b9e01140d6800500aa133c02d805f8d2620a452a8a6d08ba1b048b2894c80b711541bc8077058238a453b4055801e060c045856100b60ad4340864119fa015407782d50275016e02f805b096900160028538838b33c40e28209834638fc86441c580de08d406980d18d2632d44148c4114da034435e40d3802611541bc80050ac20604320868105362bf403bc48512990016298852f0c824d1c002401d8066066400180130b5e07142f4817b003a0c543498cb51052209c1b78c41017229b45278a070d7a06bc00784cf19e2295c90081f7037e1b8c7f6851b09ae336403b83e6803b003c22784a5266a0d1400e92b5082610b406941c5801e00cc0018013263e05ec0378837062a1a4c65a8829188229b486481af80660c54068417b9eee004a019c00f0332000c009809d006606bc0bd81c50412007c13e80d507da2ec40694209801e0804135826d17b508060078f9d008601120bdc0130006066401981af013a01bc2d78cf102f6058622785af03c61a0431786410302058410084cf15a50806007849700d215840d4851b04022f6a0b0c00f0302125c7ce80430ac2011428d81611d7e08061b7922a83c7003c04c91872029011e007844f0b5e125c27b912f00d2132c23784b3035209f402383ed06263cbc2988265183906be007844f0b5e06bc1eb88c504ca098c18941af801e125c89786108067003c0098003089e16bc04e81990192078c037803326ea18bc06d8f9d035e0acc34082611fc643dc04940db81b601a20fcc2c1261d00ce426884b151a29b434980331f7215020c8c00f089e16bc24b80c909ee011c89780690a6200fc25981c90c82064415982610aa9078e007844f0b5e18ec617806901263e748c38fe307ad06660078003089e004c2d781550246066418a86931052209c52a8a6d149e078c72091f723fa00e40b78045082e016c15a80f903ee1af42f486810c5e117485d41f78526136c9c9894c81f308d429880f883c7004c001812303320c54349882914da200c03790c9196a06ee62080d1996a04943498829104e293c3fe8a6d03763ee41bf8961031a034431b82290bbd06ee5278949129a254c629829083470a4c26d81f88333003c00980030b5e129419d817f80722e940c080b3011603ba091c1550b5e048c0bdc01f053d059624b844f0b5e01a40ea9263252e0bac2b088870c51056e24b844f1e0a3a142b4817f096905562a6800e82a3003c22785af1b6200e40ea8069012649c47ce8611230e0f5a091c00f013a16bc1658122828b1a4c08eca6f053103960b2925e8007003c00985af01ca054409986931052209c4198a5514da293c38488d9023a05148fb91fd1c8201141048201022633ac1bb8dfd14d61eec001415181ca004c04e814582661a4c4138a4f023a33c40998693104e293c4148a6d19d6331455480f31f71047683e8cea81cb004c07281330d2620a44138a6d149e200c87487bf2199039600985af0ca2027409986931052209c4188a6d149e1f9409780e51006432403786bf024a05147dc837f12ca2aa408e41459292254483e895321b60476274811c825f003c04e84a30247026419d8ba5110504766e3881a81cb004c0998693104e293c4148a6d013a238c47788ed031a43e487e8ea7100603945a18cd111e5037e4c78eb71f09032e007849b01320ed423881f307ed02de0078339016d031e3488a6f2215029e4ac8a9d12d902460078099093e3a0a046c4f5131d018e8aa806309aa26a44b28ad5134500a601489a8811313d44c54083a0ae003a027c00f013237041da8269202900ce24688e280270ba400780830066004c4aa89bb01122ee434981f712f64cd40cc804e810700cc0099075011205c400b898a8067003c0418013006625a44aa893f137609c463a848103ee25ec20a842f009d00ce041801312aa25a483a89bb011209cc019898b05a21214414882717820a845368a4f00960e02019c00f0a6e09cc1bb84590066043c0ad836d0d222a7465a8bc10c061f5a041c08d12aa25a483a898b06ee0b4494484851c2e20a4413883301061e545278709031a091a046c00f011213dc265801300660db43498827140e11640468f111de102361b6869310661c244148a6d0a6e25544b49075121a43bc7dc8083170a0542044c95512d241d44d2837702f6394c4154087831a0e044dd405782762dcc084403794e2003a009c2e9135e25544b4907506ee015c7f9897b006e262c24282d11c2e32d441388330106004c52787091be20f8a01bc00f06ee116429a803711e2125429b8d8d1fb2300465a80830c12021a02bc3770d222a7402b8829104e020c0bd8a6d149e43e47dc8cc5010f181c3eb408387622f02034c00f092e404202bc3770d222a74414882710662f042768a6d149e1c2487c8b230f76424c1f1403f801e06bc0d28f9d202100de1bb89a511e205ec7264015858a003e0078155002a032c01b8090802b00dc007801505f600fa00ac0690ad6)) (q (ReplayFast.packedGroup 6 0xb240008013004a027401a8117001e00d40098025000200140938207010200ac44540358002004c012809d027a00140938035040a0d647b481dd036d00d60078013004a00040028127040e077404081b71116209c52781f51ed100960128001000a049c04f89ef0057209c52780d6804b00040028127009a027a002c001059200040a38005002600d404e813d05a2209c52787bf1645001600082c9000207d40028097000a00040fa803500260094091818f02b9009608a80250a3e057414587cc800b00040fa80350026001409e823905a2209c015914b02b900ae0a382d1104e293c62988291532027c0aa880303b206dc96e80e0800b00040fa8035002600140918191008d0016012815d05160012012c15503b20a2c10c907e803b2d0c61c85ca800b08643e6400381a6003a000c00f0026000c002802b00020a544148a6d004a007426d86bd0bd24c7c2d08093014d0096001802b00020a544138a4f03ba417a000c003000200ac89180548003000c015800122461a4c4148a6d00060092000c00f000a000c01580130b4a46cc72080d10bd24c7c5c3911b01960004007931f0b4a284a000c5a501a208d46e781e70a6200041f340cb82da2bfc228402b800a000c00980cb01c600ac07285a104461a42072c00f040e4c7c52b8fd7048210b40108045036209b426b40d381322dcc92c402b8006176407280e30026001406985a10d2220a4536914f0056032a069c00f0b563f5c0d98d7306a6026c06940ed8512096a072c00f0006038c00280130bd24c7c2d0869101ca209c06580c300572ee401540e5801e000c0718005002617a498f85a10d22209c52780cb09020d4c53d833b042d038e065800501fe004a065c00f000a000c00980cb01c620fc54686910d2616847eb835281c7077406580050006004c40e84cf01c604e434940e3801e12047be83528197003c00980050b4a034472086c7008a026c281847309021a4c4148a6d019606b45b98dcf06de17a435f40cb821201ec9a880e507cd024e5dc894a80ef024c007403b865a003a002c03b000600140248829052901260378a6d00490016007803b00de000c02488d5000a32d409980c906d9012603b803b00de000c3488ad11052209c2708a6d149e1afc6208049129208541c4828680ef00ec037800300ee001465a4077801e04cc1b6805f89ee132a01dc003007607741c9869112fe2ee403b403b83ba176400186510076448c02f86928077000c0ee817b11aa1a4441386510bb200ec61a80cb19e238da065c4cf0196053a01dc827149e04cc662886512ee0a0c0cd8875007501de00a822712a5017e061882680af136c076403387ee0cb2015c0031295009635f8005a24a252a001c013000a0274001805f00ee203c414882714da293c40e81f70026001404e800300ee203c4138a4f00be20a4536881d031213bc01581870a36133c2d4802501c6097c1f340258026001404e800300ee203c4138a4f1052017c536881d031213bc01580250a6e1afc8a780571f7200cc2cf890081c7003c2f482490b060fbc0da81ad0212011203bc00f00be00140018013040e4c7c99a8cf10bd20d4c3498cb51052209c6208a6d149e3da48a7405f8026001404e800303ba038c4078829104e29b452781f7003a017c22a875900ed038e00781dd0026001404e933506a60156349805f104e293c0fb402b8026001404e800312b201dc015400580060154037800500c620a453691552216015c0dd4005801e000c002805501c614d41e284d30d22031c414836f18822a648bf8bda81c70174414882714da293c503910b26ea42d40864055800601540318829104e29b4527915503ee0772031c6930d22121423a4055801e0014678800303ba015429a83c5040501560028cf1000601744138a4f1fb206f2002c055000a000c00981fb078a1a44414882714da293c0fb915480ab0014001801303ba015422a831500ee0ddc09483c5018d00ae4a4894d171200aa02bc4551f7201da002c0030026015c0fd83c50d22209c527811b001e004c00181fb078a1a444148a6d22aa133c02b806300d2075424b8827149e20bc40981c30bb2001435f836f076a06f424680c30b2a18bc869865d252e3af2002c01300ae176400181fb078a1a444148a6d22aa133c031882700b6038c00280c281c708dc2fe849880b7132c0074057801e000c00981fb078a1a44414882714da293c8aa84cf2226077403780c718821224110873105e900960718024803b00744a6403386fe04943498827149e20a43fe80330c623da41ab85de806726340ba890e803b2ee44c740059772234a001c013033200cc00e80050bd2000c18a827d0d2632d4414836f14da1af402b8c41035e003c2d7910110ed015e00285e90066000c18a8693105229b435e801d0c1a068c0ee4003800a17a401981990006015c3498829104e29b452781f70d79015e22a837903f201da001c00f0006113c0cc8033003a001425281c50bd2074c43b8183012a14e427e851b00b632d41b7805683a7015422a837900ee016c7dc883f0f1a11f45a041c58bd233c430681c5034638fc35e41c5801e184404a81830c1a17a41e680130a7213f428d85310a5e15a433c81d3221e016c069cef71969016e22a8aa700ed00160198005062a1a4c4138a4f00b607dc02f405b801e) (ReplayFast.packedGroup 6 0x5c005805b01122784348806180c2209a044c00f00020eb430e800502660ed41b781fd0107133c137407b92d22c84527898b04fe26e203cc07912c1016e00783450105005e00780010016016c058804301224cd400b405b801e010c2dd933501a247f47a08045012a2dcc083823b1fda016c738856700f5016e0078f41189639c200bc9e113160aec00b4043801e47f41d6400b80860b2402180890016024c02d81170161016e02d80008113010c04482c88157003c08a8099013e024c0408dd5104e293c19d8dc1090e220a044c043013e002c04980811baa209c527800103d6022408182ad1989022600081eb0086027c0058093010237544138a4f022a299c156805b81920ba2021c0ab0016016c46a808913c21a444198709104e293c4148a6d008614dc00080b1070a02f426d84e10526137c4c4893721b60a2438b8b43076e1d3c370817d09e102ae007800b00b6235404489e10d2220a453680430002026424d84cb001e133c7ce88ad072a3f8c8c38233015d017e02f800e8113016c021800b0162013c46a80892246035a044c04f1b75016e00580b1021a016c4f0808901560aac56886bd01de2cea055c9e109b60a4c4828989126e02ac6ea405b801604340588111001e0264021844f000216bc0f1805b1f3a14147f1914310061a0434381a900de19042ae854f02c2042c67e83ab02d104464f080f125a10436058804300160004064810301133fcc26280888207003c6e083b504d20e5c10040ef890a0376482859d13110326064800e8087002c02188d50162037407740f589aa2594073c93b076e087a06ec00b008602c44ec807311aa04443474073801e235400083b506de1acc03780868087002c058804313c200041aa8133043e1a4c41488270f5a293c43286dd050601cc0c24043801e000402180dd019316bc06440dd80ae3fcc21b4043801e0cec00080991b820ed4441836f1e8204cc0c580430aa2133c7f9826e819300e4056c3cb256d002e00582c9106e002c164800f01ce002e058800b015a003c06480f501ba25cc1258103053903d607a81030d1e209c52784f5001e0324082c961145a24da081c00f0192448a07fc215050d03d600780c903be0012056c837001702b400580b101ea092c4bb822f12e503d600783451dd604cc1b7824b12ee135460040ad801602c406e80ad01df015c7cf80d7963a25ca056c00f01ba0ed41b781330a2209ba005c0b1015a003c25180d7026603bc28f84350ca2002a077c96512763e14293884b1595002e2ec81330a3e002c2ba81b90f86212c3f68932815b003c05884a3017a0b9c0bb81df13163e143e1884b198a21942938b21050602b2073c115094604f407380d302ba381409a882681cf077c17440e38d2629bc45640e1849632d206ec5970395033e00781a5019d035e00784a312c2261c49b8521020502e63598000816307ac0004007800e011a024d01f1375011e08e868e8047003c0438cb90ff5000605c80010092011c05380230142024c05880d70b3e24041d8837701ba212c5e88a6d09b632440ee890e81bb057c9c840d78d1e20a44138a6d149e1e7c2e240b9809200044a4833311fd029e0538960814325b41998910808f0004024804713c101260078001009201fc0ff80248093003c000830f01c6442406b80010092008c05080b381ba122c2cc92ea8143000407080d300460374269868f0bfa20a4413808714da293c05c831d014202cc4b040d7801e012406480d681c700040718049801e07fc00780e7009206cc99a91c9043a07cc1fa85888093039c0118955020201244c540e7801e032400940c1920a0cdc47440b3831a0e02024c04903d9022e4138a4f1eae1b82043c6130d1d0126414882714da0ba4527808680470004011804913c201fc41b824a80a7032400740498002008c125800f00022784069807f09464cd4060824319d6212c53690e903ba3e140734033801e022c67e80ee8057057419181428047003c0158001061e04242a18023006616948df83bd07f6014c1818181020900ce000802b0212008c2a1804f0162024c01988d501fe1a3c41481dd009100ce007830f0b5e12940bf4023801e00ac000830f0212150c0b680330b4a034479980b30046032c43b81a70afe025407a8467051902ce007830f0b4a3ccc06880930a8604bc8fe855102de00e402688b503ae0fec059815906660dbc16d82b5075603bc55482771b5100ce007813300020c3c01581090126150c0868099076a370444181f3057207542a88032821b0134199896512ce25840a08b4e8213003c2d89023204242dc0b188ae820b022c60940ffa2461a3c4148f8512e503ae045800e81cb020419b8142805700ac00080e393ca25a2070c379063a115206bc00f000201fc4f084a30495034e0a3831d02b900ae0158001016b073448640b1890a1154053c333120900ae0008025041600aa04bc9610926239202ac00f0192125c808912f038e069425982b3035500ae000802b00aa024e0a3833301010156000802b008e0734026c90112120f544824047801e00042a1830f01320ed46e08269020a446402380910c7a008c05880ea808f003c0008543076a370415c81f3013202d2015c2e9005600d64d2898b07aa25a2015c0010026009695989688027003c251897a800b448c04440018002))) (q (q (ReplayFast.packedGroup 6 0x472003c003000201841744003800a02c401385970052014c001800702c615e44148a6d01be1af42cf923a800f000c0298029004e02c400284750166136c4fa80628007009c2cb8003000e0014000805b007601440d481991f6610a42bf84090b41014e01480270b2e02c40038005000217a4028805302c607442c085830af216841f780d7015e20a408d80eb008a037c0c181070b3e04ec649890480a717a40288029004e02c4002820d17be02cc2ec84db00c605345fe8827149e020a028c0270b2e000c0038005000200ec7d981b50b020fbc2d0403b80b60f140e083928053009c003800500a60f1404885a0804f02c40038537004e00a401d80730632258449b913f105220bc53688130d7e0dbc0288989035a4c5c48240518162009c01d831912c200a449b831d15a213840398051227e20a453686bf07121c543aa882f10262a64003853700ae1f9c5bc4057a27e20a453686bf07122a6418e883d1c9500ee04280298002000c01480270162001401d8fb30632149c0538c290d6648fa01dc0b1005201cc01383190a4e262401d80a7002900ee014805b0006001c0e0811d224609ea013c059007618142f480b10006001404580570a4e02340be89e10af230a441480270c6a29b4563800a811b02c4293808b00ae016401d85fd000a2f7c49e8485076e41fa045c059010b02c400380050002014c4f08691104e293c35980f68107149c7274059816200a4000800300b60b9c01d85ed017a015c02c81a30d66263448793130a4e0ccc83f828507760ee439a4059805202c40028bdf03da149c12740578076180c058800106aa0a4c22a896104de149c380819a807702c4003800512da01cc02980a10d22209c5278029145a250a013c6050c06209c5278961126e0edc93c8c531782009a001c03b010a004c02b80070002026424d8059021e278456884cf000611c41f9811a80b30214009805700522784968882914da1afc1b781b30326016201dc0830075021601d800700a6020e4c5801303da20a45368f4700ae12140438a551e72209c3cf8a4f12d22c8493c832480270014009810080e7001475b808c80af000401d85ed0a7900ee00289ba806b20a452a90bc8053013c003401392f606ac024400b8d22209c52780ec800f00ec00580b1005204cc0098007028a165c0e84013801602c4099802900ae00ec00980050bd205f44f085791052209c53680df149e1b043018605006a0412014c0b1001600ec00281330052001c05981448053001400580b100ae04cc13a803b00020d5410680290bb201cc24580b300c6059c0a64073800a002c05880570266349413a4017802e068a005c03b000a002c4f080b100e602442d08691105229b404180f50d79020e002803b0016278403980910b421a4441887e5104e293c0588cc510ca065432a83f880e702c401d800b13c200141e2869110522a645368133009a00b463e808713520dbc0f781b2809b00040028082808f13fc281813901ae0112005c03b002600140008017034604cc041800a8077001401d8073009a011c205859f12da0f544c74047808e00ec0588057002604cc02d868f04de20a4413836f14aa293c078886500fa18bc5ab92fa808f00ec03980b1000a000409983c5008e020e359820c80e700ec009805b000a068c08e81cf02520f241d5808a8077004c0028001031e0dbc08d813300c201cc04883f30b42020c01d40738002004c0308005031e04cc08d836f078a01cc13784cf0b7d01860c7836b023900d605e8b3d02421c543968084802700d40958013026627840308692825704cc0c7836f002602c40e18001031e03841b7800501221684095817f0bd2021a0e1c133000a04044d284d504dd005600a8226801f0a3c00741bd9f26003a0ddd1c9001d06c60d8800e8373135c00741b5875a003a0d9cbdb001d06be564800e835b17c400741aba66a003a0d4cf33001d069e808800e834b152400741a3a212003a087c10f001d066e00a88a4833347d4007418f876a003a0c6c2d9001d062e77e800e831335cc00741879b82003a0c2c49d001d05fe89d800e82fb4c7c007417b802a2f620bad16f001d05b68c3800e82d33f8c0074163a55a003a0b0c0150721057e108800e82b33b44007414fa096003a0a0c2ff001d04e68a1800e826b0c4c007412fa042003a08ed023001d046e7a0800e822f3d2400741159dba003a088c0150585043652b800e8137026c00740998132003a085c2d7001d03f6171800e81e30b7c0074085802a0212077c395001d03861cb800e81af06d400740cb8352003a057c1ad001d02b60d9800e812b069400740898672003a02dc33b001d005e1a2800e8017003c251828106de0382003c299107e2a340038690800b001400b82c8800b005c000800b00b625ec0028095015a278489186931052209c52781eb1f0a0412002c00f0016000402d8017000a165c06880cb0bd218740f591f5075a0c3c07a813316761af2002c0170002002c02d80b1000a022404a89e10d22209c52780ad020a448c27a40ad801e02542d291f701321b1c7a080fc812b003c2d2833b075a3ccc30e80ad03cd0226007800b000a16948fb80b1002e000402d80cb0bd218748fa83ad061e03d456840058162002c02d800513c203c43484005801e022405880170016043c00240898162) (ReplayFast.packedGroup 6 0x314c6684025800601fc4b0898d00f2009c629875d226500660018019004a257c0058051066a0db407140258032001c001800102aa01fc00580e3090204cc01280291f3a00fc07e8077039208c2014c025000e00040d3809503920132012c0070006000408d80ef07da148c282803f08e2083c06d810b039219cc95c40198162194400184e109be00644af836d001601bc012807f254e32d402a8826804b40bc003401989aa133c0038003000205540058019089e01a406d8095039218fc1d2823102b619ac544803100890066001807f01ce055a005cf77000f0ba4003800500160064024898b015a131405884db004a00a441f884d1e9a0dbc0dd82bb20e500a600187b9151a2d5c953807d02e9009600285970006000466681a5104204e200cc00b000600642a1898b12d202c426d80b9098a1a4c6008829104e0e2c52a8a6d149e015a011c003062a3aea00cc00b000e000c058801906ce262c26d802300fe4a9c59e882900fa29b458f81b8804702c400580191316136c003800306ce05d403e8025167900660038019015a008c07e807d0016000c18a8035254d008e0028597000203bc0708066803300142cb81848017001c002800b004625ec00c80488047001c00285970006000401d854312f60fc425089a50706006c01e802c8037026c01b400b800e00142cb800300020624070809b0372062c0248e6312f5001e00582e9005e001c4c580158d2620a40008f8503d5002e17484c5000f000c000800700464a9c413879f11e224fc28981ea800f00144bd810100023fcc044815f017201bc0178007026632d41b780f1029e025403b40058016011c0028003028604f4249802b00361a52002c0290006002c0a18047027a124c0028fb3010203940a38695105220bc413883314aa204c527870900c2049c93c82a9017206dc1578f690efe3b6c153841f095e005437d4061800203ec0f5404780160014112802985d2002e002800300160c3c014800b005f000c01240298346150a005c00b016202e40018691000a00a41a98827149e20a45368a55008e00bc02bc0571f762632023c04712c1002e05880b900061a44002802906a620a45368827013a01644af802f0d22209c527882914da002c02b89c080b3169406886c7008a044c04e865100060d4c527895f0186015e10a82871bfa4362029c71f0e35014600188e680171a444138a4f005e2e240054029805202e43488827149e0004846886503d500a605c8029090a1a444148459104e1e7c5278a6d00f5011e22c8003012e13d2014c98b000a02e40b8869110661c244138a4f151a04cc4b480291372269484d8027025a21d40bc8c57098e36ca01dc0ad0b7a06f42c288770063026c09c402d808e11da014c00311e1009e1dc813e802b05cc79c83ea800b000c0028143028e0cd4058800106aa1a4441488270f5a293c29381491fb1004e1d5811d05590016001802700260c54347882914da001405c88ad0162136c0608989002a263a002c003000a004c18a868f105229b401380b90052209c527829701b100a6001812f016e228c014910b06de0562014c1cf0002022408e83cb1a71004e00980b1017201bc013800300020d542a1869115a2031c414882709c2137c54c802907122d0c52780030016085411b80c2802702c405c806f004e000c0f0802d00fe01745688829104e2a645368a4f00260362016c003011202dc03b814101e20dbc0438481007e04ca005d2790015009e00180b900de009c18a868f010e20a44138a6d149e22b409280b109be0a4c26d8389131a08545a14027817201bc328800300020d5401d85430d222b444148827153229b435f81250162137c013836d00aa00a64808967005225aa013c02d016202e403780030076150c348882914da1afc1b78827149e2b44267801f000a125c2248165026a009c041402d817201bc001803b0a862b4405884d50d2220a453686bf024a2a644138a4f005a24244d38965006203fa01dc0b900de194400280030b6202c401d80511f6e0db44148827010e29b43cf88ad13e2138426f805300ab0e245a18a4f042a030a029c00311ca144c4994051800600040aa807f21c22b4441484cf14da01a435f809503920dbc026c0fd0462026c259403b800a16c405c89f100de000c87088291532209c527856f20f2393a017c4e10716226a014c03102c1001600280b900de26bc05a8a0325a1008e0018494802f136c058401389c2137c0094005800a07840018017011223c44d7848d0045005e001807f21c22b444148a9914da1afc09289af21aa004e047817b0ae1001e7ce8054800b02e40374003800a000c093800704a6004c2cf80170101009e0c986fc800f000c00380d30d22006e4138a4f02ba051c51680b0800f000c00280010052001c0498691105e204c13382af0d6606da003c003000e3ecc174400780b6000c00d8527000e04f411c802720fe024c1d58d670509001e0028003013e00a40938187000e064c0498f908037000c1738005024e051c05e804d045620a4417882715321d9c527802f24f2314c390870f148e00ec04980810552006c586403b8002033c01d81cf081d0136001805f000e02aa014c05b0006013401480b1045608e4293882720fe1e7c200403b80060ba2014c00301220b22013c0030472149c174907f0756)) (q (ReplayFast.packedGroup 6 0x4109400d8012000c00280010a2d00263598001029601d400080030016002404e81dd02d6136c293882b045900263598007000600040a5811f03ba08b41d88e3f15a9001e002800103b50016000807500060004116800702d6003426d85271056052c002801b001201941a1801d00860c52006c00100ea000c0008005001616940688013045a47f4022800d03d2003c00a81370152006c00480211f720d9200ac0030002001400585a501a247f40228013089e08b425281eb0a72052c28d8aa710060022006c0050016169406891fd008a004c7d98e41007205bc07c801919b2007c0064013800600041168007018a00240b5823d09ca004c35e40058002000c003800b002a00140b5834300ca0aac03a4015800201d400a8005002e00760018001000e05ac26d8b10802f001c18a801902ed0056000800b02620942002c00100ea000400b8137000a07a403f822d002a00741b2402180020d0c0f4883f10721e3452782f90e3e010200ec003250a146200ac0030556002a002c0010006001c1168017062a04dc0b58d3d002a09141988021003a084c173811f000a008c012883f108a1ee43848f3b26322e145a140258006436c56388bf1685008e66886e1109a04443914005800200840048017002a09141168137000e0c540b58d3d023e0ee4011883f0fde1ee42bb845d13ee065c00240238002000c003822d02d60084109811f21b622fc6a8401d8002000c109816b023e06841d8883f108220e442287b904b2293c3848f3b26320072010c0010262002a00ac1eb0029005e00080750006000400380bd002e14dc08f800b106e091415580190436006c109802300420004001873f02d50086000821b048a001c29b8020804700040018213068607a4116811f004222b4601883f08fa4df2010c00100060d0c0f4822d02d613b427780210ade15dc0f2819703e200145a1874d00462134429878d0e12067417c4023800208b40138040804300040018343045a1fac3fa8a4f0e1201046298b850c6e00144fb401b9006002a00cc00b0b5e129402d8ba500720604019401780060004116800702d608f406284e5115a004e41c8843149e1f94001800102d608f427283bf014605dc1ee40078002161c0018001002604dc08f800b045a005c00381e900fe0d0c0548a2d1c3e2134425836d0f1a1ff42d782f9037e1644317863b144e084a003c00100ea00040018017000e004c08f800b0b5e0554227849702a2007c22484130426149c0b284cf1f3a11b455e816d02d22e9a00bc1eb002d001e0008003047a005c0098137023e08b40bc83bf054a02fc0f584d5000e2fbc05d87dd071201c200bc0010006004c09b811f08b2052c00b8537045a0ddc1d8801903d21e1c3c5878d14da1e544268fb921b629dc62e8cc50c0e04643eb40198002005c005812300e9005e00080030296004c09b823d002e091411683b106623f4405280f2802f000c000823d0296004c09b822d002a232c0f440158212002a009c001000608b408f801300be00541aa801703d228b44258a6d0ffa436c00c8213001222b427084df168601b42ee804b19a100663598014802f00040818074802b0004009805f045a052c1d8801504ba3e1a00ac04f0027000c000822d047a004c00b84d50a3e00640f480151805006600080130016032403a401783d6004a00ac6b304a1004e0008003047a08b40a583770026212c53681a114960772009c001045a052c1d885cc80170004035400780020efc11e85b5026d001600184ed09de1bea001c1530003000400180050b2e001c0058013024e094c2cf835301020454056810d003210b40d28139027a01f43db40138006002c0a18147066a001c00983530d26209c52780608027002c0018143028e0cd4003800503b2004c7ec80150016001c00281d9059205540ae8013028e000c0a18597032204f45e580a9104e293c50380530dc10056003800b000a0764164815500060332005c0070006002c00b8353002a008400d800b101a0012010c017000e000c1a9800b000239040f585430d26309c001800b0a86001c00b83530d26209c527882914da295400d84e100ae0a4a00dc0030002001c00b8005001602742d086c70236165c00d80f1061e0d4c349882914da209c02c81ea802f002c00280030172008418a80dd0a86005c07140218016001446a83c50006007c0038001004609f401080d507da046c08b80f1013601dc06584b28047002c0018543017201bc00288d5078a007c00380010042125c06a844907da059408d84cf08da1af407180fd107e12640c98702804302c400580030a8602e4002813301c613544d1859d121100562a180148017002c00c8001015a001c0be810d085a04e403e800306a63ecc9538827140e293c4148a5503c200840f58b570049008600080ad000e05f4086842d0272068c0028597033e063200cc001015a001c0be810d085a04e4001809d004206c2005c0b90016001400180b1003201744138a4f0f3e03642cc82a280330014003859713e1002e000800b000e05f40018fb306a64a9c4148827140e293c52a80ad0c3a04e40d7803b03c2008c012400b800e000c00c83150162002c014815512be25cc02884db066a038a014c06f00060c5403f92a701c632d4414882709b60a4c270838914da293c07f898c804f) (ReplayFast.packedGroup 1 0x4003800f000600140048f7502d5002600580010b820004003800f000a047c1268010800b07ac006800300020014004814b01d22df4116400f8012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474025 : (runProg 6 (evenMask 217) (s2474025,get4 s2474025 0) p2474025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h33 h35 h43 h58 h63 h64 h96 h125
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u97 := (R u33 Z1640 33)
  have u34 := (R u35 (R u33 (R u1 Z1644 1) 33) 35)
  have u37 := (R u35 (R u33 (R u1 Z1653 1) 33) 35)
  have u41 := (R u35 (R u33 (R u1 Z1655 1) 33) 35)
  have u49 := (R u35 (R u33 (R u1 Z1656 1) 33) 35)
  have u99 := (R u35 Z1746 35)
  have u36 := (R u43 (R u35 (R u33 Z1748 33) 35) 43)
  have u39 := (R u43 (R u35 (R u33 Z1757 33) 35) 43)
  have u51 := (R u43 (R u35 (R u33 Z1760 33) 35) 43)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474025 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,Z977,Z1837,Z2766⟩,⟨⟨Z437,Z3948,Z437,Z437⟩,(R u7 Z1129 7),Z2223,Z2908⟩,⟨⟨Z607,(R Z4035 u96 96),Z607,Z607⟩,Z1356,Z2361,Z3331⟩,⟨⟨Z772,(R Z4110 u36 36),Z772,Z772⟩,Z1491,(R (R Z2588 u113 113) u122 122),Z3566⟩⟩,⟨⟨⟨Z189,Z3840,Z189,Z189⟩,Z1002,(R u6 Z1925 6),Z2793⟩,⟨⟨Z472,Z3981,Z472,Z472⟩,Z1172,Z2265,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u6 Z650 6),Z4054,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1384,(R u63 (R u43 Z2388 43) 63),Z3385⟩,⟨⟨(R (R Z870 u2 2) u17 17),Z4138,(R (R Z870 u2 2) u17 17),(R (R Z870 u2 2) u17 17)⟩,(R Z1528 u96 96),(R (R Z2668 u36 36) u51 51),Z3613⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3877,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1055 u69 69),Z2025,Z2839⟩,⟨⟨Z530,Z3999,Z530,Z530⟩,(R u57 Z1229 57),(R (R (R Z2302 u37 37) u41 41) u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z691 7),Z4072,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1410,Z2448,Z3441⟩,⟨⟨Z903,Z4158,Z903,Z903⟩,(R u63 Z1550 63),Z2688,Z3716⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3910,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1093 70),(R (R Z2140 u41 41) u58 58),Z2882⟩,⟨⟨Z567,Z4017,Z567,Z567⟩,(R (R Z1319 u89 89) u122 122),Z2339,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z727 71),(R Z4091 u96 96),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1450 u61 61),Z2483,Z3508⟩,⟨Z951,Z1608,(R (R (R Z2725 u37 37) u49 49) u61 61),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,Z981,(R Z1846 u99 99),Z2771⟩,⟨⟨Z448,(R Z3956 u36 36),Z448,Z448⟩,(R u71 Z1144 71),(R u43 Z2229 43),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z613,Z4040,Z613,Z613⟩,(R (R Z1372 u89 89) u123 123),Z2368,Z3339⟩,⟨⟨(R Z791 u96 96),Z4116,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1496,(R (R Z2592 u113 113) u122 122),Z3572⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3859,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1019,(R u70 Z1947 70),Z2802⟩,⟨⟨(R u43 Z484 43),Z3985,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1181,Z2269,(R Z3103 u123 123)⟩,⟨⟨(R u70 Z664 70),Z4058,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1388,(R u43 Z2395 43),Z3412⟩,⟨⟨Z876,Z4143,Z876,Z876⟩,(R Z1533 u96 96),Z2676,Z3617⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3881,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1063 6),Z2043,(R Z2854 u127 127)⟩,⟨⟨Z548,(R Z4003 u51 51),Z548,Z548⟩,Z1277,(R u125 Z2318 125),(R u125 Z3186 125)⟩,⟨⟨(R u7 Z700 7),(R Z4077 u96 96),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1417,(R Z2459 u64 64),Z3467⟩,⟨⟨Z928,Z4163,Z928,Z928⟩,Z1571,Z2692,Z3724⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3918,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1100 70),Z2156,Z2886⟩,⟨⟨Z572,Z4021,Z572,Z572⟩,Z1323,Z2343,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z735,(R (R Z4096 u51 51) u96 96),Z735,Z735⟩,(R Z1454 u61 61),Z2487,Z3514⟩,⟨Z958,(R Z1612 u64 64),Z2753,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3828,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z986,(R Z1850 u99 99),Z2782⟩,⟨⟨Z454,Z3966,Z454,Z454⟩,(R u71 Z1152 71),Z2236,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z628 u69 69),Z4044,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1376,Z2374,Z3372⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4120,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1502,(R (R Z2643 u99 99) u113 113),Z3579⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3863,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,Z1035,Z1952,(R u63 Z2808 63)⟩,⟨⟨Z503,(R Z3989 u96 96),Z503,Z503⟩,Z1196,(R Z2273 u107 107),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u70 Z673 70),Z4063,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1392,Z2412,Z3422⟩,⟨⟨Z884,Z4148,Z884,Z884⟩,(R u63 Z1538 63),Z2680,Z3690⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3885,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1073 6),Z2059,Z2859⟩,⟨⟨Z554,Z4007,Z554,Z554⟩,(R Z1294 u58 58),Z2330,(R u125 Z3193 125)⟩,⟨⟨(R u7 Z706 7),Z4082,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1426 u96 96),Z2466,Z3488⟩,⟨Z935,(R (R Z1584 u96 96) u127 127),Z2696,Z3739⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3928 u51 51),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1113 7),(R Z2165 u105 105),Z2893⟩,⟨⟨Z577,(R Z4026 u51 51),Z577,Z577⟩,Z1334,Z2351,Z3307⟩,⟨⟨Z749,(R Z4100 u96 96),Z749,Z749⟩,Z1482,(R (R Z2563 u49 49) u58 58),Z3524⟩,⟨Z964,Z1733,Z2757,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3832,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z998,(R (R Z1904 u69 69) u97 97),Z2786⟩,⟨⟨Z463,Z3974,Z463,Z463⟩,Z1158,Z2261,Z3095⟩,⟨⟨(R u6 Z642 6),Z4049,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1380,Z2381,Z3378⟩,⟨⟨Z860,(R Z4134 u51 51),Z860,Z860⟩,Z1514,Z2658,Z3596⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3873,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1048,(R u71 Z2000 71),(R (R Z2829 u39 39) u51 51)⟩,⟨⟨(R Z524 u107 107),Z3993,(R Z524 u107 107),(R Z524 u107 107)⟩,(R Z1214 u96 96),(R (R (R Z2297 u37 37) u41 41) u61 61),Z3158⟩,⟨⟨(R u70 Z679 70),Z4068,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1403,Z2436,Z3433⟩,⟨⟨Z894,(R Z4153 u51 51),Z894,Z894⟩,(R u63 Z1543 63),Z2684,Z3710⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3902,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1079,Z2117,Z2869⟩,⟨⟨Z563,Z4011,Z563,Z563⟩,Z1309,Z2334,Z3200⟩,⟨⟨(R u71 Z720 71),Z4086,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1431,Z2474,Z3498⟩,⟨Z945,Z1590,Z2700,Z3749⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3936,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1122 7),(R Z2169 u122 122),Z2900⟩,⟨⟨Z590,Z4030,Z590,Z590⟩,(R Z1347 u59 59),Z2357,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z758,(R Z4106 u36 36),Z758,Z758⟩,Z1486,Z2579,Z3553⟩,⟨Z973,(R Z1743 u97 97),Z2761,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3817,(R u65 Z22 65),(R u65 Z22 65)⟩,Z978,Z1839,Z2767⟩,⟨⟨Z440,Z3950,Z440,Z440⟩,(R u7 Z1130 7),(R u43 Z2224 43),Z2909⟩,⟨⟨Z609,(R Z4036 u36 36),Z609,Z609⟩,Z1365,Z2362,Z3333⟩,⟨⟨Z778,(R Z4111 u36 36),Z778,Z778⟩,Z1492,(R (R Z2589 u113 113) u122 122),Z3568⟩⟩,⟨⟨⟨Z190,Z3841,Z190,Z190⟩,Z1003,(R u70 Z1938 70),Z2794⟩,⟨⟨Z474,Z3982,Z474,Z474⟩,Z1174,Z2266,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u6 Z651 6),Z4055,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1385,(R u43 Z2389 43),Z3386⟩,⟨⟨Z872,Z4140,Z872,Z872⟩,(R Z1529 u96 96),(R (R Z2672 u36 36) u51 51),Z3614⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3878,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1056 u69 69),(R (R Z2033 u36 36) u39 39),Z2844⟩,⟨⟨Z532,Z4000,Z532,Z532⟩,(R (R Z1237 u9 9) u17 17),(R u125 Z2305 125),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4073,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1411,Z2450,Z3443⟩,⟨⟨(R (R (R Z921 u3 3) u17 17) u51 51),Z4159,(R (R (R Z921 u3 3) u17 17) u51 51),(R (R (R Z921 u3 3) u17 17) u51 51)⟩,(R u63 Z1552 63),Z2689,Z3718⟩⟩,⟨⟨⟨Z315,Z3912,Z315,Z315⟩,(R u70 Z1095 70),(R (R (R Z2141 u34 34) u41 41) u58 58),(R Z2883 u64 64)⟩,⟨⟨Z568,Z4018,Z568,Z568⟩,(R (R Z1320 u89 89) u122 122),Z2340,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z729 71),(R Z4093 u96 96),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1451 u61 61),Z2484,Z3509⟩,⟨Z952,(R Z1609 u64 64),(R (R (R Z2726 u37 37) u49 49) u61 61),Z3761⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3825,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z982,(R Z1847 u99 99),Z2776⟩,⟨⟨Z450,Z3958,Z450,Z450⟩,(R u71 Z1146 71),(R u43 Z2230 43),Z3052⟩,⟨⟨Z618,Z4041,Z618,Z618⟩,(R Z1373 u123 123),Z2369,Z3341⟩,⟨⟨(R u65 Z821 65),(R Z4117 u51 51),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1497,Z2627,Z3574⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3860,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R Z1025 u5 5) u17 17),(R u70 Z1949 70),Z2803⟩,⟨⟨(R u43 Z493 43),Z3986,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1184,(R Z2270 u107 107),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u70 Z667 70),Z4059,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1389,(R u63 Z2398 63),Z3413⟩,⟨⟨Z878,Z4144,Z878,Z878⟩,Z1534,Z2677,Z3619⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3882,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1067 6),Z2045,(R Z2856 u127 127)⟩,⟨⟨Z550,(R Z4004 u51 51),Z550,Z550⟩,(R Z1291 u58 58),(R u125 Z2322 125),(R u125 Z3187 125)⟩,⟨⟨(R u7 Z701 7),(R Z4078 u36 36),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1421,(R Z2460 u64 64),Z3469⟩,⟨⟨Z929,Z4165,Z929,Z929⟩,Z1572,Z2693,Z3733⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3922,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1102 70),Z2158,Z2887⟩,⟨⟨Z574,Z4023,Z574,Z574⟩,Z1325,Z2345,Z3301⟩,⟨⟨Z739,(R Z4097 u96 96),Z739,Z739⟩,(R u125 Z1458 125),Z2541,Z3515⟩,⟨Z960,(R Z1613 u64 64),Z2754,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3829,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z988,Z1851,Z2783⟩,⟨⟨Z457,(R Z3968 u51 51),Z457,Z457⟩,(R u71 Z1153 71),Z2239,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z633,Z4045,Z633,Z633⟩,Z1377,Z2377,Z3373⟩,⟨⟨Z845,Z4121,Z845,Z845⟩,Z1506,(R (R (R Z2644 u99 99) u113 113) u123 123),Z3589⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3864,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1037,(R u71 Z1988 71),Z2810⟩,⟨⟨Z506,(R Z3990 u96 96),Z506,Z506⟩,Z1202,(R Z2274 u107 107),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u70 Z674 70),(R Z4064 u96 96),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1393,(R (R Z2433 u107 107) u127 127),Z3425⟩,⟨⟨Z886,Z4149,Z886,Z886⟩,Z1539,Z2681,Z3696⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3886,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1074 6),Z2060,Z2860⟩,⟨⟨Z556,Z4008,Z556,Z556⟩,(R Z1295 u58 58),Z2331,(R u125 Z3194 125)⟩,⟨⟨Z709,Z4083,Z709,Z709⟩,(R Z1427 u96 96),Z2467,Z3489⟩,⟨Z937,(R (R Z1585 u96 96) u127 127),Z2697,Z3741⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3930,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1116 7),(R (R Z2166 u105 105) u122 122),Z2894⟩,⟨⟨Z578,Z4027,Z578,Z578⟩,(R Z1344 u59 59),Z2353,(R (R Z3312 u96 96) u127 127)⟩,⟨⟨Z751,(R Z4102 u36 36),Z751,Z751⟩,Z1483,(R (R Z2564 u34 34) u49 49),Z3531⟩,⟨Z967,Z1736,Z2758,Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z3833,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,Z999,Z1905,Z2790⟩,⟨⟨Z466,Z3976,Z466,Z466⟩,Z1163,Z2262,Z3096⟩,⟨⟨(R u6 Z644 6),(R Z4050 u96 96),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1381,Z2382,Z3380⟩,⟨⟨Z863,Z4135,Z863,Z863⟩,Z1516,Z2660,Z3598⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3874,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1051 u69 69),(R u71 Z2004 71),Z2833⟩,⟨⟨(R Z526 u107 107),Z3994,(R Z526 u107 107),(R Z526 u107 107)⟩,(R Z1215 u96 96),(R (R Z2299 u41 41) u61 61),Z3178⟩,⟨⟨Z682,Z4069,Z682,Z682⟩,Z1404,Z2437,Z3434⟩,⟨⟨Z895,(R Z4154 u51 51),Z895,Z895⟩,(R u63 Z1544 63),Z2685,Z3712⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3904,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1086 70),Z2130,Z2872⟩,⟨⟨Z564,Z4012,Z564,Z564⟩,Z1312,Z2335,(R Z3210 u122 122)⟩,⟨⟨(R u71 Z721 71),Z4087,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1433,Z2475,Z3500⟩,⟨Z947,Z1593,Z2704,Z3756⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3942,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1124 7),(R u43 (R u35 Z2175 35) 43),Z2903⟩,⟨⟨Z596,Z4032,Z596,Z596⟩,(R Z1348 u59 59),Z2358,Z3320⟩,⟨⟨Z760,(R (R Z4107 u36 36) u51 51),Z760,Z760⟩,Z1487,Z2580,Z3560⟩,⟨Z974,(R Z1744 u97 97),Z2762,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3818,(R u65 Z25 65),(R u65 Z25 65)⟩,Z979,Z1840,Z2768⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z3952,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,(R u71 Z1139 71),(R u43 Z2226 43),Z2910⟩,⟨⟨Z610,Z4037,Z610,Z610⟩,(R (R Z1370 u89 89) u123 123),Z2366,Z3335⟩,⟨⟨(R Z786 u96 96),Z4114,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1493,(R Z2590 u113 113),Z3569⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3854,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1004,(R u70 Z1941 70),Z2796⟩,⟨⟨Z480,Z3983,Z480,Z480⟩,Z1176,Z2267,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u6 Z653 6),Z4056,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1386,(R u63 Z2392 63),Z3388⟩,⟨⟨Z873,(R Z4141 u51 51),Z873,Z873⟩,(R Z1530 u96 96),Z2674,Z3615⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3879,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1057,(R (R Z2034 u36 36) u39 39),Z2845⟩,⟨⟨Z538,Z4001,Z538,Z538⟩,Z1269,(R u125 Z2312 125),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u7 Z695 7),Z4074,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1415,(R Z2456 u64 64),Z3445⟩,⟨⟨(R (R (R Z924 u3 3) u17 17) u51 51),Z4160,(R (R (R Z924 u3 3) u17 17) u51 51),(R (R (R Z924 u3 3) u17 17) u51 51)⟩,(R u63 Z1553 63),Z2690,Z3719⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3914 u96 96),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1097 70),(R (R (R Z2142 u34 34) u41 41) u58 58),(R Z2884 u64 64)⟩,⟨⟨Z569,(R Z4019 u96 96),Z569,Z569⟩,(R Z1321 u122 122),Z2341,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z730 71),(R Z4094 u96 96),(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1452 u61 61),Z2485,Z3510⟩,⟨Z955,(R Z1610 u64 64),(R u125 Z2728 125),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3826,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z984,(R Z1848 u99 99),Z2780⟩,⟨⟨Z451,Z3962,Z451,Z451⟩,(R u71 Z1148 71),(R u43 Z2233 43),Z3072⟩,⟨⟨Z619,(R Z4042 u51 51),Z619,Z619⟩,(R (R Z1374 u89 89) u123 123),Z2371,Z3352⟩,⟨⟨(R u65 Z824 65),Z4118,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,(R (R (R Z2641 u99 99) u113 113) u123 123),Z3575⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3861,(R u6 Z262 6),(R u6 Z262 6)⟩,(R (R Z1027 u5 5) u17 17),(R u70 Z1950 70),Z2804⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z3987,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,Z1186,(R Z2271 u107 107),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u70 Z668 70),Z4060,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1390,(R u63 (R u43 Z2401 43) 63),Z3415⟩,⟨⟨Z880,Z4145,Z880,Z880⟩,Z1535,Z2678,Z3620⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),Z3883,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39)⟩,(R u6 Z1069 6),Z2051,(R Z2857 u127 127)⟩,⟨⟨Z552,Z4005,Z552,Z552⟩,(R Z1292 u58 58),(R Z2324 u105 105),(R u125 Z3188 125)⟩,⟨⟨(R u7 Z703 7),Z4079,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1422 u96 96),(R Z2461 u64 64),Z3470⟩,⟨Z931,(R (R Z1582 u96 96) u127 127),Z2694,Z3735⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3924,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1103 70),Z2161,Z2888⟩,⟨⟨Z575,Z4024,Z575,Z575⟩,Z1328,Z2346,Z3302⟩,⟨⟨Z745,(R Z4098 u96 96),Z745,Z745⟩,(R Z1475 u89 89),Z2554,Z3517⟩,⟨Z962,Z1730,Z2755,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z990,(R (R Z1900 u69 69) u97 97),Z2784⟩,⟨⟨Z459,Z3970,Z459,Z459⟩,(R u71 Z1155 71),Z2242,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R u6 Z635 6),Z4046,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1378,Z2379,Z3375⟩,⟨⟨Z856,Z4132,Z856,Z856⟩,Z1512,(R (R (R Z2646 u99 99) u113 113) u123 123),Z3591⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3866,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1041,(R u71 Z1993 71),(R u63 Z2815 63)⟩,⟨⟨Z512,(R Z3991 u36 36),Z512,Z512⟩,(R Z1210 u96 96),Z2276,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u70 Z676 70),(R Z4065 u36 36),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1394,(R (R Z2434 u107 107) u127 127),Z3427⟩,⟨⟨Z889,Z4150,Z889,Z889⟩,Z1540,Z2682,Z3707⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3898,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1076 6),Z2061,Z2862⟩,⟨⟨Z557,Z4009,Z557,Z557⟩,Z1306,Z2332,Z3198⟩,⟨⟨(R u71 Z714 71),(R Z4084 u51 51),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1428,Z2469,Z3491⟩,⟨Z939,Z1588,Z2698,Z3742⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3932,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1118 7),(R (R Z2167 u105 105) u122 122),Z2896⟩,⟨⟨Z579,Z4028,Z579,Z579⟩,(R Z1345 u59 59),Z2354,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨Z752,(R Z4104 u36 36),Z752,Z752⟩,Z1484,(R (R (R Z2565 u34 34) u49 49) u58 58),Z3545⟩,⟨Z970,(R Z1741 u97 97),Z2759,Z3783⟩⟩⟩,⟨⟨⟨⟨Z187,Z3835,Z187,Z187⟩,Z1000,(R u6 Z1920 6),Z2791⟩,⟨⟨Z468,Z3979,Z468,Z468⟩,Z1168,Z2263,Z3097⟩,⟨⟨(R u6 Z647 6),(R Z4051 u36 36),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1382,(R u43 Z2383 43),Z3382⟩,⟨⟨(R (R Z866 u2 2) u17 17),Z4136,(R (R Z866 u2 2) u17 17),(R (R Z866 u2 2) u17 17)⟩,Z1525,Z2662,Z3602⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3875,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1053 u69 69),(R Z2005 u99 99),Z2836⟩,⟨⟨Z527,Z3997,Z527,Z527⟩,(R u57 Z1220 57),(R (R Z2300 u37 37) u61 61),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z686,Z4070,Z686,Z686⟩,Z1405,Z2439,Z3437⟩,⟨⟨Z896,(R Z4155 u51 51),Z896,Z896⟩,(R u63 Z1547 63),Z2686,Z3713⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3906,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1089 70),(R (R (R Z2138 u34 34) u41 41) u58 58),(R Z2880 u64 64)⟩,⟨⟨Z565,Z4015,Z565,Z565⟩,(R (R Z1317 u89 89) u122 122),Z2336,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z723 71),Z4088,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1439,Z2477,Z3501⟩,⟨Z948,Z1599,(R (R (R Z2721 u37 37) u49 49) u61 61),Z3758⟩⟩,⟨⟨⟨Z421,Z3944,Z421,Z421⟩,(R u7 Z1126 7),(R u43 Z2177 43),Z2906⟩,⟨⟨(R (R Z601 u5 5) u9 9),Z4033,(R (R Z601 u5 5) u9 9),(R (R Z601 u5 5) u9 9)⟩,Z1353,Z2359,Z3324⟩,⟨⟨Z761,(R Z4108 u36 36),Z761,Z761⟩,Z1488,Z2583,Z3563⟩,⟨Z975,Z1745,Z2764,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,Z980,Z1841,Z2770⟩,⟨⟨(R (R Z443 u2 2) u9 9),(R Z3954 u96 96),(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,(R u71 Z1142 71),(R u43 Z2227 43),Z2911⟩,⟨⟨Z612,Z4039,Z612,Z612⟩,(R (R Z1371 u89 89) u123 123),Z2367,Z3337⟩,⟨⟨(R Z789 u96 96),Z4115,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1494,(R (R Z2591 u113 113) u122 122),Z3570⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3858,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1013,(R u70 Z1944 70),Z2797⟩,⟨⟨(R u43 Z481 43),Z3984,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1178,Z2268,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u70 Z661 70),(R Z4057 u51 51),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1387,(R u63 (R u43 Z2394 43) 63),Z3390⟩,⟨⟨Z875,Z4142,Z875,Z875⟩,(R Z1531 u96 96),Z2675,Z3616⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3880,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1060 6),Z2042,(R Z2853 u127 127)⟩,⟨⟨Z540,Z4002,Z540,Z540⟩,Z1274,(R u125 Z2316 125),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4075,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1416,(R Z2458 u64 64),Z3446⟩,⟨⟨Z926,Z4162,Z926,Z926⟩,Z1555,Z2691,Z3722⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3916 u36 36),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1099 70),Z2154,(R Z2885 u64 64)⟩,⟨⟨Z570,(R Z4020 u36 36),Z570,Z570⟩,Z1322,Z2342,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u71 Z732 71),(R Z4095 u96 96),(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1453 u61 61),Z2486,Z3512⟩,⟨Z957,(R Z1611 u64 64),(R Z2749 u113 113),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3827,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z985,(R Z1849 u99 99),Z2781⟩,⟨⟨Z453,Z3964,Z453,Z453⟩,(R u71 Z1150 71),Z2235,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z627 u69 69),Z4043,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1375,Z2372,Z3353⟩,⟨⟨(R u65 Z830 65),Z4119,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,(R (R Z2642 u113 113) u123 123),Z3578⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3862,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1031,(R u70 Z1951 70),Z2806⟩,⟨⟨Z501,Z3988,Z501,Z501⟩,Z1187,(R Z2272 u107 107),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u70 Z670 70),Z4061,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1391,Z2410,Z3417⟩,⟨⟨Z882,(R Z4147 u51 51),Z882,Z882⟩,Z1537,Z2679,Z3689⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3884,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1071 6),Z2054,(R Z2858 u127 127)⟩,⟨⟨Z553,Z4006,Z553,Z553⟩,(R Z1293 u58 58),Z2329,(R u125 Z3192 125)⟩,⟨⟨(R u7 Z704 7),Z4081,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1423 u96 96),Z2464,Z3472⟩,⟨Z933,(R (R Z1583 u96 96) u127 127),Z2695,Z3737⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3926,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1105,(R (R Z2164 u105 105) u122 122),Z2890⟩,⟨⟨Z576,Z4025,Z576,Z576⟩,Z1333,Z2348,Z3304⟩,⟨⟨Z746,(R Z4099 u96 96),Z746,Z746⟩,Z1481,(R (R (R Z2562 u34 34) u49 49) u58 58),Z3519⟩,⟨Z963,Z1731,Z2756,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3831,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z992,(R (R Z1901 u69 69) u97 97),Z2785⟩,⟨⟨Z460,Z3972,Z460,Z460⟩,(R u71 Z1156 71),Z2260,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4048,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1379,Z2380,Z3376⟩,⟨⟨Z858,Z4133,Z858,Z858⟩,Z1513,Z2647,Z3593⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3868,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1043,(R u71 Z1994 71),(R u63 Z2821 63)⟩,⟨⟨(R Z522 u107 107),(R Z3992 u36 36),(R Z522 u107 107),(R Z522 u107 107)⟩,(R Z1213 u96 96),Z2280,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R u70 Z677 70),Z4066,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1395,Z2435,Z3432⟩,⟨⟨Z892,Z4151,Z892,Z892⟩,(R u63 Z1541 63),Z2683,Z3708⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3901,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1077 6),Z2063,Z2866⟩,⟨⟨Z560,Z4010,Z560,Z560⟩,Z1307,Z2333,Z3199⟩,⟨⟨(R u71 Z717 71),Z4085,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1430,Z2473,Z3495⟩,⟨Z942,Z1589,Z2699,Z3746⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3934,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1120 7),(R (R Z2168 u105 105) u122 122),Z2899⟩,⟨⟨Z580,Z4029,Z580,Z580⟩,(R Z1346 u59 59),Z2356,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨Z755,(R Z4105 u36 36),Z755,Z755⟩,Z1485,(R (R (R Z2566 u34 34) u49 49) u58 58),Z3550⟩,⟨Z972,(R Z1742 u97 97),Z2760,Z3793⟩⟩⟩,⟨⟨⟨⟨Z188,Z3837,Z188,Z188⟩,Z1001,(R u6 Z1921 6),Z2792⟩,⟨⟨Z469,Z3980,Z469,Z469⟩,Z1170,Z2264,Z3098⟩,⟨⟨(R u6 Z648 6),Z4052,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1383,(R u63 Z2385 63),Z3384⟩,⟨⟨(R (R Z868 u2 2) u17 17),Z4137,(R (R Z868 u2 2) u17 17),(R (R Z868 u2 2) u17 17)⟩,Z1526,Z2665,Z3610⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3876,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1054 u69 69),Z2011,Z2838⟩,⟨⟨Z528,Z3998,Z528,Z528⟩,(R u57 Z1223 57),(R (R (R Z2301 u37 37) u41 41) u61 61),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z688 7),(R Z4071 u51 51),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1409,Z2442,Z3439⟩,⟨⟨Z898,(R Z4156 u51 51),Z898,Z898⟩,(R u63 Z1549 63),Z2687,Z3715⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3908,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1091 70),(R (R Z2139 u34 34) u41 41),(R Z2881 u64 64)⟩,⟨⟨Z566,Z4016,Z566,Z566⟩,(R (R Z1318 u89 89) u122 122),Z2337,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z726 71),(R (R Z4090 u36 36) u96 96),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1440,Z2482,Z3505⟩,⟨Z950,Z1601,(R (R Z2722 u49 49) u61 61),Z3759⟩⟩,⟨⟨⟨Z433,Z3946,Z433,Z433⟩,(R u7 Z1127 7),(R (R u43 (R Z2193 u41 41) 43) u59 59),Z2907⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z4034,(R (R Z602 u5 5) u9 9),(R (R Z602 u5 5) u9 9)⟩,Z1354,Z2360,Z3328⟩,⟨⟨Z769,(R Z4109 u36 36),Z769,Z769⟩,Z1490,Z2586,Z3564⟩,⟨Z976,Z1836,Z2765,Z3806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474025 ok2474025)
