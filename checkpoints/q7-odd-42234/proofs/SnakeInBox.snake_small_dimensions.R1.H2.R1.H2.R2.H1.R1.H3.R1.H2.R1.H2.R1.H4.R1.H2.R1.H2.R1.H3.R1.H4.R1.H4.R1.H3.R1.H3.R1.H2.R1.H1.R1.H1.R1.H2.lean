import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 7986798679) (lf 286739) (lf 286739)) (node (lf 101716705222823) (lf 119859653066816) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933327044768) (lf 123710025195727)) (node (node (lf 1543675923) (lf 141303956250849) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 128107132035269) (lf 486445941139456036)) (node (node (lf 50031738740763) (lf 3342703) (lf 50031738740763) (lf 50031738740763)) (lf 106115288719541) (lf 16040714439) (lf 131407546245291)) (node (node (lf 106113677893785) (lf 123155503644696) (lf 106113677893785) (lf 106113677893785)) (lf 1564735) (lf 6510288921) (lf 131407411994831))) (node (node (node (lf 303109) (lf 8255266907) (lf 303109) (lf 303109)) (node (lf 58827831894059) (lf 16644636744) (lf 58827831894059) (lf 58827831894059)) (lf 5167980613) (lf 8265145767599913156766)) (node (node (lf 1237015) (lf 3211529) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 120410416455883) (lf 128108608413863)) (node (node (lf 2214830101) (lf 15704563818) (lf 2214830101) (lf 2214830101)) (lf 136902151184537) (lf 132505178595529) (lf 13429734148749316948012)) (node (node (lf 29139809902627) (lf 125355600674856) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405495) (lf 1117015867454455960) (lf 62129856716849))) (node (node (node (lf 79790579942186610048679940) (lf 69826975096895) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053944578930204834) (lf 16644784218) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 47834058006599) (lf 123710025212113)) (node (node (lf 100615985504407) (lf 3227927) (lf 100615985504407) (lf 100615985504407)) (lf 1482805) (lf 6241787981) (lf 62129453998121)) (node (node (lf 8117414157133615939732) (lf 14630838362) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 104466222637226) (lf 5839151123) (lf 9298240007368016167116)) (node (node (lf 30239724216359) (lf 128654940913716) (lf 30239724216359) (lf 30239724216359)) (lf 7084410014100092207262) (lf 6510321741) (lf 132507057660081))) (node (node (node (lf 9961593105864873607174) (lf 140203706269886) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8707709976289488486564) (lf 128658296356966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7896134315035445444742) (lf 9445746397715736690848)) (node (node (lf 119307817394327) (lf 3162439) (lf 119307817394327) (lf 119307817394327)) (lf 101717107859607) (lf 1695823) (lf 136905372803273)) (node (node (lf 14966841503) (lf 13422362641) (lf 14966841503) (lf 14966841503)) (lf 139101174472891) (lf 122610110881991) (lf 61030076833839)) (node (node (lf 127005875298467) (lf 16912924726) (lf 127005875298467) (lf 127005875298467)) (lf 106115691389105) (lf 69825498701915) (lf 1007699)))) (node (node (node (node (lf 1204357) (lf 17249018073) (lf 1204357) (lf 1204357)) (node (lf 101716705222821) (lf 128655746220096) (lf 101716705222821) (lf 101716705222821)) (lf 6644342851) (lf 140202833862871)) (node (node (lf 10403111059) (lf 9482770506747171700960) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 128107132035209) (lf 15638241477)) (node (node (lf 120407194837147) (lf 10201636888) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719529) (lf 62128917192783) (lf 130857723322538)) (node (node (lf 7084274890716363292816) (lf 131951596797976) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356211759) (lf 136904298930391) (lf 140203773452495))) (node (node (node (lf 1351813) (lf 17249050845) (lf 1351813) (lf 1351813)) (node (lf 102816082665643) (lf 123159664394326) (lf 102816082665643) (lf 102816082665643)) (lf 112713432342723) (lf 9371950412022486253726)) (node (node (lf 47830836387863) (lf 3244301) (lf 47830836387863) (lf 47830836387863)) (lf 7084346957107568115856) (lf 129207314784459) (lf 1071984270166769830)) (node (node (lf 6241361941) (lf 2064389) (lf 6241361941) (lf 6241361941)) (lf 9150449853405433594008) (lf 132506252353741) (lf 132507057873101)) (node (node (lf 55528894308389) (lf 16644374568) (lf 55528894308389) (lf 55528894308389)) (lf 106115691372719) (lf 121510733373595) (lf 508967238012370992))) (node (node (node (lf 6198790635083801870468) (lf 572024230804963390) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288703013) (lf 126458870415456) (lf 3288703013) (lf 3288703013)) (lf 56630687948871) (lf 141302345490641)) (node (node (lf 118208171532435) (lf 3277089) (lf 118208171532435) (lf 118208171532435)) (lf 270245118056103956) (lf 7315628109) (lf 128108608659625)) (node (node (lf 6375596055) (lf 15436144742) (lf 6375596055) (lf 6375596055)) (lf 104466155389082) (lf 50583441129540) (lf 9298240007367613317292)) (node (node (lf 56628540203047) (lf 139650057355316) (lf 56628540203047) (lf 56628540203047)) (lf 9371810785588483047582) (lf 139103322218715) (lf 141303419117745))) (node (node (node (lf 1433759) (lf 141304359002305) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 139653412798566) (lf 7449485359) (lf 7449485359)) (lf 44535120453701) (lf 6778806339)) (node (node (lf 101715094446217) (lf 3195211) (lf 101715094446217) (lf 101715094446217)) (lf 101167352037526) (lf 6375989323) (lf 9150666052579048063176)) (node (node (lf 53328528793625) (lf 15435874321) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021037) (lf 122060287959190) (lf 69826438291503)) (node (node (lf 8486322024707362447494) (lf 117660227125306) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 141300197744817) (lf 53332690001951) (lf 679987)))) (node (node (node (node (lf 1335431) (lf 16711884985) (lf 1335431) (lf 1335431)) (node (lf 128104984289417) (lf 139650862661696) (lf 128104984289417) (lf 128104984289417)) (lf 13624713411) (lf 122610245099727)) (node (node (lf 29139004497941) (lf 3162371) (lf 29139004497941) (lf 29139004497941)) (lf 91880723694654925561987088) (lf 8560262138234951729288) (lf 1892455)) (node (node (lf 102815008776339) (lf 12885991488) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297257) (lf 62128917192777) (lf 1941613)) (node (node (lf 1335331) (lf 98967321215016) (lf 1335331) (lf 1335331)) (lf 69823350956063) (lf 136903762043033) (lf 8855513644349823500462))) (node (node (node (lf 319495) (lf 16980484317) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 131955757547606) (lf 129205167038635) (lf 129205167038635)) (lf 918844288368394372) (lf 53332690051105)) (node (node (lf 47832446984211) (lf 3162383) (lf 47832446984211) (lf 47832446984211)) (lf 8855301943827363070096) (lf 129207314768067) (lf 62129454243941)) (node (node (lf 12684861595) (lf 11275395112) (lf 12684861595) (lf 12684861595)) (lf 34638710399019) (lf 8855446076609906966672) (lf 130307900350637)) (node (node (lf 125905424130211) (lf 102266661453876) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117023) (lf 122060556427418) (lf 132507192107217))) (node (node (node (lf 630813) (lf 141304358887647) (lf 630813) (lf 630813)) (node (lf 12684992683) (lf 16913268832) (lf 12684992683) (lf 12684992683)) (lf 127007083520195) (lf 123709890896033)) (node (node (lf 7895918115861830975622) (lf 3195179) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638441930775) (lf 15906480331) (lf 136904835915977)) (node (node (lf 10805829783) (lf 2031751) (lf 10805829783) (lf 10805829783)) (lf 35738222026781) (lf 50583441014804) (lf 62129856929839)) (node (node (lf 96218610196643) (lf 117659958689846) (lf 96218610196643) (lf 96218610196643)) (lf 292768064666533936) (lf 139103322218701) (lf 9445818464107209818288))) (node (node (node (lf 139273) (lf 141304358904033) (lf 139273) (lf 139273)) (node (lf 7449600047) (lf 139653681234026) (lf 7449600047) (lf 7449600047)) (lf 3837319128084159954952) (lf 6913024035)) (node (node (lf 6789122479188201341064) (lf 3211601) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558581) (lf 14027448523) (lf 9150666052578913616040)) (node (node (lf 53330676293657) (lf 2064529) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472861) (lf 1777753) (lf 132507192090831)) (node (node (lf 57728185999397) (lf 126456320278586) (lf 57728185999397) (lf 57728185999397)) (lf 106115557105825) (lf 69825364451415) (lf 2039989)))) (node (node (node (node (lf 1597603) (lf 1153058409375531192) (lf 1597603) (lf 1597603)) (node (lf 8560118005452542083208) (lf 125357748158536) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530236715075) (lf 140202699612319)) (node (node (lf 86321931657363) (lf 3227907) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849709) (lf 58829979639883) (lf 4353900032388126785574)) (node (node (lf 837756402579759250) (lf 15033475168) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280873) (lf 114912858317001) (lf 59930565189709)) (node (node (lf 11476967587) (lf 109962437656616) (lf 11476967587) (lf 11476967587)) (lf 69823216672815) (lf 136903761928345) (lf 1974385))) (node (node (node (lf 1368199) (lf 1153060608667254972) (lf 1368199) (lf 1368199)) (node (lf 129205167022243) (lf 123159932829786) (lf 129205167022243) (lf 129205167022243)) (lf 1026932878649892996) (lf 436900847076180000)) (node (node (lf 84023517546408279781031942) (lf 3293455) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3557187603) (lf 1679437) (lf 57731273269289)) (node (node (lf 14832378013) (lf 12886007872) (lf 14832378013) (lf 14832378013)) (lf 4501275802401721630746) (lf 680003) (lf 132507057823949)) (node (node (lf 8412526040113556504708) (lf 119858847760436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551866543) (lf 6510321755) (lf 132507192074417))) (node (node (node (lf 1417373) (lf 140754603065566) (lf 1417373) (lf 1417373)) (node (lf 15906250925) (lf 131956697071716) (lf 15906250925) (lf 15906250925)) (lf 118211393151171) (lf 9445746397716005191888)) (node (node (lf 3246879172297385738248) (lf 3277119) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 4353710855362368126998) (lf 14832738501) (lf 132506789388489)) (node (node (lf 12819095707) (lf 10201735192) (lf 12819095707) (lf 12819095707)) (lf 35738221977629) (lf 4353854988144777773126) (lf 69826572574799)) (node (node (lf 127005338443943) (lf 126456051843126) (lf 127005338443943) (lf 127005338443943)) (lf 292766964886405152) (lf 1135030266232406172) (lf 974947))) (node (node (node (lf 1187977) (lf 141304224751809) (lf 1187977) (lf 1187977)) (node (lf 16040468655) (lf 2064632) (lf 16040468655) (lf 16040468655)) (lf 128107132035271) (lf 59930430971973)) (node (node (lf 7969822190145161576584) (lf 3342687) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558553) (lf 13893198023) (lf 4501501009324950700106)) (node (node (lf 123705863954589) (lf 105563317338136) (lf 123705863954589) (lf 123705863954589)) (lf 9298023808194401697964) (lf 53332287348809) (lf 132507192058031)) (node (node (lf 3837174995301750308872) (lf 16912957498) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 7121298999747529801888) (lf 69825364418639) (lf 138555109966004))))) (node (node (node (node (node (lf 548883) (lf 7986798647) (lf 548883) (lf 548883)) (node (lf 97318121824393) (lf 123158187999296) (lf 97318121824393) (lf 97318121824393)) (lf 9445602263833815416992) (lf 140202833862875)) (node (node (lf 3422740499) (lf 141303956250817) (lf 3422740499) (lf 3422740499)) (lf 16040452263) (lf 128107668906181) (lf 468429893160960036)) (node (node (lf 50031738707987) (lf 3252619) (lf 50031738707987) (lf 50031738707987)) (lf 101717107974313) (lf 16040845519) (lf 130307900137643)) (node (node (lf 123705863938201) (lf 125354526933016) (lf 123705863938201) (lf 123705863938201)) (lf 35738356244535) (lf 5973286937) (lf 131407411994799))) (node (node (node (lf 565253) (lf 8255266875) (lf 565253) (lf 565253)) (node (lf 58827831861283) (lf 16913072200) (lf 58827831861283) (lf 58827831861283)) (lf 6778593349) (lf 9371954918371161194654)) (node (node (lf 30238247673875) (lf 3227913) (lf 30238247673875) (lf 30238247673875)) (lf 132503030833321) (lf 129206509478091) (lf 131407143297191)) (node (node (lf 4093911069) (lf 16107217008) (lf 4093911069) (lf 4093911069)) (lf 136901614182553) (lf 132506252353743) (lf 13429720636300764741676)) (node (node (lf 55528894275619) (lf 126455112319016) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405487) (lf 1794139) (lf 62129722499121))) (node (node (node (lf 79791760533807327459983364) (lf 69826438225983) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053944579064422562) (lf 16913219674) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630151028807) (lf 141302345490653)) (node (node (lf 118208171548823) (lf 3277079) (lf 118208171548823) (lf 118208171548823)) (lf 270246767524986916) (lf 7315529805) (lf 132506789404901)) (node (node (lf 1302559) (lf 15033491552) (lf 1302559) (lf 1302559)) (lf 104466222637210) (lf 6241804309) (lf 9298240007368016167084)) (node (node (lf 56628003282983) (lf 131953475846196) (lf 56628003282983) (lf 56628003282983)) (lf 9371810785588751548590) (lf 6510321693) (lf 141303419314385))) (node (node (node (lf 1302663) (lf 141304359002361) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 131956831289446) (lf 1433647) (lf 1433647)) (lf 8486430125394151096454) (lf 9445746396616225063072)) (node (node (lf 101715094462601) (lf 3227975) (lf 101715094462601) (lf 101715094462601)) (lf 105015642742935) (lf 5436465223) (lf 136905372803241)) (node (node (lf 8191210140627843104918) (lf 14362001425) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665325) (lf 122610110881943) (lf 69826438324303)) (node (node (lf 127005875364007) (lf 139650191573046) (lf 127005875364007) (lf 127005875364007)) (lf 106115691389089) (lf 53332690034719) (lf 1007667)))) (node (node (node (node (lf 1335429) (lf 17249018041) (lf 1335429) (lf 1335429)) (node (lf 128105521160357) (lf 131954281152576) (lf 128105521160357) (lf 128105521160357)) (lf 6644359235) (lf 123710025162911)) (node (node (lf 84672462880915) (lf 9482770506746634698944) (lf 84672462880915) (lf 84672462880915)) (lf 62126769446959) (lf 8560262142083443769540) (lf 128108474179749)) (node (node (lf 102814874558611) (lf 11275378728) (lf 102814874558611) (lf 102814874558611)) (lf 106115288719513) (lf 53331750395977) (lf 1071986469458493610)) (node (node (lf 8264866511433774596240) (lf 16644243480) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356211743) (lf 123709622509721) (lf 140203773452463))) (node (node (node (lf 1613957) (lf 17249050813) (lf 1613957) (lf 1613957)) (node (lf 129204361732267) (lf 125358687682646) (lf 129204361732267) (lf 129204361732267)) (lf 125907571876035) (lf 1843297)) (node (node (lf 47832447000599) (lf 3260685) (lf 47832447000599) (lf 47832447000599)) (lf 8855234388183685070992) (lf 120410416439491) (lf 127558852591782)) (node (node (lf 6241624093) (lf 2064517) (lf 6241624093) (lf 6241624093)) (lf 9150418326558640242840) (lf 132506252353737) (lf 132507057873069)) (node (node (lf 55528894341157) (lf 16912810024) (lf 55528894341157) (lf 55528894341157)) (lf 106115691372703) (lf 122610245001371) (lf 508966138500743216))) (node (node (node (lf 7379382255801213173892) (lf 572024230268092478) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7315267629) (lf 128657893703776) (lf 7315267629) (lf 7315267629)) (lf 98531217785703672605851654) (lf 123710025113761)) (node (node (lf 118209782145171) (lf 3195173) (lf 118209782145171) (lf 118209782145171)) (lf 270246767524872212) (lf 14027432139) (lf 136905372803303)) (node (node (lf 6375858207) (lf 15704580202) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 50583441129492) (lf 1957999)) (node (node (lf 88858040197222780681601030) (lf 102266795671606) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371806279240076607646) (lf 123709890977949) (lf 9445818464107210014928))) (node (node (node (lf 1695903) (lf 141304358969585) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 131957099724906) (lf 4228243499) (lf 4228243499)) (lf 3837319128084159971396) (lf 6778806307)) (node (node (lf 119309428007061) (lf 3293515) (lf 119309428007061) (lf 119309428007061)) (lf 855785096552431766) (lf 6375989319) (lf 9150666052579048063144)) (node (node (lf 53330676293663) (lf 2031633) (lf 53330676293663) (lf 53330676293663)) (lf 139100906021021) (lf 118761685827734) (lf 110621361574202983892762670)) (node (node (lf 8486322024707295297670) (lf 119859250413626) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197744801) (lf 69825498701903) (lf 549504032302579762)))) (node (node (node (node (lf 1597575) (lf 141303956185305) (lf 1597575) (lf 1597575)) (node (lf 6789194545579406164104) (lf 117661166649416) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624729795) (lf 140202699612375)) (node (node (lf 3556974613) (lf 3187075) (lf 3556974613) (lf 3556974613)) (lf 91882494582086001678942224) (lf 8560262142083443769480) (lf 4353927054535982596166)) (node (node (lf 120407194820755) (lf 13422862408) (lf 120407194820755) (lf 120407194820755)) (lf 136901614297241) (lf 101553310987325458780586000) (lf 62129722712165)) (node (node (lf 2617548835) (lf 100066832859176) (lf 2617548835) (lf 2617548835)) (lf 69823216705591) (lf 136904298930377) (lf 9372026984762365821102))) (node (node (node (lf 581639) (lf 16980484285) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 16644751446) (lf 102816082649251) (lf 102816082649251)) (lf 8412634141899923931268) (lf 53332690018337)) (node (node (lf 47832447049751) (lf 3211535) (lf 47832447049751) (lf 47832447049751)) (lf 3691421747) (lf 981897982156300482) (lf 57731273498697)) (node (node (lf 14832345243) (lf 12080701492) (lf 14832345243) (lf 14832345243)) (lf 4501284810151336230954) (lf 8855446076609906933904) (lf 139104127639757)) (node (node (lf 125905692598437) (lf 105565196386356) (lf 125905692598437) (lf 125905692598437)) (lf 105015911309487) (lf 120960977551514) (lf 132507192107185))) (node (node (node (lf 630829) (lf 141304358887615) (lf 630829) (lf 630829)) (node (lf 15906218155) (lf 139653010145376) (lf 15906218155) (lf 15906218155)) (lf 118211393167559) (lf 141302345474209)) (node (node (lf 7896026205551422750854) (lf 3309867) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 31339772698647) (lf 14027432133) (lf 136904835915945)) (node (node (lf 12819112095) (lf 2064391) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 1761367) (lf 69826572574823)) (node (node (lf 100616656707747) (lf 119858981978166) (lf 100616656707747) (lf 100616656707747)) (lf 292768064666533920) (lf 139103322218653) (lf 9445818464106941382832))) (node (node (node (lf 270353) (lf 141304358904001) (lf 270353) (lf 270353)) (node (lf 11879702699) (lf 16644964464) (lf 11879702699) (lf 11879702699)) (lf 128106595147973) (lf 7181459523)) (node (node (lf 7969714099905612644488) (lf 3342673) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772813353) (lf 14027448519) (lf 1925227)) (node (node (lf 87045020344130017658339344) (lf 92369177608216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139100905971885) (lf 6510288983) (lf 132507192090799)) (node (node (lf 3837174995301750325284) (lf 128655343566906) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 141300197728433) (lf 52232909938719) (lf 2072805)))) (node (node (node (node (lf 873787397950718084) (lf 8523833451) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118009301034123400) (lf 126457259802696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5167947843) (lf 140202699579599)) (node (node (lf 702645114753925252) (lf 3326211) (lf 702645114753925252) (lf 702645114753925252)) (lf 106114751783081) (lf 58829979607107) (lf 4353927053985891008550)) (node (node (lf 981871590655615122) (lf 15301640197) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280857) (lf 123709085573325) (lf 59930565189677)) (node (node (lf 11476983971) (lf 117659019165736) (lf 11476983971) (lf 11476983971)) (lf 69823216672799) (lf 1117015867454570696) (lf 62129856946257))) (node (node (node (lf 1630343) (lf 2089087) (lf 1630343) (lf 1630343)) (node (lf 837765199746654370) (lf 125358956118106) (lf 837765199746654370) (lf 837765199746654370)) (lf 1630279) (lf 436900847076114464)) (node (node (lf 87421443301523) (lf 3326223) (lf 87421443301523) (lf 87421443301523)) (lf 3959873587) (lf 5167996997) (lf 62129454227529)) (node (node (lf 12684861589) (lf 13422878792) (lf 12684861589) (lf 12684861589)) (lf 105016045559963) (lf 679955) (lf 132507057823917)) (node (node (lf 8412526040113757855876) (lf 123157382692916) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200551866527) (lf 53332555816989) (lf 141303419363537))) (node (node (node (lf 1679517) (lf 140754603065534) (lf 1679517) (lf 1679517)) (node (lf 12684992677) (lf 16644866148) (lf 12684992677) (lf 12684992677)) (lf 127007486173379) (lf 8302034753247350751392)) (node (node (lf 3246879176145877762056) (lf 3309887) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 4353710854812276670486) (lf 15906480325) (lf 132506789388457)) (node (node (lf 14966579355) (lf 12080783412) (lf 14966579355) (lf 14966579355)) (lf 106115557187765) (lf 4353854988144777773078) (lf 69826572574767)) (node (node (lf 127005875314855) (lf 128655075131446) (lf 127005875314855) (lf 127005875314855)) (lf 106115691421881) (lf 1826911) (lf 974931))) (node (node (node (lf 1319057) (lf 141304224686305) (lf 1319057) (lf 1319057)) (node (lf 11745452199) (lf 17047683198) (lf 11745452199) (lf 11745452199)) (lf 114912455614601) (lf 57731139018789)) (node (node (lf 7969822190145161560200) (lf 3309933) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953542185) (lf 14966972619) (lf 4501501009324950700074)) (node (node (lf 106113677910169) (lf 109961363914776) (lf 106113677910169) (lf 106113677910169)) (lf 9298023808194401697948) (lf 53332287348761) (lf 140203907735759)) (node (node (lf 97318121824421) (lf 139650460008506) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595545776) (lf 69825364418591) (lf 8523800679))))) (node (node (node (node (node (lf 548899) (lf 7986667575) (lf 548899) (lf 548899)) (node (lf 128104984289447) (lf 125357211287616) (lf 128104984289447) (lf 128104984289447)) (lf 1597507) (lf 123710025195679)) (node (node (lf 10134659219) (lf 141303956119745) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 128106595131529) (lf 486444291670442020)) (node (node (lf 10404368998033204142098) (lf 3187075) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107974297) (lf 8781650092566125297862) (lf 131407411765419)) (node (node (lf 123708011454621) (lf 126454038577176) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244511) (lf 53332287234073) (lf 140203773485263))) (node (node (node (lf 1122437) (lf 8255135803) (lf 1122437) (lf 1122437)) (node (lf 10994520702001000833058) (lf 139651399532616) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6778626117) (lf 9371954918371161129118)) (node (node (lf 47830433718291) (lf 3178765) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607917) (lf 120410282221763) (lf 130857454854342)) (node (node (lf 6241394717) (lf 2031621) (lf 6241394717) (lf 6241394717)) (lf 7084382990303170461848) (lf 123709085556937) (lf 132507057873125)) (node (node (lf 29140078370853) (lf 128654135607336) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405471) (lf 122610379350219) (lf 508967238281003088))) (node (node (node (lf 79791760605864921497911300) (lf 572024230805094494) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 139652607492186) (lf 1417261) (lf 1417261)) (lf 56630687899719) (lf 123710025212065)) (node (node (lf 118209782161559) (lf 3277083) (lf 118209782161559) (lf 118209782161559)) (lf 270246767524986900) (lf 6241755205) (lf 136904835916005)) (node (node (lf 2214846487) (lf 15301640199) (lf 2214846487) (lf 2214846487)) (lf 855787295844155546) (lf 5570600981) (lf 8855504637150434525356)) (node (node (lf 56628540153895) (lf 16644472884) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588751548574) (lf 12839366271999406604316) (lf 141303419314353))) (node (node (node (lf 1433735) (lf 141304359002353) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 16644882534) (lf 3288719399) (lf 3288719399)) (lf 8486466157489704943750) (lf 6913040483)) (node (node (lf 119307280507017) (lf 3342663) (lf 119307280507017) (lf 119307280507017)) (lf 104465954168998) (lf 6376005711) (lf 132506789159081)) (node (node (lf 1318945) (lf 14630920282) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 122609976533143) (lf 69826438324271)) (node (node (lf 6715398561535624495238) (lf 105565599039546) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 141300197744825) (lf 53332690001999) (lf 811091)))) (node (node (node (node (lf 1597573) (lf 16712016089) (lf 1597573) (lf 1597573)) (node (lf 101716705222793) (lf 16644571200) (lf 101716705222793) (lf 101716705222793)) (lf 3615931174303144902723) (lf 140202833862863)) (node (node (lf 1220629) (lf 9482770504547611443392) (lf 1220629) (lf 1220629)) (lf 62126769446957) (lf 7969930299079227113608) (lf 15906676901)) (node (node (lf 120407060603027) (lf 12080685108) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184567) (lf 62127843418185) (lf 129758144315562)) (node (node (lf 8265006124671624773776) (lf 16912678936) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823350956087) (lf 136903762043081) (lf 9372026984762366017742))) (node (node (node (lf 73735) (lf 141304224653533) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 126458199326806) (lf 102815948431523) (lf 102815948431523)) (lf 125907840311491) (lf 53332690051161)) (node (node (lf 30238650327059) (lf 3293453) (lf 30238650327059) (lf 30238650327059)) (lf 8855301943827497320592) (lf 129206509461699) (lf 130857387475110)) (node (node (lf 10805813403) (lf 17046741118) (lf 10805813403) (lf 10805813403)) (lf 9150449853405299277976) (lf 8265082710607389065360) (lf 139104127639781)) (node (node (lf 88253503491431971867082756) (lf 139649252048936) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200686117047) (lf 122060556427466) (lf 132507192107241))) (node (node (node (lf 7379454313395251101828) (lf 572022031244836926) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879686315) (lf 131956428636256) (lf 11879686315) (lf 11879686315)) (lf 113812943986883) (lf 123709890961617)) (node (node (lf 118209782210711) (lf 3227943) (lf 118209782210711) (lf 118209782210711)) (lf 846777897163456660) (lf 13758980293) (lf 132506789404873)) (node (node (lf 3468267126628559306774) (lf 16107233392) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 35738222026805) (lf 48384015106068) (lf 62129856929895)) (node (node (lf 88859811084653856798556166) (lf 105565330604086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1581121) (lf 139103053766861) (lf 9445818464107210014896))) (node (node (node (lf 1695919) (lf 141304358969569) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 16644915306) (lf 4228243495) (lf 4228243495)) (lf 3837319124235667931144) (lf 7181492323)) (node (node (lf 101715631349897) (lf 3342667) (lf 101715631349897) (lf 101715631349897)) (lf 104465886920854) (lf 7449731143) (lf 8855486620552901755048)) (node (node (lf 53328528777241) (lf 2031761) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472885) (lf 999917878962077846) (lf 132507192090855)) (node (node (lf 1384489) (lf 123157785346106) (lf 1384489) (lf 1384489)) (lf 106115557171377) (lf 69825498701855) (lf 2072825)))) (node (node (node (node (lf 1335443) (lf 141303956185273) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123428) (lf 119860189937736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 111063963566275) (lf 122610245099679)) (node (node (lf 3557007381) (lf 3195139) (lf 3557007381) (lf 3557007381)) (lf 97318524526761) (lf 8560262142083443753096) (lf 4353927054535982596134)) (node (node (lf 120409073901723) (lf 14362386518) (lf 120409073901723) (lf 120409073901723)) (lf 106115288703129) (lf 101553901283135817486237712) (lf 62129722712141)) (node (node (lf 2886000675) (lf 102265856147496) (lf 2886000675) (lf 2886000675)) (lf 69823216705583) (lf 123709622395033) (lf 9372026984762097385646))) (node (node (node (lf 1122439) (lf 16980353213) (lf 1122439) (lf 1122439)) (node (lf 129204361715875) (lf 16913186902) (lf 129204361715875) (lf 129204361715875)) (lf 1026930679425286276) (lf 53332689952801)) (node (node (lf 84022336846697872777953286) (lf 3244303) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959857203) (lf 1053955576194228418) (lf 57731273498665)) (node (node (lf 10805813397) (lf 12214919222) (lf 10805813397) (lf 10805813397)) (lf 4501284810151336230938) (lf 712787) (lf 139104127639725)) (node (node (lf 6641602578041397330052) (lf 109963242962996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 105015911309471) (lf 122060489179290) (lf 141303419363561))) (node (node (node (lf 9887797121271134814212) (lf 141304358756543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879686309) (lf 126459138850916) (lf 11879686309) (lf 11879686309)) (lf 127007486189767) (lf 123709622460577)) (node (node (lf 1253401) (lf 3211569) (lf 1253401) (lf 1253401)) (lf 34638307581975) (lf 14832771277) (lf 128108608430249)) (node (node (lf 14966595743) (lf 2064519) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 52232775721031) (lf 62129856897103)) (node (node (lf 127004935774371) (lf 123157516910646) (lf 127004935774371) (lf 127004935774371)) (lf 292768064666468384) (lf 1008927827197264028) (lf 9445818463007429755056))) (node (node (node (lf 401425) (lf 141304358772929) (lf 401425) (lf 401425)) (node (lf 11879702695) (lf 16913399920) (lf 11879702695) (lf 11879702695)) (lf 110514274869385) (lf 7181459491)) (node (node (lf 7969822190145161576596) (lf 3342685) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772813337) (lf 14966989007) (lf 61030211084331)) (node (node (lf 87046200935750735069642768) (lf 98966247473176) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100905971869) (lf 5973401673) (lf 140203907735783)) (node (node (lf 3837174991453258285064) (lf 131953878499386) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 141300197728417) (lf 69825364451407) (lf 2072757)))) (node (node (node (node (lf 73733) (lf 8523833435) (lf 73733) (lf 73733)) (node (lf 8560118009301034107016) (lf 128656283091016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530505150531) (lf 140202699579551)) (node (node (lf 810733704834072708) (lf 3350935) (lf 810733704834072708) (lf 810733704834072708)) (lf 132503030849705) (lf 12175256455500821782594) (lf 131407277777095)) (node (node (lf 981886983952629915) (lf 15301910628) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288604825) (lf 132505178595533) (lf 62129722662989)) (node (node (lf 93469629776035) (lf 119858042454056) (lf 93469629776035) (lf 93469629776035)) (lf 96111964126363120197550110) (lf 1008925627905540248) (lf 62129856946225))) (node (node (node (lf 1122313) (lf 69826975227999) (lf 1122313) (lf 1122313)) (node (lf 1053937981860438178) (lf 126458467762266) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47833655337027) (lf 436900846807679008)) (node (node (lf 100615582834835) (lf 3227925) (lf 100615582834835) (lf 100615582834835)) (lf 3959840803) (lf 7315497035) (lf 62129454227497)) (node (node (lf 14832345237) (lf 14362001415) (lf 14832345237) (lf 14832345237)) (lf 103916399583387) (lf 6107619411) (lf 139104396091597)) (node (node (lf 1368103) (lf 125356405981236) (lf 1368103) (lf 1368103)) (lf 140200551833775) (lf 6241869901) (lf 141303419363505))) (node (node (node (lf 1679533) (lf 140754602934462) (lf 1679533) (lf 1679533)) (node (lf 15906218149) (lf 16913301604) (lf 15906218149) (lf 15906218149)) (lf 127008023044291) (lf 9445746397716005191840)) (node (node (lf 88520954929301) (lf 3350935) (lf 88520954929301) (lf 88520954929301)) (lf 105015777091751) (lf 15906611405) (lf 136904835899561)) (node (node (lf 12819095703) (lf 12215001142) (lf 12819095703) (lf 12819095703)) (lf 106115557187757) (lf 4353827965996922093590) (lf 69826438324327)) (node (node (lf 100617059360931) (lf 131953610063926) (lf 100617059360931) (lf 100617059360931)) (lf 106115691421873) (lf 53332690034775) (lf 974899))) (node (node (node (lf 1450129) (lf 141304224686273) (lf 1450129) (lf 1450129)) (node (lf 12819226795) (lf 17047715966) (lf 12819226795) (lf 12819226795)) (lf 128107668906183) (lf 59930162274341)) (node (node (lf 1269787) (lf 3342701) (lf 1269787) (lf 1269787)) (lf 35737953542169) (lf 16040714443) (lf 4501501008774590709802)) (node (node (lf 123705863954585) (lf 117657945423896) (lf 123705863954585) (lf 123705863954585)) (lf 9298010295745849426076) (lf 48934106505241) (lf 140203907735727)) (node (node (lf 101716168335525) (lf 109964048269376) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595545760) (lf 105784551419033653416149022) (lf 8523800663))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17249018089) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128105521160359) (lf 126456722931776) (lf 128105521160359) (lf 128105521160359)) (lf 5033730115) (lf 123710025162959)) (node (node (lf 10403094675) (lf 141303419248833) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715651750) (lf 128107668971721) (lf 486445941139210276)) (node (node (lf 102815008792731) (lf 3219847) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297269) (lf 1712209) (lf 130857723322570)) (node (node (lf 123708011454617) (lf 128653061865496) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956091) (lf 123709622509769) (lf 140203773485231))) (node (node (node (lf 1220741) (lf 17249050861) (lf 1220741) (lf 1220741)) (node (lf 10994736874783114616866) (lf 119861129461846) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97926681079912863791333380) (lf 9371954918370892693662)) (node (node (lf 30238650343447) (lf 3195149) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607913) (lf 129206375243971) (lf 130857454854310)) (node (node (lf 4093878293) (lf 2031749) (lf 4093878293) (lf 4093878293)) (lf 9150449853405433594024) (lf 132505178579145) (lf 139104396091627)) (node (node (lf 55528357437477) (lf 131952670539816) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117051) (lf 122610379350171) (lf 508967238281003056))) (node (node (node (lf 110512261243017) (lf 572024230805094462) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094009387) (lf 125359358771296) (lf 4094009387) (lf 4094009387)) (lf 56630687883331) (lf 123710025179345)) (node (node (lf 100615985488019) (lf 3178785) (lf 100615985488019) (lf 100615985488019)) (lf 252230719546621972) (lf 7315497029) (lf 128108608659657)) (node (node (lf 4228112407) (lf 15301927012) (lf 4228112407) (lf 4228112407)) (lf 103366643761306) (lf 6241689621) (lf 9298226494919463764140)) (node (node (lf 56628540137507) (lf 16912908340) (lf 56628540137507) (lf 56628540137507)) (lf 9371810785588751483038) (lf 123709890977997) (lf 132506789224625))) (node (node (node (lf 1695879) (lf 141304359002337) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 16913317990) (lf 4228259887) (lf 4228259887)) (lf 1646665) (lf 7181475939)) (node (node (lf 119309428007063) (lf 3162443) (lf 119309428007063) (lf 119309428007063)) (lf 104465954168982) (lf 7449747535) (lf 136904835670185)) (node (node (lf 35736342749209) (lf 15033573472) (lf 35736342749209) (lf 35736342749209)) (lf 139100906021045) (lf 122060287959238) (lf 69826438291535)) (node (node (lf 8486285992611741450374) (lf 109963645616186) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691323553) (lf 69825498701911) (lf 811059)))) (node (node (node (node (lf 1204359) (lf 16712016057) (lf 1204359) (lf 1204359)) (node (lf 128105521225897) (lf 16913006656) (lf 128105521225897) (lf 128105521225897)) (lf 13356277955) (lf 140202833862815)) (node (node (lf 3556941843) (lf 9482761497348356702400) (lf 3556941843) (lf 3556941843)) (lf 62126769446953) (lf 8560226109437932765320) (lf 1062977070777794724)) (node (node (lf 120409073885339) (lf 12214902838) (lf 120409073885339) (lf 120409073885339)) (lf 101717107875993) (lf 62128917192781) (lf 130857655943338)) (node (node (lf 8265006124671624741008) (lf 139648178307096) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823350956079) (lf 119311441666201) (lf 9372026984762366017710))) (node (node (node (lf 188423) (lf 141304224653501) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 128657222615126) (lf 129204227498147) (lf 129204227498147)) (lf 125907840344261) (lf 53332690051153)) (node (node (lf 47830836371475) (lf 3326221) (lf 47830836371475) (lf 47830836371475)) (lf 8855301943827497287824) (lf 129207314800843) (lf 1908841)) (node (node (lf 10537361557) (lf 10201653272) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 8855378520966094717072) (lf 130307900350669)) (node (node (lf 95119098552483) (lf 100067638165556) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117039) (lf 999920078253801626) (lf 141303419363565))) (node (node (node (lf 630789) (lf 4686022498755334094910) (lf 630789) (lf 630789)) (node (lf 11611234469) (lf 16644833376) (lf 11611234469) (lf 11611234469)) (lf 118210990497987) (lf 123709890961569)) (node (node (lf 6715326495144419672198) (lf 3309863) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1499191) (lf 14832738507) (lf 132506789404841)) (node (node (lf 10805829787) (lf 2031623) (lf 10805829787) (lf 10805829787)) (lf 35738222026797) (lf 50583038361620) (lf 69826572574827)) (node (node (lf 88859811120685952352403462) (lf 109963377180726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356162593) (lf 139103053766813) (lf 8892402629997261095088))) (node (node (node (lf 927837191354318982) (lf 141304358969537) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468967) (lf 16913350762) (lf 7449468967) (lf 7449468967)) (lf 3837319128084159971336) (lf 6913024067)) (node (node (lf 119309428072601) (lf 3178833) (lf 119309428072601) (lf 119309428072601)) (lf 1515577) (lf 7449862223) (lf 9150634525732254580904)) (node (node (lf 53330676293661) (lf 2064401) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472877) (lf 122060220711062) (lf 140203907735787)) (node (node (lf 31338833158153) (lf 125356808634426) (lf 31338833158153) (lf 31338833158153)) (lf 106115557171361) (lf 52232909938767) (lf 2040037)))) (node (node (node (node (lf 1597587) (lf 141303956054201) (lf 1597587) (lf 1597587)) (node (lf 8560081976655523119240) (lf 123158724870216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1613893) (lf 140202699612367)) (node (node (lf 83417800140907063963435012) (lf 3219847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751783085) (lf 1663051) (lf 4058752127208773959718)) (node (node (lf 120409073868947) (lf 14630821978) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184565) (lf 101553901350691461298487312) (lf 62129722712109)) (node (node (lf 11208532131) (lf 105564391079976) (lf 11208532131) (lf 11208532131)) (lf 69823216705567) (lf 136904298930329) (lf 9372022478413690945710))) (node (node (node (lf 1237127) (lf 139104127525053) (lf 1237127) (lf 1237127)) (node (lf 129205167055019) (lf 139652339056726) (lf 129205167055019) (lf 129205167055019)) (lf 1026932878448541828) (lf 436900847076180048)) (node (node (lf 84023517438318590189256710) (lf 3260687) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3557187619) (lf 1053962173263995074) (lf 62129454243913)) (node (node (lf 12684894365) (lf 12482723847) (lf 12684894365) (lf 12684894365)) (lf 4501284810151336165402) (lf 745555) (lf 139104396091621)) (node (node (lf 8412526037914533249156) (lf 117659824472116) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200551866551) (lf 1810525) (lf 132507192074449))) (node (node (node (lf 1417361) (lf 140203773386943) (lf 1417361) (lf 1417361)) (node (lf 12685025453) (lf 128658162139236) (lf 12685025453) (lf 12685025453)) (lf 127008023060679) (lf 141302345441441)) (node (node (lf 3246879176145877778452) (lf 3309873) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 4353710855362368127014) (lf 15906513101) (lf 136905372803301)) (node (node (lf 10671579287) (lf 17046757502) (lf 10671579287) (lf 10671579287)) (lf 35738221977645) (lf 52232775720983) (lf 62129856897071)) (node (node (lf 100617059377319) (lf 125356540198966) (lf 100617059377319) (lf 100617059377319)) (lf 292768064398032928) (lf 1135028616763637916) (lf 1007735))) (node (node (node (lf 663569) (lf 141304224751857) (lf 663569) (lf 663569)) (node (lf 12819243183) (lf 139654083887216) (lf 12819243183) (lf 12819243183)) (lf 119311039013063) (lf 1876069)) (node (node (lf 7969822186296669536392) (lf 3318163) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558569) (lf 16040730831) (lf 59930565173291)) (node (node (lf 88521357631641) (lf 102264782405656) (lf 88521357631641) (lf 88521357631641)) (lf 7084401006900703232156) (lf 5973401625) (lf 132507192058063)) (node (node (lf 3837174995301750325256) (lf 16644522042) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197630113) (lf 69825364451359) (lf 1876149)))) (node (node (node (node (lf 172037) (lf 8523833403) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 131954818023496) (lf 1400875) (lf 1400875)) (lf 6778560579) (lf 9371954918371161194702)) (node (node (lf 810733705035423876) (lf 3178761) (lf 810733705035423876) (lf 810733705035423876)) (lf 132504104607919) (lf 12175328519692063703115) (lf 131407277777063)) (node (node (lf 1286173) (lf 15436128358) (lf 1286173) (lf 1286173)) (lf 136902151184553) (lf 123709085573321) (lf 62129722662957)) (node (node (lf 1351717) (lf 123156577386536) (lf 1351717) (lf 1351717)) (lf 96114251522628260181950494) (lf 1117012018962432152) (lf 62129856913457))) (node (node (node (lf 40134926082057) (lf 69826975227967) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944579064430763) (lf 128657491050586) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56629748359235) (lf 436899747296051232)) (node (node (lf 118207768879251) (lf 3162391) (lf 118207768879251) (lf 118207768879251)) (lf 3959840787) (lf 5436448837) (lf 57731139051561)) (node (node (lf 14832607389) (lf 14362402902) (lf 14832607389) (lf 14832607389)) (lf 105015911211163) (lf 5839151171) (lf 139104396091565)) (node (node (lf 56627600613411) (lf 126455917625396) (lf 56627600613411) (lf 56627600613411)) (lf 140200551833759) (lf 6241869853) (lf 141303419347177))) (node (node (node (lf 918828892453732484) (lf 1153061708313116862) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906349229) (lf 139653278580836) (lf 15906349229) (lf 15906349229)) (lf 127008023109831) (lf 9445746397716005126304)) (node (node (lf 101715631349911) (lf 3178821) (lf 101715631349911) (lf 101715631349911)) (lf 105015777091735) (lf 8707854109071898132676) (lf 128108474212521)) (node (node (lf 14966579351) (lf 12482723857) (lf 14966579351) (lf 14966579351)) (lf 106115557187741) (lf 4353854988144777674774) (lf 61030076833871)) (node (node (lf 127005338427555) (lf 16644489270) (lf 127005338427555) (lf 127005338427555)) (lf 106115691421857) (lf 53332690034767) (lf 1007715))) (node (node (node (lf 1712273) (lf 141304224555201) (lf 1712273) (lf 1712273)) (lf 16040452267) (lf 119310502125705) (lf 486445941139456068)) (node (node (lf 50031738724379) (lf 3285391) (lf 50031738724379) (lf 50031738724379)) (lf 31339638497305) (lf 14966972615) (lf 131407546245323)) (node (node (lf 123708011454623) (lf 119856968712216) (lf 123708011454623) (lf 123708011454623)) (lf 9298023808193998979228) (lf 6510288969) (lf 140203773485287)) (node (node (lf 128104447402149) (lf 117660629778496) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595480224) (lf 123710025195735) (lf 8523800631))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3216400855899070acc5664c81851e1eaa63fc6b10cfd304629a8573182131f62bc8c1298f7179c3a7881b0ffa211263cc74d0df131de40f8a9c98eb14442bf842308d531ce0d48afe986b199435a8c3498e3005c0448be898df206c4234c6d802e1174067856e98d71dfc42c4c69863a0fe2633c08906852c4e4328b1296b71ac43fd8b5a984f15e46134c6583aa1a9a62ec81d18b9318e2228c618a2211aa62fc87b0cc131762f0884498b70e1c4234c5985f20b6262bc2b505893156333868098a70b6456b82d6916b22d40304c518702213a627c53d0ab531363ae884498970e4c4244c4990d22e4a623c53d0bba156a622c017022e2fa2621c19f0d0131063ca8706987f1d3461ec66d0d2530ee15982c2987310ec5ff4c3783522bea61ac1a90d052ff640d8bfc98672d1c2464c3190362112617c7110cfd30b62c081710c7130ae04982c6985315fc613c5110c6d3096049858308461542611c2b30fd530860d482c2983f0a3c1e84c1d88461a1a60dc1a90d0d306633287ea982f031418580f8982b031407c4bc990022f22609c5351809304620b8548981f200429a8bc8981b06a41634c0b8aea2fd2564c80515912f2e2b98bca981315dc5e54c07851e1e9a602c4230a91300e3a587ce980314d42a44bff8e961a4a5fec74f10892fee33387130d012fe63a5885897ef0c441744bf58a6a152a5f9c2bb17e314d43f54bef83c21ab25f6c1e10d552da60b88b6897d712d42d64be9896a16d25f3c4b50b652f963ae869297c71d7434a4be18602100a5efc38305b12f7629c853b15592a264118a88912b241c44a4bdb82de22ce459806097b314443d246fd85660b6225ec6fd0df612f424e4bd782d60e2c1eb409181220b125eac1710c792f4e1a683d297a31fb44b64bcf83b60bb2452c8a500a92f360ed8bb4979714d4449c0930a9522464498890979311142ac4bc781260b125e2c4230cfd2f0e1c3884a97831f745dfc09303520bfc16348e7920a239a1bdc411099a10da1bcc37b00b20de25dec6650cce29943b68a6c97770c245dcc1db04352c3e1b88b0e976f1de40ef86a6976b0c241724bb388ae28825d8c1850ba619725d7c85910ba0ec45754b7d88be2df25d6c4dd00be174c3a34bab89b210c25d4c45d17521a942b787790eee03340374ba98032117435286ab0ef207925d3ca470b1228aa5d2c4d9086d2e7e5cf8ba513321af450c4ba58d821aec4d04ba38ef21f4a5cfcb9f14b12e8617f803f01b52e7e50f86bf134d2e765cd8a1b0d7e268a5cdc6b30d6a26625ccc56908ee15ba5cbc15102ba0ffa55ec5cf15792e5627e84f10fa5217e1d7877d10bd2e4e1d6885c97230c740c380f8971f16543304b8d88aa1a925c5c1bd03e92e2615383fa970f207446c4b858faa09e43e54b8383a60ba25c0c81f10912dfe30384530ad92df63bb86a496f71d2c4224b79837a1ab25bbc43b0d592dd60de82d696e70e4c5a84b71871a211a5b7c38d05ad2db63b78ae891b31ffc1c68848873b01841ce88b711fe23625b5c38710912c8e222869291f32c8c49244e789ca139a45dc8f9113b018444e88ba96d3144431e4b678fd215325b0c7fb16c12d9608b83488e731ce402f4b6384fe0d025b0c76710892d7e3a9884496bb1cf43ea4b3d8e7a2cf25adc75316b319943494b578cca1a625aac3a105cd2d4e0ed86a696a3179c3fe8848969f186c5a6c78910b12d2e22b86a496930a040374b4788761a4a5a2c60910b9139e27388449687176c4224b418b0e15a259fc5ff0ad12cf639f805e9677115c2b64b3985760b5a59bc5db10912cd60b083c896672124277884696630d841a14b2f8eb22112596c2a708012cae1b38342965317c44244b278046007c29a854c964b184425785b496471fb44944b218eea216a58fc1db05d12c762ed856896370c041734b198c2a15ba58bc4b10b692c5618f82a704352c4e3ba88589623176c4274b0f86de017a586c6130add2c2e2218692919b240c4664b09889215642778692960f10ec2ac4b0588ae1aaa581c021003a07e2471c90311c517be400853d0bde11242ac4b018a6e153257fc2b305e60b1a57ec4230d052bee332868095f3208457bc5370fd52bae2808aea95eb1e2c280806e95e708e43874af18cce1c4c37d4aef83aa1b4c3554aed8eda1c3a575c28500dd2ba6435885895cf199c37e4ae589a216ca571c6b10fbe1f5c570c1c50d292b7e114834495bb1dec56dc86510b12b66389867e95af02cc0588ad5838e0724546ca8d000d2b4e19f85b495a3045c2d84acf874a0d0a566c0ab05b12b2e0e282d6959302ac2ad4ac789ba1c1a562c82910b12a6654c8a509587215c1a14ac190ca1dbc42d4abf8aea1522555c00703562aaa55ec5cd00bd2aee1dc834895730dac5514ab78e121c3c12f84d100bd2ad6140819c95671fb452848b39166229e02a8897912e229a558c74d0d2922464488006955f12c43864aad800e2aae02a8891120a2292554c86310b12a9e1298340954b218c42d4aa38e6a1ccc02f4aa1895e2a7e30b85ac953b1ffc1c988469537115c2b34a998fda293a54bc423142d2a56400869295271134548c4ab08292a3e414885c951b018444a890711652a2e459806095130aec3f54a8788221c1a542c0c50ad52a0e0ed86aa9503296c53286b114e529fe5198573149d) (ReplayFast.packedGroup 6 0xec01b856a939b13d429749578cda1fec5f14955870e0e4c4e6495190922504668494d9282252e4ee8bfd13b525260ad8118928f279446c89ca9287199c33f49418ffe312a49fc5030f2a188e03486268c3f188c035861e9277019c031862692731ed43df8706926b057c06840798d7a296a025c0790095015e00a827b0476015c007493381960b9a498c2ab04b224be1268708925b016c08c4923807600e435649218e0e245c3a449138332244a48fc2b5123b0bec61049198962105248bc70704a61c3a48ac8031221244e12781b492230aec1c182f71595243e2ba8c0e8037248c00d490d922a24ea485c911127124264878934920f24ac4994905923224c2481c927125d23fe496890691ef248448248eb9226240a474c90d11fd237648488f691a3247c4754533923a23a203ec90b11b901be48b88d0806b0e845984025804a00d2014c0290a650136139807c809700940264049804a0122022c02500950076038801c808301c4020402d80e2011200ec02d003901060168040808b00b40224013802601ba008c01100dd003e007806e8037253400d493b927e006a49cc939003524d649a801a9267255400d49319286006a497c9510035241e4ab801a920b252c00d49039276006a47fc933003523de497801a91d7252400d48e9928e006a46ec931003523464a0801a80cb019400d406380c6006a01dc03b003500e601c801a806b00d400d406780ce006a01bc0370035015646e8054800f2374003406191ee0182465c8f711d522ae47f88aa913723fc44d489992062262460c903118122f648188bc9147240c45148bf920e23a245cc90711a122de48388ca915f241445f406191720182455c8b700c101564578054915322a402a489b91560152003c89b000d226644c800698a7200c6294cf78cce2be2678c6b3195d2ea60098ba8961320045844ad7805e2b5a56ac03115a9330601d8cc098db004c6364baf80762eba66cc7ff1a0d33263ff8cc8998b20146624bc3903e2f0a5b9c81f16e532fe1918cfa99631ac466c4c37807632fa5d8c32319e12eae1858cb6974b1ad461b485f90e6217a57ac87f1761144e01d8af4816f00bc05b429380ea0a4a0b9c07302e505d60398174835b00840d640b9805e02e205ac02f0169073601881cc839700c40e541cf8062073a225c0330895109e0118426808701dc289401d803a010a020c01d0081145e03b85168a2b01dc28a4045803a011204bc01f012d14ce1278cf680fb01f46a0407f80fe32c2015c02b175514c60158ba48a5f01fc299446580761192230c03b08c1118e01d8462886b00ac21a404d806a0132296c07f0a590ac603f8530813701fc2974027804e026a04ec02701390aae03e82aa855301f415442af80fa0aba0c4c07d056101ee03d8188831f01ec0c74049806a0122025c0350095062e03d818a95d700ec57540cf806e033a068c03701a107a601c81e883cb00e40f240d3806e034a218c02b0861027e013809e855b01f415641bb805206ea0c6c07b031907ae01c81ea83cf00e40f34437805610da219c02b086510e60158438837300a40dc41b7805206da0dac0290369338e03d8ce299f3009c67c4c8f899a323a1bdc02b06f5350e2c485669a8309341564d3f82e20bf41e94d3d827e176469dc05d06fd34e602380f89a6f12bc2d64d358702211a699c45f0d5934c632f8659030e167a697c4450be214f46424d2d8302100a695c50309ea1f4a694c7cd09ee1f52693c4af0f021c1a692c4af0a09348e22b856e9a43161c2b34d1f808e03ea68ec5f11089346e38185b29a3304b41fe4d1782b60d0a68ac5290cbd344e394872b00bd344611883409a1f117c28248b191620182686c253047930f62228c3c9a17059431f4d0984e209bc16b4d07873634162f68848915b015447b88ac9a0717c4680c53d0ab1195632a87d499ff1f3426b87d291ab05542004897830a0ffa44ac895000d0a461488055112e235267ec237068133ee3738599103133e6043812f013933de0cc81b899eb011c0784cf383360d02678c0470b3203e2677c77f10c133b63a586a4838f200c0e386710d2933ae373858d103133a611c834099cf113c2b54ce58c262182671c14f025a062a670c17f022a058a66fc12d06853376373881899b7221c29587d28e870d241a08131156d1cee03088b1113d1ce639d87388e831d0402e874291c324144704cd98cca1fec3a9869499af076c1724cd58d7a301a669c2bb07260cd254eca9d108e33461c389cc999f333c3ff8805146d333e4e887fd13c5333653487fd1459332e0f082ec878b016c02c874487870f1403483c299930e6c663c5fb10913316055857d0ab9330e4cf8a4d14a627b4147838707a1330623084f30a021f3a65fc3b515d532f613f823c997717442e9805e86ef016c02e8376997315cc6004cb7875603041734cb5900632ce33687ea9963135c2964caf8cca2f12656c66d0d2932ae1c182d6969300e45a44ca98efa0ee442d4ca7853a1df43e94ca593ce27b44f58ca38afe14dc6024ca185e6308264fc2b50566272a64ec95100dd326e0ae856e993314f43f54c978cca199c5304a89900a2a2264ac1a90d0122c648288b099270ad43f54c91888a1acc3494c8f882212d2646c5dd1909322e03080b5116e23fc4614c89856a0b0a643c3b705d9)) (q (ReplayFast.packedGroup 6 0x6a4470c7ef14b9151653c8321103e25c415a854511c236fc51a85911b7637064f08b1d85b221240508b1c9b7f207c5a84dbb864216446dd881891c30e041c988e113c228d417385e70ae636f6050855a8a8b29e43f78a5d06420ad43f28535146a164440c86af0a8936ee5d580c50ad215ac17382e90c221a841d4801103cd23861c0839303ee2782285c0070a16207c470450b8a1623826dcc34d1a7d36de48f8a5e9b6b14d451b4db394220e0c4f1450b8fda142c4d44dab818a36c26d4c5e71b2d142e28582ef0fda0bcc17f8da913be262c6d381a91b5621226d8c58f08ae15aa6d5cda70bb6179c51980c50ade15a421d85710b1e36ac5104dad83c2117c6c74dab8d7e108c6d7862f08d536a64c589df070235a46ba82e7014203146c4cd97146535d60fb8a7e9ad3179c0fb8a328a171fb46d589a90a160e041cb8393072a277c4b689271b5235d4422874b1ad22d843ac876314ca29cc53687270e0e12a458788390b9e2af46c482a5013e0c2c1fd4d699b5235d4422896b129e22c44ef8da712d624946ca8d9d1b5a35a44528a33084a32e26bac9df0bce28cc6b4c2b5058e024c6ba450b9b520ad4285857114fe15cc2bf85811442262c42488470bb617b42f58569018a277c6b48afe8a1736a4424884716a2176c2f585ed0a1535a6519896b129e023c049898b1ad2163c6b089de9b5f108c35f85490fca2bf2285ca331b4e25ac4a78925056a36546ce82c7011e024c4c58d6913be03142b4856f0b1e10ec51084230d7e11ac28588a7151609a413781f29b5b16dc4b5894f124a36746448d7706962a2c41c87650eb629b43938a729b571fb46d58a0c883714e420d85489b570d3464487ed135236a60d48da78fe6296a6d2c2b5058a023c4a7896b1ad30b646848d69016d368e27386369b4315fc6024d9f94b21d3c52b4d9d86a606946444d9b8a7219cc3f54d99845e1c226cbc5350ab5365615a83551b2702541624d9182aa0ffa6c7c013001e00e26c6c03f08e1362e38e850f0f4936264188abd0e0e1c242d484af09620934115822f1246003c5cb808a9b0f29cc0d4807917f5361627d8c8e800f001c559c9c70fda2712003c0071566293a6c1c76d0d492ace5598007800e360653e88e18fda29ea003c8e1000d35de2e185c1114d23864708d77148629e42f0884912820e041c38d7313c2283c4c6830d03ed35de6bb85e11af135fe3a98c769afb0ad46bdc2ff185535de6bb8d798fda29026bbc8e110920e1c1c0832f0fda33ec5068d731aeb29244c54d738b7235c629b88929adf14e429d88909acb1afc57e45458d06151416348fd818a03d2449c58111251c86390805511f9358606285689ab705cc31f4ca5838606fc5464a53935224dc5394a49861607de06282e6839f07e40fb8193039d29160e28956800f001c51cc7f30fde29e24ddc5070c6d259629a8558928b15cc2ba8a16926f0a3c17d83d092370e4c16c48df8a02118238bc6c50d49187e38b88a6800f187c197800688d30e5c1ca88b2884f040c556440b80ee01cc31e41458cce1faa003c1450702237c003806f93f21fb44fb4007800e01bc5208a4f0bba28ca037cd63156617746af4007800e2094411899d148628fc5208aa9050a1dfc3c28a3d00de0ec41df8a01122a274a037c9650026003c008806e800f102c52d8a7f1466293c4e280071481102e6b28937148e26f45158a3b0a6a0ad42ac87eb0b7218dc4a2891b0816138c2a58549011e11a425f8426926f358c6af8937000e24f249bc53514a226ec55482b50fd619943338a4891bf254449b88e111be257e4248a7a926f25444fd8a391091237e470895111be212451b48df91c2237c4248a4491bf237c4248a5e91bf358446f88491391237e424800714a505166ad885d12a2237c4fd89ef13d227b42b987fd13d614dc51c85b912be24dc2ac855b0c6e18e4424884509c60514138889d11ca23cc65285491ade119c21287530a2935be4f5853713da16e4652854908ce107c22548df91be358c3fe8d6d8fda29f246fc8e111be24f63f689c691c3207c4128a4491bf24f43f68a5c884f109c46f88e1112219c42254d6b872a322a6b4c8c1116924f66af893d1acf1fb44d5493d927a35966b08d638fda28d26b0c573156524f64a8893d1566001e29b85b90ab218dc47c84e30a6e355c33586690cca00cc2a48bf50846023c0034d578a6e324a003c44b000e239249ec1a9146e258c49e8a29123e16e44ff8941109227441cb8395061a355a6afc7ed148535762e084250a91356e42e8d5a949329243bf8a4a9ab729fc4a88a7b1472293c4d48a5b148228cc4e289f7123e283415a81a912d6253c67d8d5b05de0c2c615898a9ab71ff448f85b9035221241cb83951aaf355c17f8d598a6e16e431b863909ce22ac46481730242152a6abc63902ca0ff41a58c88923f0d3448f4a39903e20744f5495192a2355c51c85f11451355e2f085e7144d25465298a370bba29124a3c951128d3556115870a9aa7186c30e80129aa313d427f84929a9f265c35e8a0a9a9b08e43a14d4b924a293c4a7896b14e6262c31c863702da05a46a4c50f0a1222ca6a3c15b023535160aa818a9a8309fc141819c9a0f077c3564cfb93be27dc4a08a7a99a308e468987089897344c3834be380da13ec387891704752cc636686a49597) (q (ReplayFast.packedGroup 6 0xbcc4c58c1713bd33ee025881f056a001c1978cfb182e37ca6e0ca210aea14d440f88450e961d4c5328b071b81305e0c3858b182d36366f48d8d14f137a666182b5000e37a42ed8a7314f237d451985870fe6296c2b3843b08ae2d6c5324def95ea17246f88def0b612f963368be49beb176c2f88a410b92369c0d48df50b2a37ca6fac1a90cba061c6f9cd7b131537be0bf811901122cfa017c033005e15726f4ccc314e629e440f8007065e37a44c581871bdd37c62e485ff0cb937be4b68927109221145fe8cfb07021d2c536830b07fa10041b88ab704e624c26eac2b506aa37526f6c4250e3a306a6f5c66715b137a617f82b51bcf1fcc0498c0d14b5330e0038cc314a516f62de854894a728341c38a529b831a943f986f09b6f12bc254809a9b4b0bec5064d8d9bce28326bec34d183d35d6049854c9a93161c54d4a53941a0d345294cc390fe29e2338c75b108d001e00389c70fda19c243cc71d0f5519c600389c4837f19c40df869490ef10442668432800f031c0038a7d10f221da508c44508d521e64d6887914221fbc6db4877818e29ea263c50f098e1e9221ec5370a91068621e8d48818f031c00381a110ee29424cfc2b51a9521de4cf832f10f221dc501834d05f6330a6a5c2ff178d352629f855892e701dc6a440c78342207c15a8007018e26ac43c8997070e352c2ed85e7133636e44b985911ba6264c6b4c2f11639352e43c88c9132d031e0d0881f056a001c3f680c7141e0e1c17d8db9131a23242f38a351aea16446e048c9870e2e02063c88314ea0f34494896f12a6031c2ed85ed0bd6179c51a8d7d131a35d42c889e10ace0bcc63b875b0ea636746ca8a8b14ce35246bb840b08ae18fc2bf8a2282e71b445a540c7910629d41e6892912de254c40f8849128221141c08397072a27846b4874b0eb21d4c4558a671192031c511857f1b1a26340fb81731469031e4b8892b0da21a94353845108aa07840f189071b1e031c17341738a2218f46a581729b1b1b042888581103e21143ac8de51b4a10846c64dd18b1a2a6a6d2c2ff012236744534d89870e24de1a689369aeb176c2f38dd3146935ae27c84b48a8b15142d64d69861a21e44f04d5b8b8602545fa4d5994da199c52d4d4b8a22309c092863c96ef15a4318c0a105b118b60de8b768a8b056c2d9440b82e622ac464435383c61ab20f7c1dd05c906865278007034207bc1a98d7314810d4e40f8849070e0e541cb8845128229e4520894f12d6277c4c58a0d10fa29cc3a98a651ab215fc53f8dab144107be2f08a408343001c0d08545135207bc17f881f10920e1c1ca8397108a29e4492894f12d6283443e8a730eb2352a0f7c81f108a21241c38395072e0e044a082b514f224944a7896b13be262c5068d7510fa29cc3ac8a8b1aee07bc1a981a5146614d4164808f081515164d4854505fe18b431880931ab601c406d4d5b85fe17ac2f6881f14f224944a78d5b108e36e4506887d14e61d6c6a5cd4b1515356e4a7892505fe17ac6f28d4b9b3a35da2a2c54512d6179c2f585ed14f224944a789df07260bcc63b8da5069a0d4c5068d7710fa2a2c3ad8a728a8b179c2ed85b7103e0ad44c58a33018a16c42b480fd19f2163c02581ef0a8a28345d9c34d06691516062830b01e20fac0fb41ef87020e1c0fb830b1419068640f8007065e068467d89a903de0bfc2f585ed056a16040498d5b14f224944a789df072631dc6dc8a0d10fa29cc3ad8d69151507be4b585e70bd617b42ed8a79124a253c4ef8a3307260bcc63b8da5069a0d541a98a0d10fa29cc3a9875b14ca22c46a488c702e618fc2b8857f1766159a0d0c00703de06844d482ff103e21241c3839514f2283443e8d9d0b0203546a541a1834226a2048c2b506aa02420d0c2ff0bd617b440f82b50b02024c6ad8d6b108e29e4492894f1b72283443e8a730eb6373c6ce8d95058e06842a24d6b81260bfc2f582b5124a253c6f28d699126374416341ef83de26a2205cd6b0ab507be00381ef103e21241c383811aea102c40f884510920e1c1c082cf14f2253c4c58a0d061621f453987591b9e35ac0fb8d8883df176c40f800703e235a442381ef1ab701dc039863e83e315c453f8d61131507be2f385db056a29e44c58a33018a15a42b7858f087628846ad8355012a365416482fb03e207bc506846f10fa14445394d5b94f2356c6f3c91f1b4d356e4c585e7146617ac2f685db018a15a42c78a79129e2834510887d14e61d6c28888b11ab535a61c38a0d1ad2262a6baca0d1aea262a6adc8c71ab537961cb83951515246e15d891a9bc7132c296495b92b6003c009801111d1378633286b50d05377e008807c9bbb00444814ddb854a1f526ecc75d14c935a61858d689baf06845564dd5812a0b226e9c5911ac137460d08dbe9b9f14ec047854a89db13b42ac4d69870235a26bac30b1ae9368e2f58da28a8b22c42a28a8a800f001c5594dcd8e9e211a6e4c6cd16951516452841b1129142e33586691129001e54c80070a1626ac53e85451b9226326e5c3871b7137266be8a789b8f35dc4498dbf8a7214ec44a4d7d9b7e35f26e2c19b047535ae1cb8d6a8a8b26ac2a28a7905e6278417d8a0f05de207c4b88dbb146a2d4429a85730bce0e046de82e68a8b26ac53c8545141e370e48f88e08a8b26ac53c85451b7f) (ReplayFast.packedGroup 6 0x3b2618483a119ad3b1e0d182b7058d3b1618482ea9d87024c3f34ec1819a0b9a75fc6e3103137be1d68dee9c831e0c7204ebd8efe216a75dc86510b53ae60ab80d09d6f1ec432f4eb58d9e2d4a3f3c6bf0fcd3ace1ab81ab05953ac630a85689d5f118c2b74b47968e15ba756c0cd05d939c673881e69b27364c4834ea984761c22738c2831ce1303629e8ea88fcf06a460687e715f9106620c86690d053aae3e4821c9d5317c42ad4ea782e2035a752c0a107020b9a751c3b710b52ca640e8b289d43219442e4e9f8a7a32326d4c7fd1b51379e3698de69d3b16b474dc5030e0d3a66351856e9d2f1ab4171856e9d2b09dc1564e9390c21ed442e4e91861603145aa4e8f818a162c59f4e8d80d20342745c7fb000d3a2614081e69d0f0c2c0c383f89d0b079c1764e8390e63a061d6885a84db09b413283d096eb0acc1788b749cff14443d44e7d87720d02124c357058609241e84e7b903a178446c4bdf85660bc45ef4e79846e0d2273bc8210fd539d62b2848c9ce713ac3494e7184f61c22737c58b0ad139b611b870e9cbf0a141e44d938fda240a55dc23715752f4e11e8346924f0d646c945f98c1a21c442c44418bf211042ac400d85e20e0c5e9400b84fe0d22004c00d0016002472f89269cd716242b44e698bce3892733c8830dc22062639c09318e539960f286a69cc707943564e618ec622c21cdc34104f608f2053c7ff0736029c16c4b8990fa2e2272fc7ed120d36261c982bb1c3512762cb8d88880f101c24e48e391c6112a72ec0b30ab5396e08a85b50e0a0d2272cc6bd17f5395e1d38e5586c20d02729c3a710b9394641287ea9c9f09e41554397903e0e5c682412b90d22eba091c3d702460f42093c86710b1049625f84c11801048609383d3024a04845fa41278256049c5fa4e4d8b1e15a2597c5f9165d392e14d82868843061c32e865f0b2a1082724c60310b9391e2ee8c269c8b075c1d482ea9c871c0c1a24e41846e1c2262dc81f18b538fe3b68dc89c7b0b1c33e85509c77183456e4e398d4a1aac3bc81e4963b1ffc58e4e378cd219ac4484e35838a200c34a4e33900a306270bc4450cda385a718c5350aee2b226fdc1a90d7a37ea717c7270e0d38b636884609c570e9c437885c9c531acc713c665152b111454a4aad884a107c5564e258ae6388e29a8ac89c4303040784e1f82b20f0270ec2f91c3720145664e1982aa063270bc74d152931560d58c549c2b1cc4397805e9c27016c02c87469c231b8424a4e0f888a3312706c44708922a321bac37306ea017a705c6b90d31382629a85771ae9381e29584929c0b103c2324e038a56198a700c34304a20d226ffc14f0cb537f635e89429bf71a043f382c29bf3055403d4967876e0d02482c9670022003c4824df78b6216d409f84cf00bd2aae0d18aaa9beb0c1c1724def90ea2d126f4c157019d379e0ed83110431375e36f804709212ac63368ab09b83004400980369b13061c07d4d678bea2d825d0c4310d1d22ee3b686a6807f0e1c1c98091056a001c45d87ed13c2283c01f834b1742165c6a5898c9743220418688190fde1b2c3708a5d14ce288c0d484231bc100fe3f68881072627841c38a0f061a24a44b789530702207c6b383fd02ca2e842b885890b2600fa5d0c093061a20643708a230b062e824b6c1a91ac922ee04880071176362453c834b0ae20e1c1c98381056a21ec493896d13be283458785d10a52352c4c585950b160c2c5198d3105ce176c6cac0a11b2d362653c838707260e0415a887b13be362450648bb870e0e4c1c08091056a001c493896d14f2283443d8d9506962c3c2e885290cc6061c45d4d9590f6277c6c4cdc113160bfc6f34d7b8a52198a6b3c9e1141e26344438dc0956f0a943e8492b8bfe37ba47ec257055522ee6a5898a8d830c2c47e40918d8202446b3440985160f42052c2fd178d02463608007014a1024048442189e2026a204c5db056a1fb453a84090fde29740d48421146a159c45d8d7b131922ee442818706421974330881909aa11e4279809a8bfb11cc20784328843221420487ef14ba06a44b88929125625bc4a985db0bf617e42f88a4308420bfc4c681870cba172c2e3805f048a22ec6ea85fc9177207c6fb45fd8d7a37d2210c7ef14ba1af4494896f12a63652204c92912de254c40f85710b2e16242c9898d007f28d401f8a2281b322ec2fe40a58d822adc048c7ed14ea3624507403f807e14d404982ff056a1fac2a680d9058e02446ce8421081202946eb4db7882613e42304da78cba198c27a809a956f1b0400387ed19f625c44958885103e0cbc4248941108a2ff41c089e10e961d4c537830d14ce0b940f1893108020fec0c2837d04a22ada5fdc1a917f536364228bfd0ea6298267dc7ed14e91b0636089a89987182c3038d8e94a702342a646c194a636346618a7314f2012c0038cfb14421b046d38a331bd21fcc52d81a91b6e29b43338afc9b6f2884360896d124e176c6db8a410bee17d44b5894f124a365640f8d951bef2a2c6f286708f3b1e740f94d959b3a36546facded114d36de2e48db70b5a197c2548185161e2a8c41c4da78bb6154c2f88a410b92369c69885071b6e29b43a787130f4936de6db85ac9be701dc03a87a8872b207c1ca86709b83061c18583fc99f7370451987f314b606a467d4de985fe)))) (q (q (ReplayFast.packedGroup 6 0x216c42e8d53145627444db8f5905063d3c0af8f5105cd3d3e4b88f4e9eb31fc46a989b7100627443f78a2b05ca3d46188831313362f044be4d5390ba216c40187ef0fda1fc46a9828314ba271c4f082e506220c4c7ae4d5392e218746a98011001e257401c803705d93c7e3f68a6696f30aec5bc403f858200fa048c1ed012137f63898dfc994b20ec65240c78582031a706c7fb18992b3617c8acc98ab0bd46414be58e3631523c7c7fb17c91e363c6806d0f1d2de63ff8b78807f07b401f4dfb8d762f62555c2fb1bf5024641d809080430084555403380663832652c2c10121031e41d80c683e316040f84c4d90363132018c0311949253640f894c959b1ff4566440b80e6102a54ec81f15393bf63338efc89df1ff42774b6f8ffe2dba641c805190511063fe84409bdb1af46f64be38a062f8a77bc6671ded3bee3ae8efa9de31de47784b298ffa2ca2768c7fd1819359e40e8d669283207c4a04cd3903e334a722c77f0d5937a61848e449b8b09ec6e24d8f89f23c7a6c3c1991da1319e0448de897f71244279849491a325c4008800f0026234248ec7dd1239242e4b88011001e004c4854513900220147aa8c6717f61fbc3f687f114ba299c4e38d87075a144c5074d8792e21fb43f889c70fde297417382e519ae078c0f089ab1b0e1e246c780c11eb5361e4b8885b10c2201c0af86a509fe363a289c7dd077e0edc4fc834d0a2624744d54b8d971a3d82289c97103b61b4c2894bfb92e2319c4028f551002299453c87f30fea296c4e28d8714423d445068bfb077e0edc4fb8f591ebe26a436a851396a6144c3554f5f923e296a7acc3b713ee2834400891f1ea52fee4028f5518ce20045328a791ea228341728bfb1ea53ae60448eb89ea325c477583ad10d2312417382e510b6057c7a84d8794f21fd44e287f314b61f644b68d869ea307843c48d8e9b0f25c453c85750fe6296c21187f5138a20045328c67100a3d544d48f5319ae0ba41df83bd1c12262c05e8dc10f122d4c35686af0d9e10ec27f8a7310b2219c6308a4e98cf20147aa88010aa63d7c53c87f30fea296c4e28d8714423d8c1a58f5913523d4c7a88309141a0d344fb83b706860bb40ab8c6701a13d663f98a5b14421fd44e287d912d9361e3fa89c50fe6296c7ac8f65061628345fd83b7123e27da5fdc7f314b61fd44e2880114ca361c4328827105629cc03c891f13ee0d0c5fd8a6d1c821dfc430870702b613ec7b04d8794b6216c75e87751b0e29b27b2c7f5138a1fcc52d8bc113153d664b887f5138a200453289a91ea63d4436a898b0d561a9c28983bf1eb20bb443388511052055c52785b1148216e46044f6385de1f742118c211c123d444c54f6192e2003c009801112453d7e4028f550fde1fb41838311062629744e38f5d93563d6e5e0898c9eb325c442e885b0a261a8c7abc15f05d93d564f087ed13bd3d4e4d481db14c93d46189830f13512d264b88b489e9f00446c74f4d94fa36a451a4f4b837a2ce261dc2f118753d260e28ed897b705ac5ed4f47876e0b927a2c01702313d0e04982f505893d062f58b6097a30e3476c497197a225c279fc2390e113cf60ed80c505d13cee0e982e49e73005404e49018dce12523b5c9010ed53cde1d68bb49e6b207c4234f338d6a3caa798c0d11d113cbe3fe8f2d8bce2592702ce111c0a124a795c6650d293ca60dd819c9b5315cc6d44f278e3e2292792c7ff0cca1ad45704f238e9e3352790c21d0436065c0dc4f1f8826118a78ecd7711413c6e00a81189e3321240a3c1470ab522ce14588b29e2f066c1a44f1585f20acc56644ef815217ec2ad44ed89de13b2272c4e509de1e92566c38d15993c4e25885ac95071b2454142078d5a1a9410386f082d305a431c4f1185da081c1734f0f822e0d1a478c8f10a293bde35d8ef69e1b0e344264f0b8d6e2f62784c1170b653c1e67981e49e0b03ec07c808501a53c0e2498e0509293c0615387cc9dff0dc45514efd8e261be2744c2e91d120b9a77dc7fb18dd009e00b802686cb08e4386436386c60d9402f4901913a240255ac6ff04ba2ad43a1426784ce19c277cc285079601ac3c94d478262351a2bec57d17913bde3898bc49deb137409f805e9de704b408d4ef18d9e3bbe0ec86a69ddb0ec442e4eeb90d23ba63c58ee7875e216a4aec95d0022003c00989089dcb21f415387d49dc7283c4fc8cab13c13b8629588870cc53b763538edd0d493b7e228803a9dbb11440f0803a96f30e4c63b82d70e962de26fbc5731bed25664ac80110026003c46e4edb856638ca76cc2b305e20b5a6fbc16f0b8618e2459c28d116500260048df686eb00241ba4cc38012330a6e0c0091b8138560048e149b5b00246d64d8f8012363a668c00919a135360048d4c80cb0024032493b801224ea625c0091895018e0048062806f002401b40678012019a01cc00900712b2e0048aca8077002401d49238012248a39cc0090e7132ee0048cba8e8700243a14d138012344a5d6c00917592cf60048b3c961f00245874abd80122af202fc00900bd2a8e0048aa29573002455c4dc7812605c47638eb301b6371c450802c9daf04fc09983449dab11145ad4e178d6e385a68ec81d1a393b4e09881189da3093c11d4ecf8272062a766c5fb07222132765c5e70c6d2aae212841f155513ae2ae84eb0ab5) (q (ReplayFast.packedGroup 6 0x27e448f800d135605945d84bdf8a6e16e40508bdf1a8f224c4c64bdf8a6e07dc7aa82b317be27e43a18a6f104232d2571c5db0fda294451a85731b2a2b8a641c1d705c92f1e04982fd1d4d2b8e3f687ef14ba294453a85db1eea288c2b985350fe2271c1738f550f3a2f1c537874d10422b8c52189ab0c32063c5d88c82831f06340c78135008e03da5e3c7ef0fda29743f889c714a2283c2ed82e71eaa1e747ba8a23178e351c7b8874313f20e0c6dc8915131a26ac5d88047031a04d407b474392e208dc3a14d4792e2176c0aa861902b6290c7188825131a27e407a8743068608c4650c13b06fd2f1e27f84f509f6122c49084db0e0d1e7629a8eda8afb1fb46488a670fde29743328d530f3a2f1c42d885d0a061dbc3be8a6f1eb23dc451a86190a6a290c41087eb0fda3dc40ad815f0fe2271c15982b513c227e42be82e706220d240cd81e699072b244c64bc78fda29443f78a5d0cca1fc44e38ca11eaa2f1c7c78c83141e0e9c1d789f91ee21dec42c861b0c2e28d45218535194f209476d4c839f1e0acc1c08665079a0d344fc83b91ee21dec42c85db0c36185c27d8a351486320c5f8898d1042243c5378a23122e1b8465f82a91a552f1e3f887ed138e1fbc52e866514a232847aa82b3194e29bc6a38859050a1dec7b883b102ba0eec50789f905e2208c7b68a350ad216445e34f6d856619945f84d478cca05846a38f710c36185c51a8a430a6a208476d4d47856632a44fc882317e228d43098af71485329e3f787ed14ba19945288ca11eaa1fc44e38b6d0ede05846a38f7119520ebc6538a0e9a8f176c3f887ed138e1fbc52e8f8d09f628d43838711121e3dfa653cb6d02c21dbc15983cd05e20f04036827d0e121c445d289ab0dc6329c03f8cbf178f2f1c4c64ca187021fb43f889c7077e0eb41de83b71ee2283c4fc877b1eda0ad442c8a350c2e14d47288a428f3b1fb45338c9114a229d46a38d530f3a27847c483111942216c42e82e505ce1e140af8f5a99433d943f68ca1146a1fc44e38381077e0eb41db8f71141e27e43c288591b72176c4c68f751ef53e263f68d5314ce32445288a751a8e1e744f087f1138e1fbc52e89ab1f120eb41db8a0f123e27e27c4c7ef0fda29746a38d5314ce32445288a750f3a278465086b110b621743a587850afa3e0e0de8f2a9ecb0ef47c34ca19f1a3d9442d87871eb11e763f787ed14ba1fc44e382b30f3a28d47c48f83194226aa7c4cf8d0fe21fb44e38f891eb23dc47c7c3b10776283c1a689f89f131e1c7c4885b13f20ebc1a68a0e9f071fb43f78a5d0fe2271c3ce8a351f1a3e3c3c38f8910b627e41d78f83141d3e3e3f887ed138e1fbc52e8f591ee20ec41dd8a0f1f0627e27c6c61b1f171e1442c4f598fda21747ac861d1ee13e261dc8f878f0e216a7c1c3831b7226342c88cbf144615fc21185111f0610ec2b580a117bd3e0e358846a8f3b1ac4332879d10ba21641c0874b050a1e147b883b10776283c4fc8c83131a24544d58cbf1646288a3cec5730a6a176c6428449088e176c7ba8a230ae614d4358866512de24a45648d97131a2b5c65f869513560bcc0d4879d17493dd62b98c0e9a8f1fbc3f68a5d14ce29d46488a510cca1fc44e38d5314de1c4c7ba885b10ba176c281879104fe0a0c6a38a350afa14d42b98f55190a11147bfca231c62263465f8f7d974a26aa6a3c85d0c26290c57c82b3056a27844fc82ed12ce0d240658d469eeb1fbc3f68a5d14ea29bc3898a670e9a324452887f1138e354c7ba8f5505663df451a8dfb144616347c18f8510b2184c7bf4f85850a1e427c1c61b1f03114c2b34f7f99ee290a7bec3811ef9320e1788c829eeb0e04389874d075a0edc50789f9174a37ec6dc8f739356288c65f898c992325c43f68a670fde297433287f1138e354c4368f731eea21641428c9115d63dc43c2877b09ee29bc53a87130d622e9433f89ab082e108c51185930dce122a7becc55131a396477b89ab1ef732fc5114f7985ea386a648c86d1eea21643a583810fda3da451a87f1138e1fbc52e83b1077e05740a983bb141e3d544fc8c9f05e2324470d898c992319947bc8c9114453de65d88f77923e26aa7bac7ed1ed228d429a886d0fde29744b789290fe2271c2ed860d02c23dc413183af077a0ee45078f5513f20bc45ef834d015602cc058898d123e32244d581a3197e00cc51185750ab13dce3f68f6910da1fbc52e87f1138e354c42d885d0c1a183c3018f5b148615f47aa82b31ee21e1c67b8a6e9ee325c40088013001e241a2bec9710bb61fb451a853514ce1fbc17282ed0622204440783130092263449a857d002e288c2328f6f8922124c26984369ed321b47b48b449aa71fb46a983810a2628d4533880313c20eb41db8f65141e27e47b68a5110da3da27b6c61b0fe21fb44e38f6d1ac23daa7b6c7f10fda271c2c88f6b9b7226327b4c9710b1218242b488590ace3d9e0ae8aea9ecb25c41df83bd16920044009800f1596370440882e89aa71fb42898d53146a3d6630d885d10c2202428085669aa7144c3ed87ed0fe23c7c4018d5310da202c7ac8861146a29444e389e10c2607dc521898d1ec716e44494f5f808e08727accd531012202c40187ed10a23d647ad82e51ea93d76023821a9eb70a0c7a74f59946a27847a8c0cd0ad1354e40187ef0fe2) (ReplayFast.packedGroup 6 0x18740668e98a0e31dd475d506f89623fea836c3bf10c10c0e1818cd6a0d7117422f9069801e00ea833c13700f52436009800f00222432832c1e31b5a15ba831c21b0432095415650618606320a82fc6d50d5141762798460a0b7078c1de82e4a0b31e243c58b768caf03dc078812d031a195c42c5057876e21827f9c6051fe5415629a87fd0fd5414e13a82aaa0a30c7c1fd83fd054204e402f4e618eca3982827c30b16a941363678ee48f7f1f143df8260a09716c42d6810f0952017a824c31306220122688c3691a21411e4338b449bf3198c6fc865893d7208c41089ea9ef716e47bd50458fea223a46fc6a711be1aaa11ac2350021410e36a8460a0831ab435386c708c140fe3c5885aa07b1fec063503b8f8619721afc35f06ba017a81cc6c7171940de1b5836900bd40d640e8846a0670e841725031845a0d02817c85b10ba09fc281800ea05b1dc43b9800e9dff293c2dc8a4092e325c477f4ef592e23bd2095c971025500264b8800886eb25c41ba4cc392e2330a6e0c9711b8138564b88e149b7725c46dd4dad92e236b2668c97119a135364b88d4c989725c4625401192e20042007c971001d004e4b880128e7325c439c4c3792e230da65dc9711975344e4b88d12975325c45d44bad92e22eb259ec97116792ebe4b88bae961f25c45874abd92e22af2024c971009101164b8804495d725c4575405f92e2017a551c97115452ae64b88ab8a05728e4814ca5d0fda296a813c93d138a1fdc52d50258a7214ec56a502392e20d041a18231021e017a810c97110d20e9c42d883906820d0c42e827f0a06345c2d3800f0235407e22a86a8a03b25c47a7800f0026004401d86a8982b0c3c60a501b84b606e280cc30f03ed37764b880131bb932764b886170c32327280bc85b1eb60bb280aca77071a282a809c65d0cc2135404d436392e20d8a808c9710da2123c24585990091403e4b88aa30e113ade2b3856f0b1e033a3d7c7af1d6d377e4b880131bbd3d9e4b882e90d563d9c353500d8fee2a02805c4fd201316d458685ad200f04cc6484d1782c2345a802c28303c9400e00b8015086e01740dc45798af22f22800c7fb10993ffe53e881d14853ff6520881d14f53fee386870704fe08ea7fcc5e716bd382e0e28e0a9d7f0c7c4418ebe9fef13e420984b29feb0064256823c9fe725c4254805f0b9604242d84ff18da61a9a582c6d516093fbe06582ec836306c46a04fed8f162182648c15719213f8e0b08fe29fd71b1c3534fe9821e0d1a7f3c6071f013f963728f5c9fc705642d84fe1910e3c0274bc45f1d2d3f7e3bd88589fbb1b943ea4fdb95e2067c10f82609fb30a643e84fd78c8a0ffa7eac2a508053f4e2f8884e9fa3058432f4fcf92e220c455b8cba9f9b250c4e04fcb92e21f343e582a50a5232ec5878838819303240314fc982ba022a7e3c7110a0e1f2a702ce0512e208340244fc58646347a6f1c4f11bc53f0e05d80629f83203440386589f7f044c66580629f7b0c347ddc15f02c20b9a7dcc24d05513ede3598bc49f6b075c5da4fb38d963e927d8c57f0a913ebe2c68d8e9f5b0324089808a9f57108c35f867e9f53078c3534fa78726213a7d2c1610d4e1a947d1c4ff1691392e0cb8e4b03753e8612d8340956b25c425884a9021e045c02f8ab500c93e7e3ae8f249f3b077c0ce4f9b8bb62ff27ccc4b108c13e5e2228b589f2b25c4370852b0b26399c32c8321063e01247c9ce110926103c2984f918d662d627c7c6e10b26122a49ec7f112793e264d882bb135d3dfe26784b49ef715cc2ee86369edb27bc0d489949eb30bc417d89929d4f05741e04d958b6a16b409981189a8f01642ec4c918112046263fc97110ba3d9c42c4c758d7631d261cc6b30d62287a5bbc971001e37022bec66518fd11ee05f809d01f511d623a847b09bd00366a987ef0fda29745338c9114a215f4435880914ea1ac40068b77144615fc2118511187228d42b38c8d887611aa5bbc7ed192215f44358d5314ce00345288807101221bc5078a7516ee290c63087ef17be29743f8848b092a323427c841308ca15a475385b102ae02247b880251b2a016c02e811906fe351a6cac1571ee2022425a878710c236541dc874900b20462753c8090ad21fb44378a0f10d629443f889c70fde133c2ec84b500b21d246ca88530f0e1c1476b8f7113f20334061834d1eaa26341c18d3e9b2b2184384815d04fa3dc2646c43b14ce1ac45078a51138e16d42d685b71a7a04cc2ec84dd191a14043838c3f14dd32366468569089e055c0448f71023200946a3c3b9197308cc1a04c8d94ce28d42b98535007a1ac44b7895311262fd465c8dcf131a0254010804713560a3c17d81f898c3314c2da85ad026613542ec4c5389e2132c1584c398ae61ac4222842318c12f7e1bd85b50b5a04cc26c85d896ef1fbc3f68a5d0fe2271c2dc8b770ace28d42ee890f144615cc65c84171376122a5bbc53708762ddc4f08bdf146a15cc6464bdf8a6e16e46b08d4696ef10ec358866505660bc461c886107022f7c2ee8b7697bf0acc1c082f117be2dde5bb8a3497bf14dc2b98c8495c7107c629400d8fde1fb452e886b14ea1ac44378a0f1012202c4038a510fe2271c2ed885510a22b8c30d86130c3a3dc452185b90a6e2f7c173856b1eaa10ec449898d1852288c61f8a6f0e86))) (q (ReplayFast.packedGroup 6 0x16b489388550bb61fd44af9111086221f43da87c510f60f248a580130b66184419f833b021e33e40c68ab3229a10a4372805f22ab06dc130514d94fe440c2cd914d14ca28846078a32a29b1b3c356804b05c603cc52d8a211352262c6d28ec2a2970dec21a84830b66045c89acacb1275449e8938838a25b44b489a4e638da6398a89ac4170d5e451a514c57f145144b64af912d082e1b8c36590eca25b44b41bd9111070243fc86b903d1bbb003c6ee512d86f6444454f8f7092bf24b41bd910307020a1414083b9076616b44af87ed226944064ef82f11419257e88190ff0bb61ab4800912c925b0dec888895f229a452c880892d0b5a176c30887ed22a745141c0914287b70f941ed8838a2970dec888914aa29b0dec8888381082e1abc899914d220244ac49685ad22a340f48a7c6e1228d45361bd914b953e45262d9892d8026003c4968436a28f2974537866715b144fe15a9054a07b176c3089142996b21f43e8495f996a1fb41bd85b3196a16b489f91450bb60a041428381207a45044af5145a28a207c40d89f2a28b27ec4118a70a287257c89dd13b14f5450653287fb14f544fe03483af10aa3d1641c87f506ee04c47a28436a27b297489cca6f221f29d44d58e59138d40f688186ac810f021c8874cb586f616cc2d68cb500d244ac2ed8281050a0e0489c86d10dce29f481e85ff199a44cc424503d927a27e481e8a66a2771ff45195139a20644de1c091358d5a43f265ad13300d244ac1de861314f21b4465a513393f2208c5374cb593f229bc53389e1146a0aec29a8cb4a2630224633910f01f544be3ee87fb134629544df8bbf130944ae21a8439002e24b288bc48109a610e2881c473081e10d2800d11713c6200c5344e179c2e29ca794c56108c11b1e8958a5c8d171ffc4ef4431a00200648818f290d1641f48978011022a05842d78c8f095208e421887090d8e1b643ca512f85024496119819ca0fb0ee41dd80109e53440c8008019070210dc1bd843500ba0d9423985ad02c241f40088b4904660ee41d98d07224a1b9c88a87f51e5144562ed912f21fe4452897d0ff225b212453e512b94de1c4c53a512582c200441dc9124a25328cc4ef8e311315449e19d85b2a24b0d941c090fca2472124890ca5f14e2199c341511f94c637f453051038d12440a88ec81f13f1446e142827d0e11446604889c4a207006421b837b00b6440a87fd0ff14f9445688a91178ff61ffc4ec51158fba1f6c5348a71196a278a86ccc9721b1444e44387d0a1fb43f453d50d98d06333486c8a5ea207440c888c16102b216ba881c0152205443e09781188f1f333435786dd000e279c4fd89e913e21e3c4f94e1794ca28845368e17146540063449000a21b03dc07c81350139442e8828a32a21327d450589c3149a36e44c451078a6a28c2882c80114c94006800806b06f6005400c843700b6440e08c85b2a2030dec2d950ed8fe243e23c7c4450f1d33368768ccd146d43fe40d8a6ea1fb29b477d8a64a1b3211c6eccdd914d9400686c8019200243ee37086d70869400634490d900320dec21a86cd06ca16b42ed8617070229ec53290010eba29b287aca2321ea29d287cca5d14ce26ac61a89c6a1ef29f451a85e714a1439e8738a2aa1cb29dc51885e71499436687287ef21b143d651a8a6f1c2e299a879ca63088a287a86cd0e521b20064357843706f610d402e86d10dce43ca666c7fb1999325e64b8a570cda2952879c3650b660cfc87987f103752b6653a8a6f15b22972879c19d037a1fb453e8a6f12ae299a872c68921c943c64f090ef9c622632876c801199943ae51985e7149d43a61508260a1cb436400c843706f610d402d8483090a4392873c5e7148d439600a83810b5a16cc3088601067629e43fa8839013a2acc44683eb07ca0e8407d90dca1c7437455950e1a1c215cc2bb8980a1c328a42c0897ca1bf437c40288031459437e4e8880113b1436634490d8a1bb277c4c58c551465436e4ef88051465436630b90d786f616b286ac689086d434e1b5805ea1a32b5416b50cf80be12a462550cd8e121ca468983631fd1432e0ae81570691432614083c8a18f055c04480d2a18b016c02e837ca187070c3b0869491ff004447f4d7b910e35ea860c29b0752100285fc2a70d9e086a85ecabd06de173c2e48035074204541fd83ff0616062a85dc7710ee62dda85cc429091e132c20a4b8f8a562e3a46dc6a50d5a1b240f2439f91b60e7a85bc4570d5942d636486a6884f03fc21350b38c12216282fc45720bd42c61bd848ea15b187485650af8fb63012856c61b1e9d42ae3048b12a15302f419650a782b60d2468b8251047942360f182ed211a159468350a585c61ab25a2c0c50b1615b45a28859077e2baa851c0c521430c2c1754ebb8efa3aea79bc1d71e6d42561879094a13f1b5480f509d8c1a049a84dd06b0d59407e3c4901ea133076c58250978aca0bb284ac3bf21270304175509189621c1a847c45d0075423684582ed1fde41648438036a1170efc7564c3788be30dc1d983b51ec142267ad86aaa10f1174356508587420d0a840c1db06121b3c8405083961e20e2840cf67179941fe13b87d091ff003c00988fea0fb140c0b08285002141ee065856ea0f32ddc17450778f061e045bb50758eee1de45bb50738fa61f2c12c82a89d33) (q (ReplayFast.packedGroup 6 0x1b543fa89c514b629b44d48e5914e510ce8df85312322181421985b1090612046ff5191a35e46fc8c886011ee20dec8e1c70704fe1c328e0d1b700bd46fe8d7894917bd46f68de875313ba25044fa51bd93e225044ec49498a6210dc1bd805b00ba25226aac7871aa946ee0d7819ca37301a43ca919ea36f1e1c8dac22b0e1146ce08980629b83370486ec1d705ca0bb418790dca3631e2c0ec86aca35f3a148b251a590c246942d651ad8bfe159a8d5d101138946a653d91a787b621128d2c4fd191d468e52d8dfd135127964f2838d139546860bf8ee0a31345048ae512393ee277c4a08a7aa05b08d43844e858a623a1481691890dca016c02e84cd086625262d98949002a3fea816d1231d0a0b7c8d186cd205a0dec2a2519f8212044c8cf805ea05b46843a58773205a1dc47ad90bb11fe00446ef88d10a660bb4792895ca1530bb417290a9006d46762d6919d0b65468e43b86ef0eda1c1a8d0c37b0e0d467e6cc80629f1328d45338bc91445327e64f8f889e8b0b9c172803703ba2dda742d12305be29e429890d7086a120c240843706f6016c2d98c9102b63a1443d85ff0cc620e47a281870fea0fbc1738a7b13ee277c1c990e29d0b29e429890d7086a120c21b837b0b66016c36691232282325c3728473228a0b7c742919f0fea27145198c9f17e1467e648856a9d0b14c41bd85b3086e016c4a4801502b632442b5862700da3a128cec15b010d466e0f182ec9b83003c6e08f4f05d9466652785811315465e1c989dea32b27e41c989e0a327120c2408658a32314c486b443390ee10cc26c85aca31f27e41c38a0ea30327cc1c38a08a29306a44e3512385be29e42988e931d760dec30c86172291445614f87d0a07b185c30c8f7094c7003c08c4a619d7632723dfc6cd08690b7e34482de87b70f6c3a9874f14c10f6e531875d14d50b7e16f9181224610c4207841100321efc1ed84d90d5e10e488b86e10dce1b4481e878d222a01643f685d9231e0ecc8c5518f802646363008504a31745c453e511587022af402f810f027e16d45e99114a07b00641dc83a7207a0abc2da8133067e0cec02f82610fe206da3dfc6890f7d461e13e827704c12f4e1d98bd28f7f0b7c8c087bf22471044386911b150e0cfc2da816122451efe3df9165882e43663578deb94b629b46f58a72a07b0ee430b80128f7f460420882df07b640f455e87bf1e6308c438647bfa07a0b7c1ed8abd06d2173c2e484d908721b9436684850906445c8c0840f082200642188f310746363400987f50a0606dc2da833f0f7d3cc68c590d9230e0f2400c8017076a06343fa809d22ca0cb479850d98766296c53d8a6d135229947cf89dea07b0f6c26c84390d9a0b7c8c08411081e445c8c584830702105c357903d17be16d42e58115067e0cec02f8aaf21fe159c3df819f21b11efe3df826120fe1ee42828012a26f067c341503d85be4604208840f222e462c0b0903d22362a1c3b88012a07b05841c090ff207a44dc009518b87720eec00986170ef614128c4c6db0dca10ca218c1610861461e8c383c902ba05842b65187876a159c3089185802245328acd15913c1460e3098566a3030f6c8bfc6890a6145f688d823122f71c2438684af0f2945e60ae8b76a2ef1d3460342df8d120b7a8bac5a50e0e140c3ca4ad9802e12c456c51538b96017a8a8c53514694426035910887c70f8c1f28660a247140c00942df85be0f6c8bb85a522ea0584298801917c6004a890c00713f141fe142907ea21301b41e5485793f227845078a67122a26aa218c06b02b2323c2da42df87b6136420b837b2206445c2988439002e120c242843110ae16d43f6915102c2176c16f80130c22454a6c6c2a519690b7e2e785c9157a1abc142828104ee1ab48bc86eb0bb60a1414086ad228209dc13e914507020b7c1e18b0f04c2067c89142df8bb60a14140816100da189c356914104ee45141c083a9031a15ac60a82df04261fd40cf91091b1a44828bcc8290fa145462e485b70c261fb453f914f980228ca42bc3db09b210e4298911722060dec1c084170d5e44cc42b917702c2453c8a88012a29f1abc8a79136a23f268c88f8a54a26f0a041429136a2ef0f6c1bd8531002e2b6621885b490af005c21886af0b6a058442a88570c2e2d2400986ad04ee325c3e88ad8886304cc0ac811887b71a2421883db06f61c3419f85b2a2231b84368879488631a242184d379a6e003a218c3db08620dec888917522ee2f8c2d6517786f645228bac2850e0d0f6e34483daa2bf2b448af85aca2e7003c27d8f08a2e329bc4f08a67148a26aa8b7c56f0ace1644633516d8d1629ea8b5c7931ec144664fb8a7b223226a28b4c9f914fa32944e3514b8ad2452c2b351679ed6271a5d9c2b51765459607982df01f5458e53e87fb14cd458603683c0a2bf323c2088066a2bb001c4fb515b93c2271c51a915998aa26328abc75d109d45363088013001e2b2a8a5c0cb225b116401d50dd811203427bbca6f0eba299a4afc9f9125b29745078f77138d1f1624084d30a590f6e1bd892d225a449c403892d06f644b42d6912710aa1fd44af911108620e043e2914b07420f6c43f83eb156616cc08b8cf9229a004c30890c721ba03d4241859aa29b10d449d84831595452e2d6912710aa444444686011bb91f16496837b225a) (ReplayFast.packedGroup 6 0x17a8c0c29f07fd43b60ff87ed03fe1b2c36b86e3082e43b286cca2314ce243c51a41ff88e610440ff85aca18f0c248c88bb4a07740ec32d41ff88e6104400b81ff14f216cc2a287bf1da620e434487f5082e15142d9912b21b2219443d86cd0dca462201fd141007d21468c088448737243c51941ff88e610442d9810f14f21fd400b809d0d1215142ed840f05be0e6c30b86130c06004c75d81ff0f163bac8d886ad1c321bc40f18483090a431a0ffcebb0dd21bac214805f06d20a5441c885103fd45963a78dfa873711cc20887bf0d120e6c8b25209847a40c613d827f0d590e6e239921300ba104453c8689222e1efc2a2840f00320b7c90486cf073640c43bc86ad04ea20ac3e8503186c220ac818439b90721ed41cd86aca42711cc20886890f7e105c35784391bd61b34904d14108e610443df85db14f629b46268a64a3fb46c437851ed84520d028e7c35d234708a48e7503d93be0e3450641ff845207fc130503180260aa46c2c4f50a061f42496ca0911b2276a3dfc5451d3a470c009447388e624b42d6447388e61fb421990310f7e36142a2847324060b7c8d1903d0c2e00448e2868923da201c904825b086a1b9c0dd51c590d632a281ec4730f7e47b42ed903d22bf43fc53e83db22c6211287dc9db145e38c44c350318f7e11cc219920305be1fb487d915f2062484a87dcd851e12151487d8617120e32e400850fb9b0a15142ed90fb234633cc1a08233002213fc28186110d5a469666690ff234e29f28d1cd85234543ee20b86d70dc61b2c87c47bf8f7e10cc4968480a07b43ec23947bf88e610cc16f87ed0f7e40f42d647bf85be10cc67487bf23473c244834473a3fa11ca88ac3650b56481281ec4cd20451efe2d58342890316cc19e870c88e71efc239843323460b7c24085db14f629947068a6c90ef074c172820b03391206909822d06820da453c4473a3461a2421982df238a045423984810dca21dc54f80110efa08cc0e8829d050d12062398433238a04548d186890f7e480c16f86ef0902469430b903d1d76004281ed1c5021e40f41198341222a0dfc02e8436a22b1df44399114a34b0b7c8d244738866471408781152346005434487bf24060b7c37586e9090612142399183234a176c30b8603002208cc53c8e57031a02746e090c7a18e03cc89451a38866457c6c291a2a42716b42d884cd021e017a80ac9db071a28223dfc43305be1efc6938e41202a08e4008920f822a0d228d1cf0912054056344843312060dec78447bf8d121efc80a514389fe140c35650158d1210cc90182df082e10dc21a837b2206017436a8f090a8a16b40dd920f120648442ed86110a0629e43568bef19e60d845368a7b1036450c8d19014a42344940ef8010a41f185c48191250d3e1e72906c22d0339482e4ee8e591325482642e885b0c2e35043c841ff83fe0a1a8a4d1491355481e032806700c645aa80ad01513b934c64438d30940f281c1c689d8a40b08e41a44a45948a2782901c7f123fd45de64b86c70cfe1b1c52a8a59134228148bb8a56a3fb10cc4968f0923f9480600881dd224947fe3fa8a78a3fb0d9448151fb822a18142d75125a24a004287ec9df141a0e3487e51f986ca019c8fbc70723861e52496c68906f510ce21987ed125947668ec80d08c4701b431151f594ce297453a89ab13c247ce3a98f24a3e3078c1724a298726386a496c689125a10cc21a86e70da247c4514918ba2c64482514c4330d1210d436886e1086e016c1bd8531125a0b7c514918b23df47bc53e518b861a47ca514c4330d1210d436886e70dc2120c21b805b06f6445c298892d05be3104357918b145247ce1738c910b6547c63f88432a3df27e45338a751afe2782620d1c31d3a3102514c815062637e2496ca29125947b636286d1086928a63f68432934729544d18a07123e26fa48ac9a1140a24544eb492d85be10cc7248689086e10d402d805d0dc21b9c496886f0fe2217442d90c50c32393c1fd83ff0642062a496c9f90fe224b24a2c9451452284a724c86d1c9110ce3448432a3d724444ef4b6b93f229f451a8a0f14a2207c2f38b6a98c7299c51a8a7514a2318c51151e981822dda8f3c5ff0b59479650691e38ea6316a8f0ca4513bd475e3e38400807f27dc4d490fd007e27128c0c84923ae46028eecf4f16ee0baa8ebc75d23b925364a691d713e5477e04480369b6736cc4fd51dd93e20e1c50351d982be47628edd0eb14f547660ab85aea37b46f442251d797fa27d28eac9f723a731dc4ef4e9d895e3a728e8c22b239f0a5c13051cd846a06728e5c03700723b1274dc4af1d3546e603591b90c2a16c28e4d1c70c0a46e42d851c7895e18042d651c58b6216cc30b8c8ea38328b45648984a1e7287c4c489dd21e63312125c7a904961e928dfca330aee262a19cc339066a09ac11351af801e04348e051a9842203c268cc1311a31464610283f8a1af273c5e489d8a1ab07741764e8587f60ffc18e8ce29bff27dc4d48a65141a24544ef49498576277a3cecf611a0e248a219c531086601ac2a28c8f09524352219c79d0865021604280368f3b14c41bd89490b5910ce219853121ae176c74282df1bfe1bac1bd85b30f3a45048a291a88f3b185c3098dc10fea27144fb8a5b14da29947aa8a3310461e728aec7f522b937fe2198e85086a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4c01fc7f5007d2b4e532891114da1d7440d9141108a24445368a79135229943578ad310fa0d8441c8abd054a42f48f04ad38bb648c4532891114da1d7453c8a5b13521bbc5068f2513be1fd44e28ad3149e476c0f88d2588fa02840628bc713152b4e2e4887b0a56197c41c8659026e16542d8811500f5244691886ef14f207fc92e914115a621f458787f51072445c4e28abd0b92031c4884ad3a28248c43778a791a4a283492f92310dde29e40ff925d0fea27145698f4921a605841d991171bb92b4e53c92310dde07fc92e87f5138a3d2456990d29e9326a45068a652282277c81e8f489a4b176c92b91db1a4a07fc92e915d10fa2c3c3fa8839000e2af4488c91113ed45762ed925723b607fc912915d24d349641b482311e1e240c6748d9915a60d1c08a8e5ea1233534848890295a70ed41d98ddd095e1dc4569870aa4cf045c90e8b250692185411b800ea4cb0d9467484a906bd24469308910a4c71d9c2248692a4c30e8c1d28ddc9a4b1dc429084531a49497e46489f6a44b12c4912407586be408a039c07300ea0f5a6efc00f1bbd497639384a90a4e173426f50d3a0463444869451591de1452239cd1308e5496e39481ff24b5070e0e187691e55479602f818523c9496e39484a90b8e137a92ccabd2095495e39385c910f614ac41c91810cb204dc2ca85b10b5a053c2548b0f00f530be25484de8bfb1abc20b8c2f0bf9101e2748406a4ab221c0c38b8ea4a70d8441c525186b20f4a927c595249b053c925c12d00f5492629585870cb12b864d08ae113ad491e065844f007549069208a6ea48b00cc3495243a1d6469a8bdc6050b6139c605e80368cdf19bc34944bf9ce212fc0ee917a88fb15bc23e85688a2f04342d8446d913a23cc23644bf833639c2236c46d08de12fc28b5241a31e3bea91fc35f210948f63818346a47729d453389e1141e1d4c78651d985da0b9418591d8954f0d745535239892e1be281ed03d14f548de25a8f08a46b043c1bf5173a2e62b42919c6171fbd48c63f98a78a45f0ed41d98010a45b0d241438115002148ae88d81611bb948a625884150e0e14048fb522786ca08e40ce84af0e120a0c3ca5225889e1052911c5b10b5a043c252805ea44310ec61f521f85de0b9290ec11715a238041a185b522a604fc26785d8a41b04548d1ce01234547968a99180a34b0d74679920ca34700241a151818cbe121c32e4a939526019a67ed11b19f9454e2e39152a2ff446c88f51719b1e15ba88fc7730e853abe0098b771d5d445e25787710e0d42861d090a09a8f0e8c8c04a878956004a36ec05d1a8d1a2617982b3185511ce55b805e8823096c1bf42df8b6a045c11682290076116421941ff83fe13642fe86dd08e607fc16f841110ba20a453c4433802604542da44118bfa07fc53c84d90d1210e436a86cd150e10cc20785cf08e610442da8c91002e046458c91a2950f07fc53c8abd0bfa136420b86af0d120dec21c8f310d9a37aa3e2c5670b1631b22fec5fd0fda1f122fec68903fe136423987c50b9217f421c84830ace2a1a3e2c68908e60b7c53c87c51c922f7a3e2d11f03fe1364344843914f21b9c3e284370032005c241911706f611cc16f86af17be16d42e58c91023201ac034814f23ee079c330881514fa0bac8b8511f83fe1364344843914f21b9c3e28437222e0dec2fe847305be105c3578bdf0b6a172c6a1811500be3334798878d0a0a004c114878d0d8e325c53e83db223e1a540de8287051219fc3d38a58a2ef47944fb515f92aa36ca7ecc99b145a28bc4e881c519593a6e532880313bd37d632883fe8adb00ec01b856c92230d7c1188ce9036e0a941af82608dbb1b14368843888e711cc0ff85a50bb6244436e86130c2237d436891f70fda457a6fac1ff09b21a2421c493f86be0d1236ec4730fda1b7430c861705be11cc724891103fe169426c84170d5e176402c8139027e1a2421c84370dce1b440098df5238645da36ec4730fda244423981ff0bb6136416f86891d36188c21b84390bb200643688059127e45d411e8ed70db93a6e344891108e607fc2d285db09b214c490b843923861b448d2491188e607fc26c87c58dae1b8421c448593ce266450d89cf122227f2239c473090a105c35786891bd511ce24287c505be07fc2d38a79157a11cc74d878f15be451414c85c90b9e103c2ed84d90d1210e424186cd22823f6443e8b0f07fe0fec6a280df0ad53f664288a7a95bf0da456f4e9b83fe29e42e48a878b6e2a1a3e2c1ff14f2172455e84730c2e186443287c500261df47ec4a8794fe105c8a7448588e6006400b81ff0b4a176c26c82df150e2abc74d91c3242e1e3c009861902be05548bf8ffb00b2176424291f70d1210e436a91a3a2761fd488c44859ff601643b687f30fea10e404e8483090a1b9407981e705da44a28bfc231157a29e2239d17f03ff07fc3f68472a28f0c4c8ec4e4fa1da271a6fac86f07fe393c42d46dd8d5e1b7420b91468f1f184430a80128dbb006436e86c503ce10ac8d18df50f1d486e3fe8006a433140c3c952178c0218140095213900e40fa876c9ab14ba2efc4c6447388e6104487687bf2425485653e91658d8e29d45378a2314ba45945285213882e1abc3449146a347103c00c8e6323493f367e68943183626928c8c34104e60fea8c4c35f2346) (ReplayFast.packedGroup 6 0x450409790eb146617f43998aa30fc215c429a8c851d1e111c22489f7021e48fc4ef8d9715ae32c23f0c64914f22994332812f0bfa2a8c0c085cf0e6a1c44519923100021bac374882f21d629cc3a9831d008e450435780f9108a1f8440f8a7f190a27dc33f843b2096105c24684f502be189a2fed23100021bac3748a79105e43ac5328a730ea6011c8a081ff0bfa121c74789f706c23b2c6178b91204612bc9304ecb86c22af4150922924d517f651990eb14ca29cc3a991410bfa29fc29a8c85087612346298b911d5327dc747c81f10892e4678483652452240a2feca3321d6293c2db8a7f0a6a321421d848d0a0e3b2a097d23100021bac3748a790c9220bc18e80470b1e04bc00092310dd61ba453c91ff0c9220bc53281ff1722163c53980472282310462985fc972348942c78a730ea60c7402385cd157a2c3c150822f24d6240c4fb80bf01ee03e467c817b164a003c6f491d2825f1ccc55185cf030203ec07c812f172139d60dc821305360fa43ca90d31d5137c626f851923ed2e4659282b10b6616c41bd8e7495e3045c033482f863a011c2e4887f030e16545c891811be218043028f0521822dda324d23100021ba48a0864914da206c4178af10b1e490a578c82f0c9229b45329141189a3bec2ed91db1ac240f2417c00114e619245368a0d14ca0f6c91886e90dd6011c53c91410b92165462d8c4d1df627dc2ed8381207a3a3c5788341206e149446b882f03fe137c79a848c95e3206c10f8af08c9329e491880010dd245045328a73141a19247a48ab908f13d263a98f4888f307fc81b85cd095245746178f0908f210544814649800229cc5328753141a29e48a08649111a346c55185cf18663d2268dc00114e629943a98a0d14f2450441c90831e9119260008a7314ca1d4c91886e90dd6011c53c91410b9216543248aa30e6a3d24087904b0c0218146ee8237068d192653c85c914ca19948ff89c5000229cc91886e9228207fc41c8c3d2452471c8e48ddd19fa27dc40f82b50fd62d6c2fe8535087619246908a329867043c68d8fe88bfb1abc33287530bfa30ca841cabd0e6a17348be90d29e93316c4fb4c438cca310a79ac4a1094a119261ec525185d196e61e865a9b23159c227830911eb24cc79d89068b8b015447a85c49b1b00a41094d4594ea283c8f189f8987b11e42b349059cbe248246bc5c70a4a1962462c36107463a141a14001800229ea43bc72922b91f0e0b08d908f6f0e1c42747b59fd2043c240c27d068511ce24b85ae88df3ddc61e43d58e4e445c1ea88390b66151424091c306e2298a1eac7270952420a1cdc73f06de20e2149c013120900fe1af83a307fd00060008a6d14ca450401f85db189900fe01f86e514f200041498a6d14ca45041cd89f70eba316c77d8c77141a0e0408289df00b60c242d88c9105cd0e6e01f86e514f200041498a6d14ca45041cd8c4d052629b453291db0b6216b46c78efb07020f5481e887d06c20a9c74243d5a03216842b3439b94f22b44000803f10f63d2459e85b110720cf419d836106d2488c481887721f90a4e5368a2114ca173455e85c91df60e041cd810513ee0a4c2d386110c2a2b7c6ee439ba1d60e6a149c5cd206e2af415185c907020a4c81e887d1d0a468a149d0191c020d042d085a905be159a02bc8a124ad000653c803f0dca45040008a651442015c14989f708e60a4c4fb881f0e4e23244a0884908de28344ef838110fa0a9c1848fbb10723614200862703ee0dc46a242938e4e07fc14983d5095230bc78487c30f6e449c84843d58e4e40dc81191172455015e01f86e5144229940008a7922820f544fb84731e2627dc40f8727119225044228849141a277c3a5838110fa0a9c1848f3b08020b9488b87090b62240c0a7805688e72af42e7890f1466207c464847287ab49bc92c4293957a16947984227a06e20e2000ca790e4e48c48a085db14ca296c332800121d628cc2e4887b0fea496c29a8f1310722714587926913ee207c649400194ca29e42ed8727007e1b948a080011e2616c42d684a91b1e089c3da919f24ba240c044856e844f16b425485b11e261c9c41c8b0f026215bc9348c908003176c2e68abd24de27dc0008f35020b0e041c38393141a479c4ef40018bb62af493789f7103e1b942e48a4f0bda17ac122896b129e07b43cc874b10861da44558061118a234c46b829307aa283493789f7048a1bcc2d187f5138a0ad41a68333044e000408243d58b922af42e687271b1904161a68bb307aa05bc082526f85461c9c85e836924d536366c691170a5949b64f482b5136d479e58783091711258e7bb884488e728343958845109225043a5838113be36641848933120612c4625446f908a212446489410e960e04506847313bd01de8f38d8f235901c603b807112c61114237447386120a9c372925b110e10041fd818502fe061c02f8473008a096c291821303ae3d3a92dc52924b52f762a88549012a2f72935c2311e1e08bc481525f80ce12d292ed11724ba0042837c01920dd49763b9902c845f06bc1178260a4af010423851e1863a061c201515d89520d927e4d21d1f92003a85ec4b1222e45fc2194911821e16d201fd14114ca244453c872714da206c3ae884514f2244439f8abd167a1c9c2ed803f1e93043c2d84ad3a2a6412a488ca791222)) (q (ReplayFast.packedGroup 6 0x45c42a3463181620b622a3ca79004a474c7898aa10b6216b425487f520da00948e98aa114f21c4450689f70f5a049c4b489df07060aec74d8a6514b61ba44b5894f0d5e27148808631146629fc1a682bb0cca431c2a3867ea18f2fd404791d0a0db467c8638ddc8c6318c423e45478a8e0b124b4d06d12d1474e53c8ac5004900865fa80951802008461d51d197ea02541f251c9875e0ec46ee496992d221828d7d10b17e228ca8c1c4fd0969458609385c910ce16b427e8f8510b92fa68058be898e301ac8b04be988fa2fa42c78c71019d46061de8860a2ef01ac00b84ab023216d28b8c86910b1457628084fd082a019a8a7c06b00d21e42893c8751dd943f686090eba2a616b27f9d1531fe616b2805c5012015434e0448c710b6a133c2d850c7a05a46bc0324c798cda31e2860c4af122d4246841885c906f21741428836a10b12bc4905083850a20bc23e8aeb20162dda7f4c15302ba03e2563c4a9158d2fa623e91831922113c5f44fdb875e0ec47b84ecb85420fe2754c4dd0b593a7651a8c09138d3a4e68d885a8f5b48c43d64e8594ca3a6c8f54e75877648740314a63829e04b45314961899e16d23d6c0250f5a29e44b08c9d189b0ee475d4a618b4e38024b0c86510ba0ee41dd8c4c8f5b009453c88650f5a25849198c9d1bba0ec474947ad804a29e43d68a611d251eb60128a7910ca30cc5198535221627dc5328a5b0cca346c4ef82bb0f5a32747218a6d10461faa721c72722351eb601288651a36277c1c08c330d5e18bc3d685b70fea27148808ae30b9229fa571ca650cca28cc29a89f7057625ac4a78925229e2c24571462f90ca18ba711c77d10b5368e68991169a370efc1de8c4da46637724b4c3bd1bb925861d78eba80e325a40388960987b004400985329867184c619847908fa48cc749877d22f11eb691988591d261eb43be88390fea0ddc2d68fe3150e12d2619c61308f248cc749877d105e3aba495d23312552e461de885a92572164749877d106f0efc7b8482f8c2605740ac85b508fa45c23dfc1850cbd1cee18e84008cb70ee46a680648c5f1dbc42c448789621efa23cc61310b1099605f803684171d5c79582650f4d036e38e80db114904be24380fa81b73b1c1638d6f0cfa1532016c08f0041009653d8001a462296c35791412462000437586e908ce29e453991ff138a04bc4c5802501b6082c23c8a4f14da1c4c40d8a650ea607b40168a0d157a094c12c882d106e211c1c0915d1d0a0c241a291d4841729e42e48001004a43f453940db800229cc0128a6d14ca29e491886eb22821abc06d862f189a206c105462f8b9a2af458782a114da1c4c53286650d0229b440d8a650ea63f6a06dc6af228248c400086e90dd607b453c812f14e647fc4e280250c5e293c5368713103629943a9898b08ce2834860802d82e20bf43a9896b129e16dc0498581178e036c31c8cb10f4e368c0a4802d04ca1cea317c5c908f329b45fe8a6d10362994105c75321210096532800114e604bc4c591ff138a29e48a086af0cb6293c0128aa30e6a173c1058971023e1c443a9896b129e11e44fb862f0a760f9633283e48c5f3a3c3d2862f112511e62c0810f209642142ed89df08f2388c5194479964a16cc9308e42841729cc5068f491546173c55c8c32804b11e40ff865b14ca0004539875323fe29e491886eb228220bc01289f7041639d21f2cafb004219fa012cb9109620092105c00114e620bc23c81ff0cb629943a991ff025e29e491886e90dd64504912802513ee082c02d837123720f942ed8e8e841729e4000820b12562c3a105d23100021ba40ff92250dd6310474e84a92372017c0c583e51bba0a8491591d104160fe2012cb910952009223cc65b000229cc5328a7924621ba48a0888d141a346c23c8f48905f04bc32d81ff14ca0004539875323fe29e491886e90dd645042e68abd0b9e027c4178b0f05423b2c11789f718ee277c61e8e75a1d63a3a61ed2251206032c23e85a7011520be0008a7314ca29e48a08a0d21063d2232dca65000229cc0978a7924621ba48a0865b15461cd44178a331546047c39a87330e2217243a9898b12d6253c49286af237e30f4506887f06e2479461985db1d5130f633285350cfe10943a984ef19621e9c132828d114a498c458482f8bfe161c92c8af522ed196e53c85c914ca00045398753025e48c437586e9228207fc61e865b24523a748e48ddd2236434c4fb8e8f0bb631dc2d890dd13bd196e0ff882f0cb5009674e8b0f20460e94012492b895231021f2ce9d0b6211f46718c6716ee446c8634025961e20e48118cfd07ca2d248be801122e6009473a482f90fe30f42c38839206e24aa32dc1ff244a30f42ff8587239216c4925865a8fc3314c15884f70e0d19261188f0e825f29e491880010dd21bac8a08649063a20bc5328a730ea604bc536881b224e176c8ed858f0fc235844ef8efb18ee0e044fb83611fd2457655e882d05420fea893c81b234d1f863f0800114e604bc87eca6d103629943a990c1a2823134848c5db1fd316b479ac4971df91f860008a73025e29b440d8a6524621bac3748a790c9220bc18e91410b9a2af458782a124861c4c02386af0b1e2bec626819f0bb609841098d610bfb09ec0cd81ea825f29940008a730ea625ac49292310dd61ba453c8649105e) (q (ReplayFast.packedGroup 6 0x1d1e6dc8323131911962328a508d130aec5664465a2c61a243f8846513f229f4507918f138e0ad488e8db9131a374c2c88d6913c11a266668b6b08cb1fc4232831f061a0c8464f8e4e890b199421186b31f2e284433f874b1f8d11962328689090a299a344c021110620642c685b10b5a478c6c7856f019a324402d80591a320ea45bb84af09fa13c43a387ca890b24f44fc82b5146a40ac53e8665223a4152232d16314ce2944242888308ca1fc4404880b127a2a842b385691f02113c2a384cf0bb204f409c89f9000e347c53e87c912aa1a223e4c569019603347a283810d133dac5074465890a1b742db802110121fc44058bdf13f21a2400389ad008e384424885210f92119410e801903711a264e589c6890b458c34487f1090a008440c8a5113f2001c19183111dc629f2242ca67127a12142c88a5113f229f4507918f1ed5121649e85b7090a29444d68cbf139728d45e5898c935b28d487b890f14451a2649e87f100421a243ee8ccd2002374c1868e8b054e44bc4d68a5e8d1324f43f8802113da0c7c1868321000e3db44ca89770d12272a4f6c7f110323a2c15389f1090b15c43f885b713da16342c88c33090927b649e85b7186627a44fd89ed0b3230244bb4ee392aa26345078db9138d215e42b8a5e9d173a2c77185d89d1713747454ee3827e04e42014e8b89aa1f52242c48513dd27c600389f098c733e407846b98d7226825dfd0f71f11265e5028e59132d11be4de87131381008601087ed08dd26b64d68bbf131d257e4d68e5914e112160038485132a279c4bb8423177e1fa42a44857944a36d4602482f8e263c8a237ca6700421fbc23746eb96ee003c886448593623a2c4e4447d8702386a237c46f004247943758485105e1b9c23e858d0ace31fc4378856905f20bc0104485890a1bac64f91e508de008486f895f0dce29d452e89ab13c2271c17981c518c634947714c639cb229ba4afd1e5004211bc3578a5d144628d4631886d17f2389a375d1e50042121423786af14361bac4af886d10b242443738a5d1356271c41b8ba50f0a1b1a848c74b23a51bae01086eb08fa163406580cd0ace114c2278c7f16ee15b440a83bd03dd1bae01086eb1542204c42e8f651f1a0efc757495fa1221b9c4af51e7923e283a848c6af2121479601091e50dce11bc35791e7164643b28f3c02123ca1b9c23786af2122203455051e588de12148eb446993f224a44a9896f14ea29744d58a7d146a45248ea8665223a070c9318dd51bda11a4452884f0bf622c28f1c5b10b5a363c8b751d7a2c645a28eaca750ea629f28e9ca5d1446389c51a51d193f229f4528898d141e271c8b8d18f1b7143b653a8a5d144629f451a87531c4d431e26e8748a123318c52e4e9d9d3a2632841ca5d22922bea836c2ab0801245648a89eea0770f6c3a68a708dd7008455088130dd5401e265809a905f2a84409885d0dd621644178f8d050a3aba7edc42314493f6625485c70b59301e6038a0e98c7294451a85731446108c6314d2590de217442c87851fb530f60078c3c943721bc5c946d794b2295c5238c7b145511be69280210dae11bc5b68a6913e21b8c370848514362c8c55080070b2244ba50dc9f1137e008436b8a550dc2286c21186e3199a28b40038e09130a303c4d1c9a313e13e1640f87ea9a4b008436b8a5d0cca1b8451186e30d5e1fc48a48afc981f303c6924dbb993e1faa692c8810dc21b8c0258321030e165c07c86611e0a05748eb4c0f861a1b84371804b030e165c07c80fb207602f42e5809c97d3065c01c49ed93d2279c5f489ec95432a842b44a458cca2bf2242c7f1004111be2378807004111be533848508de490453e446f88de121401086d70dc61b8435789f914de288c528857f148a43dc6078a34948b26ac53e8a451b761fc44e382b521d930ce3f8800697d3179c487446f890a008437086af164628d45338ccd08dd2c8e2c48b3f1543159c6c7854688df29f4537846f144524ae2db8c08890b0084435885910ba48cc61986e30dae1b843578fdb12561d2c5508a67192e1212550d0df0e963f62242d0df16461212547c25504b60ffa375c8590dd621724b4cadd1bb91eb617989c48dd7402c7c245478b5a401c2da4409856a46ba010d23114f2296c3d6840914da27dc41180210a8e299433286e9004a21a462490911d36277c5f98a32881300842a380250f0a1e1c6ee83b114f207c6434885c80431eb40108a7313ee296c5368713104629944b48a790fea1abc3d689f7141a008453c85cf0b9a16dc01291610a8e453c52d86e9138a07c44ef8be922020e0c55041f1856a1eb45278a5b14da208c53286650dd207c469291ae804329e43fa8a790a8e00943c387851bba28345328a5b0cca1eb437589f714e6271415a906d235e28cc4fb8a0d138a0d3415a8a5b0f0e1e146ee81430e9619944b589250d5e1f5c0108f130b623f8c08981571206064478889df22020e0c3188409248900863eb8a3313ee28344e2834d056a296c4b5894f0b6e172453f8a8f13be44041c1863100412a3e3c387851bba0efc547506d8a8e1eb437489f7004a420c23e80c3208e03344c58a4f13be2b8e1c18db888e7208c5d98c7901fa11ca2a3c7ad13ee29cc2a38a5b14da1c4c532882323a625a64b485ac954329fc5714969892e31e22a3c02514f2) (ReplayFast.packedGroup 6 0x28d47a4c2b51e9144ce19085991ccd44c63f686170c32354c7b84f499e9229f26a9c3af225d34de69b8d53199944be4358e22a24f166402386e71aa2189c0af8155176144863a68e4e9fb30e0459c48eb801e004c00888ea9a6f34dc7c9c7ed13f13d2640f90549c4f0d340524d37872e176c00687ed141e232453e4397863229942068319072e296c3f98f9288e70a840d98902872f11cc1cb862b063227dc15a8a3314ca442c4b589250b4619dc53c887f0b9234dc5398a8115f616b424b8e271fb22c3c210883913162a8c7048c09023e10942e24e2794e629948b08a6d228a3e3c77e4d378a6a34da239d02b072e3e4c2e4831913ee28341a682b5146629948858021224229cc2398a6d1e9229ec09388670e961e1c3c28e271bba288489380a51315449e2ca817d0cb93d267a48a7288e729cc2e489f714ca1bcc389916108e60e1c53d51218b920d3415a887b090a288429580a50cb216544c54cad885e017a1cbc31914ca0e5c206c6652462296a1cbc31914fe27dc1cb840c96bb149c5ae4ac5812a170c2a54397949e28cc29a8a65221625ac4928a79158a1e643f98a8114b60e5c644cd5d15f6229c6bb80950a950e5e29a894f12d60e5c5848c8915152bee38f81ab15f532261ca875714f61a5462481c913bd2b165198a79056a29cc5628c8920aa29ea206c31914ca28cc4fb82c1081a28842228a4f14f232b45398e4b98ea40aa656c319195a27da5b4ce4b037116162c28b68a1cb18548a65021877a408255ac1611569070e3fd81c29f1f1e647c750d18efe11e475e8b4f10b2187486850dd8efe21b442c86030c1a216c0b090d196921ab47b0827d0e1e446c2688ff6a187200416c80b30162434206dc71f01b5371e17e8dc6a14f20145f84e278d76389a32bc0870cad195644386548c6320143184fc9822e3f22848c7fd16bd231614d88c49c9700a47254b2f8ffa2cba105c6b104151f1622e87c4a11b0e8c8c8506f82ae44c281dc06921b940863c5908c956b01a485347038e062ad27e7c8871f9d3e564418f949e2b201478a4091858202423b4c7fb0ed140263fe926283871ad40e14ff58cda430a705c8031c152f1e2c08bc69f97184c8044fc7910e3f2a7e2c36120413b363fe8ecc87ab21f41ea465b8f0e196a7cbc60f224d3e3e348903a95b32b647894b458c122d127afc52b1f1d246e3ff891a9b5b078c6d64c7f865e457a25dc5ff18fd0e6e43e839a824f180c09344078976101a794c4ff1e513bd60368ff49de7053c7794d5b84be3bd21cbc5e9072e365c53d80b31892277a69bcac50fd5322643e923323923a82562c823103e29b43178a7a92070c747af440d9f8a3e4c18c8a7f004229945278a33138a28347d78b6b13163e5c4818d5b081a19948154903938a0bbc6d291011352011c6448903017a0b9c17483bf077a2d2469b87851589240e4818f130962173c55e85b50a8e2a8c04e9177236e298c67a4c899e76074c1de906291cf05ac31c440d8de6168c3f9802d94e60d3415a8a3314ca25ac4a789251502296c016808f058900b61a682b50a6a0b1464481ab034600b4206871d07c9103645288e7081a224224fc75515151036223840d1612127a7e2c3191f8a27da3b4c38f0ed221327e2c3191f2632b6656862f1f5f442c5068a7b23b62322656c3191f2e27da3b0c761039232b27cbc319138a2994536866d1046102268dc8651a363a827c9ca7906331fb418c4f6b8ad23ebc2b74f23a3822762761cec314993b8e2c68569248e159a4feca031412393c4fe4ec3946226244ee90e51c49393e3898dfa9c3b1f54694852c86331fbc18c4e059eb6086a6ddc5991f8936462f38e0c9a4b288c69289e09ad3165c69a4d458b2e0c6c40c4d3586462062692ce0f13192dae1a68c2e9647470c6c3870c959b31c443044698272058a18cc021063229742348589159a221461987f11032263449e830d063e024c57fc9e11356452457f4acd98fe350c21d85890ad229745338021159a286c5914acd94fa2d6c53a4a1b910214ac5b5881888d329745338319004228d429a8acd110a286c2348a230d6612148764469910a28d44008a5d13f23e542c98a7510321ac41778317063e271c2348d9d1355286e4008a5d0cca34943f88a1b226636ea566ca3514ce200418c8021001a29f46a28a3514ba299c44089ed144612162ba8801090927b6440859310322b344f64c7f8b1215a46a1886d18fd30ce442859706422062617c2b501492dae56686610cb204e40a8807a959b22042958b8f0cb203b47c949ed910214ac33086590272454c03d806b00d238143ea87d30e561e5a4bac2ff1d851956153821b043a065c80d81b90806097432a474787061d1a47ac9af12ea1a244db47478576387218cc00d063111968a48c2a8633119447a8a1114a227e453e8a0f231e0c648eb8747138d0c66183831923e923d6533802108ca294447a888b10321fc44fc8a7d22c6283c8c791d5138e36e44f685911319284618b831f061a26b6800912091eb299c8b184650fe244844fc8a7d23aa23d44aacc7713c123d623289f913da29d453e8a5d135a45945118dfb17be31843888a111e2616b461788f5095e46e44aa4a11a23a1b748378d3511e927b653e90f71d1d26b62c685690ace3644066845312ab0ea47b847c98b32011c5ef8c610929)))) (q (q (ReplayFast.packedGroup 6 0xc6430a861106221fbc9358f71242a075c17480c5008a0b9413e8277050a446c387821304ba16ac57241899e9e418a06dc0af01b61fb40c4858d0fde48520c4c7ed01b606243f788771e4943966338f7f8b6a3dfc2d8487781b61fb43f792150312222c0578cbf0fe207742ed887714f907762b48f8121a643920c4c0db0fda222c3c680af0fe21fbc90a926b0312176c0ee8fafa4b6297a0eed1391f5d06262b385691dc6114c066922f002208cc0ee834103120a1a935c31119d549a6389912119aa2662931c6110c2a158c7a78bf69b8f16046e34faf9f5e29520c4c2570311461630886152309320e1d98c8290ef400443b525d85e20bdc4c8525b9392257c53b520b935e482c4ed524b93b6275c4ec89d513ba44844e749fd941627f4502446f88de270a37ec2f10df9491e4eb89db0e262772503c11716ce032c1d9808b068604ec04f487790ee281c43b8e0d202949162b385690826490e63385b481b71fc406d523187660ed47b851f5a44e33f48ebc25b037546de88b85b10b5a045425787031d5d45d612e81baa1e3159c6c785aca1cb15a47c08e93019d3c7613c821a9d130d041bfc25f06fd354e12f8ae4970703145c14afd8b22374c0fb83b321c9036e3f780af15fa1fb45288a5d141e299c4e3892912de254c53a91f51356475417d8ba50e222d9c4c680930b02036c51180af22ea354c11c922706ca1c240dd84af0f2a096c67e4d538b1a241c77190e50766499a5b3cdd3018a0c4c0fb8611245e3a2257ec7ef015e07b457e87ed14a229745078a67138e24a44b7895314ea26348ea809305fa16046e380db884637ec2a885c316ce036a5dfcb4905d12bf60f680d506461fb44458a5d14ce271c494896f12a629d467586650d6247545118a51084615fc2888dfb0e3a1c7c57e84710346010478e8bdc91a3475c798446588020fec09b818a815f358c23280af11061e640168bbf074e354c919885d231e23442ed8c870526243c71288eb226646da5dfc465015e1fb48788bbf14a143c63f68a5108ca00b41d0830d05ce02843f68f4c977f15cc29a90f721e244cc5df40af8fe200343f687ef14a23334232802d14ce271c52e892914fa43dc4b7895314ea47547ba8a2324622784718898d015e26ac3739241a24e1f22918c30d24572d540508f4c9e4b29f47bb8f24a19b176c706487787b621321b1c239245643343b88011022a0d1c43b83629e4b299c52e8a7d13563c944f0522b8ee608dc86651f5a3ea29f28f5cac700bd2b963a490c715c945d62588c412452470c8ba8bde88cb1fc423251e584f608528ebc5a9068939fe35b8e7ea3a70e3c77d4c879e9e2ddc643895ca383380411e51b987120a2c1eb48018a222002786c5e71e19200645987a88cdf2004223866e834b227c452801d034a07e28dbc989238a21ac919918f12b146460878348a31f1864644c3bb10b902be35885730bce14d4642844708922bec6f68c89158a36a40e181bf11522a2c057889882db170c0b68638a2ef0acc1c682f1218511963f68464a2cb0a2c3d3446588ca271a73ac5730a6a2b144b94abb877639d232dc65b022e2aea73ac115240a01a430c8e7522bf12c4219465b8f0e08dc32d896389621c3a232c963146a2944533892912de003481591d514ea14d42b9880114fa43dc6428449088e21143f18f4d196202840de8ad71eaa0ba41778313062211944c651178dba431a853c3b90f0e1d0a711cd171c02328404549cb909221141c0874b1a99258e3f68a350fda24f400690a71c4613d427f8a7d09f6176c01689631b46445c08787110b6616dc5288a672056272c678915f1445258e66690ff12c5457e2cc86e11822122a853c7ed001a388c016891114fa299c87b8e0d14dd244625789111b45388e00687ed005a429c31386231a2e056c0af81611a7a0d2470085b306fe016c09d808b1c45429e3f6800d199a00b47498a7d1ee23e1487f8f7721ee21127d7ce0d14ad3e1e64b90ff146a278415990a69f0b45fc3958d13209634f43da4e9380d204542d885b5099e34f436e85d9068e04f47e48e239c4612d400c823c9c4712c411c80629aab165c78249bf903e29f2392c7a90e3a010a204c873081248cc64e91c91c451026439885d24664722016c02d00021022206c5a5157a20b46aa4409a3fe27121cbc7f1137d00b649e8001872e176c470910b14ca27dc01686050c02180c6ee8a7b0002207c20684090cca19b452d8a6d0e4a2d7c5394725910e0a7c39287730f9910263018a7b103e1022206c8e1072e00b430189f72216176c53d88c9141900b64708a65081a23844fb82b5146614d48858397005a3a4c7c28a7a9d270ad48858a330c2e32748e48a7910d22fc44118f8714d900b651c88e1149e28cc4fb8a0d072e168c7d78a791d26176c6fb8c9d14fe457c411802d05de0bec88089a9077a320a8afc40913ed3a4e64e82b50efa219474989df214e208c5368e439c863aea66ec31f19b9380e2c98e02970b01247814655863e195475f49e991021b842958b8491c327a43f68a670cca2382898ca7d23aa2112470c7ed11c13d26441831f054e34ac313816111a901fe3e9807f0f9934de8788a3493d33c7c1cb85db1a6e44c40068ccd1e9227a451b915f14613d267c9800d0fda3d228afc81f16bd45361d78f86a2631fb44fc87ed2262) (q (ReplayFast.packedGroup 6 0x4542d8436394ce297461c90ed14cd0ac651a8d2514cd07be0f48115243a481403141e980d201ac8af40db822a0ed4700915322f500260068008815f01ac7494009815e036c00483190c2218543f687f106c616340f781e91d7e26b20f7c7ed0bb628447b882b1200207bc53e42b18b1a281c1d482e705ca15940eb827500920ac4403846486c71fbc3f8893d015e002418c86150c22036c1b181e920020fd44f8800709562e6c4f744ab93e2001c4f389950b8227ba1fac883063e3afc15386e30b2201fc0228e0483d3220c1868a0703d23d3c83c43638fde1fb405780090632185430880db14223dc490a91ef075224cc1728f4504f60a0c4b141efa23a46f20f4c29f075211920eec2830e1d00263f6800907ea07745338a7d205626ac5378f9f13c1021601d80370add00263f681dd01b602bc004858d06c644cc04286110c2a1e3c0f481ef159502162b48f81248a319c04291a3002a0e940674363815e00242c687ed07ea036c1b186110c2a07a43f887ef1ee20e8c11b874300ea3d6c02e84a903761c3489284db244a44d21b1c58d0ace15a4229844f010a08e486587f10fde3dc41d191f50e862a9c0dd8d40810b15b4042926707463f22004c7ed07ea077406d80af0fde2d9c00486110c2a1e3c0f487f100fa07be00883a3223d01f689a859100f907a630a861124ce0e8c007407d80fa14cc48488dd18e623a2004c0af23c61b7425581ef003208e41b189110376118c0ce916f03d2002424041ef815e07bc25487290e4242f401d4b678fda1fbc06d80af1cda1fb45b341ef815e07bc8f143f58fe202bc06d87ed063e07743f78bd50c2218541fa8f590b1a1b9c733878d1ee20e8c14d8f85184a08cc0e8922c984b309408b8e01069206e48f24f85808e240c10d8029032e33aa7acc31f242a3afc15386e30b22011410d821d16923d3c13d81d119d7406c1a043f5815e2f5430a861101b61fb418f81dd1eb21b9c6758f7107460a6c11b874306820d247ad83f519f208546dd8f6b833e3e127acc0af17aa185430887ef01b61fb418f8e6d1d7e0a9c371878f0b22011410d821d1692499c5f44e6d8c2a18445288f711ed60e8c3a18f5922292f563f780af01b61fb418f81dd1f42478c5ea8e6c9f431fbc05780db0fda0c7c0ee858d0dce3e0473385690f92319c8d183a507463dc25eac0af01b61fb418f81dd23c62f545b3c7ef01b602bc5b391b704720d949328709095e0e8c3ca4f85938e278415989c713c226347b7c2f518553dae5288f71074608dc933890709622abc3878f598e221d2c52e8a751bf6288a736d21517ab220c15386e31d152efe0358069022a018c219823d099e24fa5b3c0af17be077406d91e3222e48a448384aba4ce045c1d283a3164a3aba0f7c5d9021e16d47b584b1006d07763f880db07421fb4057830d16aa033449982e503ee1fbc0ee86110aca47747ad8f4504ea09ec3a1834106920d7c2d58ce3082a10042148883242907760ee80db07421fb43f7830d015e07dc5aa80cd0dd616347718f8103de00420eec0af01b60c345aa80cd074224cc172923b19063cec7a791cb095611642da85ad021e1fb42ec84d509b2137428289190f1a220c15386e30fa9036e06d83190bb61fb40ee87ed0fe2036c5b3918a940f03141898a0696cf1fb43f880af01b60c6430a861106222d9c0eb82e9018a47425b3c3c723b92bf614e81d70435281e5df81f683bb400453e911d128d036e0ee87ed127a1fc406d8a7d141e3d647c240db8fda1fbc3f880db15fa1b84057858d03ba2d9c0248e6d0bb646141d98a071ede113c249850714a2283c4c6858117a93dbe7b78acb0aca4352736c7ef0fe21fb42c68ee31f023a4c917920100523e840dd448189020d1a3c7c4b10f1e1dcc7364f8594ce271c50789ab13c20acc0e28b6e95fb07743f687f10fde1242522c7d50f9609e415446eb931a271c52e89ab12ea288a2e0c1a91489124652e8a23084643e20eecd6d015e036c2e086eb0fda34fc87f81dd0bb612420eec7ed0b1a1fc40ee8f810ace15a41918e93089e02fc5bb8acb053a07447f244918922299a375c0af01b617043f884670fde07b43f686eb15fa2942375c7ed0b1a1fc41918047225a3e147c08e930dd544b602386110c2a1bac88f829d16923f9269fc58d062248ec8968c831f02339e0668b76984b2b2c0678ce695fb24a44c689c714ba283c4b789531b8d17063f68a7d0fe21702390d16f0b69170657e87ef01b61fb42e0872097070acc1c682f116391c8687f9001141e27847bb8b708b831b8c3f680af0de61c84308861514ce2e0c19185c114a12e0e8158a231ee219943598423223e0a745a4913704291c867c292428b831e64494898d138e297450789e1144625bc5c18665071a1acc21185c10b8634fc1ab87210cfd2e0e4c689c714ba30945114afd815e44b405087ed0fe22bf45c18a50a25b48ec1888bf70ade3dac17381d30b6a0ed45a48117225948ee1888c8324764612921c9111d263aba91dc3111906498a5c1ca0f131a2f1c4e34afd86222e0c57e50e58ace15a4922845321c924b62bf858112f521de2b385691b1e490a248ce0d12590ac6249849109a60ac206dc7ed14fa1fb406d83190bb621dc800923aa4b7291c5268a171dee292a43bc0db0fda21dc3f8918a90ef1fb444580af01b6) (ReplayFast.packedGroup 6 0x1fb43f7878d24291c0e90e81ef1c82004c008803b0e05234690a921d001207bc720887780261bb242bc6ab0d4a0a0c3c9479d8da60764355478da43a00240f78f130dda1b44381803b0e9335343c180108e0742243ce46ed88c21e7435cc7831ee115b63c98e62897f12fc5188a5918fa287a25fc4bf0e9e215a25fca1d18ea295a248c6a703be066c907901c87c71b4476e81e107c51196356879d0336483a1f1cccb05ca1e4c1898e8c86c7173481b8abd0b9e2a8c11888d0864b0c4466b431993aa273c6fd89d685bf1aac7ad86a481b71b4c2308aef01b50a5e27e84f90d49083635385010d55036e23080390d5500260068009127a036c47085ff0631036e3f787f10fda002406d85ff0b12350c2b48325041a221414b8f811f2a235c5bb83a3097d0a5e2ff8569064a43c46c785c722a60d7c16f834107420e8c43b8eaf030e13cc330420d8012036c2ff85890ad21fbc10682970dc2286a14bc0db001216242ff820d1f0215a41928b77052e350c22787ef0fe21fb41b190c91cbe09dc1f190e517aa113637383231eb90f8e2998ad322fa248402c837f0e050d8e2ff8569064a2ddc90e856d010a1e341198f1503a23c92192c11502ba468a14bc7f10fda3b8c69f80cd245e48044898b670681083606d80090bfe350c21d85890fde1fc43f690f11b1e171c106887708ca16d408a8f09120a15b2106c00901b617fc6a18d8f0b6a04542c490f122a60b7c2e5843b0ad21fbc3f68dd300f608344408f430cc2325c291844d0d72458c5338a7d1eee1a4a106c00901b617fc6a18d8f0b6a04542c490f122a60b7c2b487ef0fe21fb4106923115d60b8c8a5891723762f52106c7ed0bfe350c21d87ef0fe215b474440db8fda002406d8885041a0c942ed86010c0a0d8c2c989e11ee20a5c5c2880f211a0d7c2e38663030e399a1b1c7ef0fe21fb41b1865509210c9606d8009110a1fbc3f887ed064a164c66e8f9511ae12fc1d283a31ee2147c1f18659103223fc8a944bf86be468c90e84bf06820454087878d0e8239b2192c7ef0fe21fb41928490897f14cc03a43258012036c3f687ef0fe219541b1420d801222141d0830d16aa0b94192820d0c0218148ee420d861a0e8400488850e9208340c3859511ae0d7c1fe432584f609d41a48401030e3ae2106c30d0742002444287ef0fe2468c3a48cf91866061c2cb8c0f0dda03ea06dc7ef0fe21fb400480db1102241c3008605121212fc2c986e10a5620647818963041a0c940768e0314c2454a106c6e112c6377c106493583a62432484c009120e180406d8881097e164c370852b1032412478144bf920e176c3f690d8889b113425f490781b61fbc3f887ed0012241c24880090fde036c48387ed11021b8c8158a23146a121453349078dc227b23a4d1a31d720b9a25fcb771211119624881d391021b8c6b440db999a1fbc49e87ed0012036c2ed86010c0a3dc40e98465089a3e1a232d0ff234e257a226c3111905074e3f786050fda18047b887f1126a08dc0e98d55184a397c3a441d386820d2408785a70b560dfc69240db8fda1fbc49e84651f0e11943c68f450fda1fbc3f8800901b612fc1d99231089a2f5400487ed0fde48c428f85930dce2e7408b833f1b76241c27c81d30b5a46ec8a94b9d8b6216d429884f9091512fe00487ed01b611943c68f452346487425f8b9c9b77147c2c987ef231a0dec2d48fc109152e763f787ed0fe22f524afca7712be297a25fc3111b8240ec79d844d120d11963f787f10fda002425f85330ada119461282850e931d2412f89210e071c0c240456d8a66468c90e810f204615b41bf8411244e241a299c05d0b8e412a25fc0090fda036c7a285930fde1fc425f92310a3e471c25785b70b8e454c490917d15d61c445ce86e70926011c74e44bf8fda002406d8f450fde1fc48d18cf91b762e7438884bf05da14cc1724dbb8b261b9c1888dc110320b9c8e386531b763ae27a2c7ed0fde0d8a49ac3b30e8608dc7ad8b6505da0b9418989349e8742ec689870a9e2b48b41a0834904ae48d2744d1631d113c268008e8994fa3ddc5118a671f22297247fc6af11fe1c448be86c6970b22142c98cdd18662e1214bc5250c960d7c14b87b500bd39b6014805f234a473c483844d1ee1399e8778a3491ff420c533420d8dc232fc10688ff0fa61f5413f8e059c263a224b1ce5f12c60f226efc6e1197e083447f87730fa535562e384a923f6397c1e4827d0e1d3496784848723f112ae53e8a5d14ea283c4d5882f14dd11961e48605022a11942558ff2984b446c8be83c922a618148254bf7894a137a486c90d14f92f563638b9d94ce29747be89c6889b147c2268a8723192e6e30281ee96cf244c4add19108211ae65ce86b91431195644086e30caa35a402246b98d7229524acc9591bbe30f4475897512b52a9e154824d04ae0d02508c25d037127c68f6805e93cf454c91149ad80d201b413f8f5b06920d0410b810f0821258e13b87d292bb28dc4f18e31131d243650789e1071a456a485cad1046608a4911806491ff242c48688ff12ba256478a895a852f0a5c01f46ed8dda084420049118642061c6aa490986222fdc5a482e691d331544c748dd910a061c2cb865c8f1f14d44e845c185663d0a2b6c4b11e26454c6ad8f308a670c4c75c44aba2fa08c46ad834688cb))) (q (ReplayFast.packedGroup 6 0x2b4c02c833f00d207a45cd80631fc63f241c0815d02a619242db808d013e0d2c49e835b0d5611845d8837f94ea3d544d58a0f05e2307a1adc1e5176228d46058a22867f0cfc517870306fe408a19fc3b5173502be08b80af15a1021600480850d960d6c46b801500322edc19f806b0eee2df41068b8d0d4a07540f0819b20ba012c1e480d30fe2220c3e983e707c20f7440c834718c616724c8c6a30f9d258602d8d3a91c329442b98a3491af002404286cb067e1ddc14b86a50b6a116c578433f810a1fb41ad80090d960cfa25fc6dd0bb208f409f8f0e885b12bc47040858fda10b40428009097e1fbc4c88bdf18c2002410681d511ad23863c08af28ddb13f427c8bee8daf08b41a3442d810a01b41ad80090dae0e8421684fd052e113627c8e62885b021400487ed097e16b42da86dd021e045c02f8067089a10b422d8414897f00243f784be8daf00241ad80850fda1fc4036806b07921fbc25f844d022e2b4436e8d3d17a512fe69384af222e16b2057c961188902161ad8085015e0e941d18010815f1fb400484bf0d8a1b4c04286d7003200243f880af242206ec02e86dd17d51b5e00484bf0d8a1b4c04287ed00121fc40578011242245d472044bf86b61fb4004833f945e0e94057c7f11d2502161ad8009015e0e941d18a2f010a45aa057c7ed001202bc36886c5010a29f43a0835b143643fc36987f1036e0cfc08a8117067645ac5a492070766461c35692230876423c2db8945199e294425f88e0867f00243f8835b015e021450d87ed0b6a16c426786dd1a7a12d45e984130dae15b2042c0090da21b143f6835b0dda045408b833f010a3c4c88b8aae8ddb002436886c50fda0d6c2da85b1099e12c488b85d9223604f47e48063010b021437640af8fda0d6c0048a2f0fe202ba517c2df16922bac3534a1b850a1e4a482c74f10363bf236bc2810d590d6e004835b0d9624145be86d6920b0d6c3f6921d00121b2c482806b00da1ddc1068297171a1a9422d84f300ce07540cd8cf30692043c50d888306be3aa43e54a1b8d962a9c66087f106fd27b666790f70ab228d2482c0090d961b5e36b89ed11061fb490e80090d96241448989070dba2efc16f801308a20a7c3bc807e8daf002436586d713db2edc90680108daf1fb490e80090d96241448989070dae104c21985b50ef2043c35385d904ea137426a87ce922700e401d86aa920f16b42d8811505be104c01d4905a43a1c0c3b68d131246043c58b46d78fda1b7400486cb0d561a943bc8f5b047a04543f8846f9a7a0d121adc00908de1fb490e835b0dae01ac22f85670ade1644067830d05ca1fbc40681e117be457435246d7801211bc3f6835b0fe21fbc36b8905234604548b592110466077c1a0835d03762c1490a490580121fb41ad921d0fde241436bd21d0012244c88b85ad1e261bfc6a6808486b7002423787ed243a1b5c1ad87ef120e11344f689910419281640383fa93db006429887ed19e607541af84d511af4854397c45520211136004920717be0f8e22d8a9086b71b5c004846f0fda487439787ef11ae264400c80090fda1b743f7885709221184351879304f2350413f83e306820d6c0dd844d0f91235e39780090fda48743f7920711ae2646368921491af215c468c451242921de18f81d905360852397c6d7001211bc3f6921d03de1cbc88b87031c821b4443b472f8fda1b14381872f00e91b5e0048ad10fda1b5c46888ff240e1fbc46b845515de257e3f8913c9297443c52e48d78fda48523e4d0f71a6d1b5e23787ed15a200242d685b1092e045446b90ff22d6252c90384b50fe248440ef805d0fde06ec5b48bb50da6036c577874b0f9210ec8708ec30dae29c477e8a5e8daf257c77e86d692bf292c7978a2e9297242c911835d0681235e2d8811508de1fb456880091e26412c1ae8ce9007200ec49180650d564444376446f80121fbc23788d70fda487488b8bdf12be01ac22f8d270ace15bc4a58591019e20345f6495f801211bc3f6921d0fde2f7c46b91171226252c3f88e931a7a32e48b5494b8dba481c8478415099e17649048ed6922748740f78e411213004c008808491af2b442d685b111ae117c47f84fd22de2fbc04248d795a216c43f887ed021e045446b916b12160d042089211120b423c2b3880d10ad235e2d8810f022a16b45688f1309520214811878d88224842237c78d00da01ac3f78009120a1b4422a8b8d09ee11bc3f6921d11ae006457785312021235e5ef8a9288df1e34004806d00d624143688b8d09ee1e043a5820d037a11543f78ad111fe019c46b8aef2022105c3f88ccf08de3ebc484920b1226199c4a582b3138637f44c8494b8cfe353c92e8b6e9227244c4e049099212275a237cccf08de257c23792471212244c3898a31149a3c3450549139412405476c4909940a439c52b881b11b124163c687ef00121fb44828907242924163f68904920f349c1b19116920b1fbc004878d11a24852470c8e116e227f247fc06d00d62a1c2d648e193a227542f3894a91af07845f78ccb05ca13f48a348d195a21e047898d4d00cd1e363f780090fda1fc490e8e9311a21b443c691171a7a1c0c1a0916b10ae08cc76f478d8012234436891a3021e1fb43f88e93243a1e348b588571216114401d834108223e72468c7ed0fde235c88b88d091af) (q (ReplayFast.packedGroup 6 0x16ac252893e83bf002404281e9145e45ac1f08b6508660b7c0cc87f103de006490881df06920d043f785a70b560d7c3a091d7063e086c23a80db086a17fc29784de83df002404281e9145e45ac1f08b6505be00ec3118451068200240cc8c330fe20d743f781b910ee1baa0ccc0850012066436587ed03d207bc00c8bb70022181408a81611a2e48141f3473191c227b21f3c7f11a7a25845f341ef801202140cc86cb03d21fb43f881ef0eda360c1bf90cf021e0f9c302878c8d3b283c1c689e0895727443c7855887cf28bc324901c83df0024042819903de01a408a81610e2d07be36587f103d21fb451781ef1226003c119c3e116c907be36581e9145e005c00986230ef20f8421988810fde38143e641e989fe140c35241998fda07a404280090fe207bc3f781990da608cc08a8161240a12aa119c009010a07a43f881ef0fde0664369801111d212aa0ccc19900d204540b092050f2612420ccca2f0022484411988e912b606620f7c0090fe207a404281ef0d8a235c1f388e91ee2045439880630962151488b870703fe1a7448c48d7801207bc36281e9010a0f9c46b88e99c821e0c11b870f0b56354c24048d78c0a3dc21f3c1ef07ce0022311c627211e0b7a0f7c1ef03d20214004862311ae189c16f8a2f24ce423a46bc62303de00243f88085022a1e360b08731122612c42a28d3d06851cc60af81611c451cbe313906b05bd188e0f781e9010a002442b872f00d2188c1f08a2f16ca423a397c00903d2021455a916a8e2f47041a441ef801207a4042860505be28bc22686490fde07ba324c783046e1c3c5b284b1007511363029217001e244a0f7c1ef095510ce13c82750d4d104652f8ef714490f8613d827f0d4d07be04280090c0a07a48b58a2f05be1fc40ec8ff104fe2d9401d845104fe33ac1f041e98fda0024042850309fe1a94369871703d210b425541e980121fc404284ff0a061c5c35284fb0c0201b4035880d03d2349c490911709b645cc1f1913483d31844300806d00d61d040ff83e3127645cc36e8d3d047a3c3a042c085001207a40f786cb11021ddc29182970fa61f2c12c90ea86b71c0c4e141ef83d2021422686490012113436986d1009607bc04281e90b9610443f684330fde1b1c49e87f121fe01ac2db85c722a60d7c116834107020e84488835a8e0729644c489a712ea287a226c08503de00240f485cb0fda104421987ef0d8e24f43f8801921fe083414b8c3303aa07840cb85ad0b6e454c29891a5089a0e041adcb9f0e061ae41ad8fcd0846284c604897a8e0728dc47489e28d73333c42346498b5a13c47e041ef83d2002432486d3010a1fb43f8841103dd1926004808503d210cc3f784110fda08340ea84aa8b97117c6a1444d8a3e1cba219c009010a07a4208806d0fda10cc2e586c50e8207fc1f19207022e48742da83a109fa11322e5c009052e16b42da85c7022e019c22d84150d4a13dc2b687ef087115b661988850b26124c66e8048886700240f487f1010a104421980090da61fb40f74433810a1fb400481e90fe2104410682970b5a16d42e3811700ce14cc22d84150d4a13dc0f787ef0872164c24981db008e2432208c4af0f0243f20f4c085001207a43658411086600645db801108cb04547bf4433801202140f4841111021b2c0578913120e279c2e3843306be0a942e58013074a2e5c6704433810a00240f486cb082202bc48989e70ada172c219841308c9172e3658069045228bc1a044658ada00240f486cb010a104405785330fda1fc435282df0d561de408a8465068515b600481e90d96021420880af120e244c4f385330fda1fc444082571ab61f343bc80130866045420991a30d5611961da893503c910463b68ad306ff08c43958708868b006400a8069074a1e4c2324199832e06643538a1b068107a61a28019010a1fb40f480090fe21fbc7bf8115002248441bf86d3100e203c0dd825b211a12aa1bfc0191efe045400881df046648443f787f10fda215c517849104f20d041bf825b110a30cc0dd831f0436206423f804486ff00644b084b50b5a16d42e581150f190d1604287ed03d200241bf86c50e821b4c3f880af036e481c20889e700ba473c1ae916b022a48fc1a24533a11e350a208c41106fd0d1605792070da61b143f881b70fda1d042da85b10826454c2b68229230e0d12208c0090fda07a41f3c6c50da612aa1bfc1e9010a1fb400488570fe202bc01d8907082611442e39153086601a4517837f0fde1d041f38885239e0d7c82881b687cf02143f691530452172c1a080090d4e1fc420881ef07c309e44d68215064601121bfc7f103b21fbc3a081b7239e12aa1adcd9f14bd0cfe72c899883df44e481541e9810a00240f4833f0da21fb40f78ad3100e203480981530022484412e8e4083df07bc3a4433f83d208e404287ed00122b4c49e833f070228bc1da83a5022a0d1c1a5825b033a07541bf433f83de1c0c12e921083d3002419f86d10d8a02143f6853315a6026c0f4835b15a219240078d5b1c810d6e35c8923096224820f4cad300b21fc43f6806903d22e6c0318fc902a6027c40385970cc10cfe04287ed001214cc56987f100b20d6c03481e91736018c7e4815d074a027c19f8591167d0d6e517921d0e06244c39884b100261e0c490433f801202143f685330fe2) (ReplayFast.packedGroup 6 0x216c4e68af303fe1ed426f85ab105612025b2ca2114da29cc77b8a5a8f6b40dc3da4af38772209c42d4af19d9e0ffa574c1db203d2aee55d85b495cb0eec4304ad38eea1b343544acd877a4352565ca5d16b2299a55dc4f908263dfa557c31d1a712aae02d84a500c60462553c3b923d9242e4858e7c95271b5477749f194de199c52e47b58f6a27c2548c88f10b52a1e17989de94c32aec6ee4a579e2616b42d884a90212344c8cf4305860a0b9a526c507180528963be8ee6940b02840de8ad705da277a4f6c2a3043a09743e7464b8c2601b422f872f20f6192a4f3c1131efd26b61d88f60933347f416f495d90c21cbc517495b90c2256c1de81db203a13e4354495b92460f024acc6bb14b507f615083f903fa098249dca75180e26aa49ac98d146a283c3a389e08813102452d89a913ee271448f8a0c9263005c20986a10b660a1c08c80590481248e3c58eee923328845198a4f184e29ca1f1c3e3002524460bd8c68920f1a040d489c491d3151450748d78a8e12d47bf805b1921205e30b861907cd20560ec86a8901f05bc1e9478f90c205647bf85b50f1b104c352474980d221840ac8f7f0b6a00642098e628e5f1e2456647178eea2ba2381c3bd23351bb61de903e8487090c8aa464b9b2a2a1c376925e8c93283c4d589f91afa271a311c66d1c1506260c48f5b1e3915164fc89e1070612fe4fc8a0f22ce2942248c617169911d643786191dd911be0f482970b6911363c18eee88731e0484243e788c20b7a1aec1db062208ce7b38cd6836f0a5c20982de83331b4c0ed83111fe21aac5758cd6810b1e0c387403b807e00ec30c83bb241900ee01f800900761b2c43591c524661dd480e403b807e0024119819900760b3c1db835d036e005c08b843916ca0d0c30b902f190e218c82d865b060e02121aec3b71996078482c8f470d4e205442d41b7807e08cc01d83b7059e00240db844d0c2e321c82d8815207d06de119803b059e00fc00481b70c2e321c3c58fa8846700fc004886f074e1fb4715903f0c2e3dc201dc03f00120d74309861704661b4419e803b001e0ee4909433d80320044230878b1a0d00ee01f835d0c26034c00482330da21b4c02586c50c2e00ec1dc903f10c6204c40a87f1067900ee0098f4f187a23ac00d803b1c8a3bdc47b4233807e0d7430b800908de0f9c00783b9046511be008907d0f1612421f3c7ef007e0d7430b800907ce218c23a83f5877240fa1f3c199007e0d7430984bf01a6185c00484750f160ee403286a510b6104c35383e10fe2076402583f507ce1baa1fac46f0b650f9e0878cf907ce38641fa44bf807e0d7430b800908ea1e2c03284510d4911d6009891286bb066401f8009085a10e41ae844d0022201c5a6444d80121b4436281990872002401f842d089a004c1498f61187a23ac00d874b0efe393c47b444d807e00243c4806707c62aa45ef4439801200fc2168015022e2b4400785b50f1212bc2508aa9097d10b61dc8fec86bb1fbc3f881b70022002401f87890d4a117c069820d03aa2e34554835d16990fd640b80f087cf043c67c818d01e50d76025880910160cf688686ea836f00fc0048913036e28bc7f68012836f1e2422d86a4833300fc004886d0c0639245a687ed07723dc2042c9611a7a48da03ac713155500fe042803f0c0a002403a86cb033218547a48161022a01a47de81b70eda481473241b78012066403a803f00d202143028615022a05843658f491f7a06dc66781e90fda176c87f81ef09220d243a5819b0d561184899884512b907be0348716836f1b2c00c81e50d4e1db438b403f8012021403a86cb03d200fc03ecbb7002100fe0cc800900ea1b2c441808503d20b7c01f86270ac2206418687ef08ae0fd422e8a2f0fe21cbc119807c807f07a401f8011089900fe3bc829f174633fc325803e80eb02140db8161022a00240cc815500d201d43698e01100e203c83640758fde02140db87ed0c0a01d40f7843b06b907be04281b70c0a185403a894502c204540f7920500121fb40af86a5067a018c5b2808b0e0a02342a285b717ea28d219ec4b1082a0d142a24075810a06dc30a819902c204540f792050fda18140af833d00c6022c03a808d095215142db8a3511c22fd21aeca7514ba288c63a8a50868b136421c433d83de12c404281b7001206640b0854508a2105426c807483df02140db8161022a1854034819900121c5c034806b0f2600641a28e2d0921077e126823c836f06640db87ed010a00240ef81ef0d8a23a419e842d00210cf60048085033206dc3f681df03de1b144748f710fda1b1447486d3228613ec2818d2721820794387893115ca0e84186833d140907be0f48a2f05be189c22e856124ce2b2c3f788e90021077e00487f10fda17fc30081df0da61b1436888e900963d3c5bb8959214224420efc601145e0b7c3a486010c9211320dbc7ed0012077c36286d10da6066404287f1036e201c40781ef0c0248520f7d16b2422475c84641b78012077c36286d1242a00240ef86d30d8a1fc40db87410da2066404285ff0c0245ac1d191cf03de481c230903116c907be8a9819900120214300916b03be1b143a081ff002e07bc350841303320024042860122d60e8c2ff81df0d8a1b44369804b0bb6476449e8911199e1c0c4ae8bfd21f507be1d19031082a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x293c0c68a3314e602bc50689f713be0aec1c180d305023a6c01083670ad202842a38c5306f6125474289a9008e31644c54367806e02bc527818d146628344fb89df0706163c073c98b1b7204b201bc075149e0634519834f14e602bc06982810f0e339456c885900d201b455084630b422c3405f80e7006d0a0652d878719ca0a04722833f8876115c19f40d3815e01d41a7818d1466293c3f98a6d14e601a40368a5b01a6299474d8a81224228841ad88d724422c321adc01706cd034e53680d306533bdc51042f7887631d2069c06900da3fb43c5845705022c3406988d6815f01d40c68a33149e01a403683b905ee0d6c43089c5141a3d6c05782ed014203145e3898a815f01d42168e9b031a29941ad8a33069e293c3f980ae80cb01b446b8acd00c9039e413902c81cb163c23f821b0fea0ca2057c3b919ca1d2c03680750cb602bc2168069192e2a04349843b161a159c75b80cf249627f437480e501ce38d40c489a515c249a44d34367889e3ada146c5e91cb9063653c818d0aa600b403a834f051a28341adc3b903e10d3e3be8ada851b06342a9802d031a154c53f826300ea196c1dc8a4f14da0bdc4e287f303ff2994539874d129e24945408a5b0e2607fc2f487a50f4e0a3473a41ff95022994539855303fd0bde1b382f6867b314c85842f792162a9c55e418d9dd6283403685530f1601d47f6828100d210b406990410a6a0ef413e838110b23bac5898a7f04c6293c1f085e90bca24944a7896b13ee29cc4ef8a5b15160cf41ad8a6d21a63dfc043810d031a3bdc6ae834f0e8e288417782f7131633d44d4433d8bca17a4131894f12d62a2c03685530f160a048208a5b077a277c492838100d20194517833d0d5e2a4c4d4828f05ee0f5c091863510f201ca1a7c12100e701cc45988a7069e0f42206c34f114d034e00b80d30d590f862a9807514fe0f82204c82302890f8629a85531fda0ef486d82810f162c1c356435b8e12403c416851681a7104c6ca40758c2e186403a8f710fda327403ac07501a60f84004835b1d7a1e1c0f188070d4d0f8603a80d300120f141ad8ebd10c621bc32d8a0f13f227844d5838305ee0d6c89780091d7a218c53a83c510de196c3f88648878b1b4c226435b80121e1c30c86170c260a0413e8a2f1c8a1c3c3688f9881a701d40698a7910d24532069c61300ea196c069802c852b1fcc54040d380ea034c7218a7881a701d43098a7f0bb6034c4478f651d7a436c1408e450876259451940d38c2629cc03a865b13ee283452787870c2e0a547b281e30d5a10340698a5b06b626a43fa891f13890d6e03a81e30f0e1ab421d835b149d0a563c389df052a26a48d8843b06b50a5632d829513ed0d6e22681d9216a1b5452d833f98ea288214ac383126e04b63fa89c481a71cb47f5848708c101d603a80d3001221bc77440d380ea184c069802d14f221a41d78361068209fc42d40d380ea3bac53c407580ea1df406980091f6644ba069c61301a600b403a8c4d14f1034e30b861900ea034c3618a2f1d7629e2069d1ff00ea034c0968408850f2b244c5412d87723aec3fc40d38d9e248a03ac61301a6002401d87ef050e184c06980090fde0a5401d87f1067e0d6c357812d0f1601d21adc9ef025a1af44ca429581a61fbc01d80090c260a54143d107146229ac5058a5913ea199c1ad8287151227721adca59138604b448f89a6852b034c01d8009052a1fc419fc9f314121e2c4e0833f0482269219fc28f069a0bec1e88a6f0702218c81f429581a600ec00486130fe20a52193c80505ae18b44b2430785760cfa14ac78b052a1b44193812d00eb3ea464f830706b60f144db8a2b13360d3403a43c58706208c29a8805067e199c3538b7513790d6e4eb89af123e264a19fc8050fd50c9e4d889ef0cce1c4c0968f6d0d010a56096832710c61bb414a432794463bdc52e4295852a26d419f8a18852b0a54183c99713650a5614a8ef7137a26844eb8383126d0a5677b89ee850f0c1c82d424183b23fc2096c6d31245034e0698241201a0904309802d077229945198a7314da442c53f85db0259090606987f70c26034c12089f7050e436c82286ec850f29b452d8667146614d44118a7f0bb62fcc4ef8dbd0e05094e21d896484831e2c1dc904510b5034e3098a7f01a629b4016824114722a02120c3b914e629942ed8613146607fe885812d8a6a3214223844912d624946cb8a051561034e06986130f1607fc53689c513ee283441182b5069a04b452d8feb037a078c86d89df04230e0c76c412d946614d40a2878b123a04b20ffc78b01a60ee442d888f0fe629b453989c514b639643c5812d952626a208cc6d51029034e30983e1005a184c2ed80d30b6e2462069ca7907c2034c09688550fe6185c30986191332118420980170b66046476983c51071034e3f986131246012c30c878b0b36176c353881703c6005c0698327221a0d6a096c7f30c2e184c30c833d0f160f844e685db0de2076412081ff0d5a1184498841317ee0a542d9805f025a0842120c6f103b21e2c2ed83c51c320844143825304810846378859b041e084482d8f0522510f8630983e10f16385a1f0c3b90c26216c447858507c2385a2c2cabd0b4e2b7a1f0c5ab0772216c44783e110560d021adc35b1442293c5068585131516ae1dc8a910772) (ReplayFast.packedGroup 6 0x1dfc42c803b19de2b6400d8461100e1a92009c0210fde004a00dc03b00121244437872e8027008400480750026019c00d8775005a37443a580be80cf008400480bd0da200ec016801308ea01d4033885d10b21dd40ac83810862318455d848f2022011c3f884be817b0084004807500ce21643ba802d0d8e004c42e83bf0e96039401d89f9057611d4507815907022aec49e82f101ce0b5c0de86ab0d5e1b4c05e40e78a2628d2033c06710a6039c016802110d6004c01d800900ea2f7c630812d025507c667c80f4825b01ac09688d71f7e3dfa096c6d108a20d74808412b804221ac03a802d18c22f7c073801308ea01ac01d80090256235c7bf814f141e1fc4405880919f203d42a2412b8da211442458599126a27e2086c41308c1039e033874b005a008443580bf817e2942072c31913b902fe53a820b14dd02f6363893a80cf00840098075003721841df806b00121d243c74013804200ec00480370036004c437885300ce18b47b04013804200ec004803700ea2d34007c0130022003a033c01b0042002401b885300ce1b445c640678042002401b802d00ea2f7c1f1886b18c200ec00d886f0782214c05f8bef01ce003c2828067094216a42ec813d0fe2022c17180bd0d521b4c375400f801e3dfc0728d9481cf1d0401d85b10b5a039403384a1021a017c09587f106f2039a095c03b00121b4c09640e7855e090a072c00f155612d205fc021007600b4004803700ea2f7c1f1801b10de0f044298461157613e42a387f1017e00b4010803b001201d458f804b0cae1baa05fc31306221baa00dc021001200dc03a885d10c221ac3a587890036003c00980110da2244a016c7ed004329e405f8a4f005a01d4073862f14e600842578fcb0876114c30f402181ce02fc527802d006e01d46ee80210bca1fcc1df8ce50e960334586843b14ca18bc52d8a810cca422c0de8696804337744fb89df00422c34061815d131607c43fa8a0d15c62712010c7f308760a3474d8a650c5e296c540866517fe27dc0958a0d13be0a3474289a9070600846ee8ce510b205747f18ad90ad22af441684630b1e36644c581eb05f205c4072828907ad0a366ee862f14e633bc0ae902b067e2c32073c0bf13ee293c0168075051a402c6728859070221a45068479052a2c3406280e6852b402c2168858851b01d401680371bba16ac6728ea10f2229cc3a58a6d017e293c81589f71046393c51084571e6a3f2a05fc02d006e01d405f8a79076e217482b859b051a13f41f0428da0ae377414a81ff9d32422a05fca79149e00b401b8075051a1fcc2cd8a6d14b629cc1948b0d0ace07fc6ee80bf14ca4484510858f068902fe6ee8491017e319c41485b083ff02840ff8a0d077604540618b2b13162f1c4e2432994e6166c536846514ca0ca489084531441119622f845d08ca3772316c06b08be192c2508fca8c331b0c3524479a01631c467243459d6e319c56885b5105213f423c40bf88be159c586878915ba01ac05f858f068a1bc43524613818639322d5c15d02b22aec5864079801e2422016c07500f216ac527802d0efe216430984af218218643878a731b8a1ab421d84550c3f392c510461380f216ac03a802d006e29e430985e519de2b641c0877f13ee18bc53987f5138a277c50690db22020aec6558937037a26a435390430d5918662578aed218224e46e286a68c2f023467a461399de1dfc4d642818eae0a022f4c19b03c91796677877f077e3d822d5c079006e01d42cd85ab14c1166e2cd8ddd0776396c57245ab8f0a12bc54f85b50dba043c8f5459b8f0a21642578a9f24b220b4118870a8a2f240c0cb81ea8417288c7278a5c80f301e453c412d90c20efc4ad8a9e80f301d403c812d005a07fe4348e52825b04b403c802d00ea346c3fa89c5141a29fc3f98a73076e29945368a33149e442c52d81ff0e26082a14ad057076e3a843c8412d80f200dc03a802d025a29cc146c865231e25a2096c28d220204b2146c079005a28cc4ef910b14fe04b45368a65149e01d401b8799065228344b5894f124a13843cc82950a6a2b14159874d051a1d3433790c286531e445728ddc851b37cc5938535051a0e2454581250e2a187a092cdf3164e1e9c3d2812511650a060e48f2a80f301d403c886910ba2d348e4407980ea2c4c539828100f229b43f98a5b025a27dc5068037123e26a450681db0652377484a8b6b13150ca628b83288b0b076c85a430581820c1228bc1db213d0a4e1c18f4a85031fcc03c90db146629b44ef8a5b13ee14d415d840880f31fcc14983bb006e0a0403a8b1314e60a4c1dd85170b0a01e45368a5b0cce1c4c3fa89071351161601b86d51719006e007801a8a2f01d45898b6488ff0754106434590b20d1403381d50d5a10b627c83e1905216b21a2c8ff068a0f8a1b3ca7300f301e44d4429380ea218401b920d05031e246ee418d94e6034e4ac8a20815f28842118a5a80cb2a5c523401b8526004c00888eb187a23dc727801a806f00dc0048075007601a43c58fed10b20ef41d7880712b900de53c8075006e0ebc0f84037815e27dc03a834f031a28cc034806d141a00dc8c083bd0f0e1e2c7ad80211fde36540328c53191e104c5868567018a262c2d0848f009241845b589c4806f063451980d30f0e339401b872d223500de01b8075069e)) (q (ReplayFast.packedGroup 6 0x54c8848a2e90c7100c1fe81fb1df21a9a42ac56f0ad2115c2d0485382c2326a426c87f02fe3f441fe484b8e9e29ca41bc6cf054e0852394c76d0e521f3c416c4cb0e0d20a639485290f95208e1af83a507fd205e0ed86cf11751de63bc877702cd205632f865d0a56167a409ccc30add201e2f88a428faf21fc58783fc8f6b2c9425786110b5a04cc3c08d27122e368c55190c68f4b1154598478f903e209451b800f144d1d7e52e86bd13551d2643a8ee88e8f186c30e84570232059a39dc24d05551cbe00c805d09b63fea396c3bd077e2ba40b3472b9b8a1c3a0c7c0471ac2031460a8155031d1c5e30e861b02cd09c6422827110911c5636586d319490ce618e8b2c820722e444a810306711c2e0b3860d1f151c0e44288188df30efc0b346dd8be2243a34bc7eb0cca2452346cc7110b6140c42e465b80da0f2232bc42312f5192e42687d71095192602389008c5f0e8417645f384b20ab21c2c4a90e6617341ea8c4082cf18bc6ee414d854e1b9466d40a98202059c1c285f301520532245c81d091518d61d682ea8c5f1fb47b8462d8dc62c52313c6cb1b05187e2c9861e8c4317c45c3461f8dc2381a301c1a903e5179e02c8231201d11d623a8a508bcb161c59d45ab827e175a2cdc029009a084a21ec443087a290a2bdc56502be0b7a2b0c58d08ae1b442a2c56703d20b7c0af856a8a2f17846144505a00a1aaa27ccdb11b92030c83a41b1950611740ed86c9041a16147f78913199606c467341398cb2198409c807a893312643af86f8897f22142c98cdc8977179c2ee89e3001e274a250c75318b9124640e8844891717c4848440d86a2103223cca7d0bc2290a1a7ca5113c2290c1a78a3488ef103c71c4475941e278453e8e7b14850be603282f90a9111ce21d8d0288cb36d40078242889736cc63f89e48887288c2118a5c887314a452244318cce3eaa217c9d3071a2802216c951108910ae63f8b3887c710cc5d143e18c1639aa1becfff22610de67008ca106850d7654e89e5108d0d3e05588050af6311a1a2c71d1e4d0cfe388857c865310fc2218a8c8633290c2dc8a5085f324b450b8583130109766b082e905ce182c3038b48849f22441ac88a483bb1b4c1ae41b3852e12d205dcdc503b902760af82ae8007227447285351b2e156464580030895018e2398cac8073011c18e820b00c6163c2ca803880c7124c7f4845120d100e60d98047063a082c901806301763d3c0bd80390542240c12d84028073480c0318047063a082c05d8f4f074a08ec0ae817b01e205640b083b1036632fc0ed81fd013a00e409e84510d4a0cf43a585af12a20e0486d82f8813b327c0ac816121b60e0404e8017049e29e48078a5b146627dc00d8a6c849f436c3a586a3067a123c29885af063102ee10d8219054206e2031c063076228ba031c473067e011c12e81b3197e07f418e820b22760d1480e83a502c2056403183290176017c217868f1c2a3dfc127434588e60cfc023825d063a082c1a2848f085e017c01c821906521fcc1d28f7080733d3c05d8038868b0cfc18e80470d462bac10d8219074a0a84194433f96a62a0c1d58aea865306cc65f913b008e09741c081fd063a082c90183cb02f6057407880630132017c3f9837d080607ec34690b50e96286c7fd84a90633254417cc84d14f506ce0fe8047063a082c90183e907d62eec10d89031e9e3fa40ae83a5076205840ac85990b2a163c0788d87111206cc3f981b884bb1144215848e8367017402c81b3013a005c801848f0d46403c25a8ccf0b6a093e4a8894d14f507f6023831d0416480c15390bf12063d3c0bd82f900b20974127825b036607f42018fe902ba03c404e900306321a8c23b89ec8633123c3dd8b3085f3011c90182a7063a42fc48181d505f205ec5dd820b00be06e405d8be908a210ac2478319005a100c0ae813b01e10c663dd88da81770c7404c80ba85f3016c02e8527037210bc39c8991091d0b8e18e80470a2e086a157c621001e189a14ac1811a3d0a365398a65156229b2012c00f0049090e29b8535144d082e0ec829b043504b622a8519091d04ae03680690536086c5a483f8817702ec0bd8cf4824f335c0ed8f66817b13dc281866080f315a4061807880cf06f43544037801e18442b0885680273f6c52f400f801e00dc009860310da216400484910fda20dc033400f806e004c301886d0012124403a90dd007611d40074067802600dc301886d001200ec42c874b21ba1fb438b84bb141e1fbc4fc89e1146a29d453786c714ba3bdc66a87471ee500de0098067006e1e140938a78806f00dc009860300ce216442e87871bba02f453c40bf8e5624bc3e640bd817a004a033c03700ce02fc9198a72817f019c01b879914f21244009860322c1019e0338ddd006e02fc53c400f8026180c00740e7876e2172072c5950cb102fe009860310ba02f62e48fe280cf019c53c40758f162162033c0130c06049c1a7878b22c100de009886714f100b60bd873a80431df45c8401b8a6a1022009c0210fde008403a800900261dfc42c886f19de1c5c016803b006e019c70f8ea7003616c42b480bd10261a9a00dc021007600dc03a8009002633bc3bf885910de00b438b80671c3e006c36886a70b6202f636e91171b8a1c22033c5e5095e349c75484388037008403a80090026) (q (ReplayFast.packedGroup 6 0x1b4c6198323001e00fc44182a71d163d242d685b11de22e54531816702b20ce2009c0090da61fb400787f1006e004c18f8883054e3bc403e80cf097e3d2474585b10b5a338c5ca840102b2059a067cebf0caa167203ec0091de207741538883063e3afc36985890b1a2df4745804502ce01fc31686150d4645bc2d84013806e002400981fb00fa374482f86150ef101f600487f10026077401b86d300fa0a74067807d008a044c1048037053a003c01f82a3047e07ec0ce407d808a07ec3f88009002600dc369821b0332006423f807d0c2a003c01f881111ae15a20ccc009033216242ff8b3f04f214ca0fdc0090fe2004c0ee80370da607540ec80ce822700243f8801303ba00dc369829d03f608640ea80cf8012003c01f87ed02262df484780cf120107ee01b800f007e00243f880130da61fb40fd8ff10f7a2064067c58923a1004e3f880090da6003c01f87ed019e0114009831103b6379c5dc88df04aa06e2009c0131366272447a89b0802710cc4c780131c1228da067c7ed0fe2033c01b80090da6003c01f879123a2164c440852b103207746678995082110ce219898c88231a9c10087d2819f003c53e40378012003c01f87ed006e033c0ee8d6d082210ce4fc8a35141e1a244f044119312263c47f897712fa25e43fe8c5a819f00dc06787f1001206642c485ff167e09e62e590d283331fb4007803f23a100de06780150fe20024369800f007e0c7c01b8199082209e4219821d10ee01140b386151ba110ce18f80150fe20024369901b0372016404f8fad145e062c1fc4199863e1b4c44284bf008a07740cc821c8823002400787ed07cf07743e44279801218446e885cb01b500de14d8037110a033c00486d3001e1fb40ee87c902270054089816720d607a413c41138c2a06da01bc29b063e033c00486d3001e00fc3f6881903ba044c4a68015006e06dc0b3906b04f30a5c39041b7802e01ac4f34113863e1b4c40c8017001e12fc2c4811303d23ca442b41138542454c25f80170da609e42d8829702260f9a0ccd01b10c5033e3c8800f007e002406788d103321b4c0db86a508a2104466787ed14de29d48ca8dcc84f30a8487541b7801e002406788d104f20664667803f0da61e443a581b70f3a07642198451008a104410d831f06b906de00486d3036e003c01f92170f2601ac6ca419980121b4c007819916a601ac034879291a30064369908f125a1e7435581db14b109e63f6800f019e0024369803f11a21aac0ed894c819f00243f686d3001e00fc3c88d9308fe075457786a70f2609e450d8069019e036c22b80d11996253206dc7ed001e4852067c0091b26075436980db0b122c1459f8045019e0c4410d40db80121b4c6c981d50d4e1d2c23f800f007e036c06884bf199635b435cc44b0d7106de00784a5036d253653e8ccf21ee25323c6c40307f6054c767441194e2104453b41b7836e1e340d9492d88ba1a920dbc4fd0f26460c03481b68f231e4400787ed21fd1e463f6879080eb21745a6807507770eec0b34791949629ba073c3b701ce216c281914f0f22405c13f896706920dac044811a8caf24b444985490cae260a128c2a504a21f0a541c06b02fe182c8094a6b82a6404a30dc61b1fbd270e4e1898c9497208452149c19382292a4e1c89314a126f63c2878702cd13a64e184e9137924662dc8d731232260c77b897a947f02845e349c1930e28fc6b989c094c307545824a59948e1e4c0358c6c948f42b490c4a2b84fa0d4c0868084944f15c42a54a1f8ba22c3a175c0e105d5285e65b8166941716e4651439b80ba01642ea839a94130fc40bd8959196925fe4bf89d293730a9470e497f947626744dc8c7312fd28162f08940940301ac034879693fb38ec4fa80210df1022e0458d9293eb3aec3078ea093e7216c0b0885893df1d2c42749eb93f60ad44e449b593d627cc4128a3e93470e4c8ab4697993e1a5c4d148d38b1a1b4422b8dd11197140c48044e99dee26d2203c4e9044a234c46580610bee101a4f6c85d0762059a4f2c187110e100a4f1c0210c1927764c0885a939b414c17249af99760dbc7ea460d97263e5c30649ad830e0b2e2ca8662849f3b1c759824f0595141628286a4934f00d44ef49a186da266643f88388c1b18340b34997863211e461449958e960d724c9c161055d183e306860e9323028476849818a060aba4b4c5e11c190aae1fe840304ee0aaa307c60f02cd257627f815f02cd08ce0ed86cf0465256e187909291bf006446f49598ee21dcc0b349519d660b1c76382cb05720d64556493b82a6054417641cd8cca19ac0e6465b80d6196a20ec895083a229a49cc5e1109d24de38484fd0e1924d63c08d3289a31c2438784d1096524c60b08166925f0ecc73c46bd851e1af40f9492380d601b41e3491d8a6e290a140c8030501246650f8ca314b10f261a3834102b20f2248ac3bb0772059a032c5490fde0192489c2b31edd0df61be8a6686f333e41bc490b84720d1a3dfc8870f7d24261d883af02cd0f7e1ef90668313418c0348188920f1174481c5670c0e24062b5857b0acd23fe4c7874f130d23de0f482de8e571dfc3958e4491d7262c2c18a2091cb057c78248db874a0d0244ec7810f06059a447c3a502cd21e602f85d505424782431c86310f20fec14d81fb11131a9c106879290f3) (ReplayFast.packedGroup 6 0x276c2898cf680e301c486e902b10da003c7b4885b10b23e9436989a5133626744028cf680e324f40a487ed10da21647d286af0d9601c20a4c86d10b501c681590dd0d8e27c464a402f8fe200bc549886d00e20ef41df860f169a059a038c2b115261fb449e8f5504de052417a807085773de44c6426f8b1228d20a4c5970fda2632038cc9f08f900be1588f9310761624232862b005e28b43c7807121be1fc44db8a3503e21fcc5d340718b122a4c1588f93005e165c4be83ad13fe1fc44db926d1c4d00be3f68a93005e0ef41df81670c1e21b420885890b263f7c87a402f8fde162441d84650b26165c0178a1914aa275c7078982805f162454983810b26165c2b8862b05763c7c3f687991076119422685db16da261c017897b139e315449e402fa1be00bc2268665088a1acc2ae826f00e22c240a488b508da228c4f084450c46331402042bb95260e042cb82bb130a276462a839685770ac47c9800f10da15c42c485970b2620ec23290df143a30e423582bb089a176c332879b1ca228523cdcbf91c5111ae33289cf084611142358e290f362f12158ca93076e0fd441d858908ca164c2cb87ed056128c61598cf6943b43cc5184987943a261c70789da95270034548c86d0e6340fc39843f590da01d603a83f50c1d0cf641d833c95131b4c5a943bb8776217253bc61302cd29c61c88d048d33182c7a8426f8d3209bc3494a6380b614a426c8df894b3221c1538a4b8a563f72503c67d0a9d279e4388ca913ab183c42c49bf8a42059a4dac7fd1a051aa636781db0d511e963bb87a4936704f42ec49b18c2a18440b349a38f9a34a43cb4995861e3cf24c7c56b0ace030c47b498989aa14b24bccced108925de3bc87ce92cf1654770494d8bf63c624a3c3a90756059a499c6cd0a421f2a48bc45f0acd24261518fdc8ecf18dc31c84c317b51326452834503561a1a260cb610ece39ca20ecf6705c9015e02984c90982107460d80569197162c46540778b9201da47fc58b150923d63b38b0a91cf21cc3b7885b10b21c1c27d890891bb1db445d80bf1b89235e36782a71e021f3c4438de291a717dc1c88848829b20cc0a6460d90ea3cdc30648d1830e221c19c48cb861607ea43bc9090e2e2172431cb4b08ae232c54d472188ae1c8242bc52b110e0f8c3bc8b8c9023076c5e683091ecd1c0e18687028f2713ec4c941998b2e221446e81870642066407c86630f26057c27a86288a2f115c8d644338b72145a208c43308211f260c3830b08011e1e3c389b48d7727f43b787271582446c4f983c0834f1aec38f81a718390536153852b0dca05343ea87270e6e1cfc59e8bad0f7e061428187c307fe0a140b347bd8722331a3cec75b071e211a3c9c8850012165c46e8113030e180402580fb0cc6401c8ce46258626036c2c880c503ee00242b58d6109fe058431241698bda05a23c3c00f2289063e187858f031d1d8643384331eca1cc6307885c8e572c4c3678b210d1a033a20ec50b0d0219fc0d1841c8e43161c481470b8b16358235cca510a2229d234ec83b0e61039e00780e6889b154c2264385801e0e12329c81b134510ae167842a88ef006423b4631856618c2082c7ed020908263bf8208893319b424c41ef822207ba0b6c58102d917ce3588afa8b971ff468e42818d620a0208dc8030ec1042e0858d92822304446c940cb8196364a04cc0991b25045e08b8d92802f005c08d4015802a046a068c01501a1121e7ff848714f916762dc88e68a67456451a44bb948629442ee8a3486fb458c23c837c890f27848ea8b71141d11fe0c28da688df1a7453e444da1be3c8c86b855b179202ac4bd44339eca0efc385441190da217442d87870c1d0d8e2f889d1071a27fa19eca7d22d21ff451a42ad889a090213cc9331e76364a12ec9bf13f108d62b4856f0b0e118a008c011046a0212120c1670f022e3211fc58716fd02261d08e55006a0d8484683fb07fa346439d824d00be2d5479d80891b2608f4779873306c6121a104c9170e5507ee062825c83e3199464941b9835230ea0dbc49d011a1f9a0ccc597064230cc0c386d10da63ba47cb804b0c1a3c12089c5990da2206206dc3130b22358454281131266036a089c591150a117c6b08161140d036e84785651995033e0b08a2e810f1fbc004819d00261ed41e28166809b087410c804d04ea0ab42f9805d0e1a3fdc19e403f942206e402e8e1c806f275425d89d0802700240098087006e1d2c12080ce806f0024369808700fa003c0ee8037007e1fb43c88198819f1b4c03e800f171a1a9c35281d508a2364c0db8605224d021e00486d3019e09045a9800f007e00243698013006e07c40b3808701b61fb43c8800f16fa044a043c6d30646165c6b48601052e11bc2d68547010e194c07a41f180260c8c00486d3001e01ac0fd859703a605f430287f110ae2aec0ab81f083f7003c009819d006e00fc3f68791001e044e53e8ccf21ee251a067c03700260024007803f0fda1e443a580cf0ef2044c0cc819d8b22030c7584199999e0d7453e41138646030458f40cf8012077401b801300121b4c007803f01b6165c6b6800f0f221ae42ff8907167e172c46b4037802600243698c33006e164475f80db00fb234c5a5403780121b4c0098c330fda003c01b92410fda004c01b80090da630cc06d40378012)))) (q (q (ReplayFast.packedGroup 6 0xec1ae419d889614ca0b9c155078a1b4c22e845f00fa059c022817302ee182c2c483e1019205440ea90131016418a0bbc1dd009a1fb43f88475007623a20b9c3c502ce07743f6804d0da61db445d81d501920f840b9803b0c2a11348d983c3158e11a42ec41738fda03241f0847482ab10ec0ee804d078a1b4c1918173069e1a9c0de81d502ee074c108892d20d616440ce80c30ad2056c0aa808b01f202641018c4b0e523fda108cd81199e251410889ff1e5a280a108c93d17a200dc25541779b0205dc66787ed127a0d7401d8f93141e08444f0435d9486283c4f08621146905de0bb906a869f1fb412e8d810e961db43c0816702ee0c5e667835d06c506268a8869c82ef1fb42c880c310320f84445417386461b4c023845108aa05cc3b686a3031105ce02383230b321b4c1e282411fd232fc3f887ed0fde013435381d51f862ec407b817702fa0de44458c4b1a260dec38486491b0e3aaa026c3c50da6003c017877f062e2a2435286a7087607542748173069e0c8c2bd87ef0fe21e3c026802914221c223c7c00f005e12ee4a28a350976278440289648af721ac0ec434f8da61dfc0b983c5151213a4017800f069e1b4c3bf898d02e71a940b9857a89d31dfc38b90d1101213a2026c04700991e1644383ff0fa605fc29181668eaf05f433142bb90e2279c654877b05751d3e153874e829b053452c474f863a3f9239cc10b00bd136e17284db05d91cb640d88488ddb1bb44b541b5951e06d2376c7ed12dd02fe3b687270e121c1c3e687cb017e09cc27884cb0552059c587805f107204cc56788dc8dc7033483b46c78d5a41dc17446c5948626d451a462d82fe19444ac9112843b08c41a341978542017a01fc31f11060a9c371862d0fe208740cb803e8a2f161c28b4697a2da450418481db106d187e07880f50b2a012a30ec18713ca148c69487d31a56356c3d745d7910e1f222d5c0cb0115167643a914d10ea0ebc7cb878502cd15b64a7892515190ebe42d8859075e183a067c1e9019d15767cb8959229a2752298c6cf1e0113760ee800889b70c3c75c449f822a2b3a24ec5090bbe18da244c5e30b3911de06282ed03c611dc0b3447da3e247a417344778b161a6221bc9471d0d10be3b987090456433a1b1c36310890d7601d835c84bb3ffc01d825c881f38244c64363908e0d8c2174243837a1af20ddc6d10b2602ec29591330fde15b4024885708a2125429891a0827f30cc190818708020ff4862825700be04fc09d8663093a122402540ed910a001a074c34101c70ed41d9816681771b84440852b0176038c02e84db1489038e05d847d0b261b8444088190a56038c701865901da05f40c18d510c3e059c20789e90e7210da071c0bb0b261b84440881908fa0c4c6a2852b0fda00bc3f7853108ee103c004861f1ffe16ac07180ed0ad61984121806d017a41ca05dc47d0b261b8444088190a561fb47af8e1101da198c33084ff0fde127c05d83e320e6059c3b686050bae01647098a4481771b84440852b0b26206423e8e1101da198c24f87ef1ebe198427f80e301d20c4c6a287ed005e00247ff8ff70b56175c02c8133148a06ec7098243089e182c045816712c6481405d91cc8487400412186291a2e1a5a24fc05d09ba291223ec52b11021b842c980490c3e12542078a630fde10da18dc417128504d63628135005e35b209ac1350636358a192c72d06490efe0ec8fa9171a202c1df8fbb10c10c6e18d855d08fa1d2c24f86ed0d8e1fb4507893d03ba40ac35286a71f522e344d5891f08a207841df81ef1f25127e3628135093d15ee55480cf1549127e3c887ed0fde24f47aa846513e22014611431b8fda04d4376800f19f629445118319146a391c521431790de076642d8fa510b105ce27f8aa8826b157409a8173064215843f7831f062e1fb437541738aba11f43a58b4b08fa157409a87ed0e9624b43628a7d10de20643528f29175d04d63f786c51b020c6c23e849f0aba24f43f8874b0d4a117c0b986a7001e00bc274861d0e2e15ec6d681d900961d3c09a80f88e9f25fc92d8919138113a6352845f0ad221840ae8a2e893f15743a5817308fa1a9449686c51e521fb4404885914f90c6e3f787f10dda00bc3f6800f06320c6c24f855d0e961d3c3ab84e924b6247432b47578e8e37423a7c7ed12bd1bb63628d6c86371fb4191831b093e33ec4e389ab1cb240aa2aeccfb0d8a00342ae46c790de3a02362ccfb0e9e127e3f68a6e88fb1fb423e86c50d8e1b4c24f8a5d13e226ac7d58a228c471ff43de455d9f1e29a224fc6d108fb299c53a874d14dd11b68ea8a6688d71ffc003444d8da60f143b68b7d1362295c0b344118daa2ee21fac3ad0616061c3e483fd04ae27321dcc6d516a504d607b81351c310e5e42c885b07721c5a03ac86700e90aee30783ba805f1fbc01740718eae127a017c2bb00e200bc436800d0eea1e2c3c48a910c1e059c0358a6a857701c415d860f0f16003215dc2bb07ea003215dc071072e0a141c08411001a1dd43c48167077e24f47c982b51ed221b449e87ed0fe23d5451a8a6f057632fc4a54411a1ba00321cbc86d10b90ac6142917880e301c4006414990b621641dc860e80e30fd47c98071056a24f2038c071029109be84e89f31722059a0a4d0dd205621b40078f6910b2183c37689d113a6) (q (ReplayFast.packedGroup 6 0x1fec7c182e88bbb293c51991db0bba003c520462193521eb44ef45d986b2203a2e2c3ed06b915b61e2835c81e31bb42b6405781e21bb402b44c98dda13222bdc0f10dda1d9a038c0f10dda01c21cec0f10dda0e72203c0f10dda101a206c6ed08190d163768344849f1bb4078824e865303c437683288a8f1bb407889508a671bb4078876a800703c437680028a5b03c43768aac80e703c4039412581e20492293c6ed2185142e07886ed10010a463768290834b1bb40d244f18dda45da274c0f10dda22ca256c6ed0b890f9637680f107c912ae07886ed1b8d036637680f101b1127e37680f117b911a60788e3688c303c43768e60889f1bb481240338dda00ca226c0f11b7d112e0788d6e887f1bb46bb442f81e2142a205c0f1081510b60788972884f03c444a440f81e222621f6c0f111210f9e07886ed15150f5607886ed11690f1637680f111610f0e07886ed1155018607886ed00c10e6e376889a870b1bb445640558dda01521bcc6ed11510d8e37688a686bb1bb445240318dda00c21a7c6ed15ad0cd63768ad48647074c89980ba863f297418bc9f108861a0a17cc7d120fe0aa2164c94913ed0ab636a82ac833b21cc30d819c84e709cc39d42598806096415542c390ea182432e42518c0e182c0b342419da20b445944211830e259a0cec85f02cd05de36a84570b1e263a0b9c6d31a6904ce42d885922361c5a081c6070e1503c64a787ed12a502fe36683e280fb248c1e38285145501de11c82310222041c253805e804b01a403580e90791000639387ed10fa1fd44e2902b00ee299401280bf1072239c2db8a7b228200041c284cf0ba213646bc8ffd0e0e1c3452785370e961dc44ac85e100fa08e4930834302221054227843b146629fc74f407d93ee213c0789196800321f439387ed0fea27148158077004a02fc41c807d0e0e1c344ac8103157a05cc24f82510002151c5cc410390fa1c9c3f687f5138a40ac03b8025017e01f438389590e961c34473914114f620e46bc8ffd02060a941cd82510c5a100c1ff8a59171e0eac19541038a6e16dc65d805f149e04cc2f080f113be213c1c08393068627da078cbab1126262a03ec0770fda2994393887d0fea27148158025017e239c8a088390cca01f46bc8ff71ffa14dc078805f02661fac64982b3134e27da078c87d0e4e1fb43fa89c5205601dc01280bf10720a941cd862d0a56444c1ff89590702058442983ab171e438a03ec87d0e4e1fb43fa89c5205601dc01280bf10722af42e78da3085e05cc2d282a502ce2e5c24f8b99000101de43e872700fa1db438380771072133c0788d27157a17242968ab681e31c9c3b6870710fa01dc41c84cf0fda01f446b89a90e12288481587f5138a3fdc3568975033609ec4c581e51756377425684f11ce22adc8278dc480ef01f43b687270e0e235c02587ed13521c24510902b10fa1fd44e28361161e0dbc1b88dc5094e128c26587d10d5a0a7c1f683f112ea118411d816713163ce406180f0804b1fb4510887d0e4e040c41c8077004a173455e85c9137101de3f6872710fa288408188390fea27146bc853700ed05ce43e87ed004a376c55e40778b6e288453286b3084619942a4857111d615d42bf86831466293c0d480770ba2174c43c89a882071fb42118a650fea27140b98103054e30d44d441738fda2c3c0ce8d790a6e108c2948a4f1dfe3ec2081c6ed0fda0d844fb8b0f033a35e441287270fea271415a84b90696299435984230cca1bcc492894f02e632d453d91410e9623d434986950d0610fc0c981ab084e040c6f28334817f2c3c39387ed0a4e1fcc52d807d14ca02fc4d486e51dc901f63b6807c817f1fb40b980bf14f505ce39388e6817f06a405f87ed06c227dc15a834b02e628cc1618177150d06762e683d482ef2c3c29387ed06c227dc15a834b0e4e352c164898b011a163c50486c082e71fb44fb881f0d220ad42a991ae82ab1b94780407d90fa01f205fc87d0fda2ef4332866714ca29b403ec6cd0e4e3c0405f40659fee248201bc15500fa1b4c1e2824102ee202402687ed03ba019401b874b0d4a114435381d502e605ec7e18aae806f12fc667825d1b0200dc25f8ccf04ba10b46c0417780fa32fc0b9c07d00ca055425f87ed009a0f9a03ec15500ca1b4c3f7807d18661fb449e8a350886103a043c807146901f603287ed009a43dc369804d1b020774032807d0e961a9421d87ed128a333c4b28a3480fb1fb4667825d00fa00de01d8f9318ee00dc422407d84ba10b2032c155063e1fb43f783c50da601f40328c330b22263c043845f0632059c061817b01ea023448e84430a9d0196369807d02aa07743f887ed0fde01346c083c5008a019422e845f02ce06740b9803b0c2a05dc10882f90e961a9c0ea91b30b6a16c404584a913650be63f689551f2508463f881550da601f4022806508be0f140b381dd0fda117418f80c903aa3dac10c417782fe05da0cec655007d05ce0b9817f0c1605de2c48885202505ce3f6893d0fde0c6448e865705f10196369807d0fda077449e87ef078a2bbc352878102ce24042b8858902e60c6448e865700c905ce58c861518ce2c5c06441558da60554352878102e624042c4859102ed05ce36981550d4a1d2c0ee804d0fda097418b8d8082ab1fb402681dd127a05540b98d81033a) (ReplayFast.packedGroup 6 0xe741e28cd5051e23bc392402f805e00ec0068a7d146a1ff401f87f122d100fe3de8008805f003453e8a350ffa29d4009825d0ce2021c01f802f0dce12fc470848b14ce1b1421d8978805f00fc0068a7d0ce228d453a87ef14ba26ac3af8065131a15dc0178a6708da1e444f0830d132218b2017c013001a01944c68a3522a215dc53e80870ffa156421d86d119da28d40068a7d010e1ff40174065802600343f8803f14fa021c3388a350ffa0974190806501da044c368833d0b9621243a5813519da0e046a6874308aa11f40f2411394ea1fbc3af800d14fa1ff452e8a6708da3caa076c065007e003453a87ef14fa021c52e80ed1962299a076c00d14fa28d43fe80130da230cc47082530d55019601f8321001a1fc43388a7d146a1ff412e81bd00ca22148b48a5111c240cc4f08b5105aa3b42032c1bd002600fc190800d135629f40438a350ffa09740898a6708da07144f08c5105c900fe0068a7d010e28d4507800d0ce229f43fe801304ba1fbc46c88c90b9621244f089f90e9611b409a838113961b443f88ced1f5211440328b8d12c200de088834280271fc44e3801301da0c4c3f78a5d027e012c8a48173006e164406281f7150a35841748fe91f4500de01f80371446003453e8a35010e1ff42ba890f12ca299c21d862682e71fbc52e8a2313561afc00980ed006e19c429b8443125229d40b980db146a15d46f686830832069c33585c50a9905ce076800d144600dc33881890b2e004c1898a7d14ce1b740b9413f802603b4189800d006e19c45118a7d03ba299c09f81890dba165c0b9c1fb146904fe07680370026288c00681d314a211e44878625146903b651187ef0fe2271c01b8514807f288c0768a350aea003453e8037010e00fc4d586710a6e004c0ee8f8881db00fc4d5800d0026288c3f78a5d14fa1fc44e380ed01b61644542916314ce3ddc21d86b3159503b600987ef0886288c4c681dd0b06201201fc7ef14ba07b401f87f1229100fe3f78a5d14461afc18b40378026288c3f78a5d0fe213744d591490d7e0c5c3f78a5d002613744d587f100763e4c4e391e7006e00fc009830d00121fbc40680ed0bfe1a643da8567128e36b417240ed801200dc01f86cb110a004c18687ef09ba012c3f8803b0dd6061c0cc8bab027e03e42e39077210a251a01fc7ef002613743f88c330dd500de004800d0fde004c26e87f100763e4c53e86eb01b6486c51a40138fe2278401f803b1f2600dc4058597002600342358a7c807f00dc4058597001a164487b8a350fde2974511801313561afc25d890f0876299c0c487f10d9645246c1831e8027288c3f7800d002601140b980ed08ea00fc0c4c3bf14e903b63de80ec82e703b400980370ae21fbc2c481730f5e290a0b9c98d13c228d4055800d1da229f2076c013131a00dc2b887ef0886203a009c037144600342cb8591146a43dc009890f14cd004e01b85970b2228d452885710fde110c51180130d723dec521803b0b31004e3699151001a29f40098d8308760622009c7ef00260c642a44037801a29f44f087ef14462974405885301da26ac0b9803714de004c3388ef714ea3afc42540ed801a29f44f0825d127a0acc17980ed007606dc507846f11b22c7404341b790a6202c19081b711061b2c40c41b781da00ec4f0880b127a0bcc53a800d14460efc19087ef14ba07b402581b7144503b649e81ed10a6202c0068a7d13c21ffc7c98dc3141e0c847c982c101da1c5440c4853801a002433885370fde2974533866514fa27843ff825d184624f2425c881141e39ec528480b8fde110c4c68a230b06202c407c807100b024c402448794fa27843ff84869017201c4f0898d0fde297463989ab0f5e1fbc5118515931a024c2c184430a2920160048515960219c2273c4e7078a14523c8ca6708da203a2ccc9e1001a29f45b98f928a2f010c02a88f28a272d0c6b041d9941e00340ec8a7c887b0c646b88670877f265c52843258a2e00220ecc03b22e23e4a017c25d10890036017800c809b200c60c402f901610f40078d5f03b21fc42cc89c70fde00bc192804d13c21e444f882b310c628d429e85130fd500be3f7843d0fe200bc435880b227a1dfc1df800f0efe1a9c352845508a213442f4c27b0bd107663f8898d100a271a017c43d005e29440078561063228d40ec898d0fe22f2c4e341d9901610f465f87ef0fe207643bf87752279203e3328e34901710f4368800c901323f41fe443d944600bc528857f001e0c643f7843c900f1fc44e34805805e29440078d5f063235c2400c8b907cd171604780950b891ef63f787af806e004a3b9c2d316ad0ec61d8802c88c7118c2808706852b0c7414a41eb83d617f43b987088f5b23041ea414f829e055c07c421b8432095410d40bf8d9a1dd405f90728f371d641f347938ffe29c217bc2f716f1090e0d482428ce335e45214399873219c23b5c4130ed51e3e3ff8ed8819f033c635477190b61e4c38340cf819e3af23b5c45923ed1d9e0368069055d1cee4108c93138908266358ebd074e472427d84ff04111ca61ea88cd03951c8e58789988df32c3c87446ed8e7a20e21c2c38511f61c8a360c1d511bd1a8e46c89e08d3b0b8404543bd877a1be232bcb7d0ef23ea40b3465582d613a2272c81b0ea61fec27288448c9304d44258a6c8c5b))) (q (ReplayFast.packedGroup 6 0x1c56413911a8e0716246c0851516b640a2004c0091bb104fe004813e8de300248d54621801218821b3c00906cd177600485dc8413002410446ef80121cea34bc0090d2d0b2600482c88dd7002442a40f1801203c2374c00922451b9e0048d588dc3002440a418d80120632369c00911d51b460049198815f002405740d38012034a365c009235d1b160048e9a8d77002481e46b9801234c2345c0090d151ac6004916c8d470024880469d801237aa32ac009228118d6004913a8c5b00248df4627801242a2312c009223117e600490da8bef002488545c1801244122d0c0091ea5081e00482068b3f00246d2459980122ef2196c0090659165e00489a88b2700245064591801222322c6c00914d90cae004832a8b130024539458380121fe22bdc009144115de0048a328ac300242d0455d8012262a28ac00914c913b600486e889c7002437844dd80121bba268c009150113060049141233645b225fc217063a011225dcde907522c6c0034083989e14f404187ea894700246ff40db81b61a9213ec453077a0bb2099c6b519290216237872710ca02143b78adb02661dc2042c76f10e2128c42d400f801e31ac0b0860f169209f4722808508261342251c4a310e212ec48a86bb08dd03fe07f835c850f00244ef8287146512ee3b785f8894721c42ae4487801228846788a5a851b0024146447d801229fa23cc70900ee1c1a23ac45d0ed511be0048a7888db1df40b3446b901210021f0c3e1077d004e1d6801310ba114417282830e2d114642c8b910e2d110e338800f1b0110f63368e7680cb003c338403b82de1952017c065007600bc430410182020cda21cc3931639089640082248793200c61142f189d20bc41ec91b906ae15b20fbccfd0e1a1c241e484fd01d1072e3a89164832b0d8c47841118c6e1564271857a800b072c0ca8005097903ae0628d610ade117461b81f705da332c075869d022236b220cc45302cd103e15c840e87c33bac38b43bf90d23bac5a689ec8777076c49a894717990e8e43e8361074e0e8c75043af86c221a41d38e530747216c4c0815b15850e7e434837d9f1a453443b435b86b609920cec873033a289438b419d90e63bb40ce433d875a21a431a815f03890cd6295858702710c96020842711410c8e185847c86431ec43d988870e7a2cf458785d3030a0ffc32f828502c2140c0b340a7910e345439140a39236029c0518334863f221c18f8b0f0ba214a439e865f07e21f4218fc88706320c7c59e87c1112d0c7e29488871f8e1c8c3e38df48633221c7e788390f7e2cf203bc237046201dc0b384a31dea1ce218bc4d71059065e43f8b0f0fae0fec0c28196862721fc41c865f030a2a8a188c3a3111d0c3643a83ae85e72fbc852881285ab21d43a48f97075e1e240b342c38a4a26b214bc2510e15097615389e481cf219c3b0814901ce21743c5860e83ff3a8456e83bc83770edc3bd8981013a056c0dd41d38516074a0fdca69001e28f20eeca3b001e297a0ecc23702cd074e030839e838b27745c941bb956a3c5c17641b796261dd459086a909fe0ef20d3c45715a506660e4838905ad05ce2c381728313162c0c382c282e7115c3668bed120e032c2b5413f94b223442cf4135863a34b2089c2a723c104361c6878e81db1fec4698d670789036e14b810c818f017421c40bb8e123ee43e840879952186c38b83ba80cb408438b403b8f121e2c0ff8166805f3a5c1de401390ba3eec4ee40098fda0022006c09301d900260068013005e00243f8806500760c8c0dd856103ba243201dc065141e0034004825d14fa021c05d803b03ba1a8a05dc009002600342ed8dd121ed021e00480130ac2454201dc013010e01940068a7d14a2283c00487f1138e1a4412e80db146a1ff406389f9007602ec33840db810e2634032800d14fa283c004825d01b61a8a05dc4670ffa15cc2e58271129a23642768002810f019452887f1138e076421e4065801a00bc00487f1138e004c3f78a5d226626342b08093146a019452890f7010e26ac8a482ff1c62278418682c7056a48ac4fc4087802600240178561001a019487b8a51146a44cc4c681dd1c4a2782032c4bf03750026009802f0dc21fbc52e80090646164c4c687f1127a024c0328ebf0e062bfa032c009005e004c440893d0fe2164c370881906462634295800d22c6097453e8a0f01760c444f0846f0b82456c1a689f90dfa028411f856907c2176c0b38963109e447c7bb4009900e019451a8009001a294423c83190ce214dc009802f04ba29f44e19133141e2e1c4f08f4d16a20c4c75240658012003433885370fde2974533866522c609743f5893d00120c643388537001a270c159862513c100be009800d005e0194528856100120df2032c013005e163453a800d04ba1fbc52e8a7d064a19c403281ed097e1fc450789c7010e0b3c0ee831122c6299c0fd898d01260bf4076c6b10cca1304658879d11a63b1c3944087802600bc03284bf0dce0034192825d14fa278423787ff090e299c22b8d4919da2c42032c00d005e004c19286710a6e09743f78a5d14fa1fc44e3806513c21ffc15980871832299a043c5610025019601780130ac20b3c009800d0fe2271c3f78a5d14ea1d7c4d5802f064a19c4315846704ba29f48b18a6708da329401fc6650982070c42288470bee) (q (ReplayFast.packedGroup 6 0x24c0df859310fa0d841aa85cf0b9a017c1528104837f024c17e892718563b1c1ae867d0896153205bc11b1b02206c3338a9911f213e42bd80b70b6e170c1ae8355037e26544b6859686ab21f492941bf8d621a8c3f585431d8e112a05bc677015e15ec06a855310362a6447c8dcf215e127c2a881a3012a36bc1cd8597118626547aa81a70b261bf43c980b6834f21f41b0834f209a20e43bb898882372a64368857f09f215ea082c5b70cee154471e80af05de13e43c640559532157451f86ea803719dc2c680311b02206c259846f0e361c643338a9911f21c441e0801b0bba17842f685eb0fea2acc08d8105034e06fc1f3822100aa1fac33c86b080ab199c29c835500aa23b425e435586aa0cca0dfc43f06c6186c6ea81a30899069e40d86670eca20f43f58d9b0a7606fa082c393020a3d5208dcab30bba2a646c085eb0bda176c32a8009094621f42c686671b02195400484a30a2a206c3f58d9b0a7606fc13181c30b2e0a9c4d186af0dca046c5ac857b1eaa10ec0d387b18ac2159a0dfc8f907ce03c41b181a31ba9006e2c6867708de12cc01883c1037e006c1cb45c18c2a18440b3401b8b82360440d866700361ec43d9c5770c6a2fc23d8c74b0cce1c443d88697069e165c0d48d651b9215ea00dc5c11b02206c00d87b10f661f6c42747b39b02206c333884f0cf31a5c3d98679132a36ac2cb87b59aca15ea3d9c6770aba1b44049854d178202bc84c85968f632a6408287af8a6e1e3e2dc877d8e261dee6b9855c820b0e1c2c98381020a165c524855d12ea15ec36686570c2a1d9e06686ea803715dc31a801a8e2736846d5857a8d2f2a642c98db9123e15744ca85968cf3067c0d486970b2d186e04a854f0cfa37522e0c5c11b0117be22587ea8b8325047aa434f90fa14c20dfc58d0062360428a834f0cee11bc2c686670062360425986550012145440d87f51566170464988f90e36206c38c85350aee06fc225835d0c3617bc2cb461b835237520dfc61b0b2e1ad40df461b903617be427810586120a9c43e8381020a100402d901905ce03340c545c19b021954197878e8adb206c57b44a398b6164a1e0c2b5072f1fd4559434f8ca63d5208ec15b023909de77d8514834f38a435985771e5606f439c411182de05ac2b6410195661a8c2cf8eb50b2d020e40d86f502021182018c67708de12cc4328a990e2200c423e86d10afe00840ce80870c3615ec041885910b627cc38b8b4904ee069c3e686e50945020e432861b0efa1c5c53b403180ca19dc29b858d104211bc25988650cce020c3ba80310aee008404386c505921faa041c8650106176c42c408380ca14dc4328a990e22020c42d885902221c4c2fb411180ca16e443281110e2d020e54c80650b72219438880830aee00840ce839710b627cc1e08111937641fa041c0650a6e2194388855310b227cc3b3816709ea1f2c35787f515661c4c28a890f0af61b94088859680632a6403285730cee163441084b30cce154c2ee88f90e961df43ba877b0a2a17040b38143069e340404185ef0b2e111c35a80310d290d3e33b84b3153201942dc85730b1a11bc1a7867918010d3e3ba851500ca2a642b985530bba170468084470a7a156c2f7877d0ef6059c3a585b90cce23e43fa8695156606f41a78f55212a1cc6449855c822301942a985dd1a02111c2f788210cce2a642dc80830a7a1c6c47c8edb1fea3d54088874b13021a540a180308223019429e85530bba2a6447c8e830222164a389ca9900ca16e44328b1320e21d9c0b081670ebe19c6602857a8c53114c2b744b38b1a1624389902883cb219c398400f8efe219c84e800f1d7900662f481e50e121c3c00c873309f612ca2cdc3c50689008643281ff00421c5a13ec27d0ad5130e0ad8166883b078420e43c78f4e130c3d4433b8b92059c291865f03062cf441c85b105ce0cec1e340578b2a011c2468dd70a4a147c2cd903701d1013e02780568a8f1d0c2a344799e7e11e20dbc865036d0e8e0ce83a281cf0edc07345a38b4618a22eac5a30ba900562d18014802f168c00b44b78b4612da259c5a3096504762d1811c8b6716cc33845ad8b5a19c22d8c5b10ce11e468d98670822f045c33845a58b4a19c22e7c5cf0ce116a62d486708213042433845a78b4e19c2087c10f0ce1045608a8670894b129433845cd8b9a19c230ac6150ce1181630286708c03180433845ff8bfe19c22e4c5c90ce1171e2e38670895f12bc33846118c2219c2258c4b10ce112a625486708a0b006422e8504898b1e642684057898a015a0d2cb0303491cae3fe894c8a8f21c439540238046151a01cc6d500711e3e3c3885081db207407641c5875a071230ec8870c3911fe02d847e8df30c2c50b4199900606622e2c05d0df1007e00f85c4804b236c012478b903a234a1fac87507e9194e40186528ee321fc4d740638dbe018a0fec6d503f914b6011852c8edf0ea47da43a385760e8a191c9470645039e15d80e68ed71b54408475f8eee24ca3a8c283148d053643f814c8e5f1334397474990e6278a24cc821093108e62c38fe680ef08e403b426f90ce09ba3a1c86513f916d60428d8087bf054c1ef421b808e1b5410d45af8b5e19c2208c5b50ce1086e0ed841104363a5466b473b8e1609440eb8739818a0c3c17447258b122a6428a8e7f0af5) (ReplayFast.packedGroup 6 0x32ec2e98537054a06d40ef817f030e193c328855d06321de419183fb05de0c2418085971566024c37e86d9205206a416382b500de00d472a8015002e08a40f391df0c5d0c8e0bf87790e8619543a58d8107022bac410884f0be2159c2bb41df803611bc65d82a50b9214dc0dc85b7027e0a7c44383ff17c2100c4a38ab30616148c2ae86610126289a0dac8870faa34a432885d6827f006c19181b9027e0a7c00d88870e220d741b681df02e6195c1d5817f019a06c432f8b1b19962ea429481b51741077e1b6813f053e006c44381b90e221d241d481df0e160c241538a59008a2bf44d143a987520f744d143ef9d82059a0efc35d027e06e452484b303bd0db61ae8677027e0d2c00d81b90db61b642cb804b182e1574259806f133e409a0efc06f0aba165c1a5899f03bd0d760dc813f053e006c443871108de40a43a1836106da2c3c053878700de2acc294817f030e0f7c1f783f10cb20c7c3ea85870ef2137402285150caa3cec0f8901b0a6e084c1ae8f5a827f0a7c00d88870e2204fc29185c70d72197c237925507be0fc45878b5d063e464c27e84de8b8f006c191ca1f08dd04fe0dc801b0e9204fc559836d08dd04fe6c08577053e06e400d813f00de0d7c191855d125612ca191c529110e0c8c0c38b8f0a2a197c2bd86dd0b8d04fe0dc8947053e006c38882b508de0d2c4438b0f0a52174432f8659030e04fc2ae8d4b0b2d0a7e00d81b90b1a1c4451c846f0dce1d0c6c0881b0fea2acc14f85770c6a14d42f78361192601ba2f7c887107232ec32286411f9e0a9428185d7928e0ffa14fc88704a20ea414f85d71fae20e22ebc7f515660ea414f85d70aba024c443834b06c22c3c03785290bde487c62b478d921e15da33cc1db1d8917be14f82830fa112ce388835508dd0d7627e85ac837328e40dc42bb822a18142d84105820a059a0dcc35d057606e400d871108de12cc2e4835486bb163415d80651b02206c3588f5500361c442c9920315661bc41598a3908de40a437384b30b921c6438d887b10720d2c49382b311f20d7433c85ee85770e0c0dc846f0b1a006c3f986e705763d543fa8ab30d621d4641087318a6e308a37ec6d30a951bde6118ab2837306e423742f585ea1572209c4131ad5151e2ff85ad0b6204c46488b410ade104c6c7845f096906e60dc801b0706221c164806f0f0e3d542c6871114721b9c2a3867d15ee01942e48d8110720d2c1998cd30dea03f442785db0b6119f6358819d0bf1151e1c0839313ea36020dcc1b9070728e425941b988de01bc2c9920315660d343788f5505921e1c2c681b900ca1ac481587190e36151c1c18679834630ea2a3c2c515650e0e5598d9b003d06e616487870b1a14dc0dc85150d8a32ca0dcc1b90a6e0b243c3801b0a8e1ac43f5806f0b26480c559834d1eaa0e0c16487870b1a1bdc19941b9a4062acc3f9859700de164c1a68f55037240a2333cd8900dd11464348c49075a11443a890a28c3735cc5594613953230b42c945a78bee15a664c85768aa32084267c6c50fd506ce20885b1099e06ca282c5051752185432b44bf83b6222222cc2a7097e20da21fc5c10b6109ae35886bb18dd04360de810c844b09ac11242778b9e09da1adcc5b00dd0b066b085690c260d6a00dc01b205506ee43281ff03763a8a0efc7f7156502de2ee8e0c806334bc2bd401b95321c4433b846f0966006c03780b70fd200c443e87f506c20d5455985b705663d5405c830b0e6102e61d08341206642341fd8cf303bd00c605b87dd0b1a00c46c08677096611bc38d8719153202e421f82c11df60e6c28a443f872e11ba0a2c81b18de1d940a242778b9a017a0a2ca7116660f9a06bc5711ac211f205ccd810b1a1aec05c83970b260e441c783810fba1fa440d8a9911f20adc15c814508fa40642cb80d7035223e407883e7083e10fc3898de10a2905161c8838f028a0f14562835c828b206c06bc7630bd6211205cc7e91532157436887f51566024c15b82b91126170c296854c816f19dc237801b00de16340188d81103612cc3338a990e2202dc28a8655001215b40a2853b0a6a15dc13b838108b2164c35d838d071e0e442a8855d0da20e5c0b882fd0126035c7a087ad01711546062901905da165c0de8f3288b321f43fa836106aa39541a185cf0b9a00a408a85a700be46248d282a502ce045c1fd83ff08b2062c06f856e84ef16340188d81016e09da2a1c5eb109d05160188d81016e19542c6881b028906fe7cf8f54816f19dc237858d006212cc05b81bf023606fc54c85b90a6e360440d86671416152c2bd85430d621faa2a1cdab0aba024c1cb41bf8a6e360440d86670c6a1faa05bc58d0062360440d86670f6619dc237801b00de00c425987110fea02dc1c081bf09f2130435d836106aa39540d383430b9e173401485e9022a017c8c491a50ef2426a260c0eb018a466c2e041bf8e221fd4559855d037e164c26086ba837f1fd4559887d06c206fc2bd81a712ea165a05bc677096611bc00d806f0062163405b8ab2898312f42e08054897b3bc41d981e309470cb4172449f8d6203ac06285c1076613021cdc5931566206c47c884716660e6c3a5876502220d74080925088c31f6c38986b08737206c5388461108d06fe6e4875f0ef20c44082c115068502de08d871b0e3223e438880b70aba))))) (q (q (q (ReplayFast.packedGroup 6 0x93e1b88134848b21cc1538f011a5211b211fc4af0e0d08a608785b0842f12bc30085ac841f12a42d64163910e2c3c1b88361167a287c294910920fe24c405340f981f2239432e414f818605ec7f4814f0c2a058a095c58f155e030c023812b05c6059c1508bfb08a6017c269849281f7163c07d8cf90b660dec629848c840b1d3c37282a705060b8c3bb81fc84071b94153806d0a4225dc17141ef82f61de20f1c87f1976198a0ebc10f0b6506e66118f54804f009c1c141798be206820abd0370685054e2df8548827f17242d6413ba3e20fba077c3bd208d02a62c3857a804f28e40134083822e16c2034cfd30aed009e0548515004e005c0dc801b0e2211bc3a1887b10723604034806d01de18042818607026e020a077c52300da01ac3a18d8110f6197c32c906701c203bc08185950676020e2bb86dd0af501a623787f501521c4400d801708de21ec013883900d206e43a18797010604de29587d10f96095c37282a8810702a40dc801b08de1d0c034879702ce36040048711004e21ec2c690291072145400b85930af61acc0a98083026e14a41bb87cb076a083c10282e4826f095c1a5903700be078c0f781790276157410082031c41020e388801b002e02a4237802710f620e481485150af61acc0dc874300d21e5c6c080090b1a0d2c33685930fa214a481b81e30aba0a5c09f4069815206e400d846f0e8636040048711004e21ec41c90290a2a005c2c680df02a61fd414e81d70e22037c2bd887b026e01a441c834b0b262acc0ab81ef206e0dac07185291e22020c17285db061e243c6fc85630aed07be33681e30aba1ce409f41e3956630bc03741578af621ec1a587d50f9a14a4142903700de0ad424285772032079a0a9c87b2052164c2cb84dd018e40dc1ba806f123e2aca06fc87b0a5641fc0a98a4b0fa20a0c06f415390f614ac83f829d04ea037e295887b0fea0bb4172832d01be0b2a09bc6b50d66165c2bd829d149502a6054846e8263059c3bc83528153009c388801b10f620e400b81b9015214dc29a85770bfe16c4385924d0cbe14a481b85468153009c388801b10f620e40dc8691002e02a41b4825b06e6095c03787f3156640a407985970b42292c3678215042e0c3c02240f3923e164a054c711004e006c43d8017107200ac0dc834b0b2602a4294805f206e0dd40988137027601bc55982b501e6054c2cb859f02ad054e559815319ae0ac475a4153856a07ba079cab3056a164c295857b01e6054c17481e303df0c3c0f3c0a50ab9078e1778ab30b2e055e610902a82a72acc34885a103b60b7430f81298fe615744ba902881e70bb417381e303b60cb40b3804b01e6191c0b140a98e22009c00d887b037202a43e887d50ef21a7c49d865f02c23d5a054c7110036005c43d8027107200ac0dc80a9053a059c094816102be2f3a094c65f02a2054c5e740a98e22006c00b887b004e20e401581b90e8616342cb8a4505521b0c36687b900d241fc0f190290af61c6438d80830152425c1a940a98c5623e42bb85750b461fd45598101180a1f9c09484ac8107197c32c906701de0baa015c06d0a461ddc3e887cb04ae1b3c1544027802e06e400d87110b6e020c291846f10f6172465d85d10ba614dc054877700561d7c3e89029015e15ec151825704aa165c01380ff957e15da013c06d04a2343c22f84b7210e040c2b7855d004e0b844ba82cd156502a600d81b9010611bc28a858d02ae02a46c085c9002e164c65d8655001207bc2f8857710f603fc2bd85c90a6e16dc815810303cd07be3368537048a206c2708e7703421fd48158ab305720adc427838f072203c4112849b15cd068640d87b682af16340548d810012195400d846f197621ec40d8083002e164c38885db1b0a093412b884f07020e1c1a0806e805701b403587770d8640e430c85850f9e116c154825500561a3a07fc06b047e031419a40978e161b4a041c01b0106190432185db0b6e005c2c9858d0e22025c2ff860904a2182c41085371b0211bc65d82990fa21d2c3bc85150caa19b473b87f301fe40a204bc1b90036025c2c6801b0372005c2c980830bb608a441081ef0aee14d432086430b6e1c446c086350b46050c0b0846f19761fcc81486e71cee055c0378387056a0afc15e8ab3060a213c316874b0eca1d8c3e580f10d9a06842bd41ef8036020c32086430b6e07bc114c5c908dd07be2c685150cda17dc2bb85350bb6005c2c98711104202a46c085a3001201a450087d10f961b742bd86d90dca11bc81482a91cee03fe0ab87b700dd02a60dc801b012f1d0c237408394720a7c2bb85350b6e005c2c981b90036163447c846f20521b9c3a185c919761c6438d8d810c6a20842f88e7702ae01bc1c382b5057e0af442786f50eca1d8c04b8337010603fa04bc53506a210341bc852d07ce22f42a780a9012d055e2c6871b0e32005c2c981b911f2038c1b487f51c020d04559822d04520ae415b816703de055c20282e7003e0bbc503824e853f005c0dc801b0e2228e4237874303be32ec43d829f0d32280432685870f961f4415184dc853f1c2c2e4853710f640a42db83350af6079e3698c0483bf172429b85b702e602bc38586d30a9106d63a5813f952a15da00bc01b110e1c4409f8017107211ba00bc13f053e006c44381b90b1a1c442db846f0b92) (q (ReplayFast.packedGroup 6 0x17f479c812f043103d63788621039a04d4014808b18a620e41b0804705de1b5407a810596461c346e2821881eb0734310802902ee15dc29a86f1026a022c2fc883906c201bc2c680f500ca1fcc37386ee81eb16340e68621005205dc2bb8a990b1231ec6c0408b90fe0bac50f89ad0a4a2c3a014c589026a073431086f108de06243588029020a2a641758b0f06c2072404581b50fe61cbc21a408b8d6236043788621039a04d4175836100de207c0e480f50b1615dc2f8818710fe287c5878f5507260bbc0da87f3015e022c32f89ef062d022e2c585710a6e061c43f82eb143e2c3c1b083710c8e047426f84fb094e168c0b0815f080208ac529808a84573ce48d486c081eb073409a86f1030e21fc31082eb143e2c3c1b0836f06e20bbc32e81e30996146c0da91c31ff6059c79c815f01e906d62c687f3036907263788621039a04d4175836106de2c3c50f87f32056034c0578011004e1b9c33f4011847e12a47fd85b30b5a056c0084105831236042c4802908de15ec219810503921bc409a8f550af610cc2e685cf00be08fc125806f045631da125c2311e620c442d4893e84573d542bd84330c421bc42e68b0f0b9e017c09a82a1045e08fc2bf85110c5607343a587070e12179c25885a5045601bc0b387f312823f0c06980af0bba32342b741058c5600a40c486b11b0211bc09a81cd1eaa188437882ef049600dc11f81050a5e20e43f98b0f095216cc2d684df02b644aa125c1891b0216242bd81c98b1a1924727902a820b00dc0378393103e20ac11f810505361e0c38a91b523860fe4254818100bd04160b3817b020a2cdc2d8410582b604240ac85ad1d960b7201bc361006e39043c08311020900a60c486b11b0211bc2bd8589156623e409a81cd01aa3d5431081ed0de21454014887f15320a440378361049640ac8908ed50b1a15dc67e81c90b7217042d685b1095e1e5423c41c9879a0722125cab311f2073406a8f550c4207b437883cd0b6e0c340e4c7530d6e14441258e7f064615fc0e48dcf038e025414484c708360c9423843238ea63c2a186c7530d6e1bcc0138bd8839315fc3a986b71b9e152c3f28c290bda0722148c5151afe3d52144c29105020e12014c515031236042378f550de200a41b0806f1afe1622014c1891b02162428a87531eaa00a410acc7700dd00a62c4857b0de218840e6813508de0bac54c88390b6e06246c085150ea60bbc3f9902b09da44842bf858d061a0c4449b85fd005208541448724861b16242bd8a990a22342c1fe41b59eaa2acc1598cf720510626032846f0b12062454c85b90af615fc29b8c052055062609a86f10af6073431087f305d60b5481480d3143e14543328189036a0c320e4c1c70d2a1a4c0e4832880f3162c7208078863318142d640379c823cfc38384af096212a4188816706be00da182c75b0f350c061cc8cd90f36211211fc781047d0bd63678d2884070b7438341fd83fa01ac10142eb90fe478441c82a119750b86383837f05bb12a402f407984a201e216dc20502a90b4618b81e2849f21145268636826b1bc431081cd026a11bc104c2a7167a21f412741cd9eaa0bd45594135841204d42bd81cd0afe2a620e6c1cd147204d431086f104ae160a15fc607122d0a7e057867e84af061c2c5829f0281082623781350af6162437886211eaa28e41048d810d6207341688a990a22063406a871103da0afc12b8bd919b21d641e2889f015e495a168c1870b160504237829f8e6a0a7a059c0b3016203c20e6c6f1041236047aa86b10aee11bc15f858904ae2cbc66481cc84af0afc1cc41cd8de208246c086211eaa28e48148ab3026a1ac42bb846f057e063415988f90e220bbc1f38257039a1fac29f8541084e068c34041cd81aa07b41ea88cd07ce15dc47c83cd0dce10bc0e68aa30e6602c408f840b05a2065c1c082da85a32a642ee89450c79095e51c8135031a15ec559858911f240a4388850d015e19fc3738aa3023e30740d58362841311bc378886904ae17e40328a39026a3d5455982b320521c4467b858d0412121c28a425780ca28e47aa8ab3056640a4378846f07c21b1467b839f0b1904d65598a391eaa1bc409a806504ae16343a086e705a20f84362875085a304d403282570b1a208451c86e705973d5455982b30aee17e464c42a98a7a16e42b98d970a96028430b425785de1bc451c813500ca3d5455982b3205211bc4348aa312e208240c083fd0a6e14541d3839f00de15dc4128e32826b18840238a390de20bbc12b8595028211bc07cc18710fe2a8c4b8813510622bd414d825101f105060c381410e81095e3588d810b122acc51c90290e223d54378846f05520afc12b858d0c921b9c133c67f0f4e2ff463b868117ca1bec48282670346101a12bc6f10c423d5451c8d810d6211bc2c482ef154625c412b85cf0595095e15f8a990bc22d7c28a817704ae15da165c181008e0264165858f04be03ec83782cd8aca16c2165c06f15322dcc2bb42a98de23604237858905520afe40d881f103a16340378aa312e20af60c085cf01310aa63108a39098a05dc2bb8a991b023d5412bcb5105a236a20a0c87f04ae1d1426b81e28133043c4858141013212c42d9429f997621fc0f1847f09ae017a141c0c304bf163c557425b89ae026a12bc2a104be478212acb5f0a29) (ReplayFast.packedGroup 6 0x1bc4014857b00ba17746c085f90aee04d40e68f550c42111401686af0db640a43b9855e8167017407085dd013a01946c08029026a073431086f101ea251405940f583fa08143a785150bfa3834384858c816700a431080fb01ea1b6c05940f581c2027403287df00ba17746c085f916f502ce01486f1026a188407082a70f9e378c07a857b0fca01742ee809d00ca36042fc85771eaa1c1c2c686750ce6156c22080b30b5a16cc13184f5098503ee01481350c421bc481486e70cca166407bc51511ae1c1a07ac5b7026a038404e80650de21f7c02e85dd153236042fc862100520a9c12740e18de200a41778621039a09740c3809d00ca23440b1846e81bb0b4c34d409d80ba1bc4014846f0002163404e882105950276237800114721b9a04cc2a7010a21cc1d882450db61b9c2b4405d8de200a40ce86f100520174046c00108dd016e2588706805b0a9c3e782a71bc6023402d851d005a01bc63b874b189500b61538311189625643dd802c811b378c70e87bb0e0d01760468029026a073431086f105de026404e805d034e11ba02ec6f10c42073409a80290132017429881ef1eaa3604037839305de1bc431081cd026a00a404c809d15321b3c2c6881b0d62023415385310faa387419c874b0ef2378c26a816102b224e42d7409d8d9e0a9c4688fe10c3a1de4158860b1cdd02666c08f55001208542c685150cda360400480290de21ac4046857b0c420a9c7aa8ab305660734177846f10fa0d84815840307f63e44188856d087618442b380e10add023631086f1005204d40e68063840a055402ec87d08dd00a6014846e807305ec1414029839a188401480471eaa04d437882ef011601745878a39007220e44348d8100c6023404e857708fa090406e815d0dd2026402f8ecb046224dc18840dd81162a6401b811c813b0234358858902ee145404e858f008e03740c08295155e03ec67c82cc81bb163c0bb804700be04ac150812d045e037438680f709620992046ca99008e176c2f085dd0b5a16c42c7814f095e33e41608167052a33f478d40638de204d402e8b0f007220e443486b11b0228e431081cd0052022c2c4812f01ea17740bb84d0807301743788621039a04d401482ef00c600e46c04063811601942ea8181027a347c67a85710b1e02842bb85f90bba313a01cca390de2017431081cd026a00a404580470b120bbc34580630b9e017c150803902ee163c09685c5035e02342ed82c0811b188402e85cf00be1bc417781cd0052011c1508a39007205dc09685890b1e053c09a86f10d1620ec09786e9011a24dc0b340398de2188402e85cf00be0a84345883b14722c3c0e681350052022c023858905de1774097822f00721ba40968105926e092a046c5cf00be01b41254039808e1b54105823f0fc2059c01c891080c72a6440e85e10baa2d7c0c0813d0a2a347c67a81770ae20284623857680bb1fcc0e680290c4202340bb85770de204d404585dd0daa018c43486b11b02017454c80470b120bbc79083f7025e0aa4082412f97fa1632082c05d006e12a408240f5a05216245598f550b1a009c37386491036099a046c08d0de2018c43486b11b0218840e681350052022c54c80470b12145407a85db0bc217742c785ad18a613342548495091a1634357922081eb145404686f100c621a43588d81039a188401480470b123d5409a82ef01ea1b7c04e815f025e10a4266848317fa05742c68f05155e1ba41b28fc282bf14544348e0d0b1a12a46f8415d8de221a431082ef07d60fdc0968e550dd104be02d804702560fac1fb812d1caa2504037412d8bfa363206ec0dd0ad610ec381412b8b1e011c23d825e81eb28e407a86f100c621a46c0851500ba016c31081cd026a00a4045804705de3c841f483f307ee04ac2bb847d0a6a321405b86e9087616341a18ce92172045a07ac5150de2018c43486b11b02162404ec81d16bd0236378806310d21ac46c08621039a04d4014808b153216242e684d509b220742f08255153217840e68621008e1b540bb848f025e15da031c6f10c42073409a802901162a640238f5505de018c2db84d901ea1b540bb820b025a15dc23e816717ea05ec0468cf502ba02741fe83bf06c2360408ecb7300dd03d603185cd0a6e016c3788f5515661b1428a80f5023a01bc412815f0fe60e7c8148edb0aed057e03786f10c42073409a802901162a647aa8a051b0104763788621039a04d4014808b153216247e284a11b0103d628a86c50b9a14dc7aa8ab3056610f42c640638de204d441c836100ba016c31081cd0052011c2c482ef01ea105c03184cd2052047428a84c502be2c8c3868ffb0bfa3ce410c821309060fc468f415f8cca009c33f411d80de18840e68135008e2acc17786d502ee15dc2fc8535020a1e1c3738c9281eb03d437881350c420734014808b008e047436a8177091e15dc2fc85dd025f11f4129411d826a03d426f84970de220e41b0806f0b122acc3628515023a1634013878718f10476254902b104a14dc0f840f580ba1bc431081cd026a00a40458c530a3203d408e817b02ce470c36286f1026a2acc0978f54823b00a43788621039a04d40458c5300ba2acc7aa82ef01ea1b1408e812f8b1a145433685890e9a20e41b0806f18ee36043a88064823b20e41b0805d00b6011c591870d1ff6))) (q (ReplayFast.packedGroup 6 0x154c3158c6f17fa1e7435d8391071a176c06c870b001a1572011c02302771624085c5930b1a04bc814409f803e0b1a011c4570b0e352453086d50c160944483856b0232477c065827f1cbe0d22002c7f5009e009c31a8023192e13442c9858d1b0216248148577156620bc2c685890c92206c133851509ca172c766879d07ce018445f88cf000a0a32011c6350b2616346c0858920521b9c2bb8ab3103620bc2cb809f0a6a164c3f582b31eaa04f42ae809305fa382433d8022813f15dc29a881b0b12164c47c86230cfe107c40d879d165e0f540c087ea812b08c40fb40798da60302027c7f30b1236042bd859311f206240c69029009e01e41c086bb07220e1c1c7806f1a2207f43fa881d012a195428a8753195e027c2b885130da5027e29b881d16be30142fa85bf0b3501e60279029015e16246c08593031201e432a85150ea6027c62d806f067e01f204fc753206901f62e481b503fa17fc2d880d109620da4118811502ce045c1a08285205901e60279029015e36042c9807903a201bc3fa8ab3013e03f403e85710da61cec5c18f5481fb01bc0ac8ab2813f172404f407d956614dc03e873b018335d42ae409f8bfe16c404ec0fd176501e60c4804f205202bc2c982030fea025403e85710da6027415f8078813b2a8c0c1873519760afc12d88270cc5025604e80950276390479f847904a20d0c075903706d6027c0a585aa813b0ecc071878108be0bcc49a407d956614dc6c0881d0d623d5404e82b30fd60acc334866b0a6e15340e68249003d013e81485891b0215ec2c981890aee013c1c086bb070e01bc06081b9012a172c3a587071b6e01f406d409595462ae467483430682041c0858701046e059c22d86a500fb081c66b84e2809f15ec2bb90290b12360406085771b022ca40c48d810b12063405790290c6a15dc0f587f50c4a15ec6c0857703d62acc2ba853511f218ac2a6804f012a19fc2a4871f0e3a12b2027cab30af615dc2ba85351c1215342ae8095009e076c1878b1f00fa0b92027c6690cd62acc2ba88f91eaa00a462a863107da300402784c883d72ca40dcc5c9037207ac30286010bce06fc0b3836b021e1202102c8af078a0e2405a42038bfe06e20feccbb0bfe06d42d884a9021e017a09dc7830f0204ec0b38477065a03345e741eb8f061e040f581de83df13a41a287a6824b0d1409241eb8c0a059a0f0c5170f5106e62e481df0bce06e20efc7830f0207560b381150b61074640f806e839b14dc21285bc839317ec464806e837f2a8c10141b98b9204fc25484b1206e017c041810f121506c6364858503620a1425f41898fe606220dac5ff027d06be277855c831340a42c6857b1dee16220c0c2b7081d05e628a8665056a20942d3407f90ca2c4c3ba81790d9e2d3c38b8747053a01fa0bcc86516422c4c346899282c7090c2cb41618bf206e2088ce450efe075427186a48207044431f863d0b760d8c081415f821e0d0a0aec9950ab9056648f8596829f39ec7aa414b894e1c1a0a3c4a90b6600b6016811512b104f6187821a81833b5428a407d818201f2012c82500dd005602f9037045a00541a085ff0cb612d42d64015845a1b5c0128014826b16344b48514825f20bc2cb412d84f63432095c57b031a2f62089c14b028d040e2f183e681ff3d5441d86b11f4e01ba07dc0bd10f601a432980dd8bb6492205ec6f3004e02f428a87f32052037436786cd0b2e10c42bd40dd8fe603ec05e85150b9214dc2db80dd0c8214ac2bd80af03be03fa06ec7f301f6037403780bd0a2a32ec39f85c910f61f543e582a50e96164c081829904a2077a081c83b0aee18d40bc40fb8fe60374164883b0d62172429b881b0de61b9c3f540dd817a172429b881b10761bcc3f987f50dce2acc06e86b1037103de35786cf192a165a06eccbb0e7e21ec3f985d1206e145406e808d0b2e168415186cf05ea1f54071864103be136c1a140f58206038c23b40dd8d9a14ac3af87d5049a03a205eccbb0e7e21ec06e852b1212165c3f990290de6009c3fa80bc8093145402480dc81c333c481540dd8fe601a62bd90290d661bcc013866d053d012628a86f3004e14ac0248069167a43343df40bd974a2aca034c14d0b2e26843f98ab3174a40a2024c51501ba0534024852b10f61d743fd883b0de6009c2e48cbb143e3f3c152873f14021f543f986af205201a432780bd0f2e09fc6218260817b40a437980270a020c6c24640698a56206c1ff838120fe059c05e858700d1037640d866d01ba15ec07a821081bb21ec336881b01c22c3c0898597030e03d441c80dd0e6e1f042919029086e06fa07ac1870b921dc429b830b062a3d541e48ab281bb197c06e866281c3061c39e85d11af626841aa858b156601bc89f857681bb176c2c5878c81a312bc2d640b38742078417282ed06160342046c0270b1a15ec218902880c7186c2ae402d821e016c668811680531bc431081cd026a00a4153805d0aee02740328d8101c22a64016894503fa1b943a782e30a2a07440f58d910b1900b631086f1005204d40e680630de200a4046802d0e96017407085dd013a01946c085f918621632016c57b0166017407085dd013a01946c085f90aee00a409a8f550c421bc401680f50a2a002422280dd0abd03d61a7846e805b00a409a86210de203dc070809d00ca) (q (ReplayFast.packedGroup 6 0x15ec07984230b2e2654060407b8a6e18d4815804f856a1022015c06f1b0200142c680bd10f61fd408680050fe640a43fa8ab3002a023c079859680473604002858d017a009c00a87f320561b9c01586550a2a0024006802301be3edc2bd403f887623fa011c7f5156640ac2c6881b017a009c43d85770be238a42bd8023107240dc768884f01420e0417382ed037a255c5d286af0b2e08045ae40238aee17c42c6881b10663b4442780a107020bb41a0819b0259003628a902b0fe621ec027800d01ca00fc2bd88390a52037471485770bfe008c833865e805700143fa8ab30fe61b9c8158d810b1a02f4013801510f601a403d802b0b2e20e481b80c70d5e3252034c69102e615ec07a855d12ea2f142cb85a10d5e01a410680e2805720cc39f87f300561fd455986e72056009c2bb807b0b2e26d421d8c950d5e2fb43528cbd0eee03a208bccbb106a025207dc959026d037e2c3869910f614ac11c8167076603ec33180df167a20cc66f40fb997620d48f640e58b9221ec006822681bb1374063404f8b9221ec0068839206e14a401f804f0c02037c0b3408f8b921b3c0ed8eb50d561de4209831880f73ad403d83b50ef101ee43d86cf1d6a076c77887790d560bb44ad84db127625747008cbb0dc101a636781db1d5a195a015c7f510f6172401f87791d6a003441c8369206e00ac8eb8529018e480409882f90d42440c31384a509bd003601f85c9167a20cc0878481001a16c200ac0050d62360435d80150fe63d543fa8ab3056640a402e85150cca01a403781d11aae3d543fa8ab30566023c3654069a05219943fa8ab3056602ec40e8af680bb1fd455987270b261db403e870900de074410f834d066500563f9858d1eaa36042c98005002a1454004805d00de01a407d857680d301bc40d80bd1eaa21ec34480ff00d215742ed852b01c9017628a8d811036001405e86bb0d6221ec02e857700d20374427405d9eaa36048148f9f0b2e206c35d86b100d2213c2f8805c802b1b9c6c0858d10361ac400280150592045c2bb8af700f5045e164881b17e100563738d810b1a206c7aa86bb0b261ac400287f5156600a415981170aee2bdc00a41178fea2acc15990290dce163440d802701ee2dbc0de86a70e961de442785f1007d01ee43d87f50b9217fc0da85b1021a104c03d8566821b0ddc376408f90f617242ff81b50b6249246c7808f00f715bc2c58c66802b001443d85c90bfe00fc2d887c5021e045c00a85290cb2197c2c5807a81771c9c43d85c9028e089a03ec76d0e4e21ec720837f197620e481b852910521b3c05d405d800a1b94295887b0b9200fc4b1804f0c02059c14e8b5d0fa640dc5b1404f8cb2197c92785b0808721ec2b8862d02fa317c33188351a2d00fe2e482ba800b1fcc0024023a0320ecc14b40058086001401183970b260bf42cf855d0e76165a011c00500861fd402e40058b1236042c9804f000a010c08680230caa14543a9835b2052008c28a86650b1201f4233832f00a6207429b87f515661fac40e8753059e18ac01f82cf19620adc40e878b1ace1e74394410d8b1236042c9804f00861aec7aa810d00de047c6bf8514823f36040e886b1108e01bc7aa86b10e960a4c85b410d9eaa1aec35885891b02013c002804300a620744238d810b261d2c3a985150fea42dc0868ab2811f17fc2b340238046023c3c18250811f008c37185e48047115c1a9802280fb161c35784d108ae240a029c1fd0e6a01f2021cd810c6a010c2c9806f00a6316a030c6d5024d014e2bb80430c6a16243a985150e96013c0298189072d014e2c4875b0eb2164c0e483c5118e01bc1c387530e9640a431580611eaa014c3cf83d702461a240ba40618a2a013c1dc806080a716243ad87590b2607241e2806f060a232402981ed00c31fd431240539eaa01bc1c388f900a6155c48d4053916e14d4090834500e6014c212867f0a9a1a1c335842f011e06b2021c6350aee01843fa804280af15dc29a862d035d01462c982fd0d46167c0ac855c80872acc81485890b26001402785cb0372134428a804305fa167c2ae8597009e00142e582ef0d4606e426885c916b232c421d81bd00ae0dec09f81d70c022a8c8fb40438b9606e428a8665201223e42e581b90a2a0604233862b16b232c433784f100860e3c145826d02460d5c0f040439d9a172c092864b070234441e288ef0cca1724233862b0be6073c028811f00862a8c02f87a90a4a12a426f828f082e1ca40c98682824b0f143f18555024907861e381e0839f0f9c1e28363068a10942be41819d9a21143ce8b2f078a0f545ac866f0aaa0604092c927024901862bb85890c6a0014027874b0ea61d643ad851500c206e20c4c6a30b3e0ee42cb4159827a165a030c5f1103a145481485890b26119c3c58b2911b201841e283810d76233c44f87f507722acc1b38597051e06a417d81cf0d7a00740de80d5094504ee20f88e2801b18040b34005809e003400285931b021924814806f02762acc48f859718b6052e34590990ca904ee027800d000a36042c9806f2052192462d8d810b2616242c6868b0caa04bc18180d91246286a06cc4570232008e1288d48801b3604013804f000a1fd401184d1027616242c990291566003417782fd0d4615746418296801b163428a84e51036164c0f683db0caa) (ReplayFast.packedGroup 6 0xd0c59a85cf0105000e3f980051532000c2dc85371b0216348148135004618d43fa8ab3112611842ae4023800a2a648148023059e16e429b8d810b261a443fa8ab3112615743898a990bc2206c538884504e21d8c02040239b02178435886bb0e59000e6c0858d000a000c28a8009004609ac36890cd01ad008e6c080030012145432a90290b1a001454c8593005614e429d80b700461fd4559803123a638342f585ed01260bf476380f08057360400180090a2a1954814858d000a006c54c8593016e1fd45598023005600c62ae90cd018a35842b7858f08763e442bd402b91f2024c5d2854d084612aa011c26b1b01000e00680050006046c23e40038dce163400680050036164c00187db0a6a15dc3fa802b006201bc01186110b82038c01940319566360454c8387000e36e40ae402b95661f6c6c086bb0e5a1aec29a85772052360454c85930bb6015427c80af0056068c342402b8fb623e42268144800740a400680051b02164c001868b0c6a1fd4559802b132a127c2cb891f00dd00ae5598a990b26157402a8dcb0b8212f40374003806240a42c6800d000a360454c859300061fd402e88c90e5a01bc1c0802a8067130425e40038d22360440d9029000a2a642c9800d0aee1fd4559805d11b21cac6d48965108a1cb4138843b0e961d8c1c083c302021aa401988c30b2e035405a800301021f9a018d029001a00146c085db0bba01b434588410fea008c0188ab280db00142ee85db205216346c08a990b2600343fa8ab300ba008c03783870d2d01765598d810b261aec7aa8029056609246ae839a806736a44b280a108760b9c354832c8057008c26084bd0b81008e07586eb097a03343bc81671b92117c3d8400d8fe6008c32a802b1b0201b424880330046195401585931b020d6c011800d000a164400a8073206e01742e781d70dfe20e2039c733095200fc30891f680db008c32a802b000a2a642c9800d1b02176c2f08c5b00de00fc02e85cf0451017681b800d1546017201fc5cd041d00ce0118515205200ac2c480051532164c47c8d8108fa15dc2ee8535190a1fd42248ab31bee17cc7668769039d008e3f9802280571fcc01540238fea2acc006802b2052164c00285911b02008c3258bc307021aec0378033108a207401f87830f02059c08a8343069240dc38285cd0b6500ce54c87db0c6a1e3c00a87830f0217040b384c10ecd008e3fa800d005640a40028a990b2616446c085db0bc2008c019881f007e01bc0ef85cf0b9a2a8c81b805d812a017a011c005153236042f085dd0bb6164c00686bb070e008c0374033953217842ee85db108e1a2c019802380460052019cab300de36e42ae899501f900ae8148589000a36043a587530fea00ac55985151532164c01480510b3e0bf42bd85970b4215742bf86ad132a10ec31a85770bba2592015c0051b021644006874b007e2acc2c9802b006500fe40e881f00de179c0df85cf06d6043c41c923d03ad00ce0068589000a36043a985150eb61d643a58a990b2623647aa803307020e1c1c8883f00de00fc2dc80410a6e1df2021ca0b0af5010654c85b908fa15dc29a88931826000a01fc5e7037e0dac0af40338b2600146c088d91eaa2a6442487db0c6a1e3c002800d002a00c634b806e80572acc2c487530a2a1d6c3ac874b153223e42ee85e1107a17b44218015060a0f140378625113e0d346dc809100820f441e9855d0bb201cc3cf87a10c6605dc21284710af5008e07587830f02339c37540158bce06fc2e7836b021e16c424085c0801b1fcc0028d810b26003400a85890b1a2a6432490291c9e15ec47c826b0fea2acc417810b031e12ac2ae40158b1a02dc28a400d8fe6001454c85891b02163463d85770c9209ac8148e4f0af6164c84c812e800b001400a85931b0200343f987f520522acc011802b00de0ad41a68031123e165c39d81e680631fd4559806f056a074428a86650d9500ae0028d81001a008c32a87f30e4e005443d917f006220e481b8529006615dc0158575008603ec2bd403390f620e481b852901be094438580dd0cbe419c1ef893b02a23c4417382010fa900c6002800d0e4e045a015c5770e4e45fc05d80230a2a1fd4559859310f620e41a590370a5200c409b874b12b2050c01585950ead00ae2ae80a50aee17c440e88f905720adc427838f006626d2011c7f51566164c03e806f070e0ad402e400d9b02164c00a800510f6163405e80230ae200ac32a8009001a00fc037808f0bb617c432c85770a56025a01fcd810056002428a865500460054002902b00da037c2bd86d3007e3e42036c005002a3604015800d004615c42c680bd10f615dc31685750af614ac32c86630086060c2d18b3d00da140c09b8838801b00242c680bd00f60034037402b80463604002858d017a0054015806f018205cc36987f5132a2acc2cb80f3205503062b8887b0aee18b42ba857b0a561b34331817d03061de459e87ca8057009c43d87f30fea40ac3738ab300d215dc2ba857b0a561b343d283e30086059a011cd810b1a001405e80270b2621ec011806f0056195428a800900f6023c2ed85f10aee4924070857a811f06842c6407b8b1a145433680091036009c3fa8ab300f648e40da407b856a1454336881b0d9500ae011806f000a163400a802b0a6e0e5c03d902b02e6)))) (q (q (ReplayFast.packedGroup 6 0x3e001887f06c20e840448e5510720c24139800e8063001c0ec402f800621fc2e481b50bfe00742d884a9096210846338234804b207402981d080471b543904021800617240da85ff003a12a46a4809b161e0c4a00ec5c9042d006e40e82cf079a17c43958b2904e20e041ce8bcd1949003e44b8aa2800b0014001400780060d841d288390686041c55140058c0a00fc2d8872302122a8a001c7f300061fd40328005153214dc00386d108fa15fc2bd800f010a008402d858d0dce327c27c8550801f2a642bf857b08fa1b442b890290b262acc2c4800f09a2006c0c780c50b2e167c0d4828f03e606f413e401b8a2a2acc7aa80290d8a0acc49385f305660a0403285b911f2006c21681cf0bbe1d5431d8b590f520f3c21d82d9014215aa00dc2b30b72178c0b5838b17ae18ec16c87a3015a0f92007c5890afe15ec2c090290b2600bc028817708ae3d542cb836703520a3c0f981f917ae06f40e0801d1c8a227c01383c50a123202003c005153240a42c980030fea2acc0328007001e1e64042801b0b1a00940148022804b00140018065001e02142c688212052001c28a86650fea2acc01081bb004a01ba011c5150b7214dc67888f91eaa0acc0cc89270a92109424c8075032a040a007d029000e000c0328005153216e429b85930fea2acc2c4800f00460bbc2cf82fd0b2e1574018818f0ce100c654c85b90a2a14dc2bb85f70bba15e431c80310af5008e00180650fea2acc2c99029000a2a64003858909a2003c16785b91076122424e8023007605bc2ec8359124e0f6415a81d280772a642c480650b7212742c984890a2a073447c84e90be635cc1bc83630aba228c038850b0e4a00740c78597035207e2011ca9900ca16e424e848911f215dc2fb85dd02f22f2c6fb8c471ef601bc2ae80a10a1e0edc17382ed09d20c3c0de86030b2d003e28a85b911f23d5401482b30502249c244849d0be6073a003c003000a2a642c987f51566001c014859f05fa165c2ae81b7027a010a003c00300ca001454c85b90fea2acc0038865010a2c4c2ed86370a0e003c0db8597017e0232007c003010a41c41c086e70eea21944f9800500362c4c81485930fea2acc7aa82b3001e016c037807f069a008a007cf5505660abc2fc84ff05ae03dc033400780ca2a642dc90290b261624003802f0aee17746fb8e471796003c2bd855d027a0d9a007ca990b1216e424e8593091223e42bb85dd1c8e2f2c7bd86390af61574287803b027a165c0d481f9034a07cc00e83c504da22841ab8362800f16240328a990b72164c7aa82b3124e001c35780d306ce003c0bb855d00aa176c309400f8a6e2a642dc8f550aee17e42ee8e311ef615642ae85070876011c608848e800f3d5454c858900ca16e424e84890d2214dc814883b000e003c379877f00ba143c38e8d8b0f5609a4299405d91f20bc40b8855d180a15ec85b817702c5003e29b88f9004e16346ae8a0b039613a4178857b078a05c40d2855d02ee165a003cf5505662a642c480650b7212742448691205223e441d85770bf217747188f7b188e259428780b10876001c3798e45001e06f40f782051db1001e2dc85890aee391c24e9029004e163434e813b000d003e6848532800b000c3fa8ab32052003c07387430ec20014037878709a21b9c15a86cb00061d8401380050e8609bc8a788670c122d1407784f7178a02a409c4025856a1b2a007c00300ca14dc81487f515663d54159806d001e017428a86c5004a3062036c00300ca163441086e70fea2acc7aa82b30a6e01b4267407583560d5c61d406d8dce009c3fa800300ca40a44338ab303ca01d4346806d0c1242cc85582b10bca01ce2bd818d178901b6037858d10421b9c29b85f91925017643390a70292183c64489bc80b72194043404380ca010c81440419f5615ea019cef70af500c60b282a8805b01bc4128306801b345c1574007839612241ea400584de07943c483bc800700140068003000e00b43fa85931532360455985e10a6e16e4449855d006211f42bf80c50af638fc0c786550a2a165c2cf902b0d6a06a440e81c3109203b41c0889f05da00745c54031a0562acc54c85370b72224c2ae80310caa118431a40319b022a643cc8a0b0b7220742f0878b04e218dc0e684e6805b001c00285931532053c6c040078fe6000c00685931b0240a4003803100de0e1c3fa8ab3006600b42cf8597102e0102016c03100de0d346c08387005a010632a8b808067001454c8d810b2600340018007006201bc1c387f5156636e42ae881f2052176c2ee80c51ac215bc2c780410b3e165c40b8032808300c4037834d1b020e1c40f802d0067363c04e8410805b00c403782b5102e008e6108596800f360435886bb000e008c5c0806e8047003400187270066000c0068727005a008c0ab911b1669001e7aa87f515660acc01486b1205236040028a9911f2000c00685db0bba17ac2f6805b000e1454332802300de207c02040238e4e00b481b821d0055001e358800d00061c9c002876d004638fc384870700de378c00386cf1de231943e782a30475016e2ed803e80831fac227842a80631c9c0168031006717340a34031925e40dc1a18347076a08c40b3805f095e173c0eb402b807e16c42e7805e8047000c00687270eda1c1c254805b005a390479f82e1206e) (q (ReplayFast.packedGroup 6 0x3b1c1628247044900962ae87f51eaa00a400182d51b0200242bb82ad00d600c433340158aee1574005c0af1c11002600480150caa1b140058012802b009400a800900060f8435883bb036100960048003054e19f403b86550d9e426401940158012000c2c480151532009432a86b11b020eec84c8649004e04aa012c0090006004c1f086c4802b002481487d90006002c1f086b10776426401380728017000c32a8def0d8900263fa87f3002a018c0048003001621f4104807100720b6a004c00b00ee36040058077002a00f403c807b00fa2cf439f8003054e1b9443e8b5d161e009413b808100fe01bc64b80090ab901fe184876f0806170467185b080132acc15a858d1036002428a8a9911f200a47aa8c230a7201fa040c003021e231421f407f87260b5c2a180a280fb000c15386e510fa2d745878155134620e4500828515e1009601e802480f7000c15386e510fa2d74587872702aa3b944ac8b970f862e6203cc063002a002c0018071992e40a42bd80171f6e145201ec071007901de0ce8002807b00f46c0407580060d8405c4071802a002c0318049800601242c640638046002a028c0030e4e0a9c43e83090ede01144ac81670a4632d2022c17f07561002011c00100050056011800b0d9e000c153887d002a05dc22b8b5d161e01143bc87d3023226fa022cb970f861baa012cab30ef62a6200ac00300160a9c36780330052008c00a83e120522acc6c080af002e1b9c7aa80450412069c01240458006002c00a82a70d9e00cc54c85610aba35cc3678ef10a8a170422e86eb18ce06ca011c00300160a9c367814d004600ce1848995008a2ee2011c02900463d52012c06f07261b3c59c81bd0d0a067c22c402380060f846c0800b002a163405e86cf054e21f47788b7d04a2059c0bf865f014e14a4190883310461a9c3c2806f037a3f6200ac00310fa1db4393853080171fd43f98015001600940198003004621fc0c382570b160bac5418b0f06de22741684033802a002c012802315660084057853700f100960018015001600f46c08025205221fc559851500660c243b7808900de07c429b85c9000a00740b34033a05214543328015007a3604005802515663d54398802e801701442c690290b12002c84c80328017014400a803d1b02163440d864920521624019858702ee115c6a480d90ad6176c128860718ce0ac400580fe80a300542c690290b12018c77b857b0b0e0142031c515002a00f46c0858d10361b9c8148ab30b123d541598b5b08763bdc2bd8af70bfe348201ec003156601943f9805f1bde40a42c68a311ea90056001801507c21454434837d0b1a0194410866d1566004c3988f54802b1fcc6c0800d0c92163454c85892052393c2bd814b0b1240a46c0800d0c92163454c8e4f0af6206c0138ab30006005484c80390a2a13442ae86d1007a01bc15a8c190a7614e403b83e4807b000c1848361074200d46418f3b1caa338c765823c802b16248148d81001a19242c68a991c9e15ec373881b004e2acc7aa80152052360454c858902ee15746b98f9b0dd6319c2088497120900562688266801b1fcc0068a991566005401e86550fb2165c81481a900c636ac3da40639782157201ecab300061894748877b00a900560068597205236042c48f550056360400686b10c4a00a45598597205206a454c8589002a10cc031857b0b1e115c01e889d018615aa01ec45706ce42dc0de85e90e1e314c1bd848d007a07d200ac0370b9e0052015d1f30a2900363f985891b02000c00683bb0a2a1d4c32a8a9920521344332807100aa01bc01580c5097617045a3402b9566003454c8d8100060eec32a8515205201c402a806f056a207c33284d10b120c2447c855d0da201d460c853b0a7201dc1f283450e22112c0c881a30ede1a0c2e08417005609e40658629128d01de2e18dd502da05a40d185eb072a03c203aca991b02003400183bb0caa145481480710b121d4c2bd85611bf61c443b785c10ace363c23a846280e312842c4400d8d623d5400685891b02145454c84a1000e35fc037400d80522acc3f98f551b022a642c49029001a05dc2bd8433000e0bdc037400d9eaa0acc6c08a990aba35cc00680070ac201bc40f84388033000c1df8eeb10d201943bf89f30032450c0b3406d8c1a004e00188690612004a033c003061231241f081db0679017e2ce800280bb000c1df83e11dd60b54434877f019e0ebc4f986d502ce13fc0888be2801b003436a84570c2a23da02cc0030742395201cc0c500b200e46f4841880b7076c40f8b81108a0e043a586790d5a028421d8d9718ea284a02cc58f1509015600183a1006a344472a823700ee045408781671546017c3838503007d00de55180370005014e00183610579001e0018361000d00365308d23055a319c06484b10821001e029800719fa01542e08d17130200342f381be80ab03440ea402b896211d420a400d80060d8402c810f03ae00ac257800c800f014c00188271546231400381d7095e059a029c0030b9e1734551805f0462041200ac003006e209c003889d0029011e001831d008e022c07c814080a30144001830910fe010c32c85d1032e3e044a3405180061dbc128404380060c2428f8525128e065a01dc00300621e0428f85e703c500c6001887f0622344472a8cbb0061) (ReplayFast.packedGroup 6 0x1c2cb80090006005c6c080bd001a0bfc2ae82110081005e00385970012000c16a81330a2900362c68027000e165c001800910fe012405e800d00de0d841aa8321167a06146a38017192a03dc35f86a50d4e15ec22a83111e0d005e001836110fe2cf40c28d470642009c1d0803500b201a418f815b01663432006c1a9056a3594615857b04221572004c7f50fe6002423e8ab3000e165c0019029001a21a403b837d0017002c2c4400d801211f4001801700020032004c7f31566001c0048f55000640a400f806510d214dc011801906fa0ebc28a8577194e01ba011d029156600247aa82b3000e165c001858d1cb216241d1840900dd007e8148ab31532001c2cb80091eaa000c6c08017000200342c485770bba1894734855d003e014c01b802a803f14d415985b91b9e009200bcd8120522acc0048f550566001c2cb80270b1a1b9c40d8f9f0a2a007c00b8c9503521afc2bd84f91226157200fc58d0b2e40a472c8588802f2fc42bb40098fea1fcc001800910fa001c2cb8001156640a400b86e7003e36041d68b210059007e0048a99003e008c0018001002e001c2cb87af0059008e00f80090006000454c887d004601bc03a830b0ef5008e00f85770a7a002400180010b1a206c649401f8012000c0008017000e165c011806f003e00b4019857b12ea15740628bab0616292401cc2e9128e184483240338f4a1b3422b82df0a0a2fb430a8791036500b65d285148047000c43e8361074200d403a810f022a0c2c59e818b06aa0ffc1528276803f000c00485770a6a0004027858c80131fcc003859706ce40a400487f5156606a400d80270dce1a0200dc003189221a41d6885b0a06019441d8a991eca0df437c84651ec61572004c7f52052001c2cb8589156600242bb8015801a002a004cab32052001c2cb85890012002e72c858c8013001c31280550a7a36042a9800315662a642c480090a2a11f42dc849d0035002602a881d1ff1001e0018009000e17e431a85f705aa019a003c7f30fea00540038003001600e40118d810746327c8148cf70b190056003801f001600b43a18051192e00cc3fa8009002a28da00fc0090fea15dc003800b003e00e42da853d0012000c6c085dd0b1a2acc7aa8821056611f41438209013100e60058442803f002c0018007054e00241848039146e002c004800700060a9c1848039005a007c0118c970fea005600380150f0e14f44f587ea8073000c43e81ff075a23540e2401f800e00b400a800b001201943fa81dd03f627ec4e48465003e1e1c0f8401f80060c24153887d003e25641d58fbb07f600fc5874033800621f41538309008a053400485c90ede059c29186010d7100b68408002803f01443938003054e21f43e881551bc638ba00ac00306120d841d08b888017000c00380090aee00042c686e7103614d40058f550fea1bda005c007000640a4184800b04661452005c003061200242bb80070002163440d82a710fa1a443ae8e29009215ec2ee86e516ba2c3c6288b88800f1fcc0018015000e01b46c040078016145400480070b1a02dc00485772052162400585150ea6001c0138e290af6163440d8003002a0c24167866509a207b443f8043011201bc00f85c9135a30fc37d84490446088402b87290519007e1e08af8800f00242bb8589001614543a9801f0bba122c0038e8f00dd007e00485770b12002c28a875300060054184902909a221fc04481d11e5606f45da8381128e213c2f8801c802b40a400584d1001215dc00a80270b1a00b46c08f550fea2acc159802900ca20842c485150e9a199447c8003187e1bec33f8449088e087c21281c70a4e2f9400f82c50662395c037402d8016145400a858d001202dc0048577002a40a42c4800b0a2a16343a68e290af6199401e858d004e00243fa8f55156600a401940159eaa40a400585150cca00242bb8003002a3604032805f075e14f401640159076002c28a80090aee162400a85dd0916001c3744015801240a400580131eaa1fd4014803d0fea2acc15985770aba18b40558c0d003a00c4514806e802714542bb85890af63b546c0805f153217747ba400b8016002400a8003061201844a280131b023b2403785dd153240a402d8588802b002c00a858d0dce00242bb85350072360403287f5156620840b04039953231ec2c44015801601746c08f550012177454c90290aee14d46d480b124062acc1598015004b23e42c4881d0fd620742178300802b001c08e400b800600543b58015031a002c01c80030af6076c18482d51b0200242bb8575176a2eac4a386c708e60072005c0090aba1fd4559800b0aed005600a8025007b16540234025831a009401cc0270dce0a7c8144025831a000c00a831d030e21fc81480af004a172400e800502ce0a6c201840112e2446a012c0090aee000c3fa8ab31eaa0acc16a8d81103a4154004857700060b546c085f10af615d418e81870fea2acc7aa82b3005221fc012836100620ff43c08381064d009600485771b0215ec2ba853500060c740c38f5510fe23e42c4806f0726054c01291e107fa0bac14d910904b620c442683ca804b000c5878631097211a426440159eaa1fd4014800305aa360455990290012005401280270b1a1b9c3248033903615dc2ae80ab056618b404985351c361bec089839309d6))) (q (ReplayFast.packedGroup 4 0x2c31a8713018a16e45248bab0071002e00280030cfa0eb483840018aba40ac0028ab3000e165c0048a990006000433e8d7312ea01942bd8655006618d2004c0051566000c33e80070b2e1d0c32a863502e6012c2bd8c17025100163f987f50006002443f8007001a165c559800b000a0bbc01482ff0aba061c007897104b1003e0018bab1196006443f80892052001c41c872306de0b0c2718013083a227406d8ffa800b002c00690291566001c1b38009001e005c7aa80050a6a15dc010802e800b002400e803100de0ad402f8d8103a2001c2cb8589009a14540028711192a19a433582b5035237b46ce809e800b1724002889d003a059c01880030e4646d40084017801200742e4800502ce000c43f8947002e0c2c3e4827505c9005e004801d006201bc15a80070b2e06a400b400f8012002c006805f1b0214dc40e801f00de00c40078cbb106208c449b400f80060d848148ab3000e21fc00788391eaa2a8c39a82b3009a061415585150656008c2ca803a804700c43c0800310fe0d8441c8aa3030a001c39a82ab09c6081c0f484f30625007e00680090016017c6c08ab3000e329200cc0031062287c43f8007030e0c2c20183fd04e624dc4a3401798561572005c00d20522acc003800b0b2d0036001800120521b9c2c680271566) (q (ReplayFast.packedGroup 2 0x6c228400b800a00242ae8001000e000c005886905aa0f8477585f906160eb40e2817b08d5002e0029029156600042c480070b2e18d400a80050d6200242ae86351196000a004c0051566001c2cb8bc1205100063fa80090fe600048144009800a195403b85f68003000c002867d00020c2c0048a990fb6) (ReplayFast.packedGroup 0 0x23787f50fe62acc004855d0016000400280070006195436285f707ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  intro h42 h60 h62 h64 h106 h122 h173
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u208 := (R u207 Z3875 207)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3625 u209 209)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3013 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,Z4093,Z982,Z982⟩,Z1638,Z2410⟩,⟨⟨(R u1 Z370 1),Z3307,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1153 71),Z1837,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z596,Z3825,Z596,Z596⟩,Z1402,(R u71 Z2003 71),Z2730⟩,⟨⟨Z777,Z4024,Z777,Z777⟩,Z1534,(R u42 Z2236 42),Z2844⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z3122 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1019,(R Z4110 u60 60),Z1019,Z1019⟩,(R u42 Z1704 42),Z2430⟩,⟨⟨Z474,Z3352,Z474,Z474⟩,Z1200,Z1880,Z2630⟩,⟨⟨(R u6 Z644 6),Z3930,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1420,Z2043,(R Z2777 u62 62)⟩,⟨⟨Z847,Z4041,Z847,Z847⟩,Z1561,(R Z2275 u106 106),Z2869⟩⟩,⟨⟨⟨Z162,Z3230,Z162,Z162⟩,⟨(R Z1055 u69 69),(R Z4137 u60 60),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1751,Z2463⟩,⟨⟨Z506,Z3425,Z506,Z506⟩,Z1269,(R u6 Z1920 6),Z2666⟩,⟨⟨Z682,Z3962,Z682,Z682⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2080 57),Z2800⟩,⟨⟨Z903,Z4058,Z903,Z903⟩,Z1581,(R u42 Z2340 42),Z2901⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1105,Z4153,Z1105,Z1105⟩,Z1794,Z2486⟩,⟨⟨Z560,Z3642,Z560,Z560⟩,Z1356,Z1958,Z2690⟩,⟨⟨(R u71 Z732 71),Z3991,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1511,Z2201,Z2819⟩,⟨⟨Z939,(R Z4075 u62 62),Z939,Z939⟩,Z1618,Z2385,(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u122 Z3090 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z988,Z4097,Z988,Z988⟩,(R u1 Z1650 1),Z2414⟩,⟨⟨(R u65 Z405 65),Z3311,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1163,Z1844,(R u122 Z2581 122)⟩,⟨⟨Z610,Z3904,Z610,Z610⟩,Z1406,Z2019,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z786,Z4028,Z786,Z786⟩,Z1539,Z2255,Z2849⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u122 Z3196 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1032,Z4124,Z1032,Z1032⟩,Z1720,Z2434⟩,⟨⟨Z481,Z3375,Z481,Z481⟩,Z1210,Z1886,(R Z2643 u113 113)⟩,⟨⟨(R u6 Z651 6),(R Z3935 u62 62),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1424,Z2051,Z2782⟩,⟨⟨Z860,(R Z4045 u60 60),Z860,Z860⟩,Z1565,Z2311,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨Z188,(R (R Z3234 u64 64) u191 191),Z188,Z188⟩,⟨(R u6 Z1069 6),Z4141,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1763,Z2469⟩,⟨⟨Z513,Z3472,Z513,Z513⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1925 6),Z2677⟩,⟨⟨(R u7 Z704 7),Z3968,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R u42 Z2138 42) u58 58) u170 170),Z2805⟩,⟨⟨Z916,Z4062,Z916,Z916⟩,Z1585,Z2358,Z2905⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3294,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1120 7),Z4157,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1800,(R u57 Z2496 57)⟩,⟨⟨Z567,Z3663,Z567,Z567⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1973 7),Z2694⟩,⟨⟨Z746,Z4003,Z746,Z746⟩,Z1516,(R (R Z2219 u105 105) u123 123),Z2824⟩,⟨⟨Z949,Z4080,Z949,Z949⟩,Z1622,Z2389,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u122 Z3094 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z996,Z4101,Z996,Z996⟩,(R u65 Z1673 65),Z2419⟩,⟨⟨Z433,Z3317,Z433,Z433⟩,Z1184,Z1849,Z2594⟩,⟨⟨Z618,Z3914,Z618,Z618⟩,Z1410,Z2028,Z2753⟩,⟨⟨Z792,Z4032,Z792,Z792⟩,Z1544,Z2259,Z2855⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u122 Z3201 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1039,Z4128,Z1039,Z1039⟩,(R Z1741 u106 106),Z2439⟩,⟨⟨Z490,Z3382,Z490,Z490⟩,Z1215,Z1895,Z2648⟩,⟨⟨(R u70 Z667 70),Z3946,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1430,Z2061,Z2786⟩,⟨⟨Z875,Z4049,Z875,Z875⟩,Z1570,(R (R Z2325 u105 105) u125 125),Z2888⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3245,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1091 70),(R Z4145 u62 62),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1775,Z2476⟩,⟨⟨Z522,Z3519,Z522,Z522⟩,Z1328,(R u70 Z1941 70),Z2681⟩,⟨⟨(R u71 Z717 71),(R Z3974 u60 60),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1484,(R (R (R u42 Z2143 42) u58 58) u170 170),Z2810⟩,⟨⟨Z925,Z4067,Z925,Z925⟩,(R (R Z1609 u64 64) u160 160),Z2369,Z2909⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3298,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1130 7),Z4161,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1825 u164 164),(R u57 Z2503 57)⟩,⟨⟨Z574,Z3690,Z574,Z574⟩,Z1376,(R u71 Z1988 71),Z2699⟩,⟨⟨Z758,(R Z4012 u62 62),Z758,Z758⟩,Z1523,Z2223,Z2835⟩,⟨⟨Z966,Z4084,Z966,Z966⟩,Z1627,Z2394,(R u122 (R u121 Z2976 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3103 u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1001,Z4106,Z1001,Z1001⟩,Z1696,Z2424⟩,⟨⟨Z448,Z3321,Z448,Z448⟩,Z1193,Z1866,(R Z2618 u179 179)⟩,⟨⟨(R Z627 u69 69),Z3924,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1416,Z2038,Z2759⟩,⟨⟨(R u65 Z824 65),Z4036,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1552,Z2269,Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3208 u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1048,Z4132,Z1048,Z1048⟩,(R Z1745 u106 106),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z500,Z3388,Z500,Z500⟩,(R u57 Z1226 57),Z1905,Z2657⟩,⟨⟨(R u70 Z674 70),Z3954,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1453 u157 157),(R u57 (R u42 Z2072 42) 57),Z2791⟩,⟨⟨Z896,Z4054,Z896,Z896⟩,Z1575,(R u42 Z2330 42),Z2892⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3258 u123 123) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1099 70),Z4149,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1783,Z2482⟩,⟨⟨(R Z551 u140 140),Z3610,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1345 u155 155),(R u70 Z1949 70),Z2685⟩,⟨⟨(R u71 Z726 71),Z3980,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1493,(R Z2191 u171 171),Z2814⟩,⟨⟨Z931,Z4071,Z931,Z931⟩,(R (R Z1613 u64 64) u160 160),(R Z2381 u106 106),(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3303,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1146 71),(R (R Z4165 u60 60) u62 62),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1831,Z2553⟩,⟨⟨Z578,Z3757,Z578,Z578⟩,Z1381,(R u71 Z1997 71),(R Z2721 u181 181)⟩,⟨⟨Z769,Z4019,Z769,Z769⟩,Z1529,Z2228,Z2839⟩,⟨⟨(R Z977 u148 148),(R Z4088 u62 62),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1634,Z2399,(R u122 (R Z2998 u106 106) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3014 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z983,Z4094,Z983,Z983⟩,Z1639,Z2411⟩,⟨⟨(R u1 Z382 1),Z3308,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1155 71),Z1839,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z599,Z3854,Z599,Z599⟩,Z1403,(R u71 Z2004 71),Z2736⟩,⟨⟨Z778,Z4025,Z778,Z778⟩,Z1535,(R u42 Z2238 42),Z2845⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z3123 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1022,(R Z4111 u62 62),Z1022,Z1022⟩,(R u42 Z1707 42),Z2431⟩,⟨⟨Z477,Z3353,Z477,Z477⟩,Z1202,Z1881,Z2639⟩,⟨⟨(R u6 Z647 6),Z3932,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1421,Z2045,(R Z2778 u62 62)⟩,⟨⟨Z854,Z4042,Z854,Z854⟩,Z1562,Z2276,Z2875⟩⟩,⟨⟨⟨Z163,Z3231,Z163,Z163⟩,⟨(R Z1056 u69 69),(R Z4138 u62 62),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1752,Z2464⟩,⟨⟨Z507,Z3427,Z507,Z507⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1921 6),Z2674⟩,⟨⟨Z686,Z3964,Z686,Z686⟩,(R (R Z1477 u89 89) u125 125),(R u42 Z2124 42),Z2801⟩,⟨⟨Z905,Z4059,Z905,Z905⟩,Z1582,(R u42 Z2342 42),Z2902⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3291,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1110,Z4154,Z1110,Z1110⟩,Z1795,Z2487⟩,⟨⟨Z561,Z3645,Z561,Z561⟩,Z1365,(R u7 Z1965 7),Z2691⟩,⟨⟨Z735,Z3995,Z735,Z735⟩,Z1512,Z2203,Z2820⟩,⟨⟨Z942,Z4076,Z942,Z942⟩,Z1619,Z2386,(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u122 Z3091 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,Z4098,Z992,Z992⟩,(R u1 Z1656 1),Z2415⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3314,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1172,Z1846,Z2583⟩,⟨⟨Z612,Z3906,Z612,Z612⟩,Z1407,Z2022,(R Z2750 u125 125)⟩,⟨⟨Z787,(R Z4029 u60 60),Z787,Z787⟩,Z1540,Z2256,Z2850⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u122 Z3197 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1034,Z4125,Z1034,Z1034⟩,Z1722,Z2435⟩,⟨⟨Z484,Z3376,Z484,Z484⟩,Z1212,Z1889,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z653 6),(R Z3936 u62 62),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1425,Z2054,Z2783⟩,⟨⟨Z863,(R Z4046 u62 62),Z863,Z863⟩,Z1566,Z2317,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨Z189,(R (R Z3235 u64 64) u191 191),Z189,Z189⟩,⟨(R u6 Z1073 6),Z4142,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1769,Z2470⟩,⟨⟨Z516,Z3489,Z516,Z516⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1935 70),Z2678⟩,⟨⟨(R u7 Z706 7),Z3970,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,(R (R (R u42 Z2140 42) u58 58) u170 170),Z2806⟩,⟨⟨Z919,Z4063,Z919,Z919⟩,Z1586,Z2359,Z2906⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3295,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1124 7),Z4158,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1820 u164 164),(R u57 Z2497 57)⟩,⟨⟨Z569,Z3668,Z569,Z569⟩,(R Z1373 u123 123),(R u7 Z1976 7),Z2695⟩,⟨⟨Z749,(R Z4009 u60 60),Z749,Z749⟩,Z1517,(R (R Z2220 u105 105) u123 123),Z2832⟩,⟨⟨Z950,Z4081,Z950,Z950⟩,Z1623,Z2390,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3095,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z998,Z4103,Z998,Z998⟩,(R u65 Z1679 65),Z2420⟩,⟨⟨(R u42 Z437 42),Z3318,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1186,Z1850,(R Z2615 u179 179)⟩,⟨⟨Z619,Z3916,Z619,Z619⟩,Z1411,Z2033,Z2754⟩,⟨⟨(R u1 Z795 1),Z4033,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1547,Z2266,Z2856⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u122 Z3202 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,(R Z4129 u60 60),Z1041,Z1041⟩,Z1742,Z2442⟩,⟨⟨Z493,Z3384,Z493,Z493⟩,(R u57 Z1220 57),(R Z1900 u69 69),Z2650⟩,⟨⟨(R u70 Z668 70),Z3948,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1450 u157 157),Z2062,Z2787⟩,⟨⟨Z884,Z4050,Z884,Z884⟩,Z1571,(R (R Z2327 u105 105) u125 125),Z2889⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3246,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1093 70),Z4146,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1777,Z2477⟩,⟨⟨Z526,Z3524,Z526,Z526⟩,Z1330,(R u70 Z1944 70),Z2682⟩,⟨⟨(R u71 Z720 71),(R Z3975 u62 62),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,Z2170,Z2811⟩,⟨⟨Z926,Z4068,Z926,Z926⟩,(R (R Z1610 u64 64) u160 160),Z2371,Z2910⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3299,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1139 71),(R Z4162 u60 60),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1828,(R u57 Z2505 57)⟩,⟨⟨Z575,Z3696,Z575,Z575⟩,Z1377,(R u71 Z1991 71),Z2700⟩,⟨⟨Z760,Z4015,Z760,Z760⟩,Z1525,(R u42 Z2224 42),Z2836⟩,⟨⟨(R Z973 u148 148),Z4085,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1628,Z2395,(R u122 (R u121 Z2977 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z3116 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1002,Z4107,Z1002,Z1002⟩,(R u42 Z1698 42),Z2425⟩,⟨⟨(R Z469 u106 106),Z3327,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1194,Z1869,(R Z2620 u179 179)⟩,⟨⟨(R Z628 u69 69),Z3925,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1417,Z2039,Z2760⟩,⟨⟨(R u65 Z830 65),Z4038,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1553,(R Z2270 u106 106),Z2862⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3211,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1051 u69 69),Z4133,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1746,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z501,Z3390,Z501,Z501⟩,(R u57 Z1229 57),(R u6 Z1912 6),Z2659⟩,⟨⟨(R u70 Z676 70),Z3956,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1457,(R u57 (R u42 Z2074 42) 57),Z2792⟩,⟨⟨Z897,Z4055,Z897,Z897⟩,Z1576,Z2333,Z2893⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3259 u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1100 70),(R Z4150 u60 60),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1784,Z2483⟩,⟨⟨(R Z553 u140 140),Z3611,(R Z553 u140 140),(R Z553 u140 140)⟩,(R Z1348 u155 155),(R u70 Z1950 70),Z2686⟩,⟨⟨(R u71 Z727 71),Z3984,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1508,(R Z2193 u171 171),Z2815⟩,⟨⟨Z933,Z4072,Z933,Z933⟩,Z1614,Z2382,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3304,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1148 71),(R Z4166 u60 60),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1832,Z2557⟩,⟨⟨Z579,Z3816,Z579,Z579⟩,Z1386,(R u71 Z1999 71),(R Z2722 u181 181)⟩,⟨⟨Z771,Z4020,Z771,Z771⟩,Z1530,Z2230,Z2840⟩,⟨⟨Z978,Z4089,Z978,Z978⟩,Z1635,Z2401,(R u57 Z3010 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3015 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z984,Z4095,Z984,Z984⟩,Z1640,Z2412⟩,⟨⟨(R u65 Z396 65),Z3309,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1156 71),Z1841,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R Z602 u5 5),Z3866,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1404,Z2005,Z2742⟩,⟨⟨Z781,Z4026,Z781,Z781⟩,Z1537,Z2241,Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3124 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1025 u5 5),Z4112,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u42 Z1710 42),Z2432⟩,⟨⟨Z478,Z3372,Z478,Z478⟩,Z1204,Z1883,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z648 6),(R Z3933 u60 60),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1422,Z2048,Z2780⟩,⟨⟨Z856,Z4043,Z856,Z856⟩,Z1563,Z2304,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨Z164,(R (R Z3232 u64 64) u191 191),Z164,Z164⟩,⟨Z1057,Z4139,Z1057,Z1057⟩,Z1754,Z2465⟩,⟨⟨Z510,Z3446,Z510,Z510⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1923 6),Z2675⟩,⟨⟨(R u7 Z691 7),Z3965,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1478 u125 125),(R u42 Z2126 42),Z2802⟩,⟨⟨Z907,(R Z4060 u60 60),Z907,Z907⟩,Z1583,(R Z2353 u62 62),Z2903⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3292,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1116 7),(R Z4155 u60 60),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1798,(R u57 Z2490 57)⟩,⟨⟨Z562,Z3651,Z562,Z562⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1967 7),Z2692⟩,⟨⟨Z739,Z3998,Z739,Z739⟩,Z1513,Z2214,Z2821⟩,⟨⟨Z945,Z4077,Z945,Z945⟩,Z1620,Z2387,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u122 Z3092 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z994,(R Z4099 u60 60),Z994,Z994⟩,(R Z1661 u161 161),Z2416⟩,⟨⟨Z421,Z3315,Z421,Z421⟩,Z1178,Z1847,(R u122 Z2585 122)⟩,⟨⟨Z613,Z3908,Z613,Z613⟩,Z1408,Z2023,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z789,(R Z4030 u62 62),Z789,Z789⟩,Z1541,Z2257,Z2853⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3198,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1035,Z4126,Z1035,Z1035⟩,Z1725,Z2436⟩,⟨⟨Z486,Z3378,Z486,Z486⟩,Z1213,Z1890,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z661 70),Z3938,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1427,Z2059,Z2784⟩,⟨⟨Z866,Z4047,Z866,Z866⟩,Z1567,(R (R Z2323 u105 105) u125 125),Z2886⟩⟩,⟨⟨⟨Z190,(R (R Z3236 u64 64) u191 191),Z190,Z190⟩,⟨(R u70 Z1086 70),Z4143,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1773,Z2472⟩,⟨⟨Z519,Z3501,Z519,Z519⟩,(R Z1316 u89 89),(R u70 Z1938 70),Z2679⟩,⟨⟨(R Z709 u143 143),Z3972,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1482,(R (R (R u42 Z2141 42) u58 58) u170 170),Z2807⟩,⟨⟨Z921,Z4064,Z921,Z921⟩,Z1587,Z2363,Z2907⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3296,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1127 7),(R Z4159 u60 60),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1823 u164 164),(R u57 Z2499 57)⟩,⟨⟨Z570,Z3670,Z570,Z570⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1977 7),Z2696⟩,⟨⟨Z752,(R Z4010 u60 60),Z752,Z752⟩,Z1520,(R Z2221 u123 123),Z2833⟩,⟨⟨Z951,Z4082,Z951,Z951⟩,Z1624,Z2392,(R u122 (R u121 Z2973 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3096,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z999,Z4104,Z999,Z999⟩,(R (R Z1687 u105 105) u113 113),Z2421⟩,⟨⟨(R u42 Z440 42),Z3319,(R u42 Z440 42),(R u42 Z440 42)⟩,Z1190,Z1851,(R Z2616 u179 179)⟩,⟨⟨Z622,Z3920,Z622,Z622⟩,Z1413,Z2034,Z2756⟩,⟨⟨(R u1 Z804 1),Z4034,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1549,Z2267,Z2857⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u122 Z3203 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1043,(R Z4130 u62 62),Z1043,Z1043⟩,(R Z1743 u106 106),Z2444⟩,⟨⟨Z495,Z3385,Z495,Z495⟩,(R u57 Z1223 57),(R Z1901 u69 69),Z2651⟩,⟨⟨(R u70 Z670 70),Z3950,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1451 u157 157),(R u57 (R u42 Z2067 42) 57),Z2788⟩,⟨⟨Z892,Z4051,Z892,Z892⟩,Z1572,(R (R Z2328 u105 105) u125 125),Z2890⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3247,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1095 70),Z4147,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1778,Z2479⟩,⟨⟨Z527,Z3546,Z527,Z527⟩,Z1339,(R u70 Z1946 70),Z2683⟩,⟨⟨(R u71 Z721 71),(R Z3976 u62 62),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,Z2175,Z2812⟩,⟨⟨Z928,Z4069,Z928,Z928⟩,(R (R Z1611 u64 64) u160 160),(R Z2377 u106 106),Z2911⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3300,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1142 71),(R Z4163 u62 62),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1829,(R u57 Z2506 57)⟩,⟨⟨Z576,Z3749,Z576,Z576⟩,Z1378,(R u71 Z1993 71),Z2704⟩,⟨⟨Z761,Z4016,Z761,Z761⟩,Z1526,(R u42 Z2225 42),Z2837⟩,⟨⟨(R Z975 u148 148),Z4086,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1629,Z2396,(R u122 (R u121 Z2979 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z3117 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1003,Z4108,Z1003,Z1003⟩,Z1699,Z2427⟩,⟨⟨(R Z472 u106 106),Z3328,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1196,(R Z1874 u5 5),Z2626⟩,⟨⟨(R Z630 u69 69),Z3926,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1418,Z2040,Z2765⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4039,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1555,(R Z2271 u106 106),Z2863⟩⟩,⟨⟨⟨Z141,Z3228,Z141,Z141⟩,⟨(R Z1053 u69 69),Z4134,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1748,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z503,Z3415,Z503,Z503⟩,(R u57 Z1234 57),(R u6 Z1915 6),Z2660⟩,⟨⟨(R u70 Z677 70),Z3959,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1462,(R u57 Z2076 57),Z2793⟩,⟨⟨Z898,Z4056,Z898,Z898⟩,Z1578,(R u42 Z2334 42),Z2894⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3260 u123 123) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1102 70),(R Z4151 u62 62),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1786,Z2484⟩,⟨⟨Z554,Z3613,Z554,Z554⟩,Z1353,(R u70 Z1951 70),Z2688⟩,⟨⟨(R u71 Z729 71),Z3986,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1509,(R Z2194 u171 171),Z2817⟩,⟨⟨Z935,Z4073,Z935,Z935⟩,Z1615,Z2383,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3305,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1150 71),(R Z4167 u62 62),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1833,Z2560⟩,⟨⟨Z580,Z3817,Z580,Z580⟩,Z1387,(R u71 Z2000 71),(R Z2726 u181 181)⟩,⟨⟨Z772,Z4022,Z772,Z772⟩,Z1532,Z2232,Z2841⟩,⟨⟨Z979,Z4090,Z979,Z979⟩,Z1636,Z2404,(R u57 Z3011 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u122 Z3089 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z986,Z4096,Z986,Z986⟩,(R u1 Z1647 1),Z2413⟩,⟨⟨(R u65 Z399 65),Z3310,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1158,Z1842,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z609,Z3868,Z609,Z609⟩,Z1405,Z2011,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z784,Z4027,Z784,Z784⟩,Z1538,Z2254,Z2847⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u122 Z3195 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1027 u5 5),Z4123,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1716,Z2433⟩,⟨⟨Z480,Z3373,Z480,Z480⟩,Z1207,Z1884,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z650 6),(R Z3934 u60 60),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1423,Z2049,Z2781⟩,⟨⟨Z858,Z4044,Z858,Z858⟩,Z1564,Z2306,(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨Z187,(R (R Z3233 u64 64) u191 191),Z187,Z187⟩,⟨(R u6 Z1065 6),Z4140,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1760,Z2466⟩,⟨⟨Z512,Z3469,Z512,Z512⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1924 6),Z2676⟩,⟨⟨(R u7 Z703 7),Z3966,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1479 u89 89) u125 125),(R u42 Z2135 42),Z2804⟩,⟨⟨Z913,(R Z4061 u62 62),Z913,Z913⟩,Z1584,Z2357,Z2904⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3293,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1118 7),(R Z4156 u62 62),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1799,(R u57 Z2493 57)⟩,⟨⟨Z563,Z3661,Z563,Z563⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1968 7),Z2693⟩,⟨⟨Z745,Z4000,Z745,Z745⟩,Z1514,(R (R Z2217 u105 105) u123 123),Z2823⟩,⟨⟨Z947,Z4078,Z947,Z947⟩,Z1621,Z2388,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u122 Z3093 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z995,(R Z4100 u62 62),Z995,Z995⟩,(R u65 Z1670 65),Z2418⟩,⟨⟨(R u42 Z431 42),Z3316,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1181,Z1848,(R Z2590 u113 113)⟩,⟨⟨Z616,Z3910,Z616,Z616⟩,Z1409,Z2025,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z790,Z4031,Z790,Z790⟩,Z1543,Z2258,Z2854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3199,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1037,Z4127,Z1037,Z1037⟩,Z1731,Z2437⟩,⟨⟨Z487,Z3380,Z487,Z487⟩,Z1214,Z1892,Z2647⟩,⟨⟨(R u70 Z664 70),Z3944,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,Z2060,Z2785⟩,⟨⟨Z872,Z4048,Z872,Z872⟩,Z1569,(R Z2324 u105 105),Z2887⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z3237 u191 191),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u70 Z1089 70),(R Z4144 u60 60),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1774,Z2474⟩,⟨⟨Z521,Z3505,Z521,Z521⟩,Z1322,(R u70 Z1940 70),Z2680⟩,⟨⟨(R u71 Z714 71),(R Z3973 u60 60),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1483,(R (R (R u42 Z2142 42) u58 58) u170 170),Z2808⟩,⟨⟨Z924,Z4065,Z924,Z924⟩,Z1595,Z2365,Z2908⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3297,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1129 7),(R Z4160 u62 62),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1824 u164 164),(R u57 Z2502 57)⟩,⟨⟨Z572,Z3689,Z572,Z572⟩,Z1375,(R u7 Z1978 7),Z2697⟩,⟨⟨Z755,(R Z4011 u62 62),Z755,Z755⟩,Z1522,(R (R Z2222 u105 105) u123 123),Z2834⟩,⟨⟨Z965,Z4083,Z965,Z965⟩,Z1625,Z2393,(R u122 (R u121 Z2974 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3097,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1000,Z4105,Z1000,Z1000⟩,Z1693,Z2422⟩,⟨⟨Z442,Z3320,Z442,Z442⟩,Z1191,Z1852,(R Z2617 u179 179)⟩,⟨⟨Z625,Z3922,Z625,Z625⟩,Z1414,Z2035,Z2757⟩,⟨⟨(R u65 Z821 65),Z4035,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1550,Z2268,Z2858⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3204,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1045,Z4131,Z1045,Z1045⟩,(R Z1744 u106 106),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z496,Z3386,Z496,Z496⟩,(R u57 Z1225 57),(R Z1903 u69 69),Z2653⟩,⟨⟨(R u70 Z673 70),Z3951,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1452 u157 157),(R u57 (R u42 Z2070 42) 57),Z2790⟩,⟨⟨Z895,Z4053,Z895,Z895⟩,Z1573,Z2329,Z2891⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3257,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1097 70),Z4148,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1780,Z2480⟩,⟨⟨(R Z550 u140 140),Z3550,(R Z550 u140 140),(R Z550 u140 140)⟩,(R Z1344 u155 155),(R u70 Z1947 70),Z2684⟩,⟨⟨(R u71 Z723 71),Z3978,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1492,Z2177,Z2813⟩,⟨⟨Z929,Z4070,Z929,Z929⟩,(R (R Z1612 u64 64) u160 160),(R Z2380 u106 106),(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3301,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1144 71),Z4164,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1830,Z2541⟩,⟨⟨Z577,Z3756,Z577,Z577⟩,Z1380,(R u71 Z1994 71),Z2707⟩,⟨⟨Z766,Z4018,Z766,Z766⟩,Z1528,(R u42 Z2227 42),Z2838⟩,⟨⟨(R Z976 u148 148),(R Z4087 u60 60),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1633,Z2398,(R u122 (R u121 Z2981 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z3118 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1004,Z4109,Z1004,Z1004⟩,(R u42 Z1701 42),Z2429⟩,⟨⟨(R Z473 u106 106),Z3351,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1198,(R Z1876 u5 5),Z2627⟩,⟨⟨Z633,Z3928,Z633,Z633⟩,Z1419,Z2042,Z2766⟩,⟨⟨Z845,Z4040,Z845,Z845⟩,Z1560,(R Z2273 u106 106),Z2866⟩⟩,⟨⟨⟨Z161,Z3229,Z161,Z161⟩,⟨(R Z1054 u69 69),Z4135,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1749,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z504,Z3422,Z504,Z504⟩,(R u57 Z1235 57),(R u6 Z1918 6),Z2663⟩,⟨⟨(R u70 Z679 70),Z3960,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1468,(R u57 Z2078 57),Z2794⟩,⟨⟨Z902,Z4057,Z902,Z902⟩,Z1579,(R u42 Z2336 42),Z2896⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3262 u123 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1103 70),Z4152,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1789,Z2485⟩,⟨⟨Z559,Z3632,Z559,Z559⟩,Z1354,Z1952,Z2689⟩,⟨⟨(R u71 Z730 71),Z3987,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1510,(R Z2195 u171 171),Z2818⟩,⟨⟨Z937,(R Z4074 u60 60),Z937,Z937⟩,Z1616,Z2384,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3306,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1152 71),Z1834,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z590,Z3823,Z590,Z590⟩,Z1389,(R u71 Z2002 71),Z2729⟩,⟨⟨Z775,Z4023,Z775,Z775⟩,Z1533,(R u42 Z2234 42),Z2843⟩,⟨⟨Z981,Z4092,Z981,Z981⟩,Z1637,Z2409,(R u57 Z3012 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
