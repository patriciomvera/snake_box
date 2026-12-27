import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2463063 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 62129856897103) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 3342667) (lf 15235080355) (lf 15235080355)) (node (lf 35738221977645) (lf 128657088397396) (lf 35738221977645) (lf 35738221977645)) (lf 52232775721031)) (node (node (lf 1695889) (lf 1693419987324829752) (lf 1695889) (lf 1695889)) (node (lf 1053937981860438178) (lf 3408255) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9371810785588483047582) (lf 9224371956933029675210)) (node (node (lf 47830836371475) (lf 8121098305) (lf 47830836371475) (lf 47830836371475)) (node (lf 12550840499) (lf 14362402902) (lf 12550840499) (lf 12550840499)) (lf 12027736546106338197510) (lf 14966988961)) (node (node (lf 981886983952629915) (lf 3260709) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35737953542185) (lf 12080021544) (lf 35737953542185) (lf 35737953542185)) (lf 14027448519) (lf 1071983720075411622))) (node (node (node (lf 1089541) (lf 132507192058031) (lf 1089541) (lf 1089541)) (node (lf 810742502000967812) (lf 3440987) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115557138589) (lf 131956025983066) (lf 106115557138589) (lf 106115557138589)) (lf 999917878962176198)) (node (node (lf 1204243) (lf 8255266875) (lf 1204243) (lf 1204243)) (node (lf 12685025453) (lf 1089576) (lf 12685025453) (lf 12685025453)) (lf 106115691323553) (lf 14832853197)) (node (node (lf 7895918115861830975622) (lf 3482023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11363464596172608782356) (lf 17046757502) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15638143175) (lf 7181492323)) (node (node (lf 12684894365) (lf 3178801) (lf 12684894365) (lf 12684894365)) (node (lf 136901614297241) (lf 105565196386356) (lf 136901614297241) (lf 136901614297241)) (lf 16174948557) (lf 136905372803303))) (node (node (node (lf 1368199) (lf 1974385) (lf 1368199) (lf 1368199)) (node (lf 127005875364007) (lf 3457383) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823350956091) (lf 136355146301546) (lf 69823350956091) (lf 69823350956091)) (lf 14564384921)) (node (node (lf 12013756563) (lf 1024061) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 15301910628) (lf 11879702695) (lf 11879702695)) (lf 5033746499) (lf 1826911)) (node (node (lf 84628054252200188107194376) (lf 3244303) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 34638441930775) (lf 14362484822) (lf 34638441930775) (lf 34638441930775)) (lf 12175256455500821782594) (lf 6778806341)) (node (node (lf 12819112095) (lf 3522871) (lf 12819112095) (lf 12819112095)) (node (lf 34638576050203) (lf 125356540198966) (lf 34638576050203) (lf 34638576050203)) (lf 14295916691) (lf 131407411962059))) (node (node (node (lf 1286277) (lf 1007699) (lf 1286277) (lf 1286277)) (node (lf 1400875) (lf 3424627) (lf 1400875) (lf 1400875)) (lf 106115691372719) (lf 52232909840411)) (node (node (lf 117110136283283) (lf 140204578693311) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607917) (lf 1187975) (lf 132504104607917) (lf 132504104607917)) (lf 11953940561512599404548) (lf 14967038111)) (node (node (lf 1269787) (lf 3162395) (lf 1269787) (lf 1269787)) (node (lf 855785096552530086) (lf 17046839422) (lf 855785096552530086) (lf 855785096552530086)) (lf 6241755205) (lf 57731273252903)) (node (node (lf 10805813401) (lf 3473729) (lf 10805813401) (lf 10805813401)) (node (lf 105015911211163) (lf 138550948364346) (lf 105015911211163) (lf 105015911211163)) (lf 12544200349672429731908) (lf 7181475885)))) (node (node (node (node (lf 548899) (lf 61030076833839) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 3424597) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723570810909) (lf 139652204838996) (lf 68723570810909) (lf 68723570810909)) (lf 52232641470487)) (node (node (lf 1433759) (lf 16711876792) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 3309953) (lf 1417261) (lf 1417261)) (lf 4362592317) (lf 9224362949183415074970)) (node (node (lf 84023517438318590189256710) (lf 3187075) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388643) (lf 15301927012) (lf 12282388643) (lf 12282388643)) (lf 15503777987) (lf 14564335777)) (node (node (lf 4093878299) (lf 3260711) (lf 4093878299) (lf 4093878299)) (node (lf 66524279119913) (lf 14227767336) (lf 66524279119913) (lf 66524279119913)) (lf 14966972619) (lf 57731273498665))) (node (node (node (lf 565253) (lf 131407411994831) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 3277149) (lf 1368103) (lf 1368103)) (node (lf 139100905971885) (lf 126459138850916) (lf 139100905971885) (lf 139100905971885)) (lf 999917328870719638)) (node (node (lf 5570207763) (lf 16980599003) (lf 5570207763) (lf 5570207763)) (node (lf 3288719403) (lf 12214902838) (lf 3288719403) (lf 3288719403)) (lf 106115288670369) (lf 139103053766869)) (node (node (lf 1253401) (lf 3178761) (lf 1253401) (lf 1253401)) (node (lf 103916265447603) (lf 1187880) (lf 103916265447603) (lf 103916265447603)) (lf 15638143185) (lf 7181459491)) (node (node (lf 14832607389) (lf 3195187) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184537) (lf 125356405981236) (lf 136902151184537) (lf 136902151184537)) (lf 5839167571) (lf 16175145189))) (node (node (node (lf 9740061023700435124228) (lf 925745) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1035927981531652230) (lf 3391851) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 34638576148511) (lf 138554572243056) (lf 34638576148511) (lf 34638576148511)) (lf 1777877)) (node (node (lf 29138736029715) (lf 16980590780) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226795) (lf 15704563818) (lf 12819226795) (lf 12819226795)) (lf 13624713411) (lf 69825364451407)) (node (node (lf 119307280507029) (lf 3490067) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638307581975) (lf 15302008932) (lf 34638307581975) (lf 34638307581975)) (lf 129206509478091) (lf 6778560549)) (node (node (lf 14966579355) (lf 3440955) (lf 14966579355) (lf 14966579355)) (node (lf 94905178124558541550665770) (lf 136351656640566) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14698569923) (lf 1126030764498763978))) (node (node (node (lf 1679517) (lf 679987) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 3252619) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200686117023) (lf 104576584816600607743361050)) (node (node (lf 117110136348821) (lf 140204511576254) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 1105960) (lf 1466419) (lf 1466419)) (lf 117111747289283) (lf 140202699612375)) (node (node (lf 50031738707987) (lf 3440925) (lf 50031738707987) (lf 50031738707987)) (node (lf 855784546461073558) (lf 102264782405656) (lf 855784546461073558) (lf 855784546461073558)) (lf 13758980293) (lf 13208337187768711561254)) (node (node (lf 2617548835) (lf 3490115) (lf 2617548835) (lf 2617548835)) (node (lf 9224227824150620029082) (lf 119859653066816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 12544200349672429617172) (lf 7584129101)))) (node (node (node (node (lf 1597573) (lf 69826438291503) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 3359063) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557187741) (lf 128657222615126) (lf 106115557187741) (lf 106115557187741)) (lf 12617969311018801217558)) (node (node (lf 1187857) (lf 8523849851) (lf 1187857) (lf 1187857)) (node (lf 4094042157) (lf 1106053) (lf 4094042157) (lf 4094042157)) (lf 4362575905) (lf 68725718605909)) (node (node (lf 100615985504407) (lf 3252619) (lf 100615985504407) (lf 100615985504407)) (node (lf 6863008549520194945170) (lf 15704580202) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 118211393151171) (lf 122060556337312)) (node (node (lf 6241361941) (lf 3506473) (lf 6241361941) (lf 6241361941)) (node (lf 66524816023577) (lf 15435874344) (lf 66524816023577) (lf 66524816023577)) (lf 16040845519) (lf 66528037642341))) (node (node (node (lf 1613957) (lf 140203773452495) (lf 1613957) (lf 1613957)) (node (lf 56628540153895) (lf 3514795) (lf 56628540153895) (lf 56628540153895)) (node (lf 9298023808194401697948) (lf 138553766936676) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 66526426882073)) (node (node (lf 82814444134824463330082835) (lf 17114816699) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3154468903) (lf 12885991488) (lf 3154468903) (lf 3154468903)) (lf 869299194305052832) (lf 14832804045)) (node (node (lf 48929945346057) (lf 3178765) (lf 48929945346057) (lf 48929945346057)) (node (lf 101716973625493) (lf 12215001142) (lf 101716973625493) (lf 101716973625493)) (lf 1044949476048404616) (lf 15369789603)) (node (node (lf 6375612447) (lf 3473717) (lf 6375612447) (lf 6375612447)) (node (lf 1116998273120780440) (lf 136351522422836) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 6107619411) (lf 1925227))) (node (node (node (lf 630801) (lf 132506789224625) (lf 630801) (lf 630801)) (node (lf 57727112241161) (lf 3309933) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823216672815) (lf 139654889193596) (lf 69823216672815) (lf 69823216672815)) (lf 14564368537)) (node (node (lf 46731190542357) (lf 16980345020) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040583343) (lf 16644087928) (lf 16040583343) (lf 16040583343)) (lf 15235342531) (lf 12913148743045081579550)) (node (node (lf 101715631349897) (lf 3211543) (lf 101715631349897) (lf 101715631349897)) (node (lf 11437260579666835849238) (lf 15704662122) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129206509461699) (lf 127558718603460)) (node (node (lf 8191210140627843104918) (lf 3178813) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94905178124557991190806554) (lf 116560715481146) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 48933972369477) (lf 1126029114627145898))) (node (node (node (lf 385041) (lf 2056371) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 3473785) (lf 102815948431523) (lf 102815948431523)) (lf 140200551866543) (lf 138003676373211)) (node (node (lf 7822230220957683957892) (lf 8523849841) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187603) (lf 12214919222) (lf 3557187603) (lf 3557187603)) (lf 15369609413) (lf 140202699579599)) (node (node (lf 120407194837147) (lf 3244321) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772813337) (lf 119856968712216) (lf 31339772813337) (lf 31339772813337)) (lf 14832738501) (lf 128108608413863)) (node (node (lf 3422871587) (lf 3342661) (lf 3422871587) (lf 3422871587)) (node (lf 1548349) (lf 131954281152576) (lf 1548349) (lf 1548349)) (lf 119311307415701) (lf 13429734147099646853164)))) (node (node (node (node (lf 1335443) (lf 132507192090831) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 3490135) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100906021045) (lf 139652339056726) (lf 139100906021045) (lf 139100906021045)) (lf 122610110881943)) (node (node (lf 1187977) (lf 8523833451) (lf 1187977) (lf 1187977)) (node (lf 11879686315) (lf 1187973) (lf 11879686315) (lf 11879686315)) (lf 106115691421873) (lf 68725718556701)) (node (node (lf 118208171532435) (lf 3318163) (lf 118208171532435) (lf 118208171532435)) (node (lf 29140480991253) (lf 16644104312) (lf 29140480991253) (lf 29140480991253)) (lf 14027382981) (lf 6913040483)) (node (node (lf 10537361557) (lf 3244331) (lf 10537361557) (lf 10537361557)) (node (lf 101717107974297) (lf 16912449576) (lf 101717107974297) (lf 101717107974297)) (lf 1712335) (lf 13282196226605860044900))) (node (node (node (lf 319495) (lf 8855513644349823500462) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 3539301) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564735) (lf 136354877866086) (lf 1564735) (lf 1564735)) (lf 136903762043093)) (node (node (lf 14161191059) (lf 9372081034554964132026) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 14362386518) (lf 7449468967) (lf 7449468967)) (lf 4765294659) (lf 16980353181)) (node (node (lf 84626873552489231146975240) (lf 3293453) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 828761849185206420) (lf 12886089792) (lf 828761849185206420) (lf 828761849185206420)) (lf 1663051) (lf 15772442819)) (node (node (lf 6375858207) (lf 3408183) (lf 6375858207) (lf 6375858207)) (node (lf 33539064487963) (lf 105565330604086) (lf 33539064487963) (lf 33539064487963)) (lf 6107586579) (lf 7181459499))) (node (node (node (lf 9887797121271134814212) (lf 132507124760752) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347790445215167578120) (lf 3342703) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691405495) (lf 16711884953)) (node (node (lf 99516071190675) (lf 8523604031) (lf 99516071190675) (lf 99516071190675)) (node (lf 91882494649641645491191824) (lf 17046741118) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1613893) (lf 17114587355)) (node (node (lf 7969822190145161576596) (lf 3408153) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015777091735) (lf 16644186232) (lf 105015777091735) (lf 105015777091735)) (lf 1053955576194228418) (lf 127558718357668)) (node (node (lf 10625612834976808796176) (lf 3244351) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 103916399648939) (lf 126456320278586) (lf 103916399648939) (lf 103916399648939)) (lf 51133264076869) (lf 7584178253))) (node (node (node (lf 647215) (lf 137454121795762) (lf 647215) (lf 647215)) (node (lf 129204361715875) (lf 3219847) (lf 129204361715875) (lf 129204361715875)) (lf 7084410014100092207262) (lf 122610245066907)) (node (node (lf 47830433718291) (lf 8523751489) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959840803) (lf 12886007872) (lf 3959840803) (lf 3959840803)) (lf 1630279) (lf 14967087313)) (node (node (lf 120409073901723) (lf 3391779) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524816023607) (lf 131951596797976) (lf 66524816023607) (lf 66524816023607)) (lf 6375989319) (lf 1071984270166999206)) (node (node (lf 12013838499) (lf 3342663) (lf 12013838499) (lf 12013838499)) (node (lf 68723839311931) (lf 117661971955796) (lf 68723839311931) (lf 68723839311931)) (lf 972894631594852500) (lf 62129856929895))))) (node (node (node (node (node (lf 286725) (lf 62129856897071) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 3359055) (lf 12013887651) (lf 12013887651)) (node (lf 35738221977629) (lf 131955623329876) (lf 35738221977629) (lf 35738221977629)) (lf 52232775720983)) (node (node (lf 1302663) (lf 136904835801273) (lf 1302663) (lf 1302663)) (node (lf 1053944579064430763) (lf 3441023) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9371806279240076607646) (lf 8191345281055680184474)) (node (node (lf 47832446984211) (lf 1729451534465237056) (lf 47832446984211) (lf 47832446984211)) (node (lf 12148170915) (lf 14630469639) (lf 12148170915) (lf 12148170915)) (lf 12027736550504384708614) (lf 14832836817)) (node (node (lf 981886983952621714) (lf 3162407) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35737953542169) (lf 12214255656) (lf 35737953542169) (lf 35737953542169)) (lf 14966989007) (lf 1908841))) (node (node (node (lf 73733) (lf 140203907735759) (lf 73733) (lf 73733)) (node (lf 1026915284114751620) (lf 3490139) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 139101174472885) (lf 136354072559706) (lf 139101174472885) (lf 139101174472885)) (lf 999917878962176150)) (node (node (lf 1543675923) (lf 8255135803) (lf 1543675923) (lf 1543675923)) (node (lf 12684992677) (lf 12080021509) (lf 12684992677) (lf 12684992677)) (lf 106115557171377) (lf 16980353243)) (node (node (lf 7896026202252887867526) (lf 3514795) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11363446580124630417428) (lf 10200743953) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14564335813) (lf 6913024067)) (node (node (lf 14832378013) (lf 3211569) (lf 14832378013) (lf 14832378013)) (node (lf 106115288703129) (lf 116560312827956) (lf 106115288703129) (lf 106115288703129)) (lf 16174948557) (lf 16175145191))) (node (node (node (lf 1630343) (lf 925807) (lf 1630343) (lf 1630343)) (node (lf 819750800901554310) (lf 3506535) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 35738356211759) (lf 138554169589866) (lf 35738356211759) (lf 35738356211759)) (lf 16711885015)) (node (node (lf 14161240211) (lf 8389369917) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 15435874309) (lf 12819243183) (lf 12819243183)) (lf 6644359235) (lf 52232909938767)) (node (node (lf 88520954929301) (lf 3260687) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339772698647) (lf 14630469649) (lf 31339772698647) (lf 31339772698647)) (lf 12175328513094859710530) (lf 6778806309)) (node (node (lf 14966595743) (lf 3211577) (lf 14966595743) (lf 14966595743)) (node (lf 67624193450011) (lf 126456051843126) (lf 67624193450011) (lf 67624193450011)) (lf 14698602707) (lf 131407411962027))) (node (node (node (lf 1417349) (lf 1007667) (lf 1417349) (lf 1417349)) (node (lf 58827831877675) (lf 3473779) (lf 58827831877675) (lf 58827831877675)) (lf 106115691372703) (lf 104576584825608357357961290)) (node (node (lf 99516339658901) (lf 140203773386943) (lf 99516339658901) (lf 99516339658901)) (node (lf 864788446912544912) (lf 10200743943) (lf 864788446912544912) (lf 864788446912544912)) (lf 13758931139) (lf 17114587343)) (node (node (lf 32437673631771) (lf 3195163) (lf 32437673631771) (lf 32437673631771)) (node (lf 855785096552530070) (lf 10200875032) (lf 855785096552530070) (lf 855785096552530070)) (lf 630853) (lf 56631493189671)) (node (node (lf 12953329821) (lf 3522881) (lf 12953329821) (lf 12953329821)) (node (lf 102816351084699) (lf 139650460008506) (lf 102816351084699) (lf 102816351084699)) (lf 12544200349672429731860) (lf 8389484621)))) (node (node (node (node (lf 9518817198302440767492) (lf 69826438324303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 3473749) (lf 55528088969251) (lf 55528088969251)) (node (lf 95509714830349899919622172) (lf 119861129461846) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 47834326425623)) (node (node (lf 1695903) (lf 136904768684216) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 57349) (lf 3020251173) (lf 3020251173)) (lf 35738356162593) (lf 9224371956382669815962)) (node (node (lf 84023517546408279781031942) (lf 3195139) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 15435874311) (lf 12282388627) (lf 12282388627)) (lf 14430101703) (lf 122060556402896)) (node (node (lf 4093911069) (lf 3375401) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119897) (lf 14362001448) (lf 66524279119897) (lf 66524279119897)) (lf 16040714443) (lf 66528037642343))) (node (node (node (lf 1122437) (lf 131407411994799) (lf 1122437) (lf 1122437)) (node (lf 56627600613411) (lf 3342685) (lf 56627600613411) (lf 56627600613411)) (node (lf 139100905971869) (lf 128658162139236) (lf 139100905971869) (lf 139100905971869)) (lf 1777753)) (node (node (lf 1812127763) (lf 16980598971) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 12482723845) (lf 3288719399) (lf 3288719399)) (lf 7121298999747529801888) (lf 121510733455517)) (node (node (lf 48929945346069) (lf 3211529) (lf 48929945346069) (lf 48929945346069)) (node (lf 101716973740181) (lf 12080021521) (lf 101716973740181) (lf 101716973740181)) (lf 15638077577) (lf 15504023779)) (node (node (lf 8117414157133615939732) (lf 3375413) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 864792845495992472) (lf 126455917625396) (lf 864792845495992472) (lf 864792845495992472)) (lf 6107603027) (lf 16712016101))) (node (node (node (lf 684626317392527492) (lf 132507192074449) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 22542605918217) (lf 3441003) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216705591) (lf 139654083887216) (lf 69823216705591) (lf 69823216705591)) (lf 16711885013)) (node (node (lf 46730922074131) (lf 139104999932092) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040452267) (lf 16107044869) (lf 16040452267) (lf 16040452267)) (lf 15235326147) (lf 69825364451359)) (node (node (lf 101715631349911) (lf 3227925) (lf 101715631349911) (lf 101715631349911)) (node (lf 11437260579666835947558) (lf 15435874321) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 120410282221763) (lf 13134550210374361710628)) (node (node (lf 12819095703) (lf 3473723) (lf 12819095703) (lf 12819095703)) (node (lf 94905178124558541550665754) (lf 138550679928886) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14698569875) (lf 1126030764498763946))) (node (node (node (lf 1679533) (lf 1666398938913718322) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 3375481) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 105015911309487) (lf 104576584825607806998102042)) (node (node (lf 6641530511650192507012) (lf 140203706269886) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691421747) (lf 12080021511) (lf 3691421747) (lf 3691421747)) (lf 125907840311491) (lf 122610245099679)) (node (node (lf 10404224882845128286226) (lf 3522847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1515577) (lf 105563317338136) (lf 1515577) (lf 1515577)) (lf 14832738507) (lf 13208364209916567142438)) (node (node (lf 2885984291) (lf 3178821) (lf 2885984291) (lf 2885984291)) (node (lf 9224227824150619963546) (lf 125357211287616) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 117112149942421) (lf 7584129069)))) (node (node (node (node (lf 1204359) (lf 110621361578709332567638062) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 3408215) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472891) (lf 131955757547606) (lf 139101174472891) (lf 139101174472891)) (lf 12617996333166656798742)) (node (node (lf 139273) (lf 8389615723) (lf 139273) (lf 139273)) (node (lf 401453) (lf 139269) (lf 401453) (lf 401453)) (lf 4362477601) (lf 51133398294557)) (node (node (lf 118208171548823) (lf 3260675) (lf 118208171548823) (lf 118208171548823)) (node (lf 1482805) (lf 16107044871) (lf 1482805) (lf 1482805)) (lf 127008023044291) (lf 122060287901856)) (node (node (lf 6241624093) (lf 3522857) (lf 6241624093) (lf 6241624093)) (node (lf 66524279021593) (lf 15704342568) (lf 66524279021593) (lf 66524279021593)) (lf 8781650092566125297862) (lf 62129454227497))) (node (node (node (lf 1105927) (lf 140203773452463) (lf 1105927) (lf 1105927)) (node (lf 30239724199971) (lf 3375461) (lf 30239724199971) (lf 30239724199971)) (node (lf 9298023808194401632412) (lf 139653278580836) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66526426865689)) (node (node (lf 10134659219) (lf 16846250203) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 14227767301) (lf 4228243499) (lf 4228243499)) (lf 869299194036617376) (lf 16980353237)) (node (node (lf 48932092846103) (lf 3195149) (lf 48932092846103) (lf 48932092846103)) (node (lf 103915996881045) (lf 12482723857) (lf 103915996881045) (lf 103915996881045)) (lf 1044953874094915720) (lf 15772475619)) (node (node (lf 2080595991) (lf 3506485) (lf 2080595991) (lf 2080595991)) (node (lf 1531963) (lf 138550545711156) (lf 1531963) (lf 1531963)) (lf 5839151171) (lf 7449960523))) (node (node (node (lf 237573) (lf 132507124957392) (lf 237573) (lf 237573)) (node (lf 57727112224777) (lf 3342701) (lf 57727112224777) (lf 57727112224777)) (lf 69823216672799) (lf 136903762026649)) (node (node (lf 46732801155093) (lf 2089087) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 16912449541) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14161633475) (lf 12913288357382577569822)) (node (node (lf 119309428072601) (lf 3227927) (lf 119309428072601) (lf 119309428072601)) (node (lf 11437260579116744491030) (lf 16107044881) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 129207314800843) (lf 127558718603428)) (node (node (lf 1318945) (lf 3195197) (lf 1318945) (lf 1318945)) (node (lf 105016045559987) (lf 117660227125306) (lf 105016045559987) (lf 105016045559987)) (lf 48933972369429) (lf 9224444022773874507946))) (node (node (node (lf 647185) (lf 1859795) (lf 647185) (lf 647185)) (node (lf 129204227498147) (lf 3506553) (lf 129204227498147) (lf 129204227498147)) (lf 140200551866527) (lf 121510733439179)) (node (node (lf 7822230220957885309060) (lf 8523849793) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959873587) (lf 12482723847) (lf 3959873587) (lf 3959873587)) (lf 15369674949) (lf 140202699579551)) (node (node (lf 102814874558611) (lf 3277089) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524279136309) (lf 125354526933016) (lf 66524279136309) (lf 66524279136309)) (lf 990906280989769924) (lf 131407143526599)) (node (node (lf 87650737709102135901454371) (lf 3162439) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 35738222026805) (lf 136352327729216) (lf 35738222026805) (lf 35738222026805)) (lf 121510330671253) (lf 13429788193594112835628)))) (node (node (node (node (lf 1597587) (lf 132507192090799) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 3539287) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100906021037) (lf 125358956118106) (lf 139100906021037) (lf 139100906021037)) (lf 122609976631447)) (node (node (lf 1319057) (lf 8523833435) (lf 1319057) (lf 1319057)) (node (lf 11611234469) (lf 10200743941) (lf 11611234469) (lf 11611234469)) (lf 106115691421857) (lf 12839492372788972978204)) (node (node (lf 118209782145171) (lf 3326211) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339638464533) (lf 16912449543) (lf 31339638464533) (lf 31339638464533)) (lf 14564253893) (lf 7181475939)) (node (node (lf 12684861595) (lf 3260715) (lf 12684861595) (lf 12684861595)) (node (lf 136901614297269) (lf 17046683688) (lf 136901614297269) (lf 136901614297269)) (lf 16174948559) (lf 132506789404901))) (node (node (node (lf 581639) (lf 9372026984762365821102) (lf 581639) (lf 581639)) (node (lf 100617059360931) (lf 3359079) (lf 100617059360931) (lf 100617059360931)) (node (lf 35738356244535) (lf 138553901154406) (lf 35738356244535) (lf 35738356244535)) (lf 119311441764505)) (node (node (lf 10403111059) (lf 2072701) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 14630469637) (lf 7449600047) (lf 7449600047)) (lf 5033730115) (lf 139103053717709)) (node (node (lf 84628054252200188107210772) (lf 3326221) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 846776247694688404) (lf 14227767313) (lf 846776247694688404) (lf 846776247694688404)) (lf 58829979623499) (lf 15772442787)) (node (node (lf 86441664369572614550798358) (lf 3424567) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 33539064422427) (lf 116560447045686) (lf 33539064422427) (lf 33539064422427)) (lf 14430150867) (lf 7181262891))) (node (node (node (lf 1286289) (lf 1085498367650955440) (lf 1286289) (lf 1286289)) (node (lf 89464347826474012186542088) (lf 3482023) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691405487) (lf 16711884953)) (node (node (lf 117108257235091) (lf 14093884496544365527102) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751783085) (lf 139271) (lf 106114751783085) (lf 106114751783085)) (lf 55531042021443) (lf 14967070879)) (node (node (lf 7969822186296669536392) (lf 3473689) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107859607) (lf 16912449553) (lf 101717107859607) (lf 101717107859607)) (lf 1053962173398212802) (lf 1892455)) (node (node (lf 10805829789) (lf 3350935) (lf 10805829789) (lf 10805829789)) (node (lf 103916399583387) (lf 128655343566906) (lf 103916399583387) (lf 103916399583387)) (lf 51133264076821) (lf 7584178221))) (node (node (node (lf 9961593105864873607174) (lf 2039929) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 3416479) (lf 129205167055019) (lf 129205167055019)) (lf 9371810785588751548590) (lf 122610245001371)) (node (node (lf 30238650343447) (lf 8389599345) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959840787) (lf 14227767303) (lf 3959840787) (lf 3959840787)) (lf 56630687883331) (lf 14967087265)) (node (node (lf 120409073868947) (lf 3522851) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772715033) (lf 136349643374616) (lf 31339772715033) (lf 31339772715033)) (lf 7449731143) (lf 8781695141208057757862)) (node (node (lf 15235063971) (lf 3162443) (lf 15235063971) (lf 15235063971)) (node (lf 33539064504365) (lf 119860995244116) (lf 33539064504365) (lf 33539064504365)) (lf 990909030104334484) (lf 69826572574827))))) (node (node (node (node (node (lf 548869) (lf 69826438324327) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 3375445) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723839311925) (lf 136353669906516) (lf 68723839311925) (lf 68723839311925)) (lf 48934106488855)) (node (node (lf 1433735) (lf 16712007896) (lf 1433735) (lf 1433735)) (node (lf 1053944578930204834) (lf 3178881) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1581121) (lf 9224371956933029675162)) (node (node (lf 47832447049751) (lf 1729450434685173824) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170899) (lf 14630838362) (lf 12148170899) (lf 12148170899)) (lf 13893165251) (lf 14832836769)) (node (node (lf 1286173) (lf 3211559) (lf 1286173) (lf 1286173)) (node (lf 66524816023605) (lf 12482723880) (lf 66524816023605) (lf 66524816023605)) (lf 16040730831) (lf 62129454243941))) (node (node (node (lf 172037) (lf 140203907735727) (lf 172037) (lf 172037)) (node (lf 1026919682161262724) (lf 3539291) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 139101174472877) (lf 138553095848026) (lf 139101174472877) (lf 139101174472877)) (lf 972895731106496662)) (node (node (lf 1812111379) (lf 17114833147) (lf 1812111379) (lf 1812111379)) (node (lf 846773498580123812) (lf 12080685108) (lf 846773498580123812) (lf 846773498580123812)) (lf 106115557171361) (lf 14832853149)) (node (node (lf 7896026205551489900678) (lf 3547567) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11363464594523139899412) (lf 10201735192) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15638077637) (lf 6913024035)) (node (node (lf 12684861589) (lf 3244337) (lf 12684861589) (lf 12684861589)) (node (lf 136902151184565) (lf 117659824472116) (lf 136902151184565) (lf 136902151184565)) (lf 1974481) (lf 16712016103))) (node (node (node (lf 1122313) (lf 7584210993) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 3539303) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 69823350956087) (lf 139653681234026) (lf 69823350956087) (lf 69823350956087)) (lf 14564384921)) (node (node (lf 7748434236364146507923) (lf 139105067049149) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 15436128358) (lf 16040468655) (lf 16040468655)) (lf 97322144410151951708749891) (lf 69825364451415)) (node (node (lf 84122774184073) (lf 3326223) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638307680279) (lf 14630920282) (lf 34638307680279) (lf 34638307680279)) (lf 12175328519692063703115) (lf 7047258149)) (node (node (lf 10671579287) (lf 3359035) (lf 10671579287) (lf 10671579287)) (node (lf 32439015923739) (lf 128655075131446) (lf 32439015923739) (lf 32439015923739)) (lf 14430134467) (lf 131407411765419))) (node (node (node (lf 1679493) (lf 811091) (lf 1679493) (lf 1679493)) (node (lf 58827831894059) (lf 3506547) (lf 58827831894059) (lf 58827831894059)) (lf 140200686117047) (lf 104576584825608357357961242)) (node (node (lf 117108525703317) (lf 140204511707358) (lf 117108525703317) (lf 117108525703317)) (node (lf 1080961229026328720) (lf 10201653272) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14295802051) (lf 17114587295)) (node (node (lf 50031738724379) (lf 3244315) (lf 50031738724379) (lf 50031738724379)) (node (lf 828762948696850582) (lf 98966247473176) (lf 828762948696850582) (lf 828762948696850582)) (lf 761933) (lf 13208364209916567371846)) (node (node (lf 12953329817) (lf 3547567) (lf 12953329817) (lf 12953329817)) (node (lf 7010609527555859234970) (lf 116561118134336) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 12544182333624451366932) (lf 8389484589)))) (node (node (node (node (lf 1204357) (lf 69826438324271) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 3490133) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557187765) (lf 125358687682646) (lf 106115557187765) (lf 106115557187765)) (lf 12617996333166656897094)) (node (node (lf 1695919) (lf 136904768684216) (lf 1695919) (lf 1695919)) (node (lf 368683) (lf 1105925) (lf 368683) (lf 368683)) (lf 4362592305) (lf 1810525)) (node (node (lf 100615582834835) (lf 3219847) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550824099) (lf 15436144742) (lf 12550824099) (lf 12550824099)) (lf 15503843527) (lf 999920078052524192)) (node (node (lf 6241394717) (lf 3408169) (lf 6241394717) (lf 6241394717)) (node (lf 35737953443865) (lf 14630469672) (lf 35737953443865) (lf 35737953443865)) (lf 14966972615) (lf 62129454243881))) (node (node (node (lf 1220741) (lf 140203773485263) (lf 1220741) (lf 1220741)) (node (lf 30239724216359) (lf 3318163) (lf 30239724216359) (lf 30239724216359)) (node (lf 7084401006900703232156) (lf 131956697071716) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 66526426882133)) (node (node (lf 3422740499) (lf 17114816747) (lf 3422740499) (lf 3422740499)) (node (lf 4228259887) (lf 12483338298) (lf 4228259887) (lf 4228259887)) (lf 869299194305118384) (lf 139103053766861)) (node (node (lf 31338296188951) (lf 3227913) (lf 31338296188951) (lf 31338296188951)) (node (lf 103915996995733) (lf 12080783412) (lf 103915996995733) (lf 103915996995733)) (lf 1044953874766020804) (lf 15772459235)) (node (node (lf 1302559) (lf 3391797) (lf 1302559) (lf 1302559)) (node (lf 1116998273120780468) (lf 128654940913716) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 5704933443) (lf 16712081641))) (node (node (node (lf 237585) (lf 132507192074417) (lf 237585) (lf 237585)) (node (lf 57727112241189) (lf 3457387) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823216705583) (lf 138555109113976) (lf 69823216705583) (lf 69823216705583)) (lf 14564368537)) (node (node (lf 46732801122323) (lf 139104999932092) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226791) (lf 16107217008) (lf 12819226791) (lf 12819226791)) (lf 13624729795) (lf 69825364418639)) (node (node (lf 119307817394327) (lf 3277077) (lf 119307817394327) (lf 119307817394327)) (node (lf 11437260579666835947542) (lf 15436226662) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 129206375243971) (lf 128108474425541)) (node (node (lf 14966579351) (lf 3506491) (lf 14966579351) (lf 14966579351)) (node (lf 94905178124558541550600218) (lf 139650191573046) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 8043744303020015894674) (lf 1071985919098699946))) (node (node (node (lf 918828892453732484) (lf 2056419) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082665643) (lf 3408249) (lf 102816082665643) (lf 102816082665643)) (lf 105015911309471) (lf 122610379350227)) (node (node (lf 7822122132367603810436) (lf 1148555359906676926) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959857203) (lf 12080701492) (lf 3959857203) (lf 3959857203)) (lf 125908377182403) (lf 140202699612367)) (node (node (lf 10404368998033204142098) (lf 3178785) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35737953558581) (lf 116558433779736) (lf 35737953558581) (lf 35737953558581)) (lf 14027432133) (lf 13208364209366475784230)) (node (node (lf 6644080675) (lf 3195205) (lf 6644080675) (lf 6644080675)) (node (lf 9224218816401005428890) (lf 126456722931776) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 121510599237829) (lf 8389435469)))) (node (node (node (node (lf 1335431) (lf 132507192090855) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 3424599) (lf 55528894341157) (lf 55528894341157)) (node (lf 103916399665325) (lf 136353804124246) (lf 103916399665325) (lf 103916399665325)) (lf 12617996332616565440534)) (node (node (lf 270353) (lf 8389615707) (lf 270353) (lf 270353)) (node (lf 368677) (lf 1187845) (lf 368677) (lf 368677)) (lf 96716463925156082222497824) (lf 68725718605901)) (node (node (lf 118209782161559) (lf 3285391) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339638579237) (lf 16107233392) (lf 31339638579237) (lf 31339638579237)) (lf 127008023109831) (lf 120960776274080)) (node (node (lf 85837127663781805736280084) (lf 3162411) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94300641436780481776779288) (lf 16107044904) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 1712209) (lf 66527500738601))) (node (node (node (lf 73735) (lf 9372026984762366017742) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 3391845) (lf 56628540137507) (lf 56628540137507)) (node (lf 9298010295745849426076) (lf 128658296356966) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 14564384981)) (node (node (lf 10403094675) (lf 16846250171) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 14228168788) (lf 7449468971) (lf 7449468971)) (lf 869298094524989600) (lf 14832803997)) (node (node (lf 48929945329673) (lf 3244301) (lf 48929945329673) (lf 48929945329673)) (node (lf 846777897163571364) (lf 12483436602) (lf 846777897163571364) (lf 846777897163571364)) (lf 1044953874766020744) (lf 15504007363)) (node (node (lf 6375596059) (lf 3522869) (lf 6375596059) (lf 6375596059)) (node (lf 34638710399019) (lf 139650057355316) (lf 34638710399019) (lf 34638710399019)) (lf 5839151123) (lf 7449960491))) (node (node (node (lf 368645) (lf 132507124957360) (lf 368645) (lf 368645)) (node (lf 89462576903014139050622984) (lf 3244399) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 96114251527134608856825886) (lf 2040025)) (node (node (lf 46732801187861) (lf 8523735135) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 16912523388) (lf 1450033) (lf 1450033)) (lf 15235375299) (lf 14967070935)) (node (node (lf 6789122479188201341064) (lf 3277079) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015777091763) (lf 16107315312) (lf 105015777091763) (lf 105015777091763)) (lf 129207314768067) (lf 1044961022799544484)) (node (node (lf 35736342749209) (lf 3277117) (lf 35736342749209) (lf 35736342749209)) (node (lf 105016045559979) (lf 119859250413626) (lf 105016045559979) (lf 105016045559979)) (lf 51132995625029) (lf 7584178277))) (node (node (node (lf 253959) (lf 1859763) (lf 253959) (lf 253959)) (node (lf 129205167038635) (lf 3539321) (lf 129205167038635) (lf 129205167038635)) (lf 140200551833775) (lf 121510733373595)) (node (node (lf 1237015) (lf 8523817073) (lf 1237015) (lf 1237015)) (node (lf 3691405347) (lf 12483354682) (lf 3691405347) (lf 3691405347)) (lf 125908377247941) (lf 9371950412022486253726)) (node (node (lf 120409073885339) (lf 3293473) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953558569) (lf 126454038577176) (lf 35737953558569) (lf 35737953558569)) (lf 1695823) (lf 131407143297191)) (node (node (lf 11208532131) (lf 3211591) (lf 11208532131) (lf 11208532131)) (node (lf 35738222026797) (lf 138551351017536) (lf 35738222026797) (lf 35738222026797)) (lf 990910679573217476) (lf 13429788193593710182444)))) (node (node (node (node (lf 1597603) (lf 140203907735783) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 3359067) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100906021021) (lf 126458467762266) (lf 139100906021021) (lf 139100906021021)) (lf 118211661586583)) (node (node (lf 1450129) (lf 8523833403) (lf 1450129) (lf 1450129)) (node (lf 12684992683) (lf 10201636888) (lf 12684992683) (lf 12684992683)) (lf 106115691389105) (lf 12839492372788570325020)) (node (node (lf 118209782210711) (lf 3350935) (lf 118209782210711) (lf 118209782210711)) (node (lf 93089501971846011145191444) (lf 16912539772) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 15637995717) (lf 6778806339)) (node (node (lf 14832345243) (lf 3309867) (lf 14832345243) (lf 14832345243)) (node (lf 106115288719513) (lf 100067638165556) (lf 106115288719513) (lf 106115288719513)) (lf 16174948559) (lf 136904835916005))) (node (node (node (lf 1122439) (lf 9372026984762097385646) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 3408231) (lf 127005338427555) (lf 127005338427555)) (node (lf 35738356244527) (lf 139653412798566) (lf 35738356244527) (lf 35738356244527)) (lf 1777879)) (node (node (lf 12013723795) (lf 1024123) (lf 12013723795) (lf 12013723795)) (node (lf 91277957943850287122169894) (lf 14630821978) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 5570601027) (lf 139103053717661)) (node (node (lf 84628054252196339615170568) (lf 3162383) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 846777897163456660) (lf 14228267092) (lf 846777897163456660) (lf 846777897163456660)) (lf 58829979639883) (lf 8634112179769926238370)) (node (node (lf 10805829787) (lf 3473719) (lf 10805829787) (lf 10805829787)) (node (lf 34638576115755) (lf 117659958689846) (lf 34638576115755) (lf 34638576115755)) (lf 14698586323) (lf 58830516477995))) (node (node (node (lf 1417361) (lf 132506722107568) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678582280) (lf 3359091) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691405471) (lf 1794139)) (node (node (lf 99516339626131) (lf 140204578824415) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 1187847) (lf 132503030849709) (lf 132503030849709)) (lf 55531042086981) (lf 14967038159)) (node (node (lf 7969822190145161576584) (lf 3490073) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015642841239) (lf 16912621692) (lf 105015642841239) (lf 105015642841239)) (lf 1679437) (lf 57731273482311)) (node (node (lf 10805829785) (lf 3408193) (lf 10805829785) (lf 10805829785)) (node (lf 105015911276715) (lf 131953878499386) (lf 105015911276715) (lf 105015911276715)) (lf 48933972254741) (lf 8389484645))) (node (node (node (lf 1302673) (lf 8121032793) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 3359103) (lf 129205167022243) (lf 129205167022243)) (lf 9371810785588751548574) (lf 138003676356763)) (node (node (lf 47830836387863) (lf 8389599297) (lf 47830836387863) (lf 47830836387863)) (node (lf 92484965266054652776169490) (lf 14228185172) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 56630687948871) (lf 14967054545)) (node (node (lf 837756402579759250) (lf 3178789) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279136297) (lf 138548666662936) (lf 66524279136297) (lf 66524279136297)) (lf 7449862223) (lf 1044962122311188646)) (node (node (lf 11476983971) (lf 3195211) (lf 11476983971) (lf 11476983971)) (node (lf 33539064504349) (lf 125358553464916) (lf 33539064504349) (lf 33539064504349)) (lf 990910679573102740) (lf 62129856929871))))) (node (node (node (node (node (lf 548883) (lf 61030076833871) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 3391829) (lf 1351717) (lf 1351717)) (node (lf 68723570810925) (lf 138552693194836) (lf 68723570810925) (lf 68723570810925)) (lf 52232641470535)) (node (node (lf 1695879) (lf 16712007864) (lf 1695879) (lf 1695879)) (node (lf 1053944579064422562) (lf 3211649) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 35738356260913) (lf 9224371956933029609626)) (node (node (lf 84022336846697872777953286) (lf 3162371) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550856883) (lf 15301640199) (lf 12550856883) (lf 12550856883)) (lf 14430036163) (lf 14832771233)) (node (node (lf 1946378261) (lf 3227943) (lf 1946378261) (lf 1946378261)) (node (lf 31339638497305) (lf 12885426216) (lf 31339638497305) (lf 31339638497305)) (lf 13893198023) (lf 66527500755045))) (node (node (node (lf 303109) (lf 140203773485287) (lf 303109) (lf 303109)) (node (lf 1026919682631049348) (lf 3195229) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 139101174472861) (lf 139652607492186) (lf 139101174472861) (lf 139101174472861)) (lf 999917878962077846)) (node (node (lf 3422724115) (lf 16980599019) (lf 3422724115) (lf 3422724115)) (node (lf 1433647) (lf 12214255621) (lf 1433647) (lf 1433647)) (lf 106115557105825) (lf 121510733455565)) (node (node (lf 7896026205551422750854) (lf 3383707) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11363464596172608667668) (lf 327697) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15638143173) (lf 7181459523)) (node (node (lf 14832345237) (lf 3260721) (lf 14832345237) (lf 14832345237)) (node (lf 136901614280857) (lf 119858847760436) (lf 136901614280857) (lf 136901614280857)) (lf 1728595) (lf 136905372803301))) (node (node (node (lf 9739988966106397196292) (lf 925801) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1035927981061849222) (lf 3228009) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 34638576148527) (lf 136355548954736) (lf 34638576148527) (lf 34638576148527)) (lf 136903762043033)) (node (node (lf 1220629) (lf 16980590812) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 15704342533) (lf 11745452199) (lf 11745452199)) (lf 13356277955) (lf 52232909938719)) (node (node (lf 101715094462613) (lf 3391763) (lf 101715094462613) (lf 101715094462613)) (node (lf 30239992635415) (lf 15301640209) (lf 30239992635415) (lf 30239992635415)) (lf 120410416455883) (lf 57731139018789)) (node (node (lf 12819095707) (lf 3391803) (lf 12819095707) (lf 12819095707)) (node (lf 67623924883483) (lf 131953610063926) (lf 67623924883483) (lf 67623924883483)) (lf 14430134419) (lf 129207851638955))) (node (node (node (lf 1417373) (lf 811059) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 3539315) (lf 58827831861283) (lf 58827831861283)) (lf 140200686117039) (lf 104576584825608357357895706)) (node (node (lf 117110136316053) (lf 140204511707326) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080969475564863632) (lf 327687) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 15369543875) (lf 122610245099727)) (node (node (lf 50031738740763) (lf 3277083) (lf 50031738740763) (lf 50031738740763)) (node (lf 855785096552431766) (lf 100065759117336) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027432139) (lf 13208364209916567371814)) (node (node (lf 7084274890716363292816) (lf 3391811) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9224227824150620029098) (lf 117660629778496) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 12544200348022960848916) (lf 8389533797)))) (node (node (node (node (lf 1335429) (lf 69826438291535) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 3539285) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557187757) (lf 126458199326806) (lf 106115557187757) (lf 106115557187757)) (lf 12617996333166656897046)) (node (node (lf 927837191354318982) (lf 2056315) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703013) (lf 1089543) (lf 3288703013) (lf 3288703013)) (lf 35738221944865) (lf 51133398294605)) (node (node (lf 118207768879251) (lf 3227907) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550824083) (lf 15704342535) (lf 12550824083) (lf 12550824083)) (lf 15503909063) (lf 122060556402848)) (node (node (lf 4093878293) (lf 3457321) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023593) (lf 15301640232) (lf 66524816023593) (lf 66524816023593)) (lf 16040714439) (lf 66527500754985))) (node (node (node (lf 1351813) (lf 140203773485231) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 3342687) (lf 56628003282983) (lf 56628003282983)) (node (lf 9298023808194401697964) (lf 136354743648356) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 48934106603545)) (node (node (lf 3422773267) (lf 17114816731) (lf 3422773267) (lf 3422773267)) (node (lf 7449485359) (lf 12885426181) (lf 7449485359) (lf 7449485359)) (lf 869299194305118368) (lf 139103053766813)) (node (node (lf 48930482233367) (lf 3326217) (lf 48930482233367) (lf 48930482233367)) (node (lf 103916265447589) (lf 12214255633) (lf 103916265447589) (lf 103916265447589)) (lf 972891882010476680) (lf 15369789635)) (node (node (lf 2214846487) (lf 3424565) (lf 2214846487) (lf 2214846487)) (node (lf 1116994424628740248) (lf 131953475846196) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 5704933395) (lf 1117024664621465828))) (node (node (node (lf 368657) (lf 132507191877809) (lf 368657) (lf 368657)) (node (lf 57727649128487) (lf 3178861) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216705567) (lf 139654620758136) (lf 69823216705567) (lf 69823216705567)) (lf 16711885013)) (node (node (lf 29139004497941) (lf 139104999932092) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 16643981317) (lf 16040452263) (lf 16040452263)) (lf 14161600707) (lf 69825364418591)) (node (node (lf 101715631349909) (lf 3162391) (lf 101715631349909) (lf 101715631349909)) (node (lf 11437233557518980268054) (lf 15704342545) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 129207314784459) (lf 128108474179749)) (node (node (lf 14966841503) (lf 3522875) (lf 14966841503) (lf 14966841503)) (node (lf 94905178115550791936065562) (lf 105565599039546) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1744981) (lf 1126030764498567338))) (node (node (node (lf 253969) (lf 2056403) (lf 253969) (lf 253969)) (node (lf 129204361732267) (lf 3449251) (lf 129204361732267) (lf 129204361732267)) (lf 140200551866551) (lf 122610379350219)) (node (node (lf 7822230218758660702340) (lf 8523849849) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557187619) (lf 12214255623) (lf 3557187619) (lf 3557187619)) (lf 14295867589) (lf 140202699612319)) (node (node (lf 102815008792731) (lf 3211553) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339772813353) (lf 117657945423896) (lf 31339772813353) (lf 31339772813353)) (lf 14832771277) (lf 131407277777063)) (node (node (lf 2886000675) (lf 3227973) (lf 2886000675) (lf 2886000675)) (node (lf 9224227823600260169882) (lf 128655746220096) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 121510599237781) (lf 8389435437)))) (node (node (node (node (lf 1597575) (lf 140203907735787) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 3473751) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103916399665309) (lf 138552827412566) (lf 103916399665309) (lf 103916399665309)) (lf 119311441748119)) (node (node (lf 401425) (lf 8389615675) (lf 401425) (lf 401425)) (node (lf 499757) (lf 1089553) (lf 499757) (lf 499757)) (lf 106115691421881) (lf 68725718556749)) (node (node (lf 100615985488019) (lf 3293443) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339638579221) (lf 16643981319) (lf 31339638579221) (lf 31339638579221)) (lf 8486466157489704943750) (lf 1859683)) (node (node (lf 10805813403) (lf 3195179) (lf 10805813403) (lf 10805813403)) (node (lf 106115288719541) (lf 16643981352) (lf 106115288719541) (lf 106115288719541)) (lf 132505178595533) (lf 66528037642281))) (node (node (node (lf 188423) (lf 9372026984762366017710) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 3457381) (lf 56628540203047) (lf 56628540203047)) (node (lf 9298023808193998979228) (lf 131956831289446) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 14564384981)) (node (node (lf 12013707411) (lf 16846119099) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 14362001413) (lf 4228243495) (lf 4228243495)) (lf 1597507) (lf 16980353229)) (node (node (lf 48930482233353) (lf 3260685) (lf 48930482233353) (lf 48930482233353)) (node (lf 846777897163571348) (lf 12885426193) (lf 846777897163571348) (lf 846777897163571348)) (lf 1044953874766004360) (lf 15504007331)) (node (node (lf 4228112407) (lf 3359031) (lf 4228112407) (lf 4228112407)) (node (lf 34638710399003) (lf 102266795671606) (lf 34638710399003) (lf 34638710399003)) (lf 6107586627) (lf 7181459531))) (node (node (node (lf 630789) (lf 1085498367650955440) (lf 630789) (lf 630789)) (node (lf 89464347826477860678582308) (lf 3285391) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 96114251527134608588390430) (lf 1777817)) (node (node (lf 83417800140907063963435012) (lf 8523735103) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446953) (lf 17046683653) (lf 62126769446953) (lf 62126769446953)) (lf 8338874188302428700867) (lf 14967070927)) (node (node (lf 7969714099905612644488) (lf 3375385) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015777091751) (lf 16643981329) (lf 105015777091751) (lf 105015777091751)) (lf 981897982156300482) (lf 125909249589412)) (node (node (lf 10625473221738958618640) (lf 3162431) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105016045559963) (lf 125356808634426) (lf 105016045559963) (lf 105016045559963)) (lf 46734814781461) (lf 8389533803))) (node (node (node (lf 385031) (lf 1728691) (lf 385031) (lf 385031)) (node (lf 102816082649251) (lf 3187075) (lf 102816082649251) (lf 102816082649251)) (lf 140200551833759) (lf 122610245066955)) (node (node (lf 30238247673875) (lf 8523817025) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691405331) (lf 12885426183) (lf 3691405331) (lf 3691405331)) (lf 8412670172895966150788) (lf 14967087321)) (node (node (lf 102815008776339) (lf 3359011) (lf 102815008776339) (lf 102815008776339)) (node (lf 35737953558553) (lf 128653061865496) (lf 35737953558553) (lf 35737953558553)) (lf 5302214727) (lf 1071984270166999238)) (node (node (lf 11476967587) (lf 3227975) (lf 11476967587) (lf 11476967587)) (node (lf 35738222026781) (lf 139650862661696) (lf 35738222026781) (lf 35738222026781)) (lf 990910679573217428) (lf 1957999)))) (node (node (node (node (lf 873787397950718084) (lf 132507192058063) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 3391835) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557138605) (lf 128657491050586) (lf 106115557138605) (lf 106115557138605)) (lf 122609976533143)) (node (node (lf 1712273) (lf 8255266907) (lf 1712273) (lf 1712273)) (node (lf 11879686309) (lf 327685) (lf 11879686309) (lf 11879686309)) (lf 106115691389089) (lf 14832853205)) (node (node (lf 6715326495144419672198) (lf 3416479) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11363464596172608782372) (lf 17046683655) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15638077639) (lf 6778806307)) (node (node (lf 10805813397) (lf 3440943) (lf 10805813397) (lf 10805813397)) (node (lf 136902151184567) (lf 102266661453876) (lf 136902151184567) (lf 136902151184567)) (lf 1712333) (lf 15638257893))) (node (node (node (lf 1237127) (lf 9372022478413690945710) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 3424615) (lf 127005875298467) (lf 127005875298467)) (node (lf 35738356244511) (lf 131957099724906) (lf 35738356244511) (lf 35738356244511)) (lf 16711885015)) (node (node (lf 14161207443) (lf 1024093) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 15301640197) (lf 11879702699) (lf 11879702699)) (lf 6644342851) (lf 9298154428528259072156)) (node (node (lf 84628054252200188107210760) (lf 3211535) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1499191) (lf 14362001425) (lf 1499191) (lf 1499191)) (lf 58829979607107) (lf 1876069)) (node (node (lf 10805829783) (lf 3506487) (lf 10805829783) (lf 10805829783)) (node (lf 34638576115739) (lf 119858981978166) (lf 34638576115739) (lf 34638576115739)) (lf 14295916739) (lf 109412288176132714901618730))) (node (node (node (lf 1679505) (lf 1007715) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678565896) (lf 3391859) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200686117051) (lf 52232909905947)) (node (node (lf 117108525670547) (lf 140204578824383) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607919) (lf 1105937) (lf 132504104607919) (lf 132504104607919)) (lf 11953868503918561476612) (lf 17114587351)) (node (node (lf 7969822190145161560200) (lf 3522841) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015642742935) (lf 17046683665) (lf 105015642742935) (lf 105015642742935)) (lf 630859) (lf 57731273482279)) (node (node (lf 12953329823) (lf 3440961) (lf 12953329823) (lf 12953329823)) (node (lf 105015911276699) (lf 136351925076026) (lf 105015911276699) (lf 105015911276699)) (lf 51132995510293) (lf 7181475917))) (node (node (node (lf 1433745) (lf 8120901689) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 3383707) (lf 837765199746654370) (lf 837765199746654370)) (lf 9371810785588751483038) (lf 120410684874907)) (node (node (lf 47832447000599) (lf 8389533761) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282405043) (lf 14362001415) (lf 12282405043) (lf 12282405043)) (lf 12027664488512300269574) (lf 14967054497)) (node (node (lf 981871590655615122) (lf 3227941) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279136281) (lf 139648178307096) (lf 66524279136281) (lf 66524279136281)) (lf 100949364644900102929465414) (lf 1071984270166769830)) (node (node (lf 12013854883) (lf 3244363) (lf 12013854883) (lf 12013854883)) (node (lf 68723570860085) (lf 126458065109076) (lf 68723570860085) (lf 68723570860085)) (lf 1761367) (lf 69826572574823))))))
set_option maxRecDepth 524288 in
private def p2463063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d4013802500460c7407f8aa70a062b3c67a8aa30472097c4c6891f135a2614555830706ca0e7c557849189220c9a4c2ccf51a522a8a3b0c2ed0645122e43888c884732a9c11480531526000c0008a8b05561d844c28239091601ec49f890d12c6266e0b588a302d91d861148aa70ec20aac67a8aa300a62a4c00180011516261411c848b00f624fc486896302d60bb43048d1d0792123e49389c4891733d455185750afe2abc247875f15560bb42458d1d10be21844938a111476261a3afc3071a220da2245c5750afe2abc247848b19ea2a8c1768d1d14fe1d7a4c2c05300022614486896302d605b4451899a8aff2a54546839f06ce118c230808e8a0704bc0968027004615fc2814d11952a2a34236846b011d15fe155831d01fe04bc09681b315262a2c68881b30afe124c68781b300a62a4c0008a111a3e05b44c1cd0112c115fe1558982863b093c114812f025a06cc07a8053004e008c0008a8b063a2a9c085894f12a22424486896302d605b4451857f159e33d45518d29135a247c4c6899b04bd34a61768d1b804e00941914ce9873e22224cdc22919ea2a8c17686091a3a249c3af87618872122c1b3839f155d182616a81d30c111d7e16a81d3138a0f24304c3f1091e2abc1cf84b48b2b143c3fe457f804e008c674850384be0f1e2bf898e878b0e941918aa287831e74442431d81ea04b4097822904622b0c18e8ab68777229c464431d8052009c01285030a1e29b43fe891f1566281c51a85e510ca1d2c2ca424f845204bc09681b301ea009c01282b113360f141dd83c7049e0f041188aa71a361e0c3af878f0ec22b3c67a8aa3063a26ac4938a1114ba33ec55b8d290c1221aa694c60d0b52349e5598d258c9e221268dcaa70366266c1dd83c5025e04b407a8d1a9a271acc4c4c8a5118d261e27e860d0afa1d921e0c24f03660ac44cd83c707760f141e08229025e04b407a80531526009c012800300022a2c5618cf7154e08e44c2898713122434488891512c625044aa816d00f6042c36185b11a361e0c6928acf19ea2a8c18e89ab124e284452e8d129a4b1e0c3cb879515962afc39587790efa1fdc40e84f915ae183446d8a1514de2a0a68dc027004a008c12f898d131e247c49089ad14e2346a67bcac3045204bc09680f501fe2adc67b878319f233ec5674d23955e34661d2888699f718fc4424cf98f061e5455f872b0a1e1df267bcab71586009c011825f131e2484538850293ef29a44fb450399ce3462127c1b30562266c1e383bb078a08a4097812d01ea01540298a9300060004545824f19f205b42818aa719f62adc2d88cf71a3a249c5088a5d1a3e01ec49f890d132e09ac690c72110d5347e2d886c309fa183268ec027004a26ac5358d1b863a2a8c67a8d1991022b3a68bc39719f933de158898380062a2c11c8cf7130534563958c609a27183427c877d0e2e21aa67dc001151617fc0858cf7129d140e02981b300020ac44cd83c719f205b41e08a93151603fc1188cfb159e140c688c07b19ee24f2685c5ab0bc91ff62dd86370c49140e15880550006140c1358cf71329140e07f8231049e08a4097812d03a603d4674890913e6140a2bfc92114e22202281c53d156e2b0c0028a8b0a1e140c68587fd0afe343e4938a0394d622022cacabf0e561e7c3be457f940629f42bf88db15ae1654686c63d0dbe1c4a3fec7f70ffa1dfc3d18aca9a171b04684c63d0c4d341e0138025063a34164408d03997e26b267dcab719f62b0a680c90912da076267dc053152633cc67d89a7122a25cc0ec4cff8b562aca67ec423096933ee02a8a9310920b6267cc96119ef24246744cf585fe0e6c1b24cf385ae2b2c31f8cf18f422212677cad319db2294675c423119133a64b680531526124c0ec4ce78a1e1e94321877d10e61892672c8070ec9266e02a8053000600040b5826912ce295c4cd4ce385da0ffc18f4ce185d60dbc11883230ed226ac66fca7f147533762b8806c99b719644444cd981c217da66bc89f0b5621aa66ac5bb0c72188a667c58f199d334e13e87d299a30b4440f808e999f0b440474ccd8e361efa665c27707dd33261b6878510be0b5c11882130ece331e12b8cc5947629fc4c54cc388e611c40474cc19046239265fca7b14d932f6082810318e132ee1a58767197326f465bca5b148132d62c588e49967031c2f14cb18ad6231a650c931194132be1f481cf0d0932b60bd86849957248451b4ca981fe0d32653c36b194b08c41a54ca38c1e178c64ccc99142132863f58058993f1bbc376808e993b247c4d6832099371ccc43c4c99924e281264bc2210ead32563158c938f06221263dc00b042a31ea648c6ad00d9323e186830f003d323632286249917223c4644c89905e20b40474c8794f225ba642c93f12670164486893299071fe43b34907920e002a640c7390aaa1f4263fc0d518fb002c63dc059120e29dc4984c7994fe26da63bc41b119d31d6180840d07d131ce287862098e308d411b8c6f801601ec4858a79127d31b649f807a98d7297453f8a6a98d3132c26487c898cf17142e3801e98cb04543124c6389da1d5a630c4f30ea1317e5d5878b175d31761c28bb898b72ee462cc38f1705315e62a8bb9070a2e7262ac37306f22e82629cc53185e30e43c28c4698a7314c614878b1859314e3c38791186d) (q (ReplayFast.packedGroup 6 0x34d40474d11911e227444d889915562aec5638d110d461b5c2a986869b9b223c54a8a8d120223dc5658ad711ce34d447488250dca023a6e5c255153d372620c83e8930b0c1c1b14493930603fc5538239025e04b40138025130a2b3c2498ad31b7e2a8c6e38405064d371e0138023135a26cc48f8923131a28346e18ab30c9622146dec7831b79371665b87689b8700a40128dae8927009c01284931b7e2a8c191832705da0fc46e0cd3d155536fe0148027004a008c1cd8889110e192c3c18ab30b521794503891f131a36f612d8a9e9b772a54546847508ee229404786e311ca16146dcc6550e2526164c2898301fe2a9c54a8a8d11ee2b5c23a8477011e34d46d34db79046167442c4d358dc622946608d349b6b17d46d9c86f118d26164c180f502c204b4097823901fe2a9c4c28ad711ee2b3c6d988f315a536ce07a8dad1546009c0128493064e0c8c1f883f305d22aac6d8c8ab07d1124e2498a9e9b5f16a42f24493935a247c4c680270046124c12a4dad85fe0e6c1b14da99362096c693c921131d261601380231b522b3c4c28871115e2294458836315762b4c555839b15462a7c67189ad1366247c491898d141a096c68587831a4d261654a8a8d11d2239c36c86e30dca2aec0478c890b6220cc1678ac715860da43af872105d22aac4c28dab90d626ac53f8a5c9b5335c44528da791fa2b4a6b8ca95151a23a447386e30dca023c4198d71158536963738da38aa61a2a6d0c88f1122226c5698abb0b861a8c36a86849b3b1b7c4744d939156104c4644d0189d217d2649c8ab18e9260e6498439156e04bc09681b301ea014c013802500022a2c6808d9d155e260c553810b073e35ec4a883631546243417488771a5e0c8c4b189b302da248c5068d0b156618e42838624930706cc07a8053152600046c98ad70896260c0b54d9f83ee0a026cecab703a603d46cb8d9115ad365e0d9805300022a2c220844502d6042c4b18a7912a134066498ab7047204bc0968d971b3a2b0a4a7c10b1a02253a6cecacf0872074c0b080f5152a2a3454f8d6f0f061e5c3ca8acb157e1cac28787771042207c04786e103a1366e6ba8ab29b3320744734d97959e08e4097812d1ae135964778ad299e71aec4634c93956e35945678239025e04b40d980f500a600045458cf3154e042c4a8890d12c605ac54f8027004a008c31f8d9515460bb419189ad123e2634649825a9b2b0e6c4444d9383a6364631f86df0e26189c28f88849a1700a40128d0a9b1f18fc4444d898dbe348e287862699e736145518a9f1b122b0c691834b10ce21a46798aaf074a363c3c188869b1f00a401380250046096c4c6891f140e28d42f2874b15662afc31c8d8d8f3a222a679c029004e00940118cf304aa18fc4c6891f140e179455985bb1b17143c3124d23804e008c4db89271316095412d8cf30f06348a6c4ccf90052009c012802304b6262c4c68927123e26dc51d8a070696219c43487690bca13e455986391b0f16ec3124d85804e009417583230696360e63c89aa9b0322c422f8c749aff22a43424d6b923e28f26b2cab7047204bc09681b301ea00045458d6b0216253c484896d1ae235945614d7d8d82188a6bdc2ff072e0d8a6bcc63d1aef16943894d758b7618d46b9c6df0c4535960298a931ac935c654f8d6d8f1e35ba6b5ca9f00a62a4c0008d6d124e26dc1a582f302d62584484896d1ade1e3c6b54d6f804e008c1e3c3c704b535b654a8a8d0052009c01280231316281412d87830f2e1e3c3ca8acb15862afc395850f0ffa1ddc5598821103e17942d5808f0b4e2aec37586289ad72b0c6b2cd6503b135a620c88c89acf2a545468d670de21bcc0474d67952a2a3431485150eea023c23488ea9acb35046b1c6df11fa24045698acb1ac322946ae4d378f1634dc5654d5f8b7a1a7c34249b5924a26d211cc239153d357640e88e49ab71bcc6acc825011d355e212806c9aab169442e4d3783a618f469b4d5394f626b41914d51924628326a7c74b0bca353651b8a5b1415352e5068d49946226ca6a3ca7b140d351665589b09a87247c50385e5156616ec31a86230dbe1b5456b889b1575350647b8ad69a7722944644d378b4a23dc38986df15ad34d64808aca9a6729fc53e4d2d99be29aa2bfc6e90c51093e38c874a847308a4097812d036603d40148027004a093c11c87831a5a03fc5538d33159e33d4551857f1a6a218443183231366248c5068d369a6b15d41148cf51546074c0298a93004e00940008a8b1a6a2aac0b5830712c60d941b4890d073e10e4237893f155e2b5c03d82b91a7629f449389ab064e0fc42028d3f95a634f645588c89a77236c36086c511f223cc55d8acb15a61a8c69cc59d0e2134d667a8aa3130a0bb44d589b3124e248c4e28a0d1a562abc1f98d35079115fe67a8aa3005200942bf875f155e2aac1f9898505da26ac4d98927124627145068d350792218469bc5e51a4d34d60148025087211041b48ad710e223a444286d90c962aec55985b10bc934ce553878304522a5454687970f1e1e545658ac3157e1cac3be87790a12143440e8821011e2b5c697836908c634c647b8aae9a5f2a34010830b0612007a696c2391a3a2ada695c39f110d3476114831d159e33e63c18cfa8a070f14443431d8f1e33e45614239849e08a4097812d0366) (ReplayFast.packedGroup 6 0x45458239067e042c4a8890d12c605ac55b807900060d04281c36b1b1d0d16166808e86830094011814112b2247c4d68d2915460aa631f8d9480072b3c02981b300022a2c11c833f02162544486896302da05ac4a989111282265c03c80f50c5604cc674862b159e2adc02a8a9300062a2c5578d95154634a417683f3135626b4493891f138a297453e89dd07921254154807b04d60c7456b8d8915861c8466b8d9a863b1b2440588da84732adc03c81b302c203d40128023154e08e4557831d08720d041a483450a062b3c49f814112b2247c4d68a0714762b5c647c6df1aea23a455988af1a162aea51dc43908962aac0138025064623bc5518c9315a524fe21c816100a62a4c0008a8b0c66124c5598ad708a2112c555816b12c6243449f807b0aea16ec3158a95151a009c01287fd0c4613e428785070dc22b0c047880f191e2a8c19189ab124e28ec43e876a991f2a340108c8f081a0f9413b801f01c20312281caaf004e00940118d53028225644ad891f124226b44c78dbd0a05354e5578027004a18ac6f58aa31bea354c4c6496180aa014c000816b12c224244e8c9d1081537d601380231b7a33ea6f9c8851be3009c0118dbc9bd70e944444d3f804e00943fe8885111213e428787830f560e945618a9f157e2a8c38c8ce0868729ec4d6431d80f203d401280231a7e0d0c1a38983028225644ae891f124626b4539831c8a07009c0128502863b37ac567822911020c7454f4def8bca342c2d38abb1bdb1b543114deb8c7e0f160138025078a22224c1cdd1159e18cc55987fd0a1e260a6c4c62b1b1134fe03c81611bd634fc1b5837f1b1e2b3a51aca7b146934fe0148025004605044ab8959124e247c4db8a07069621a417582f30bca2a8c5558ab3081a37b45678d3f1b022b5a69fc023004a05044ab8927136e0d2c1798aab11de34fa6f6c6391bcd37ae07a862b0266379c5678633156637ac2498ad69bd718ac6f38acf11de2b4c6c286b3154637a621188d09bcf009c0118889110a0e943c18aa3153e0bac12d834b1bcb31e44c54de39462257211ccab701ea08e455b862b152a2a346f28de315ae124c56786df1b22188c31381c110de333c4724de58c56378c56b86df1b99378e6ef8de191ee2b3a6efc62b1bb537763d688849bb7221447c87ad15953766402876c9bab13bc2fa4dd18452339c4c14d41892635026e7ca7712c1330e6e78ad293072b0c1188a9e892718cc6cd4239954e0ddc03c80f5004a008c0a0895712b2249c48f89b7140e260c11c8cc315a623f45678dd508720d2c54a8a8d0052009443482f30925330e21c8485154e058401480251b622b5c47b834b159e0ba443482eb05e617945518aab156622ac20c83ed19aa0b240e78480892717945558ab319861bc466a423981ea124c56988fd0471124e0b08dd10925375e55d88a9119537464ac891f140e36c64528029004a1b7c6ba8ab31a1617942f48abb0b4e1a34342498392ae249c4db80f5130636c46e84dd591e62b5a6e7c8fd1b9e2b3a6e9c8b107d136c60b0812d15ae11141a582e905d60bcc5518aab083236c24c1c0f51306374656988fd11e62b3c56b8dcf8dbe18fc6e6c8e91b8f21bc3114983825a124e56b88f704732b3c31f812f92b624844c78885153e1e0c01380230462097c56182d70f422b2a096c8a51b3901e60d9816101ea04b40978239130603fc5538493155e01e464fcc9f08ca11646b2cad7113a2aaa64fc88f152a2a346b28ad3112a225c4488abb15562b5c18383ef11d20da41638c9e9acb223c54a8a8d13e62aac44e88a111462b5c5638abb11ce23a44178c9e93e70c1c20983e89337014c000899a92eb009c01189199b7a221a3aec39f110e2a54010842305fe33d419a84b503ea0a7c17287a7044501e65578aa703a6014c549800103b225b44b7897312ea24244868915123224f44b089d713e6289c4d38a8902d605b42d8807908ca2b5c362875d159e359456980271b8e36fc6718aa29acb009c0128d7115460bb46e8475d88ca2b5c6b281d30eb936ee2ce885c8ebb119456b8439004e00943ae8d71952a2a342308463011e008421182ff072e12d419a8365053e07d411182e5048a16743cd8cd110a501e65578aa7004e009403c8acf073e36b42578aa307e2371c1934079954e01e45698d7111de115e5578aa7004e008c22b82ad1af62a8c67189ad123e26346e54d719a0e34464778ad69a0f2abc02a8a93004e008c6b88d7b115a2a8c56383ff19c60bb468389ab135a2a7c493891f0f2e27144c683c904aa099416c40798b622abc553805700a62a4c0138025151622ec69a8aa305da344419183b7135626cc68389271246284450e8a0d1b861a7403c86c5089a198c306857700f501e645d800515162b5c22b8903114a23a403c878b0d8214043064d3588460e5c2574d118b62344456b86c5004e00946bd875d95460bb419189ab135a249c48f8a1114ba29f4536860d10d6236c44084f90e2e1d743fb87830eee2b0a688c8a51ae1124e4c180ff154e08e4097812d03a6058407a8a95151a124c4478d11159e34d46e68ad3112a224c4488abb158e2b5c36c81d1191223b2688cdd31b9e36ec6888ad69ba7218c01380251b5a2a8c6e8cdc7064534d669a8dcf95a6225c4488aab08de2b5a69aca95151a344456b847508ee))) (q (q (ReplayFast.packedGroup 6 0xd9c12f84390c120f2a3aec49301fe2a9c07a80790472266c557839f110e008c012898515561d840a081d3025235ec67a82ff08ca118456b875d15a624666988ac30f4223c45654761804e00944ac895b123e24844d6898f12321d824cdc027004a192c5598a3b1546370c506892313660c9c1f8840507e6370456949938c962aca11cc239154d260e43a87ca8a07170c6f64493956e140c249496386d62222249cab70c7e124a4b0c8a9118d124e55b807901ea009c0128493155e37ac6748aa3154e0bac4b18ab312c20c8a4b1cce91a7e2a9a4b0c9b3124628341a0449381ea2adc6ed8ad7152a2a3436f86230c4e21bc47488e5199e07046c843c585d60c8a1e1c4f90c510d0601480251bdd01e61a0807886931064467412f82f60fba03ccab700f22b3c0978aaf01ea124c56b8633156618ac1a443b98846232a1a4c5bb152a2a343fe86230b1a1b8404788f511de2b2c56985a505be1acc2fa81338a3a2172097c079159e03d46a08ab6821724944c94079956e04cc3158079155e37ac5518ce9154e0bac08583491bea263448f89ad0789042e31580f50266260c6f34079826601e4553862b047101e655b862b01ea377c56b8dd11b122b0c44286df0f5a1eac3138acb157e2a7c27c8719004e008c67c82d704b233143b4400381ea0094011816100f2000c08580ff154e327c557812f077236a456743b982c2327c5578d2f10c6009c0128023028225644ad891f124226b44c7832312322a8a097c341021706cc001899b12c624344a8886100f203d40148025004600045458ab702160ee40978acf06fe05046a18958825f0ee40d980031336258c4868951151600040858ab7111e218c03c816101ea009c012802312c20504097895908720f0c48f8aab135a0c8c5518c7506022abc1f48d970832330c56b496186f62a7a097c86310c200a401280230282256448f89ad140e17945598639025e0f14557412f90c6255c49389b7025e0d2a1dccab70006058407a83b9159e124c6d08ad68773000c07a81b31336258c4868ab712a22a2c000810b02660ee45518d8510c6009c0128323135a247c4c683491be225826c2cdd11b0925863158884877303d40018ab712c22b0c099862b0366266c4b1890d12a22a2c000810b111e05841dc843907862aac63a8301155e0fa46cb841915ae2b4c44a88e90dd22aea4b0c62b1b12143c56b86251136170c55d43b9953e218c118834b136e249c4c58df2800701e40d980f5000603fc5538341077225845674db180da13d43ab4d118052009c127496193ba36c45578161004a008c0a0895912b6247c49089ad131e2a7c6688aa31a5210f455583f112c2319c6884cd1872e0bfc54a8a8d004e008c6bd836508c2118c114808f04b609543c1878f0f2e0b545618acb0b3a334442d4dbd88ca35ea6d8c025004636a61c8814112b625744908923131e29cc47b8ad711022a7c3c1802700461e3c3cb879515862b2c55f881d0e561de4114825505aa366e2d2885a8773000c07f8aa700f20d0407a83b91b362b5c6978aaf08ca36b46a94d9b81ea01e400180ff154e0d041dc836b025234bc5578d9b1aa5369e38c87649b3703d417f8cf51b5a365423088871a622b0c3d08acb11e2363e569875d08461c144684d5b8e321da26a9caa31a7b0e1c54f4d31951a00843ad8245003207d419a83390842193c0764d2f871a2a7a649c7190ffe1e143b349118fba2afa1dcc027004a008c0a0895b1242263c48c8aa3087a0fc41dc8ad719262abc1cf8465095a0d9c16a82291b950ee601180250282256c490898f12322a8c21e8959123e26b40138911155e0e7c4c28aab07720c8a4c2c45913092466013802319ea0e6c1148918992705841f88c6715560fcc51d8aa298cf0c1c2378dd2922323cc5698911155628ec55183f3087928ee67a82291b7d244669e83f1083210f4551434181fe2a9c315863102662b3c11cc029004e008c4448885073e1e0c3d687a50f562a7c5578acb15862afc16b871904be1d2c51a898c800701e40d980f500a600045458ab704720cfc0858951121a258c0b58003068224444eec393153d244601280230282256448f89ad140e34a455189dd155e35ec2328ad711de244456949dd91ee2b5c6d381611b61254e378893f90622392488ca95151a008417f8d7b072e108c1b2846108c60cd404781f50dba319c2858628876f143c3bb43418006000402981b3151608e419f810b12a224344b1816b12a624444a08ab701ea2a545468a93004e008c31581330c66124c5598ad70b761ff428786230b1a141c56186e11a5e023c153807b101e0d0421c83bf076e365c1b18369155e0e5c1148aa3153e0c7c3c78da886832a54546862b0c662acc2dd86230ffa1634370808f0d82124c56b8027004a236c53e892713560d042308d7b0ec31d845514341892634c456b400380a606cc0008a8b04720cfc0858951121a258c0b58ab700f203d4567800308720edc6d68aa30682140c21ec027004a008c0a08327068625621a0c0f504722b3c00184391b5a2a8c000805303662a2c19f810b12a224344b1816b076e254c4888941156e2a545468a93004e0094011862b02660c9c4d6891f131a22241cf8a9f155e10f46cb807b15ae15d467c825b04be08a416b8369159621c44738d5b11d1000e56780530366) (ReplayFast.packedGroup 6 0x2284179886a9b971aa44634dc191560f9a485ca7912153216642807a9b7f13e43084daf85d60d326d6c7bf0abe15026d4c09d01360e141b98d6f1671369606783209b43034c6d74d97870a0bb41f9831e9b230bb459a4d8f903a2162498c93100b1362636087109b0f027c04e885c9b0b1b0446d4d718b52034c2f1490987262ca2483c909120d35be6b28b309adb29cc6a885e29acf21745aa4d6588ca12ca6b1c0d30641356645985c31b49355e13182670cca198c0b281690a7e14ec63e4d5390de323608a8c8c93f729dc4fd4431899215a427b442f8862019c2174d4383ea0d6c19c4d418b7a1a12679c8c919e634da69fc5a310b934f605e811e9a6f109c6ab4d31904208f43bc4d2f9a2234a635b88c69a3b078c35c870e9a23231c46486b91aad341e47288e908d2333a4b6c51512d933e62e2851319de1ddc3148821103e04740474cef803a144c3bb877d1042090a668c57109ed32fe410885a993f1cac3aa4c99918e232421286ae992306fc0e584b08d5f1abc6484c8f88ca322645288e8990f195c3894c6788460cda553c50d0eed2a2e43985f8944f18ec6c34a15903a214a4eeccbf1101274e36e870a938b1e8c3bc49ad81ce19340ac49a78c5a370a4cdc85d058a214a4c9c7310ea5263e36e850b0c4d25b640f877692bb08743a9491192222b1a4adc92314e5253e151806c928b0e9c443491586d6221a486c7830f561e94029475f87e2232234ec81711c9124640a885288af29bc50a443d9932183211cca7f142106be1d38cda80f30e9c4444057874e0156323888880a7014c561400384722b3c4ee800280a7344455f4003835e03fc5538239159e01e407a8a95151a009c012800310c6223c02a8ad700a62a8c19189b3124628346e18ab300ae2abc64f846511d2239c0e485911912023c56382cf11421d7c555405791fa330c569405380aa2b5c44780531b7a2aba029c8fd00a5015647b890d155d014e4a78ad2800706bc07f8aa704722b3c07e8079000603d454a8a8d09222abc02a8ad708ca015c440805315a6229447488e70dca1b8c047882510662b2c3c58ac280a72a9c5578ad708ca35ec5518a95151a014c54988fb1596251421e81d912da25cc484891513ae269c22b88e911ce1b9434e4457954e2abc56b846510e222c41b48aab0452115c6834945952a2a341f883ff155622c463388e911ce072434ec6e31ab1015e2328d7b1546009c012802314da29c4539891f1242248c4d6898f12ba0c8c193814105d20fc40e9836904522a7c12a82d509610156557805500a62a4c0138025004623bc56989451546015c5598dc3140e283448f892312b226cc0a083271a520764205896f14f2274a02bcad300ae014c54980250046173c66188a911562aec55585b10d8a34a44d589ad124e247c50e89590cca050434e81d9190e289a4a2c025004635ec6b881d30282256c4908a9f131e3342248c1af04722b3c03c8027004a008c4a28ad711fa2b4c452894f1546330c5598dc3140e283448f892312b226cc2488140929f2a5401088c70d6e1ae4036891d88522322486c88f113a224444d8aab15a62aec3b0c41306831a8c46641af81ea01e411c8acf156e0d043b08aa7121a2abc1c580531526009401180011516247448f8959028206bc4a7491d8052009c01289ad140e34a41918aab05d221a422c85e506d22acc54f8229132635ba486c38b004a008c47b899a8ec308e4567838b00f2009c012802305d60c8c4d589ad1366249c48f8923136e25645368a0d0282220403c8239159e03ec07a89c50ec22b5c64784390696347454f476180ae014c5498029004a23bc0ec896f121a289c48e8ac30b2a1d8455949c591ee34dc4e28ad6868308e456789dd068128ee3968752868308e45678341154e28ec55780f5154635ec2328ad700f2009401188ef19f22b4c0a081d31ae1264e3c78992947708e45678391156e01e407a8025004625144cdcad7133605040e986df120235e456549458472378248cc5a70c510d0607a807904722b3c5518a3b155e246456b8cef14762abc1bf8ab70dbe0d0444088fb0f062b2c6978945158534be40e88eb11ca119c436886f1ace1de21a0c34114d933de2d28d0c923301e411c8acf154603ec51d8aaf06fe2adc0948a95151a01540298a93004a008c0108cf9028223d456581d912e624544d38a9f009624645618d2f1ade08b416c8cf69a5f1e0c31e85a51a17143c29a4cf9805200944ac891f140e23bc5698423198a2acc2f48d0b0d1a375a662c6b311a1330e35988c694772adc47b8ad7128a27166b18ac2933725641a0c91f140e18f41a049938b2a2b0a4bac301081a0cd24a2c37f123b2a7c48cc2311ad91d862f48d0b0d351826517849380f624744a243419aea0d04559423980f203d424980ff154e18243b08aa31a7a2a9c3b08aa310c6009c0128323047226cc4918a0d1b86264a3b0cdad073628ec6978aaf130a11946b246098c12354c07a849301fe2a9c304836b1a5e2abc4448dad08c2363c07a849301fe2a9c304836b1a5e2abc44481291b5a119456b888708c20bfc48c8cf48ebb0ffc1e546098046009403c80f5092603fc55380030472266c557839f130a2aac3b081410eba2a8c1cf898515560bb44438783004e00940118323135626b4493891f138a26344ba8229153e)) (q (ReplayFast.packedGroup 6 0x2662d8862b110229ac53f8a110c1e03d430684f914da29ec52f8a0700ba027c04c868d0d66229459e85e109b214c432b8b251c2a38745988b39120223944748b55102e391c23787a916a2335c59a8dd31691394e3d4885c9a1f343c4db4e518b7631ca727c5570f91393643b85550d160f8c6404e4b8b623852722c79d1c731cac3a9405d9c722d74722805d16b2392647d8b55013e027442e8859102e2d443ee87a91691391e40e8817169a1c845a84e3b8c96222202ece3916ba017432588850f5a2d543d58e3a9c8b391402e808100fa1a7c37a4e4580ba1b7c5b08e3916ba23bc4788b5916aa390e3258ddc9c831fdc42c4de18e32378271fc9b5063d38f618083e89c771f9c5a44e398d66017271bc09d0136359271ac7f90e421d92719c2eb063d38c618383e69c5f10e44734e0b89f2382a03fc0c700fd1d7e3af831e9c5b04545134e25875a039c1d8407f89b217e202ec05d0dbe01fa6b3c7c307dd345e0698322924308c43b3407f96c2017459e86f70daa2d142d5889b00fe2d644448885124e359c59687ab1652345c5a68b490e321e0c3ff892116620bac6b5c23110d61d9c6b58a5e92430e7c4904e23950626ee53789ba9acf37ac59c88f91a2f1eb45aa4a7d950628fe5378a3e924f1e94442492191f22ce203fcb6100ba1b545a2889b167a16ac37b89210d821a3404f809d00fe2cb447b8b391a2e2cc41758e2314d6249c50e8a5d14fa198c43585390e2e38945a68e2f16a21c6c5a488f51c5a359a717c921114e1f2447a881516a938b63cd88f516a9389638b872116a2229c46487c908261fdc59a844b11b5388e59e8b6100ba1b545a285ab113601fc59686f711ee2ce468b8b3106e60bac7118e2511ea2d546c387a30f522d345948b490e32084c715c86b14ba249c714c9ab1466389e19185dd0e95389604f80990f0614d42878b4d0f1e2ca2711c09f013a38944404d178d1a027c04e8d171c462c946b68e258f0623d46b34e238136026470dc115073a05726b6c63301a635b44404d17813602641b5838b1a2d364639987c880ff2d844908e1b118a22ac6c8809d013601fc03e8ca3090612c270dcb6111ee33ac59c4cfd813a026c1b5837919fa2ce26c8c8f71671345e592811502b9328e04e809b1a2d248602e805f00b61b5435f491f943228c44df424f942629ec52f405d967a2d042d486c10d1a027c04c86f700ba093c4908b59167218b46c8892314d629b4493891f1422281c3068ca30bc1385e39588789b23026c04c836b072205745924923813e027444087831202359a490cb3d1682093c5ac862d00ba1b04346809d0136017c02d8921164a387471186d9146e1afc4408e17165a034c70d8e0501fe2834598892308ca26cc25883f1082636441904e178f06027c04e809b084612c44718b2910b6385a711c08100fa2d8437a86a31add387631685a9013a026c5358a6d124e247c5088a071c2a381459880d3165a0e5c6de84b516c2108c6b7c8ef16b928de04e809b06d60dfc6b749218c5a16a404f809b013205740ab836b018e38145028a07124e247c5088a6d0c1a220427c87830a69093e444805d16822cf4360868d0136026402d8a991c3a093c592815701e2006c442809f01320204570805f15321eac27b87a50a2e14ba21ec43d1c09093e70e8b2d0b5218bc0698e05140a282c4938921142228dc5948885049e1832710c213064d093e12787a51699093e3c184f9013e02643d5852f16921364109824e9c3b16a46ca83a716622c9459480ff0c5e183c5088a17124e24845028a411c3a221270fc2d704b938763c1809f01321eac3d28b49169a1c6411885e10ed2328e26c890989f214ba02ec0f5167a2d042d486c10d1a027c04d809912122cb402e8b590c5a183c70d8a11018e034c4938b25140a29ac0af85e106d61364710405d967a1a343608909165a03d45a085a900ba2c9431780d319450176596809b0132016c54c805d021a0e84078815e80bb03d459e8b410b52027c04d809900fa2b8402f8a991662049c1758019003602cc05d80bd02be0dac1d48b29167201744df89231432185427c85350f5613dc297405d80fe01741a7834d046210e4222843b169a2d8459a88b11bf60fbc41382809213026c04c807d15c238744848b591b2a04941d3815e921303d45a085a9013e026c04c807d15c218b43078a11124e281453585e109b224240928e2302bd242626c8b410c5a387c0868b25013e026429b878312122202711c36b1c4322043c185369c3f026c04c807d15c20484093839902bd387607a8b4100fa2b8406380b3024e36545ac862d1c3716a46514e19847229aa6e9c2f90fc2374a70bc79716a9385607f860e92b728644ad88809c27281407f89271422183a704ce090641384604f809d102e2162707c3f1063d38362d485e09c171fdc3b24e09847226aa703c7f711c938162d485e29c071e1c635c86b18d62202700c23f0f0137fe11f877c868322a41a049e38f06361a492c92513c537f640287649bf722c44734df981fe37de179834c9beb0e6c17f83349be720143b34df1872e12d26f7c5b3120d37b607f8ddf88760d326e9c7df1bbe178c26d8dd29bcf1d242f04de184621da26efc5e90bc21f7c2d68dd29bb71e844434dd7827e255e4db8a7f12ad374e56e8a950122032c0688c7c9ba3) (ReplayFast.packedGroup 6 0x29a4523497f94d225fa4a5ca69129524b6534892c85fb29e417e49e794f227f24cbca79132d275e53b89d6932b29dc4ca496b94de25aa4f2ca7b1ce9131653d84c483e729ec0f940b194f602c24e7ca7b143d271e53d89c692d329fc4b4493b94fe24ea4d4ca7f1439250e4f28942837727940dd499f93ca273a4afc9e512bd251e5188946926f28c449b497b9462288a4bcca31143121ae533886a92ef2994435496b94c221aa4b4ca5d10d52526531886a898b279c262494793d2131217ec9a905f90af64cf82bc83e725e40f9494392f607ca49dc97703e506ee4b581ba832b25a40ca40b1928e02c249bc949016101ee4a1807a80b324ec02c4935926a016248dc93700b1002e48d800a922f245c00549139226002a487c90f00153be63c58ef78f1e2e52669c73b116a334a6abc8a11aad3bd645a8db899f3005c67c4cef802e33ba638c03918e135b61c58d6c9a0f010c6834983916a260a76ec72d1db939364598e4c9a870c246a14dd98e42376223ec79f08f93a3e1848e8e9d070e747414dc986023722698c7371a6127ce45589f2821300dc08442d9812e0b620ecc09503b1075e04a81d6842f009c10b44ff807613fa280c03b0a01138601484e089bf00a426f4ef3914a3302023c023008d0126011804881af009406b4ef1874a25d269ec8ad0d3933460188cd08a2f00fc69e42e58086145a075c02d01d503be01680ee81db00b407640f1805a03c204ec09d05c90b8e04e82e285cf027417341e78136079a025c03d0095333e0218cce823f00fc08f4121807e0482092c03f0249048e01f81228493010412442438082090a093c03f024d03ce01680f2844f00bc11342478082091a122c041048932064598c8089ef00c427b4223805e088a112c02f0449088601782209cab15a472a4e7f9d0239fa218c03108613bbe3188e149ddb154c3404d218aa61f4252fca7b14be3482775c5530f913ba62a9873310521f22773c5530b25296e1b88ca8949b296c5264ee58a1e18f42964ee39d42300a770c22909f21df24d7ca6f135d292653d8a489dbf065c2574edd8f9215a43a84edb8b622fe276cc5a30e213b5e13a83e6927b24f403d4ed58a921f22769c4131a753b4636c88e89d9f1b8c4754ecd8d8223aa765c2bb05720d2a764c0cf08120c82763c869069d24e602c8a2d12713b163628ec38b621832760c71917f9242e485800a9307260c1f349ef94d227ba75fc27b07cd3af610387589d77031c19049ed94f227b275cc8ab119907fe0ff81fd07cd3ade43688750e5a1cc414083e69d6b0a6c1f34eb38fba3002758c2350e4a1d9a757c4f10eb13ab62cf870c9d5722c46ce4ea984fa0f9a753c4e70ea13a9628386209d47170c43c4ea18fae300274acc031d2a301a74fc55109ad3a762d88bfa9d3713c43a84e99916a1f2a74bc2c70f953a563f38bfc9d2722cc3e54e9185e6112c1e54e8f847e0da223ec72b0a1a1df223dc47d011211ea6ffc7371bfd3a361f483e5116a3a2e16582808d7b1af435d806c9d131adc35c806c9d0f01a4035842c9d0b0ce419a81a501d93a0e231811106c53a0645788b717c539fe61388b117a939f601887549cf70dd473cc2f31cef10ec1a54e7594be21aa739c2311ce31c8465d4e6f8d1a2622736c2311c221d921a2c041068939ae412847111cd39a63788cc09ccf00b401885f89ccb190c6ee4e638f4e1d62730c47711d1397e150842c9cbb1b7c4724e5b85da0bac5db4e599632023a72bc1cb0c51374638c871b1869093e6e8824f1c2924f653b893c9cab13242ac4e5190d6093c3064955805a00c42fd410780f6041c4a18a5712a9391e176831e9a9b17846a6874a9c6f03d43084e1d88de0da2708ccb9069537e633988789b7309f43e84d8780ba027c04d8db8941329bc5044d6f904e23926a4c6371ca133f63908805124127064f289c099af1cb43a84cbd8c7a1c4a651c7c707dd2d56060817c96a30bfc43c4b4d860e21e202dc6a300b52d063068765167b32dc50b4b39862221e202dc05b00ba2cd604f809b0e252ca61808add8e5a2a5645a8878948313e43064a37914a2392506c7a918c1281e2dd862080b7016c31e8b4093c728346a4832093bb277450349b794da220202dc05b0caa2d6204cc91f0699024600c801d0b99017e63c8a0480b72d1402e805b00be1a3404c86c50d861b1c5b086490d7e229404888e492830d3465e834a8123195c0484923928201ea048c7f7167a16c43158add01222a545928a37136e2ce4480892316aa29b45388e1113c620747238a7b14b62d445a68a0714be290470285e119ae1d943b380cb097207c4005890f14d22ca44a0822f00f526de3158b3516aa33f451b809d013626da59aca370c56027404d89e3136f35b44408b2d14d6108c53f84b1136e10e4232845f166237e459a4099968a16c404c8b611ade17fc315807d15c21a3447a88f711de2d5459c8b5d0d662cf432b8b251b0e1e0c4408d6d1c3a2cb465181249ba71cac6d4c79b0ea135be04c8b61013a026c1b58d6f11ee2ce425a8423165a0e245944a3787220dfc1c58b391662328c5964099946e02644f18b5519fb1e5c5944a3786d636a45968a3719fa2cc471b8b390722195c5924a3780b6017c5ae86bf11fa193459c8a37164902665a2805b00be026432486be96932074508c46511d5)))) (q (q (q (ReplayFast.packedGroup 6 0x1a22826c7ab0ea5412e1c38d62a09313cc2fc50478b661832445c7e716e5191e323888aa08b16a43064501914e1f42261c4c30a01410e185830914d141064f285a700fd40fe7888688a07b161c2ac5031a0621a0281dcfc3187140e6620871b185d40de3ea8c40a06b0c24819c73b10f140c60e48688a05f09043c0502d84760d82815c199016a03aa814c1990bf50ede3cf83b6a04f0ff4190502584120c8a6d2c2ed07fa3692811c44f089a31b27c1c2f31f052cb65968013002e005452b502189e6327a80fc5bb0bf140761ce8f96815706cc055816ca0371c643c4874aa03300545115017802a298a806c63b2019405605185b50c1d404e3d38d2aa0230b8442e500f900a30e2806c11506c6289c1b38309061617d426380408047009401180030279402e08a815aa01313cc2fa5007841231f2802c5b50156183a801c0d5064940062d780cd0bc53ffe6498ffd996e25227fdc71b17593fe63d183b69fef34dc4664ff58b5a16bc4854ff389b21d527f8c1fd04fd35f607a8d7c9fdf196c7ed4fed8b5230627f5cbf708762f327f4c9e31c093f9e3238f729fcb04546c5c6451b153f8e11f85151f950ae6049809704bd0abe15782b904ad12fe25f89e49fc3178438b84d90ead3f7e32189269fbb1c6c6084fdb8f56221202ac3a900a9361e6c388c69fb3196c4934fd78b5a1c9c4b54fd58e7609cc7494fd38b52183a7e8c5a912d53f3e17683fd1f9b03541904fcb802e004c0204fc98abe1efa7e3c72d0ead3f1645987c89f871cac3cd87529f831f546234fbf9152372a7dec5891ca93eee40a87769f2b0e241768f949f730c8c2ebc8650bae1d2a6c1cd8315d13ede2d685af120d3ed608a81589f67034c5b14fb18b72243a3f9c7f300b2294a7d7c7d5172907ce13381f296972d2c5858c849f5b084c03fca3506861d2c03f83229f57031c2fc4fa98b7618ec7d3c1150c453e963938fa38b6e27927d0c22f045631ba7cfc86d0ead3e7631d85f49f3713cc43687509f3313643a84f97822a0d8a7cac3fb041e0c7a7c9c6bd118d3dde0638f7706413e464e48a211aae0f227c7c7b70cc53e362f2832309b2081c64f4f8b83ea1d4a7c4c7a70ea53e1e2258ca49f0b0ea44464f8388960d327c0c7f710a53dfe3cf87509efb113c2268c849ef721d41b14f7991120e7c1d08b6a9eef0fc44684f758ca63dce1d088889ee305a463e4f6f8ca63d827b6c871118d3dae56c8b61188a2fdc688c8a71eae1aec6884b45968a005c009801514393da64d58ae89ecf138400589f09ecb27041a54f6385da27927b0c3a911113d7e3ea8c489ebb22744518c269eb70c241224f59807615dc280800b13f13d5e45388c69eab13742f04f538e3227927a8c5e3141228827a7c5b10c1d3d367a6838f070a2e027a6cb8707122e827a5cf4b06fa0e245ce4f4b97020dcc5c14ae987e62ba27a4c89d11362f527a3c2f306953d1613787ce9e871bc437980169e83160c2c685349e7f3c6c26886249e7b09f474c4f3b945a1f7452e4f3981d2108419b4f3781fe184a79acf3517060e4c5b34f3586fe0df45b14f33978a1f745e04f31839205fa797cc331e5b1e545cd4f2b85960b3c1024f29847a1e02793cc2f1e4b1f746204f2384fa1f2a790c5890f913c7e3d187769e3b225c4498bda9e37010c01f86249e3316242ad4f178b1a0b9278ac8951126307a6f9c7211be53c4e220844b17713c460e4817c9e1f31143ee8c329b93372461f87dd185939f60178e7c9bc330cc5cd8c3d1bc22f32786c02f005a0ce2785c73b060621e2784c89711222f8a783c5bf0e7221e2782c1cd02413c0e48f834e9e0313bc2974eff89ca14ba77ec1cd024d3bee39a87769ceb1e4c3cb8c2e9b931f5c3f38c2a99f30034007831099df1f9c6174c9997822bc45ce4b2196e203fc5df4b1d8bf2069c2fa4b19860a170443c4b1582360d8a588c895112e2f52586c2990f952c26034817c960b00bc016833c9603010c020878095fb27943b4860b8c160d3a57ccbc914c607f41b04af58eae2b560fb8ad495e3084c6714aed86720cdc151822295d30bb41c08ae584260c7a570c55509ad2b7e3d5888a95ab0a6c1104a9198d21cb427a8e4e951b1cd467c4a7f8e6a33ba53dc8a91931007e566801e94ef2ae453b4a6f956a29ba534cab114d1299e5548a6694cb2b545324a6395a2298a530cad914c129765648a5c94af2a9452b4a47953a291a518cac5146128b65608a2c94472a845114a1f955a287a50ecabd143929e64558dc893e711644f9408f9532023a50cca99143127f654b89fc807b00ac01e4033951e00ca4edc02113b5012e015804a808f024c023404981260122023c035008d012601a8048811f2a440474017802e023a00ac015011d004e009808e803f2c5400f4a779602007a537cafd003d29a657c801e94cf2bc400f4a65963a007a531cb19003d2986590801e94bb2c4400f4a5795da007a523cae5003d28c6586801e945b2c2400f4a2395d2007a50fcaf5003d2876582801e94332b8400f49fd95be007a042c085003d020e041801e8087010c00f40418082007a01ec03d003d00ce019801e93b72a3400f4087810e007a01fc03f003d01664ed80588017276c005492f93b624ba48bca2d122d01ee52b807a9237295c48d491394ae244a4c0ca571301243e534890e93d3) (ReplayFast.packedGroup 6 0x298c43882e910ee21d447488e50fee20744128823102e28c40478ac908d2072c3908ab10c4618a41bc84f90a4239f45608a230f0e39b28aad14d0022003c006894114c60bfc5548b0507e20c04556887105d221dc54b8a8f005a00ac01080651572455447488e5103a209441188171462023c5648559035a11a40e081cb038e22843458ab102aa28741bc8a470b6203fc318834d137226fc4e3897907920f2c308826704ca05a488151559572453417f8aa9005a00ac00686c11dfa454454e815b0dfe05528a9c8251046023a8a8c011001e00344a08a6305d221dc018802d01fe0dfc1a689bf12f23bbc85885b114de28748a7c69f0bf5453617f8aa906022ab4438843908962b648a5c8e711d245264128823222b1b940474fff8c7e37aa4a0cfff154a0bfc4a08b0506024452895c8f9003d25064a0863f2255451e3be8821048544ae4428011001e00348a3801f22563ffc55283a515620044007800d144622143c182ff15520c04556843b06d6250443882e904620d2c4de8cb70f562b0438c8c930ece2b643fb8e5ca28f39944a051458e3a1c7c483511d8426431a7ffc94119f61e0c006800f00224474532894110e20ba432187ab0f4a1eb44448ac1144628c400f836b042623241f88fff063e2aa488989b104622ac4693914385ae095a88ec011001e00348a187ab0f5a4472683c87110ee1b7c683500b805a00ac805514399f6250288fc2131541250688f8ac112824506566913f8f5a44f632a888492bf257c09e4941801e003400889410fce2992899c64b1ccd44ae3d28ac4928321c44a088c69c1316a431780d31c1238527ffc32900c60184183839f0859250655c8011001e003434686b30d462ad450e85a9221e0dac88f8ac10caa221449387830f5a28c400f8a230e323ffc4a084db09f644f43178a9d07420ea41d38aa91562295c11882d70426331c3b44941801e00344a0862f153a0e841d483a715620c4489588f915b13ffe018802b00221be478b852e92831c642d48011001e00344a08fff060e0e845568a47114644ca7ffc71905d22aa4118913f15b2226c7ff513f95520dac43882e911d244ac21c8cf922220e9c54e494186d621c41748a97151e008436186c515b223a4895843906aa2ab455488a321fe250289ec8711a9a084c4648329154944ee008800f001a1e743d09139958244de3ea801ea26b444c46451338b520ba4008800f001a27944bb8a131aa238546b88a6705fe2a92898d04d158144be1098d4ca25b08c4511512b90e223a41e988c8a253117c47451278ed203f47d0507790ea41da892c7e7003d448e06a912189ba136c63e511f90ea00bc826511d803e1f9c560511b8fce44663ab8ac0a22f1624344511599f20ca48875113801e0034211841306214446008800f001a03fc1a689bf12f238547e985b114de3efc50e510f8caa2222886c1e70dfe0704474507f8c6a41fa885c2310e460d3c081890ea213039c19b51078c222cf43b451058f5a14da881c4fb09fa31ba880c429085601b266ec8c9118e10a42158cdc929f232446387530352253a7c9c41b1f2543fe4e0886aa0cb16a43179064a1fb16a431780d321f7278c2f250f98b4a14d287bc4c705c943d62d28714a1e728f43b350f1869a327664e89b8a1df0fa414e83eea1db0ac40f78268a1d7219c18f50e98386079a63dc20d18f53eee3998fbaa1cf1c7c17789e4a1cb0e6c1b04d079a0e1882871c3ff0d2243861908d4b0bc5437e1d18974a1bb071408f42b7869a0adc1a750db81920bc41904c838e42320a86cc74f0ae5435e2779058a1ab005400b803ea1a707940af50d1835210d2867c8150ef143361038ce2a19700b401885fc93a716744e950c98c9633a2863c323218b351480d4da989ea36a2861c6c5181943062d18714a17f34dc015802d15522a7485ec1e5073a057a85dc2e1096142e62d58664a16f02cc07550b585c22162859c6b30d3e3092858c62d1fa542be0f5828b04d542b63c88b8e92bf257c50d50ab83de095a854c4af0582429e150809ca14b1f5c62050a381563f4a7dac1e5073a3ed2850c5e5213f35444bb509d83ca1c3a6b1c3831ac5426e3ea8b8ea13316a45c450978b7a1a7c2fb46d1831a0762304c6090da142564538cc2a127352c2f24d87914e361c59a50918caa3f6a847c6e10dba3f2a846c03500722c1c109825aa1170ae41098b46a11307941ce84aea10f2cd460f8ac914f542160cf8714966b41cc396907680bb017459a5083805a00c455a86b30bf9017604d809f00ba1c52840c6b320ff16ec2fb4e1b83ca190470d507d8d46258283bc02f00621d5a68ec5ab05da03340b48936957b34740068abd0d46170c83b8d7f03be05f283dc03b006e184283cc929008d0aae12f825b05560b6283bc6a30daa1c3a83ac66b0cc605a40b2868f18f9400e17683fd200541ce4538d2ea0e3232c837c86f0bed3dfe3958f7e876f1cac1db506d8d1e1782835c38907022fca834c63d0d6616ec804506795d2306a832c0d30bc931ce31e8c72a0c71d94432860ca05b0c24816506184623d1a82fc72504561d9a68ac79f1a2941763f38c32a0b71c9c3f84a8b8c9e1eac2798a8b0ea941662dd86370be9415e31d85f6a0ab17e44398756855b0ab412e49ef93de137a829c8a7119d414632d8ade948316a4520504f8ad2)) (q (ReplayFast.packedGroup 6 0x46064e0834ea2e722c40318061230a0c4c21a8aad001a003c0088a6507fe2aa417988ad159221bc4a080652266298c8b886c10dc61b7c372808f157245cc55a8e09153a079425882df231545ce018802d22e544ce006800f00222994360911b1bf6239c52b8aad10de0bac1ff91810dbe336c55c8a471c1244cc537518981fe026604c8e14a30b01944a088a511ce44e623384690dc6023a032c94115520044007800d00ca28dc5324065801e0034008913914ae01948b7c37306e22b4466d8a9c80cb22ec8c188eb08ce11a4047845f155a003c00680112272295c175806100ca239445688af159228748c28a6323122a740f2916f0022003c00687110b3a462e3eb801ea3130bac8c48ab50c6645e28c4c6491ccd45e62d59178a30b0034008800f143a22ec22f8aad19b6291c8c4862b230946260308031005a01942fc88890d7e461e24f870ea30b18fc3258ab9156a16c48bc4cdb8752336a8c1c86f11c946061b78aa0a2730ca4016802f06720cec24b88ea993f327c5624941928244e48bfc46922fb1b94474517981a6438a88dc329005a00bc88d516f8d7e19347335139801a004400788ad15922294532886d006200bc3ab87dd158141de437916e99f311a44744941955241dc41282cb08ce20bc4198cf9227225042d38031005a0044007800d11d2444c53791739cce1bdc2fd4941959245cc4a08011001a003c518801f006200bc3ac878322f145ee4b48a6aa2f345b45115139a0ee20bc5648011001a003c4129138a2e70ca4008800f001a224c4508a6522f2287a889c011001e00342d585a9222533e6008800d001e20bc5648825003e00c4017886d0eae33e28b7c6351ccd41de5548031005e023c4118591106220b483b8f9f0022003c006801f14622b243fb916e997708c48b98cbaa2f3117c20983e6a2ef0ca4016802f22eb108c19d517186520dac1b99170a2e70ca41b5836f22e33c34552516f8e4200c4008800f001a00bc3ac87830fae29944648413084623a45568a570872288c118836f0ece32e47a3511b874a0ce24a0c011001e0034179894108be287a83bc08f105a2b24008800f001a208c89c4cf98faa2b024a0c3290022003c00682f305d6287c5528401881a0f9a194c011001e00344a08a630652007c4808a69223641dc5608011001e00344a08a630652007c47a8ad9120229a420082ff191e33e437186e5011e20bc3ea8ac8a2db1fe43908d6aa2d70b1404e4cf990e233e447351698022003c006868d0d4628748b3c5ab0bc54586016802b22bf079432b8156a2b318b470251578326063c70251518c8a188a8a5c011001e003438d871914ba209c56251358b5635b288dc40110e244d2889ca770dd22872200c011001e00342004e0390e2117c7684b05918e2992200ca650022003c0068329003e21d4018802f22350f4e10a8401063d0d5613d87ca86530d545588011001e00344a08a63065223dc56c432986aa2ac45828011001e00344a08a6300c6018447e8a651a76452c19483d308590d56582836b0022003c006894114c621c41748875006200bc8ac911315b20d5440e88251046205c518808f15921c8423488e90de61bbc55c8a1d0b62227c3ab8e0315810d564388011001e003447288e70d82073c21c835519f2119c55483a3011e291c37891511571444e008800f001a250453191571eda0044007800d1282298c582868d11de299435986a3156a28742d58011001e00344a08a6310e221d4018802f0eae232456083292226295c1ce8a4714461e546b651598022003c006894114c621dc018802d005618ac2fc8ab50c6618b454e8a770b4a14bc0f2815722ab187c38950bf902a3fe273ecd4713ca1d042f04b058022003c006894114c62c1456c9157001e00440068e7d14de00c401688770d6617ea582cb0510e2452c8af9161006200b443b800d0022003c73e8a6f0bf6399c43888230dee239267cc45f08ca33e273ed15510ea00c40178757158242fc56c9159001e00340088b0514ae25045318e7d07122a8273ece7d0022003c006894114c60ba44408a6d0686447c18f5155a17e2b648aa800f001a00445828a5710e20fc44648a6507fe287c22f8e6b11ce23a425788230386023a85fd1551cfa0044007800d1282298c5828a5710e20ba443a8a990062019401788ef14ca288c1c487571192231c56083f122261a343518213063e0cfc50e83430b5629b46b688810c5642fa88cc213223139f6008800f001a250453188750f0639f48b2cac122c71e54550515d8b4a14da8aac011001e00345828a5710e22ac48aa83f1080a232453251558022003c006894114c62c1452b8ab1070a21c48aa8ad911fa29948a5915d153a05547799161811e39ac23a8cf89de71b8c7794155805a00ac0ee81cb02a9452e438914aa2bb003c006801114ae21c4174915d11ca3bcc412808f22bf11cc23b8cf8a2bb0044007800d0d821b7c37186e51572023c704847514cd456e11c86c121614566008800f001a25045318871153200c4016802b0c5618cc3168a9d14ee16940af8d9d0dbe14bc0ee8ccf11c94556008800f001a2504736c8f714c52c167368ad922aa39b456c8011001e00344a08a63160a108c8abc8ef14c94556008800f001a2504531914d91ee2ac2736d1550dbe45548a682ff15520044007800d1282) (ReplayFast.packedGroup 6 0xac0ab862703ba333a0aac099153a0034008800f00ca2ac40aa91531202007a216c011001e00340178c9d14450eb604c8a9d15520bac008800f001a00bc1d68a23085a2b644aa88a51cce3bf451b8c9d993a1c5c8a591309dfb026454e83ad001a17fc32c842d15b22554452802d00563bf40ab86fb118d399e0328ab115520ca40308011001e003421c843b11d2239c50f86e30dca1b648994d8786520184008800f001a1b8c37286d91e62023c50e889f1146297450f827b08e20fba64ec659110a1e0c51b87f7197646124aac011001e0034532806515620eb404c8a9d0cb223fc466cddd159910b6008800f001a0194558842d11e62992216c06515622aa42228011001e003404c8a9d075a17fc32c8a23085a2ad42d482eb06da00bc83e8a1d0b9a226c4668a3104620d2c4dc89e50e2e1c6489848cd86520044007800d110a44ec52e88a719350eb604c8a9d0cae0eb2465c20f200d100e2018fcc875b0c4c0328099153a17fc1d688ca885b026454e8011001e00342e7864d223e2994865869f143a22542d88e6700ca2ac42028aa905d60db40188011001e0034017887311fa2b44216831f2232288a465c02d005600340ad815f037e049a216c0310022003c006802f135625a447f8acd0eae33c45608719146102660068011001e01946c38a6301321a341898ab100c60184008800f001a240447b88fd159a2b645328489085a22947798e6b011e11cc8be4489914a233204cc011001e00346c38a63155201941758ab106da026455a80d30c66232c50e85ab1ada178c5028a0f18f226d4190832309120d2c1268aa091970034007801100ca2ac4554836d05d6361c5318099156a23f4532831300c6018445486a311ee2b6436c834107e210b44f18a770b8636741eb8d7e81330044007800d006200b404c8a1d0b7a453a04cc06515622aa404c844515b20034008800f0876287c21c8d8714c604a418988cb11621974006832900c21b8c3728f31011e0fbc1658dfa81332aa4008800f001a361c53182eb00ca2ac41b68c9d221a2b644aa86df157218c407f85b101314436008800f001a361c531806522993276008800f001a1b044aa8ad90d8a29dc31a8c9c92ab0044007800d1b0e298c094831300ca2ac4465c8cb11fa2992465c5cf00c601843599083114a25544659183085a4434474871108e211cc8b4c585011d44ce798808f05960fba6c3c6551b0d278e069862f13c635c2869c9611439384e3d691329b0f04a403283130eab0eac44440658022003c006875500ca361a545c5ab0c5e35c43628e1280cb003c006801121a62b440328a6f0c962214016802f15162b04008800f001a45963d6912480cb434c568806521222b024abc13d12ae0d3a879c23121e501968698ad100ca459454e51398cb244e28b2c3a90022003c006865b224a2b163d6888c80cb2aa4007800d002200bc3aa90d315a23bc452b806515b245a456287a50fce1f745668a5d116a205439991650f9545a6550871901a60dc4175821304621e2419189b1135632dc63c876711ae0d2a8b2c27b102a090c3bc5163901624f264fc031005e1e0c3c78c9ea2c302940b5515588a603ec1a65133806200ac2d2863d0a6d434e89987550022003c0068d879b2629923a3c97710d627946a889b514da1794191874711012af62de85fa93ab034c3198a97004235b42f281930ac2102e205891b13a91d565548065155a434c55e8d87153a2b64008800f001a298c532917714ae0dcc88f81e5113a0bcc016802b22c226e44e08a750eaa29dc320815722c600c401585a522aa14ba8aec03100561e0c8ae4755806200bc31685a9110227943c187170eaa45928b0c00f001a00448bb8a5706e6112c179834d01ea4582896c6a3118d447e0068011001e29bc32690829b0f0044007800d14c6299456c844b05e60dfc6c38a6f21061acc31a89551572169c2de80ff143a0d3436289bf12f23bba6c3cad9001a003c0088a6514c60dfc8bb8a5708960bcc017863301a6447c1a591691b0e2b047e1912d146145a6008800f001a298c56c916391ea007a88fc9b91a8e0d0c19083f122d223426c3d11f06460d0c536916311012af6006800f0022434c532806515b22af45544c9d8b76399a55ec00f001a00448bb8a57155a227422582f322de446c55e8d870c7e19648b88ab9148e287407f80d306820d341f88c9c9b0f003c006801122ee295c8b79139148e361c4f289b9069a0d2c07a80ff045229dc5118ce7046228c26c3c00f001a00448b98a5d1b0e2b0438c9185924e2b128b9c71b0e422b041e08ac4a2e32ab422582f30022003c006862b0c7e196455c8a470d8a444289cc3a905092af688d8011001e00342d485ab14ee287431f86d51579446e008800f001a29bc3259082a1a72ab40328aa921a62a94899911b15a144ce03288ef15b1434e56c8011001e003486990f191de298a869d16f07fe2b6422582f30022003c00690d30c7e192c32c8ab9156a291c07f80d321e1434e56c8011001e00346ee8f0391e2007a142c02d0056434a032c06522720a124a0c339092e0cea142c94111ce2aa4008800f001a250403291852266298c8b886c10652018c016802f116222b44578aad050a28741799173154a0ce419d83a30946291c37186df0dca023c55c82d30b6203fc77782291e05))) (q (q (ReplayFast.packedGroup 6 0x166443c8f650e7a239c474882f1571233603188a500ca0044007800d1e6227545668a69191e119446649d580c63cc456688f715b222947798f65191223368a488e6883319647b940638022003c0068a6500c62ac447e8ad10caa0034007801114ca018c4668ab080c70034007801114ca01940318ad911de23c45688acd03e30e7c32a8ac480c70194008800f001a07c400f841915a20e7c786806283e30194232800d001e00445328285005e2b040f88a5713aa298c031836b14461e54109888114da0d0c6718a1f116239ac55c88e880c70194232802d0bfe0ca40318061001a0d8c8888435095e42240df812093ab00b42ff806506520e7c89c8d2b06c244c41b1402d8022003c0068a77001e00340088065005a007c20c8ad10c7e3f9c6748ab1124e39b220cc011001e003447d8f3114c900b65508011001a003c54c8e1314c6106456c863d005910660078011001a2a6453480650dbe119454e841922a623aa016c011001a003c015806514d2386c5238393005e2b043ca8285005a23bc532888122ee42045368a57156a351c1a1821301a60c8c193886905da0a5c4ea4a9d801e00440068a9914d2019436f8b4895330044007800d1532299447e8a9c95332a6456c88f7153b384c5684a99914a36747798f64850b0194008800f001a18ac83b8a9d2196298c1428a7720160e7455888fd120223dc5328acd15b22a6488f42858022003c00690cb14c641dc54e862d14de447c53288fd050a29a2865d077153a18ac7b98064a0ef18ac0328011001e00340949077156a18bc3198a7715a2453c7098e6d19d229a2736c011001e003400f848511fe23e45328ad9114a1b7c6ce8a371cda20b47b250778c560194008800f001a432c532907715a243244428ab111fe1eb45665077801a003c00890cb14ca019431888fd11de29dc5348ad920ee45c62328d9c850b0194008800f001a43245318631153a0e7414250cb8c561acc865516f916a1ccc4158354a2d3209c473515d838a0482869d0d314c9453e3d280310056143c3218532a29b03f48a641bb82ce10fc0dd514d8d8e3f4a8a5c02f006200ac8a54e6780c200c401580110a5e0b9478b808b1ccd452e29785330b4a1eba20cc0650652003c044811d083144ee08e8368819f102406783269d2f3a5c1225133858212ca74bc2cf1d2d0a163268284a22b16c488a513180ca018c007800d02420d7c04481bf048a12cc3d0809ca23306fc2594a8f951e008417882ef120d3d967b28064a22b1b1430751138b3a214a888c065065211bc4588dfb06c223a41678ab8a21b11bc6fd5083905a2392786c3291e19407e2d48610a00f1a042c887c89f9b0e7408a8984805f00c4008800f001a00bc8488a63200e299447d8fcca00f0044007800d2122298c018802f1e623f3656687a90eb13d9623a8477011d3cc603283290022003c006890111ea29a456c88a5191e119455c86e50dbe239c167836106d20e740904e6d914a01940308a3711d20b4441c84770b0a399e0f387129b131eac4434aad859a0912552c1e509551066122836883e30194194802d005e0e5c19c41e983be1c3204cc1f103d20c7a032c41900ca195c54e4065955a0ca4016802f01322a9419c806502520ec265dc2f70b5e2792556c65508312aa637188e48867074c6c4441981322a940328ab115520044007800d08660bcc50f841914ca23fc4798acd15b222c47358ab911ca23a4239915288330ca4016802f08320cea219caad086532764498a5e955b0034008800f15520194558843b143e111456c88b11ccd10ce04c8aa500ca2ac4554832900c601840168011001e0034017833b193a2b445118aad14ca10cc47f88f3159a2b646788c9f22ba22c47358a3115821c6465d87f711ca2ae63719114955b02645528329005a00bc7368011001a003c19c8c9d15a20e9c523806515622aa488d8aad003e23e456c8f31146e1b0436f8ab90c5e4442798cc9d15a201945588011001e003400f88f915b2288c55487f7110a1e0c008800f001a42444938ac11462452c65d4efd914a1a8c36c870f11d207040f34aad993a2b4488d8099154a0ca4016802f1cda0cec20c8aad002200340078339074e291c5118aa919e2327c8ae8a31158208c438c834b197626e44de89bf0fee32dc4bc8efd15b237cc44e8a5d13ca229c2d588c70d46287277ece65146e2ae436091131b0f18bc70a4c9d9cda01945588011001e003447b88fd12022b645328acd21062a646c38881193a2a826c3ce6d00ca2ac4006800f002223f4532908312022b3447b8ad9155229b45358c790696361c51882311541361e2e788a5065200440068d610dbe1b648898d870b9a279438b887895330044007800d0c6618b454e8a7715321b7c8a98a369cdb0264552832906d63c3264fc7a7110932763ca8c9f158125462d586910bc518ee31d901e875b09ec1f7415592fe085a084c9510211026604c8a9d00ca2ac4008800f001a0eb453b864102aa2994466c8fd11fe233254cc641005a00ac0ee811302ad255643582311ec923364668ad082ab055456c800d0022003c0328ab1075a29dc7368ad90022003c0068e65225510b6168848082ab026454e800d0022003c1d68a770c822aa417586df114a28dc4748e6705a210b4531815512aa052c08991690e2525563208a99005a) (ReplayFast.packedGroup 6 0x14d439583b712da208473b86e10c4e044c0254f3f803a17142658efb0c421df44108ac89e633c344558a7b1e37106c4644f0d9156231a77ec5a50c921c2a75ec635140d3a2617084ac9d0b20cc23388e69cef2cc400a8013002e299a736c69f20fd399e70d8bf511ee314270dc8ef11fa2fda709cbf517c239dc5e54db195362c8c49c4d378ef21ddc284823f008534be02c8a530fe134463a190ea99e70384074817e99bb16f488b8d40964b02fc7824a47964a005400b8013148d325e175836d069531ee5a4834b069a08c407f8b749693303c8308bd29603228c4f24ad98972411a006c00d19b92b460068f92959b00348804ac9801a423a560c00d21a92ae60068d10929f00344a74ab5801a4032558c00d1fc52a860068fca953b00346d84085801a0212041c00d010500fe006803e810f00340434041801a010254cc00d1e35010e0068042952f00345804a8f801a3cfa35ec00d0d7929ee0068e8894f300347424a29801a33ca50ec00d1a5d28660068d3693e7003453d46af801a1aba4eac00d192d01b6006806c924b06a40ce83ea8fd71acc7b6477b8ad2155a39ec19b02f90ee627a85fa850f0a6c13f402b8056007c21183b9074a0a1c53143b98772108c6f4848b001a286419a829f1d110ee60068041007e1cf41dc82ff06c90ee600684230772020c042877a8e7b003421183b9010602141cb877a8a8b21c419b43b9884612b41d28a630056007c21182879192229447a8a60805700342118083010a286453d83b90e7a28741d283a3072e298c523854500ce0eec0bf88d10ef6297453c868d09620a1c15287070d66081c10f885d14de28b43c185ab0c6600ac38d8d4c8a8b108c2a2477b9a76232445584828e7b108c1708545801a28642a243b9801a28642118083008200fc04283b905c2151674488d08773108c6c984ad1a762324438836509050ca63998780850b088c19d41b1801a41ca032c4dd09b631ea015c00d008600f426c85a50a5e288c0068a2d0056295c31e8a770c9229bc2d4865514c6020c32b8a47010e28644fe89db0c560e4c3ca888114da29c45358a73146a351c65b823900ca13642938cd109ee15b42f28e0d00d2157406580d103621c743a582951262246c4fd8a29050a299434d865d19ba234445284230dea079c3884285801a1c742d4804100861f9c34887dd003e29741498a310e6620543bd4065801a18f453b865514c618ac32b8a47072619245378a2d0f2a2204535823914e232dc5368d47146a29cc0158a570b52010c01e89fd13b601942f28e0d019603442b281b10e3a1d2c14a8931123627ec51482850fce1a443ee801f092228c4149c98709f615144a34285801a1a340438a1914ca1a6c32e88c711a2229c880855b0b3e15ca0d8c03313fa276c017874b20361c7c518890f065224d2032c00d0c7a29dc32a8a630c56195c52383930c9229bc5168795110229cc6f18a6b047229c465b8d2714da351c0158a570b52010c01e803313fa276c26e84db03623814030868d050a007c2d28491006228c438c898701f20194349869921a5019638c802f00c60192142c8f511f624045308a6514d222941dc41b1801a0e4c3ca888114ea2494535823914e232dc6938043007a06c45188491003e23d447d890114c229946768a688363276c4fe803309ba136c06580d1005e16a438c898700c60a14032905f01fa242c487860f150e24d436781b903620a5c3f782930fd6125448144918b4a1e8c29844338c2215e430743298fd61f8400f8a5d055f16943d18490850b1fdc06880cb09b613742d4803313fa276c3a4806501fa45343078a1d0d821b3c5308211915e2392032cfa118da095c149893280c708bc157876680c303f430781b1027500c63078433027500be108820b18f900ae31e8a770c9229bc32a8a630cae291c3158a23001a034c1c585a9008600f401989fd13b600c46b688810d1a29b46a383430bca00bc26c856114ca00ac2988011145a1ea400f88f513122982008c5a90bca084c00884db06460c9c1789157121e0a5c49a4031801a010402187830f2a1e3c5168a310e561df2017c8ef1186298401083208057167c2d2802b003d00b675e83268057003450c88f511f624045308a6514d222947fb4021801a010401f82e905d60bb45338e1d143d004610682ef0645003e07f813a801b003c006801100c6018456c803114c623dc534917714ae3cc456685a5005e2b040158a310f0e1c6401685ff050a288c1c4888114e229ac65b82390042452c27c8f170eca1c2c46a86b30d46183455a85ab14390086007800d0022018c0308ad90062298c47b8a6922ee295c0178ac1005628c43c38285071222045368a350426406c2b183431a8e00b454b80210c92195c55a8a4701a6136c1918327151e455c14b893080630194008800f001a00c4534808f8caa33a2018c06115b223e48a0402b8e7a0194016806115b2018c142802f15820ca4018802b0022003c0068f3111ee2b3453485a50f4645dc298853714ae14343248657156a291c2d4838b01a6275441088150eea023c56484630e3622641b48747038a0bb44f98a1e93ab018c7988acd119b1694429406180c2233439ecad10b9b1954493406180c62294032802d0bfe00bc19480610022003c00688cd15a2446c32a85cf1ee633a477e8e670b9a)) (q (ReplayFast.packedGroup 6 0x232280bc05b002e405a72cc05b0dda1bbc72c525f91ce46dc1b4525d9c6a32e41a6525b8dbe367447282d108f2478c0e086270a3e1c4a92cc6210c4e171c08f4fe380b63f8a80cc05b002e406292bc05b1d362b328ddc05b06ca1df48dd8778a4ab1f5c61a52538b16170c345857f0d0249460ce91de93a323ec47e8bf0890f121c31185bb0b8e03b2243c0b3023d0a461b782310f121c64109874b146628e466f8c79021626d488d876906960d3c0318257063e0c8c2bd81b70522121c0c7893d13a13bee43a877d1df6493e16782429ae718fc6b9524d80b61ac435a806ca4971a9c3445249a492314444a8c26a493224444d8c24a48f31244488c4aa48b1f443e482cb04fd490e02d80150026005c50f4c8b80b6223c4638c8b085229ea920c7c90f9e1cec91fc2c904fd48f65ee88a3184148ee5f788f7188148e67338c4ca46f2f3c47b8bdea46b016c47781b1176527ce02d89f2a467016c74d894ea4631d443ac8731044148be2c384cd0aad48b600e8551050148ae08d8368a453006c09051df838a477a913c79b0ef148963cf8778a447142c31051efa3de2eba910c5d10e9547be8f78ba8a43f0dfc5ce521d8faa2ea290dc1e50e2548663eb8baca42f265449851618cd2198c0da9160a42b1b8c660521385ba2162908c71b18d5483e23484671659483617084b4a4170bcc635517b85e645ea904c7a31aa9481e02d90b514f5481602d885510a60b842d18a7b14322342901ca091c1948060e580c48097016c02551ff88960bcc1a951db9036476a8fec29905c547ee3808858815f02bc0b551f98c7e18828fbc2410ef147d622591f393ca47c654088daa3df1f9c5d9512780b6195447988f117422ebc3d685a5158a0ea40259126a3db351c45f85e0a20b016c3d685a50caa2b1438583a90096441429a84c719a147ae3ee8baca3d32e7c1798b9ca3cf15ac2ac4ddf86da377a8f2cbd704262e1264ccc991705478e0e58478a3c32f743f38bd6a3bf02ec0be51dd80b623a48dd88e4a3b71f9c5d751d980b6004c56051d78226188a8eac89f23a73ff471a51d1834a10da8e7c3ef03fa09128e6c2c90f95472e23a91c6a3931bc484151c7905e239a8e2c2d11071470e17585a901fe034c3178371195226e44df8d471bc625e42f1868d006147063ea8c42a37f016c00a8017002629928dec5330a6a15b427b51bb8396333a8dcc7e7182546de1678aa0a2f304743114aa180b62a827afcf5f186141d64519074a2db1e348b650e38b56438a704c2eb1c112c561858b14906f016c0cc806c906b20d40468836a0eb16ac83a402f804e00ba032c02700c9440e01d9102a1c70bb48714fa180723e828a6c2ed22f138261b88e0896972b0c5a54f598c5e453255ac5bb156913062608f589f4b227c7d24f218b223c826fec7211bf92a3e4398a8e9e531cdc7944e91913a3a42735c8b11cd53bd639d8ef49dd322cc7744329904e0ca2840c63521013fc61638ff0850f07dc14350dd817643728dac4d90a5946ce3f38c36a363016c00a8013002e28c28d7c7e7172946b602d80150026005c5344f5f9ebe310a553caa72355457605d915c9f833f0462051ab80b6004c00b8015152d0d1602d83449543005455050518742414275cc4131d7146a653683431c8d469e179834ea34b0e5c2328360a347112c7a351a18f5633ea443c39b110d467e00c821d14f146762028e3386da38ca8cdc0c906454666183846f06c1465e17f811507320d928cac115073a01728c9c01901d5464617f8a7921a60064556518f81a60dc4190460b8c1638528c0d181148946360fb8222a30b04546de517d8ca217da2bfc5c30afd45de00c80f09bef10ec6fb5169803245a28b9c749064d45a60fa8a78a2af007427b515385d60d3a8a7c81d1389296e1758a5aa2973dbc6f580eaa293006c075514199d2015408f51398c9e249a898c1211559449e88290f70a69447e1118334a2371c643b35117844e0812888c2ff21c93a8e1838ea29eb707d41114e49907a3a4a5b0c1b70c1d2d7645a8e3c96b30de41a8405d86c63d6c1b3405b80b62d7402e8b5911de39245b0510188ca23a202ec65500b928be3ce88868da7124c51786d2a1ab03f4367860e813f087419d409b9f321782040c0ed067501f62aa868080b7016c86a88c71152027c04d805b0e22017403e80810c7a1bd286ac05b1311434e19c80b314f1134626882e4a197132c27b508f82f61a22844c78f0d2235b283bc2f320e727944dc8ca8a0c716f443c502585de40920afc15f02ba02cc093506181ce17da823c74b10ce0c8a6cfc53521ee14da255c459072e019c8068199033e31d41f284ab116a0afc6cf8334a01b0e5c19b500b915a45a2305c8690c152ab61b28aad06c53fde00d80ec9fcf0c0419a8fe3882a105c0364fcb861a0c3c533461399be08e47d8860d0c26203c43285b30b6a449a7d8ccdf0472418a7c9c3a7009535c63178d709ecb16dc7d84f3f832e05fa598c5a50f46143c31e8ee51eca3e4c59884311e7e3f2c73b86e10e1a06fc3134fcb903e1b742c94f3f90421dfc160885696632cc43d1850f0c7a16947728f3f1f2616ec2ca8d49039a1b7473b8d3114ce02cc2fb4f939eca2cc43d1850f0c7a16947728f3f0ae2334435a85951a9201b40e686dd1cee0b7465f4f6596621e8c287863d0b4a) (ReplayFast.packedGroup 6 0x10c49d98069275e01ac00a82d11f8a4ed479493b7044e37ac6ca847aa77731449dcd3b918654ede16182d1276d4e1e9c38c50a7731f9c62553b790b21eba9dac01505860b44457885926c54ebe9d793b3839e071c341c68310de1a1a9d7c015068a4ebc16493b190e208129d7c019002a0d140be82c90d1221dc10253ad88ee11d400a53ab97ae1f745ed53a986124e5c074821900d94e9e0cc817ca74b162c42c53a38a4e17da3aec2ed0eb94e863d1935aa73f30fc61687dd189105763eb8c4c82b7056c0ae819f01e14e763908766a737300c2d48c12a733170c3105397a56e4e561cb8334a7272f4c2d48bd0a723149c28e8620a71f05f40cb85270a4a1c329c6c8b3271722a49ad5389915e1bb43435387912222646215385893a21629c1c3a322114e066208c2f0fba3132807d00f188148e699c9238a6ff3c3c628537d8dae1a029bdc7dd185d4de66188b1b16b630ec5cc8bcb17660a461758290a6ef1cdc43c5375861a4dce45b8878a6e30924102536f8faa30d26e8cdd118561c84614536d989623cc5f8536b9122224c62253698dae4d9a852d0a5188d4d9e29393658a4a1c2a9b1c8c726b54d865fe8c010faa300a9afcc4917ea24046265219976648645d7535d9dea4d6e6e48f5ea43b2ebc90e8baca6b330bc9abcc470fce31329aac6db03821c329a9d27920114d460428083010e23d480b534f98e20d2a9a6d12514594d2e0e581c507dd1f3e0e280bb024d1f363e7886d0f994d26109838104b54d1e1b588811cce18cc1d18b7e80fb22cc2e4807c995b172c6565345888e11246365343845e20243b353418dc21b7497ec01525f94cfe2b685710e29474e39091d2a67b1184259460b942626e43054cdd8b7a337472a8688a677240447d8bf713e631428fec859057e47f299cce1b266f2fcc4798c4ea57b01b495b92bca66b09cc3e84d2d9a5a2202999c571256d321e2d28c86a6630bec4b4532f90f20c0c1828042a65b1f545e3463b81ce18ea995cbc70fce2f2a7b8c1651ee14ca63eb8bc4a64b1bcc99253279e662f2a992c6f115414c8e36f8d60a6234a6c60852898e564a22984c4770dca23b27a1c8eb26220da47a192dea4571bcc378922b04824c2443a830926261e02984c24106d24c2430f8f28a4570c2c009824124554c8608a86411b8e189c6ce88e508ee333a98fc115073a0d9a98ec8a52637209447352238c6e488a98cc47508ee005a98bc6e3146d4c566038eb39d662ff27f9cff30bc94a06609928118194c4e2898042a62304749645309a6220da491592c925a64c2401f531188ee44ea987d1b70ef94c3608e846306d14c2e3f38c50a613144c3c0530788b20fa2982ca1911a14c0e47d8c4aa603286446452ffa5f2312a97ec013002e298297dc591039e0b4400a52f9988a4bde3ea8c32a5eb118c1a282ff072e11848ec8364a5cf145400a92e6a5e720ac41491d8a5e3207c41091d8a5df2fdc4808c4aa5db168c56688d0a5d71f745f54f438de6047423b80891d1e1dd47a186290b8e020a974c81d11d54b9e28985150026010a972c1a103cd29de00b8013002a29da971c8fd18754b861208aa11d9f20c476752df84822ac431452dd958223aa96dc79717214b660d380ec958320944118ac0a5af012c29a52d58fce30ea969c7370e6a00fa53cca7901da019c11152d18ef2090455352cf853e0272966c64d249a17da965c24108ea0d82964c831106647627a1cf430b8a18a2963c46f116223b2962c78706e62202961c5a91ca14b06160809ca2c720348b152bf9cd6239c41191d8a57b038c19b52bb8cae0bfc8cb81151f2e3a0c4c78344a5731a4433452b78842107c03652b3a5661a1295ac5bd1a824ace34081750a9e01b2518c5c90b9628c2958c639140d4abe45a841b1dad12263598488a55b4ab45b5837916cd4ab61c8837f177143a638a90e90e154aae450889f17a94aa646488c70d762b32953c7d718250a0e14e8282a54b077423b811103a14a8e1d28e3aa54309843e5529f95d21c646d55291843a1d5a93cc5bb252249e460c529b8fba3032948c5bb2522305c2e085bf14ee4a6c47d8c13253b21bc9478825104645fc00a529b8b764a4494ccc17252f23f45f35295809614ba949c27900294a462dd92791a263062947c86f2306239c0e786e308ce0052946c83311cd4a2e208840f00d94a263cf8aa6a50f233c942c41d083601b2941c53b19094a063f38c16a4ff3c34464841b0d79389619a8e25067549f6679833aa4f711641b052798b7621bc47788f7182e28a45f3527791ce23a41658591002549d640c881b002549ce4398c72a2fb036c8be5271a4de2e3c3c78c28a4df1e1c3ca8b909f2730c43ca8b9880b7016c7c94fe780b63f9a798c05b1e6106c602d81b0801b016c0064ad180b62b42566c05b15992b2602d8ac89583016c560508780b6421a55cc05b15712cd602d8b349a0f016c683494f80b6253a558c05b15612a7602d8a9c802b016c00a401380b6004a00bc05b002d3d0e02d8f428d7b016c35e4a7b80b629ea546c05b151928a602d8a28943b016c50e4a1980b62862357c05b0d5d333e02d8cce80db016c036526d8f46207c286877ea4d7016c5508013002e0054021877ea4d320748a787770a1a0d12933c05b0d561a9c0365265914a22a46135263833605fa930c05b159a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f94a13c7ad0f4a20f2a08c8b31f8a1f3443983e10d11502e1688c6901093bb645986810d0621cc1f087d0961319f44598b090e9a4ef481f8eed039e3c8400b80130f561ea400f940b118e46faa05c1cf002623ec80b4eed8cfa22cc584874d277a40fc03e87ab0f52502c77688c727dd3bb645985cb1dda004aa05c1c70106172c34253ef94ca298c9f0c8fb003d2c2633e88b3118e40fc33e8b09229622cc9d193e1207e19f4584914b27de120c23f90c927c94fbe81f867d1612452c45986d9274716f49d18684a7c340fc33e8b090b7a22cc16882c905863374634854f010a149c292917d0bee038406f806d044a0a949f090e8a4830b0c1688859276d2c2645984312766337458493ed0d023c842c890cb00d64902584c43111662c2400b868909ee21cc035924499bb0b447a292408cfb337445b88c70cfa1eac9f74f0394ca3c0c53053efa07e19f43a78cdd2822502c9f793e5116e32b4a1185c921e150969f29423916e32b4a048680a7df117c9f75411916e023416482c3278e39548478689010a0f5c0ba84eb282150860098589211f22dc2e5908e9d4722dc75153efa81611c49f786ed1cb246b447e91bea7df11c445b940b195a50249f791ad237e23f480b4cdd92c23372a0fd0b500d950766218bcb187633f45cc541b8c52188432090dc99bb19f43d58cdca83320ec8d554178f524eda9c7c79b276d337666e938f276f4c0c62893b718994e3e3d4867c99bb19f481f940b0e9a4e3c66e4b49977a2d245c55415a56e0cea9c7c5cb28121b649c78682a8272f7c5d882ed07955046152806ca7ab4f549b6d36d276a23fc5fb4a9b8fae311a011c0231535337636c88af19b950363eb8bf0a817022c72a93b2a7cf0bb41f983caa6d3023423c4cdd90f21a1434080c1281119f681f867d0b7a452c9b488b719ba05ec1eb88cf28121a049f3845b28154f9e33e85bd26d222dc81f8cdd02f6502434083d7119e0f7c8a5940d27ce120404284cb20c5503e40288daa7cf22dc23893ef27cd5036235940b8dae4f9e00b93e6a81339542648086a6d325849b4935aa7d74c4c312538b85fe0ce28f2d1e5173d4da69c5867d22964fac9b48482a803310c5e58bb3182e30ec5be880514b6388c46d53eba80219f48a5903f08c2502436b93eaa8133bf433e5407872e2bb2a02c623140e476408d8511008550069ad87ad2801500e5f588f3186550069c59238a7ff4e9c84b514b8116452a9d1d3a727453c9e4778f26a7f7310c4028c3aa6fb0b0c9be538b8cfa22bc66e81c7274e16f49d1467d8cfa4fec9c553fd844a0a929fdc8b7118d4e2e9c5935aa7f3004c00f53f3a69a29929c5d03f0cfa4e2c3d693f308624ecc9fad3f50dae4bf400991bf27ef23bc80b50f194ca43c453053f5916e10c465686810b923cec53253f3916e10c49d993ef27d531761188c8298ab31545e4836d17e5315662a8c5ca6fb21649ad467da07e4e2c33e88c726f94fc617f8c66a7832f6c5eb93898faa2f729bec43127664e24241847f27822c249f6937ca7831494218868910ee17242e5803f0082149c9e083648cfb22a433e538988624fbc5849388a7df1bb434093ed8b92172c0435389a7124fae00b801327cf3cec8df538d8fba28b233ec525271a149c33e870a9613005c0098b0909ed4e369c58431207e1a0c9f387ad27194fa636b8016a7cf22bc0e793e58dae005c00993e3a5fa43c48df53e189361c529eec73d119d4e2e9c588c727b94f7e9ef889d11322f6a9efcbe3114231129eed36926b54e7e478939ea6074c0c62788f1188d4e9e05a93a6a7b74e6c9ed88ff17c94f6e9cd85a911fe2f9a9eccf1d17c2228462153d785e616a48b653d3a14a31329e3c5c90b9602129e2c8892783127c38a538ba7164da616882c30a4a216288bc56d10b140fe9b4903f2296005488b88b7278a4f1c9e053c58e621d3c9e253c1a22e4da481f914b002a11c445b8cdd07ae233c22d93d30f5a4f029eacc51189223e45fa53d3a22e22dc81f8cdd07ae233c9b4914b002a11c422d9238a22f4da481f914b002a13cc88b53cda79a4c0e4779302a79b31449dbc8f51891452e0e781c71a821a0c4598e54a22f445c39d88b32779445e88b82c9059a022481f85bd0032149c9e693b70bee2224198822700ce452c07583a108f54f3e16b8beaa76f14949e793b6a7a3078c03653cd8b7a00649e693b190da4ec29e7c2d10a3a3ca29e6c5f7274e33729e5d35b27930b0c1688858a22f22bc88b93c78e764ef288bc8af011240fc2de801919ba4e9c9d1503fa6d240fc45b91170e621d3c9d793c5002a05e40e786831caa09f43e5879f0f5220f29e2c30d059a4f0e13b8204a75f11c42398014a22f40fc18688b726d2007427b843100d615b477a85270e16073c00a834504ee116c23893af0f5a445c9e0d37f1ebe4ed6478936ca75f073c00a847108b609dc1a2830d116e48e488bc349222e4e1e45b8873119e0f5c3445037988e40dc617536f94fa33f29b5d36f186d4d569b59386a07f007400c935510da21cc3a684f7086201a481f8680a6ab4da42928527276a1d3c9d78e5511664ef49aa8014a77f3c2444e8be0a77b0b448e653afa75e4ef40e78015068a0b24102887710e21a240cb8714a77b1a0c0b88015068a0b24102887710e21a029dad3690a4a1474293801d09ee) (ReplayFast.packedGroup 6 0x79412550159e4e3132125cdd111de2f846188ad316362d6c61d8c431732305c5be8805072618c44408a6d14e229ac5398a35196e34cc11c86131bc61d2c88d88db09f613f4125844f1f4240540a0545194fa236aa27c82120a551365f0844b1795512ea209366a88f4dfc793944397c231345e58c1716fa0bcc2258f351a1e32a29b9c21317651aa63548cd099bb149c2928cdca24b2094829c2df10b13cee37686ef1e753c6e45788e899bb1b64a20870a8cef0064111459388762faa20ec41d0ae219dc45b85932886172426484cb19ba449478d874f0f4e414ca1a9447002e1b5c9b95449a8921ffc3fd8c34a89330dc4028c3ea88f116ca1c841b27a951161d283369e3719dca218cdd0b2610742b887ad286a22dc78d935aa887164c898841d288315c434f84f6a2631d343a7904c8cfb0c0489845938cee10745aa867d0cee22dc2e48cdd224a132c264859320a64edaa1cc2c905860a92829c5c9116e51049b94593a0a61d3c33b88b70cfa172466e9125098e132420e85710d4a01b4a1c85c9116e1a2c1f083d7054a21442c950538cee19f48298cdd899613242e488b70fa24ef463483e10d16073c66e5053883a19dc5aa905326b5510623886ed002d50fe13a87d0a0a7414c33b8b550839414e33b867d0992132c2e488b720a64dce9b9868aa8233cd4a1e88ef180e504460b543d98123064a08d3db2765164e15293c9109a164c00b537387be4dca829c6770cfa149426588b7039e414c9de8c691032005a33ec41d0d3e19f2892c1cf22494e6643c830f061a2a627eecfdd181944c61868224a0871ba48218ccf11c9413e376882d1dcd410e37493989b470c04827467d883a33443d4867d2821348674987d10aa620f265ac1cb23b119f620e8cd10f5214943a785270cee1e0c33e85710d1a136436c86a308de117c65a89d1180e305c626862d1e964eca65ac45f08de0c047f18fe706760ec40a7871296ab1abc20d83408cfb1ba4a1e46778cfa1d343a7904d083a19dc33e88e38f52504233bccb50cfa1d343a7841d11c6413433b48e38cde238c7e24677996a22cc33e874f0e9a10742b8868d09b21e0ca1e86770d4a1a7c351806d0a4e14943d48b550b9619cc3e8827327dd2d5603688b3277a368c821903f11664ef46908b5510f1410e45993bd08ee410c690887922620c2c53b8a6f0c5a298a6d1cb51207e11e490d92b727ee0cd419e830501d92d56459831116aa368c00946778b9219da821c47708ca21e489883090616410c53b9019202e29bc1c793b28cef22cc00d85550ced50f6293851d273150ee5cd8bb520962dfaa1cc6d70df24f2400b543791ee23d45f854358d4a01b265accb5083a19f43a7874d209a1ea436c9410a867301c2d48c16a8630c0c1828a98a85f0e8c19a542d980a2f7c6208c1518722ec42d48e0d0e420bb484f542b91de30645da8b9b18120e249d95429834e06a419d44838116120a65ac41d0d3e32d2a10c2d111c932d633e874f0e9a10743c18527209a1474292879f0f5232d4a08c6a3276d4fde24f8712a72f0bfc9cb53db8c6618b45b74cb58d4632d29e5c8a127d14ece4ee8e0c996b41349cc86a527664f2c65a85cb01da486c9ed4cb5915e44949d3868b196a39529e5c46526bf4d7c4e8c9d1188e23fc5f953b3a7321a349d984390e264f6c24f81e509360cf49e593f7180e305c5e5940b9766470c5be53f791f6300c5bc939b1ada2eba9edd3d926be4f6c4e88bdf18822e5c61c8bc9188e4fa6179916ca797301460a8bc91762470c5bd53b388ca4f4c9c3c9d117ea2404624516587324e2a790c7d714b933762c880168cfb19f4459841d22ca19bc66e81cf0d3e15c466890cb1e42005a8b2c67d1166107434f9164a6fb47845f04d21916609cc00a873b1a414dae17f9406a56b00548be524187fe0fe45d0517da37e004c9a651658862334400d85c90ced452e459869c89070234241467d883a1a7c33e4f3ba37e005c00a80131e7544c6184830b010d19de33b868aa24b022c0e38e550d1519f620e86a30cf935362d48d4c8cfb107466885250cfa414e0e793cb27d12c269b58c288cfb1074218851d0a4a33442938b090b92006c33b868b0c4219f49ad8871003a006c3d19053107e022c23f84830e26486c24f9130a0a7164c00b903f83821c4a584cb091ddb1eb49ad4b09883a33442188525248219f600d86770b9222bc34581cf11c61bb49be80168cef06740e3817c883b19f44598b091dda1d3433b9053083610741ea806d0ad21f4233bc6771dda1d343a7904d282d19de776874d161219f481f88e328223a4c33b83dd15b940fe584847308be19f44598eed0e9a4ef43a7903f00fa32b40438a65209a1ea44e89016a09f3f8c19d4eed961219f44598eed0b7a4494467841b083a0f5c827806ca24b4ad4776914b161244948be9421207e13945168a6522ca4f9295ac6d9224945f677685bd161219f4459903f08b6502c293852522fa17dc06f90e8a24b3bb48a58b090cfa22cc81f807d195a35040428a2d010e0f5c46791bf224a29843f3801f0f5a4fda892d03f0cfa22cc5848cad00fa0214043914b1a820f5c46791bf256a09d42de8681224a1f04472512580fa3a4c40b91249ddb2c2433e88b3207e10c49d9908f1dda502ca0888e30b22005ca1493870fa20f544675429810e)) (q (ReplayFast.packedGroup 6 0x10420e946c9447010407588b728463ef48479031010a1b6446393e493fb03ac45b841d13fa3ba48b787a314460c3413e801502f20fba511c9fd14461ccc02080eb26a222dc5184a57808203ac45b8c77256528c618788789447107480549fd8f461e7c66e423d847a0052148c6d904df231c9db404181d622dc1d98349083a136443988770b7a172c13787a5199610c43d68eb51dea519c52b8041007e28b401989fd010e020c518801f14460da473b87e705213ad61378ccb0f5a337607588b726c5332e3d5826e8cf330dc4788c3c84df03ac45b88c70b7a19e421885cb01d6337487880eb0cf209bc66e85bd09ee01ac1a482270a4e10c42928ccb28163ad2827d37317313ad643b8873290e4f0a665c5bd0b96021404193f484df332c2de86790a3a10c429285cb10e603ac137940126b509be2de84310b9621cc45b935b1dea519c827826e999703ac45b88c70cf216f43d184310b964d7407546798a4e03ac45b84f1250e1ea42e593ef10ee03ac45b841d26ca1b5c36d867919960052343c27d07dd0d2607588b7083a0c0434383490ae217cc9338fe31d6a368a9cfc30110f10d26343939f0c96425c07080e9083a16f407588b728fa0d2418084ef0f5a5022a3ec30128bb1d3443c5453860210349c1539f8a4e4e7aa20cbeb284b1f745f7539f8d0e03ac45b8349083a4e7a9a8c01f26a229829cfc5bd0bee03a418088b70a4a13bc9cf8fe300da0f9c71e827504da09c40bc9424a8133f8c03683e704e24fca41bc6d927c91a1e07588b7083a1a1c2b88cd11fc61eac3d48e3d02f61a8c41b46878a4e03ac20e8687211e22dc1a4940928821eb49ae5441a81203ac20e8687211e22dc1a494410f464d729e1c01527863cac1608858a883502427b806b01d622dc1a48525083a4e7ca208301116e088c0fb83e7081a48e2a20c0eb083a1a1c45b8349211e502427b94410a4a4e7c87880690602514c87a840d03ca4d9c1f380ed0dae0cf42548859059620faa29d39f247143c677a90f0a88303ac20e8687281222dc1a4908f26bb4d749f9540b82f21b6c341540981d610743a794090f4e3bc445b834929224f529e1d3c3002950263d4940881030c0420690df0101502607588b706921074343908f106d500645b8ef5010e20f67e2946710794e7e36c870a906f1d3c18088b709e23f8c6d183e71c7a05d441b80ed04e2437c9c38a628d0f0c0445b856908623f8c3a783e71c7a368c0bd883704ea09c4a0440eba936514c075426f81064ad2075c6870f4a03aa0f4c24106c103ae34387ad0d0e50043259097293651042de945d083a1e0c29284ef29425274a3e90c903d24d9c38a86c10dae078c0f292b500da03ac16d8019048e4eec9df939f23d209bc16987f723b6502c61d8c3117322f2ca26871904260dbc46d807f1501502e47891e1185a30dc5ca8c13178e2de438c821306de112c654807f13715006a50868729361e943d685270a4a3344a2e84d9294a51f49b387150dae079467493bb11120daca008c0717965134a058c16a80347a489388f123c2300c6098b7907fe43f29cfd39f289a5002a52c6870f5a5272a51c8b326b5528634387ad28ba4f542938deaa93f1ffc3b5549da8ba4f52a4dc7ab0d0d52666148b9117da2ba45d550c584264314574549785fe0e6c9c5887903f62bb2a47cbed08762f0a343d48f0d461a1aa4acd471c1939ee1188e7aa92704448ec54918db23c6aa47c9610d0d523607f8f82a91722045388cb7291323bca0e4ffd97be31045cb8c39180a2f2460a82f319fa1c842d48ffca90f1b5c385414786c2051c1b454858c9a4182a41caa123b20d9aa40c33909460ceaa3fc0c7067551f62e186d5272102ee05d803e9fd73fac5f14fed9fda3022a3dc701096151ce8fe8e928d0f1a1c3d49472a00f22cc2a99006a8f309bca3bc2db054951d65da838517ed51cea2e93b683d31b6c0f45471915e1a1434486ed1ca951be1598c15180a18bc5bd42b3a7b62fe43188b6c84d70f3c1e582b304d551b636c944aa8d7205c475546991fe007a76fc19b1dbd2d265e98bbd17ce10ec5a4545d915e107476853c790ee3cac9e3545997e210ec5e35389a7122eea9e7d3cf171d3ca61798bc8952f46ac7948a96a74702cc01f538988762f92996d38917b54a4e5e0932d17891a1ea2986868d53034c0084687a8ba22cc35488730b7a172c66884f70a4a10c4034806b0a4e1f243e892450d0e1b6ca2c4687916605f494985910d0d1aa6354945d27464eda995d32b1781519e3e482cb0fa151861b9838b16cd4e8ea2088b30db21a0434285270a4a10c438681bd2745476e5d991db1751517e5e38baf06e60c826d0cc17180e2ecc6d08b7ca69b00549a6545d8d524d6aa25c8ed0d0249d62c58e548d53512c45992750d52231a9f1cbcf088a2eda93ad44128be49d429393d183be43d293ad45d28964f4440d9275103200549f153d1a8961494293945f28c213bc87a90b527a1519631280b31531518e39d92931d25518645984f7086201ac3e487cd0e76414c13f53358e764cd2a2fd23928bb512c40b88b3083a239a8f4ce5b23d1516e1b18361007e08ec8ec54598d0e05f40de870ca8af112c5dd545583924e9aa25d44b28a71aa44b0544b99ba13643c1944b0d82510436a85270a4a1e8c9c0824ba6fe4f7c91c871503a6) (ReplayFast.packedGroup 6 0x310c71a8c48a11f05ec65690ef1a99405e6a685298e2214a4387501587464af27e5c013202d3c6e1838fca9e23206c13d8e929d7f4ef475f4d4d8d4250d259cc641243524ee2a988191f89238e22d8f108a4f1a7c2fa4431927a268416c441d900a2d02148c20905de08ac49d417d874a2bb2020c51d0f4a0a4420e8f1b008103ae2e4801702f21a2a020c0410d46147407588b3271e4e82075c291008210c407585c909921a2c0ce801b02fa06f429285270e2510c684788e3008215c428e843121961e8c59c48e3a71e147602086a311c614743d694a31a9a423c020857111c613dc2e4801b0a4e149421882910d161a9480a4d4da11e01042b888e30a3a1eb48658431116e2ce63528b3900d9147628e88af008215c484788e309ee17241489391116e22cc438888f003a006c29385250d1a107426c8783222e1c4c352921b03be51bc07681211a9a501ca234d4d9a9a50b41b583631e95445e45792388a3b423c47180410ae213dc2e4801b0a4e149421882910d161a9480a841d008215c484788e309ee1724148851d0d4a01b4218868b219605e4a1f935b1dd2005c41288ea8a3b01042b8908f11c613dc2e482910d4a10c4345801b0a4e149428e901582fa06f4389451d808215c484788e30d4a01b421890cb287e4d6c28e80410ae2423c47190cb08620a44352806d287e149c292868d083a13643c192392516486c170946f095a0dac8188d4d072e504480a4d4d9ba2445c6028b97185e30545d882131a99445ea1591169d472fcc2028bb08a3b01042b8908f11c6432c21884f70522149c292851d1d46189c2e4868b21ba486c91c4f139e263faa8f5ce83290542ee3528705217601b28d4c2312739238e47184e72935238e148841d116e23a43d588e3008144c638384b0a22f301c9d98c16a1e32e241188bba9b4709d46404c5b9b460c0414d8c5a9dd3208c4754a318e421da241ec043007e189a41ac2250def0b8494582a485230a443d2841d292201042b88291211e1eb420e883521961bdc27b4835a2620a4237bc01d0cde19c435186f70d4a1b5c37d8fbd27aa01b441e883514613ad665c8e7a9d534a2c1f54b39a87e4d6a518c2db19d212c4123829d05a50a4602086a3052119b6412921285231a1c36a86d9008215c4352806d0df63ba47de86db211e3ad4265801d003619c4336868d083a13643c182dd21e20a4491c8ea909664adc1f8836b16720e74a378a3120610a460208ee90d4a1b6c14850f189ce3ba2847c69f00813ad677484cb008219bc75a8fbca06350f46274ee9808203ac5aa85710d3e13dc3d4868680832584020424b8c961c3a020c24b008213242658ee909ce4d6a7fec3a506693ef636b86db002d3cee6018c13178e38245bc4f2787ce0afc2564f1185be12c2774c8b304ed092e3d6824a9d6b22cca33424b84964d9a518d0150e7b23bc4408be1176630c482791a88497010426485c9003628c412588a90d1240c49ee424b94621b04020801b083a13643c186870e7a223c43888af116648e436b86d50db6005c16f84e70a4e149427287a321ea21640f291b71e0a0da49bf824b1ff91cf63438a31008213242e4801b083a1a248188f110e7a1b640cb8ea92471164e2c98bd69d531b5c25882df002d28c645b88c71461392666e8c4f188e23e45f94cdda86e4bba52bcba304262e22518c041099222dc2e4868902ea40c4148ccdd0db20074271868727ca48e416f8291116e1074036928b14ae28c266ec6d9003a1d3c275806d146348e49f2928b1461328e07f915298b73f8c1f34a578cfa0f9a518c26d28ed288e5d48837a3d62eca33dcc5b07b70de41be8b86852309b4165911700d909de2e49031200e09bea33801680834d9c20e949101d622dc020826f118e09dc7de908f05220c341ed945d26b50f6e3d6826e852329745328a6111e20f6c00f4277883a524420e80eb146209bc3d682910cf609dc8478f028cf71eac13743db8f4e4e321ecd1eb17510a4620e80eb14620a4466e841d01d628c41378041116e162451187a507b221e2148c41d01d628c413780410e9a1e7480383d915b909de45b867b194509be02080eb116e1074137827707b60a449598a57081e4d7a148c8b705211a1e36c93b687b722dc4688ed1276d09de137804101d622dc20e883707b64acc52b840f04ee48e21edc41d01d601041378837116e28c43438e49211e1a24818808507b61f34463881727c9392645b856908622b4494586d924711a1e20e80eb008209bc41b88b70e9a231c36c8687247215a49454837916e27f44688837195a298c53288ef04ee298241bc8b713fa39248479031010a20da724c8b713fa19ec1f483eb061e09ec3e280831bf64f9266ed08f27e5328e1f4830f27e528c645b8ef50cf610da511c875116e19ec65149fd861a3aa21ecc30f07b202147244687916e1a241ed87d0886f0c3434343498e764fca13bc81711d909be07588b7118e03ac45b804126ce3ef4818826f13fa10dc511830d14620ecc1a4841d0dae005413b83e72472006426c852721ea1294a2d937919973c9c9bf443784de03ac0208a2314620d2420e852519962624a388175061a22dc79d882504ee0f9c8929213086d332e0758041116e1074a254a318e9a28c45114c778b06164442c4a3181d601049ba426f81d622dc13780eb116e))) (q (q (ReplayFast.packedGroup 6 0x2e6c2d290770cfa07943828b7f00960e4c4408a71196e147429784f91c821d9233ecc090e2637c425a863d179a4d1c7f6917a80fb0bf46289017278601f417e8c51202e4f0c350867d1a9901f678788b7195a279c03e928b28ee298233ecf0f081e22dc13a8f110dee3d1433e83eca0ef18ac319938ea02f41f491c45d589b617544f282fb05f2241a7a2c8b30cea05ec99a8a6093cf22dc656807d14c209f44f34f25861a0fb217ed07d05f931fe17588990e32084c1b78cfd1f7228f2309c2c907d10bf69e182fd185e48e4626861318fe3c92773c2ed12d131fe2d286db0dae3f2c16f889190362162309d23927860bf46178613189a224461c87191e4a5004602941725164adca158bdf1762206440d82ed1dce3f2c60a81df0b5214a464389690d1a2dec5028d708c2748e49e182fd185e184c63f86db0dae3f2c34f8c4d0b4a192438a8f251a0b0b7c40d91fa98ff5004309c2fd189a4f0c61786131e49255605982191559184e17e8c05189a224491c93c3185e30e438c94170c261b5436b86db182a3f2c2d482df103647ec25a84b1246a2e5c1b5843908c22f7c5e482f312a924264dc834a8c270bf46028c4d112248e49e18c2f18721c64a0b942b109a206440d8ee71f9630540ef85a9096a12c4643836b0872512c2318b7b17be41dc5e442fd85fa3efc17e88ef0c2648e241ac64d2139184e61d869f16b62c6c5698783280216943248b990d821b5438a8c1703ca2df41c98631110229ac309851d09f219ba39ec21307120c7c7dc89b1135629b4655896924422202338cd051c8d19be37f81e525290bf633882fd0d824f0c4778783247230ec6188c070daa1b5c36d8719182e46fc31685a905be19bc9aa8c4327f62d042d284f909f62e647a2890907e231fc9ae883517660e2439e4835872e20d42594c7f8b5218b45ad8b1b15a64a2c206855d17660e244408a6d1a8e0d0c4f290e70fc231fc0084f4591de118422d935c921312c441ac6ff03ca012c28e852e8cdf48e417e86d711de1b6c8df82df180e1b5460b862d278619bca0b881b23f60b7c91a88ef0f0643d45cc865716fa510c1c9846109620fc495b873c8d53109446842fd85fa19c6454866f118d0bf647782fd11de48e433794170ce10bf662188ef05fa2f849df93c3186230ec38c8c0716b62b4c91c866f0f062e64294890903ca18ac31e8b7d182e0e4c2d4888114da29c453589e5196e08e417c82fb045e37f486a91028ce314a4a1581df1032206c8df42fd876623bc9e18c3118761c646038b5b163648e433787830cba2e642d285290e1607940ef862b0c7a2df460b83930b5222045368a7114d632dc11c822f28b6435463682fd282e19c480b42fd98761c64a2d8a490686351c2d48b5b16362b4c9aa8c4327f627946f98cfd0fbe417c35482fc8ce301ac5cc8c310e3209d4a31942d106919be35190bb0ce219bc9e188ef0f0648e460386d50dae1b6c3508d4d0df60b8460b91bf0c5a48d47a2935d08c212c425983f1256e0dac39e4f4590363d1291ad28b08b612c285dc6a321753ee651a83431f72279285dd34b0d1a23bc3c19239180e1a846a682e12176310c9ae89090c7a195c3828c1716fa16a46b68bb3256e37c285dc6a10b4a1a3447787832856206440d91bf03be321c3898b7d0c5618f4a218c1708c616a485d8d6d256e48d2a44c01901d94d2e35188ef26961e0c5cc9239180e310c350928b121218ac32b90bb16fa11641c9948a9213169461d8b990f06486c0258b7d072618cc4408a71196e14744848dfca6974f0c35188b724721694a0b86a51a9a507c13a881910361bdc8df867d02f211740ef934b03a1521e5e982ed1749508e9459422a82f168ca0b54638e7624ec00a881b28c551f60f284b4a8ef153c77a5201834e01b2847c30f211e48040094f1191661ce42aa893b1e2203aaa38c1a7067951b60208526a7eb22cca364d59916605ec187908f1ab20fbc375827b00253cf639d8f3c9dcf169436a863d27ea3b9c389881b03be3f2a63fc2f118fd51b677a89fd0a9e4a2aa2ec30f211d516e40784fd0ec9512e22d845d1f953b9e40c859b0a163b9a88bc7390aaa445a80cc0132031511e2d08572a87b2b34467543785420b8aa11c8b3284550d640d82df08b647ec258542387d20f9c0ba9422a82f0104a0b4b15872e0bfc285850725ea2c54a2d4ae18e722b82a16c783256e50ac3fb884d1032206c49091bf1796077c6f8422f845e204488d542b8b4a42d480bc06d03c6405aa11c27500d9505e2a786a10ae5463601d80390ed1279e39d830d13fa24ec78883ed038e0052293c5bd0c92149a4cbc29b23190bf64f3899705f950460f28c86a8171694a04c63d0e15150617589e485fb0bf400385410f7e1f84876540793e2137aa00c69f1df94fd62d2863d0daa42d46a6870aa7874f0c4549416a7df30dc6f98c3ea7cb4bd41b153dd871e0e445b153c3a25a505a9d0c10d007d4dd639187649a433a5c9ba823b1a41148631485210c454e3e90d8b7ea71b2f2ca268ca4a6eb07f474b537387fe0bb41e453659246442e392910aa6c70e241c98b64855b08bc156535d97322f8461d948917965134522837d046227047a353518d9e236a983cb8506fa2eda977ccb719054ace183930699831bb466052878b2e21625aacb55118d445e28384d6a197) (ReplayFast.packedGroup 6 0x23c46038b7d13c6305a9b8cc091832278c5bf46739826300c4f18b7884e721dc2e4867327e64f1c1399370a7f308448879099073e4f52887d10f04214d36a2487f9188905f6108934d02f94e462de869f0c9617d28cfc01527f105f610887ab02f9445e5ee8c3f0e4243ca23fc303233d05f684c847f222e05f49ad5117915e170c108847b8c8614841cdd1dd0c410b9e9d18aec82fb170c10886430c42141c28582fd0a424e44459839b1e1621e49289117048e4e8c3e087c702fa11ec16982e729370a7c150833a88ff08443c1847f17c230c438c949b115e23943fb8655173237ac6ca8bf517963ad675a8920a937426410894579a424f5223fd09908fe4d6a872c6551b2911fe84c88b308fe30b4872942ba8ae526a872d099185a23c4619447f9166426410887830caa11fc6ca88e50fee478438c88970fce43ca23fc2112132195469091e11e121c6423f942a9a4319546f5447f91660e6c6f5887305fe22cc6908cf521ca072c9de847ea92f23a4472882d28c543ce5ca8bc7291643caa2bc8e911ca119c234882d2443004c910542b8fce2e545e3948b17e226e473d53e1840e031c9c553d7870e43f29c7c97912ed0e6e1cd8f0b05fe525c43c8aad0e724e8a9a6c5bd0d3e192c02085f4a60f23cc5f551fb8036047a8a5d45717a142766008805181142663d6821180fa22bc89682109da320b4a5c49dd853e0a8c2584211a13227749af807d115e08447688f3329710846108807d105a50aa84cc9dd26b201f410889dd198222bc9af8f331da13d8e3168c029e67119c2349463002a004c00b93e0998322bc84149dd8422452c03e46e98c5a27748ac451d91fa2f92108c07d23f6147403e82111ec5147603e851d1ec6330437493d90f061ea46e88f3317b22e445ff8c0f17860df42d4862d24153cce84e88fd27b237447998bdb182242645e24f33a53637447998aab16662e145e89393260e2edc5e782310c5a50444408b6914da29c453580ff13ca32ec65b8c79047242c488382f526860d440dc91029e6737447999099a1324d34a0883db17ca18b4440534d9e6a51bc440509985e629b457e909913c942769ec8be1182e30ec62192bf17962e64390837d15fa2202660d09d11fa22bc88093a711d2330423b91ac9ec714749ec807d115e1e0c9af8f63271e440455e94c129864d3447d8c17180e2f2c9eb8b98a69b304c5e3934d18062e54316837d1101530e5ee88fb17c1530661f88fb18854deea528f10957b30dc47d8c3a8a3b31049bd93d2842322bc28e821110962af2a53c36f17614dee62687a926f54e3e45794a711c93d8e03e88af0a3a4e3c7b194a511d5494634092510d1552fe1799180a97b03fc1bd834ea3a70bb48e94daf81aa36baa5dc9c9079552e623384691f953f467e88c14a96f086c3ab54b597ca2e8468b8b6aa967162c2ac54b197e22f1c73d8b94a95f30d45f78bc51cf62e4a9b4c08b26d152b659691ad1b2e490a88bc521222e04648ec54ab8e322fb288bd117007e1482339c8730ce61f22a54d43908f1529e92991c51b395296045808910713d8e34f8f62a71f1a7c9c74eeb915e3baa929c8af0b1e494aa15c72d1f8b154c7e2534d982630fc5e3942b17294c6647482d1263141de47482d120ed3bae4168eeaa6334c6423b934ca94320b49ad549d985a526e47f8beaa9174e6c9988bc6a8c7119c23491bea69b004c9a6544b97c2301c60b8bcb0b520bcc4b45443980e305c6b88bb2a86322bc660534ba69630e2a16c82508ce23aa9d3c47511d124ee396893a957b1a7c6af8abd0e2206f49d3542b8e422bf2a0bc1c108f143c65e890f11e8e2eea9e1cb8b06fa2ef284ec8af21394d7640b935ca6e7225c9b9538f9a822af40e393a69ec73d8c6a0535d8e5a4ef43e582870ead4d2e73d8bc8a68f22bc23b847519823f2a999c8a11dcd4cc617989e4a52b0c1c94a4afd94d631e45388cb714da0df411882f315f94b561c48af0a57f301c3168c16a52b11bc95f925ea443005400b8a2c9e8b11bc47446e98dd23d121a3c769068e25a28fdc6a313113d1645785c31e8a148466088e9104a32d28bdc08b011a208c23c88eaa13b330484e50bb88ea239a84ec8e511d2209483bc477237d40c65c78beb1cf62f0280bc1e30e213d8e9d38abc84ef1ce42aa82769e8b22bc37488e49e2311a437788ea95c317245704ea5821e00fa6d7c0cd00c901f603e93c30f5d24be49789f0995b22747b14a618faa2f6a515c96111521ab4930463b8c8a18ec51584e5286128ae31d948526664e0a34dc05914561a6a4f3c3731b5d224613e82048e7b30dc96a8c288cfb067c0d083368bab18f42e1870b0a3e188217ecea528610a4e350859f0e1501f683e923905fa4f0c628807d0dae1b6c2d292fd05be2244787407da02e27cca00867d05fa01f45f18c511e12405c9e1865d181230cc61e8719189e2c7c56b8b5f0f062e6c29485a503ca1c2c83b8b7f0c7a0e4c60c8fed110229b45388a6b14e6351c4f28cb704721fb43f782f9052640c48ac84db01a21bdc49842938e32279417c82fb0fda1a6449889fb0baa241c3ee82928cfb0bf4604807d17c6314478493c3186630f438c8c4f0f0619f45da83ff05da1cf45cd46f79f6e4cc4483467da02e353417086a1256e0bf4604807d17c6314478493c3186630f438c8c4f0f06)) (q (ReplayFast.packedGroup 6 0x329e2d482ed07fe225c4b4886b13562704a518659296e23cc5f587a720a222345c38f13194e2ee2a5bcfef1865528e6b187a72279525e9ea85a905da525c5fa8c51113a25a44d58ae91731525e4cd9496a9432ba45cd5497a5fa23cc8d6499b8f5a16944cd4d6397d6358c5b9547997ca30244798c06a8e7247c52d546d93e630ea8e3c467238d2b161d4865b1589519e6b88b7ea8bb2dfc70a8bcca887119c98d53198026005c98c484584ae211488d5319802a29ba843c72d27793bae1a18d629cc70fcc1768d6315d22d8a728c7a71cc62212421c7ad2631148e2d984fb1ca102ae32e805f0f8230e45ef82ed0156210c38b87190e4230bc6209087116631341ff9443276e44045e4945d03ca3bac38787110a461d42a2ecc15180a16a45bd946f231e03fc1b889ab18f208e48a987630c213bae6a68eeb297227743a954438e3230bc3908717180a510c4d98d51282230545bd8f9920c9510e6178bdf0cba421c62683ff05da510c6024843a0fa1f040558c15180a30e4626945d27a64edc4598c4717be0bb42d48897129232dc8808bc91086211c4908b96a8bb02ac3e08c0517be0bb460a85a9112e25a4502945d117e35c2a2ed41116f5510ea088b7b20962e5a055d07d0155260632b81dd0e1d02ae3e08c3900be02ac3908c41247226049af534789e201b24c0c817119902ae3e08bdf182a30141768c4d112e16a4435899f138225a44d58bf307e630e432e923926be510c9a38bc918aa4d2c21d8e331bbe325c11a93730eba0a2c10b89811f9e259c0555347915e4d1c474544395d22e5aa15c0d50bc5423e45b908ea45711d491554278f5248ca92bc7a924ad4d3645b945c98bb1e3462e52b98b564ae28e5c841269912ae45691ca882f105c255534f923a29ec46351ab904e22b447287330dc6239c0e793bd2355370e1a6810502064d3a008cdc300213e4644f8f90a4b718f492d4afd8f1e2bf2847c17b211d475639091d4a80b1cb4a39466f8e0219ba218c09708613c9e22d8f26a76718b49d953f98b76501295ac017256948ae419922a82fb22b40be529591624a52799cf33270d08be3c4822e9d7f22d475f40eb916e03aa62dc06b18b5410e4579042a6871c849a152bb87324aea95cc89525713bee00e8efaa4d31e8c9344ddf85d6377a17ec87705f918ee2dd863aa7e322c47a2534d8eb64d329e3c8b5287d0a4639282908ebb225c3ae52a58dca4a92700c7371c01488e2dd9222a44b1cac91253bf8f0e22027dac6411f694c8636f9320a67723d499d51c9915a4722925c5bd249540961c4902489570bfc2554ab184822ac2789c3b31e254ee639894b693fb22d44fe4437916a10da62ac31318a94ed61cb93f0a683234c9da522d8dbe4d0279fc08d245936a63958da8964b06f479f461b8c362c923bdc4c90ef54dc640482372739398e4548341118e1abc15182a11cc6148c42e53198cb6221292ac321266626aa928d3331356358a8edccb919f946d65e591279cf62e626f7c5b51bdd443e10e8992a1fb13e48da50f78ae21d4284fc8f117b942764788c02a1334264604493b99c21cb449d87510caa169487b92d6a1333c248f48bff15662cec57d8ba31776452c600909d16da0ffc52d8371137226ec1a189c7193a2a0c86d8ce326e616cc46d81eb04ca1b343678c6ea0ef45b45cc4fd5840e38ca7c2c29f10b9381e7cc90fc9bf31cb47cc4deda8ce0a1c3e84ce18cb23e12660caf117290dde17983771bd9220e4798c3c8f831954339c05f110917563a483248a530bcc87f8e7a8a070a8c036447b90ba0b1441f4199816a0664076434985d221a4659833686231e2463f42d38ade217202fd07d00bd09ce5ca8bdd186e30b45d78bf11b0652c2108d09f0bc1017e02f8c3b213230dc10888af292223941689255115e20b48d88cf911fe2fb2108d09900be19e461d405f84221eac02f424786de0e1c5b3417d91ca20b483b415ba3b2004c0ad40bd91e22eba02fd46d0422017c45780bd0b8611ea05ec17d017a47a402f88af2132091c5f08c4918622e645e58bb306de08c48e0949717ea360c7094247a3d222bc8f08897048e30b45fe8b8f178230342d4916d285630aa123c8af0f061f9c38c8bdd112e381c87940bd80be22bc84c88e5017a528483b40bd915e3724660931880bf4264a5180bd26ce017a05ec0410179017e0be909904221e0c9ea93f90baa14a40f2805f17c230c46038b9918a2305c5e58bb301821c642d48231195a28f488d405f80be0466478905c80bf19545ca8c2d178e2ebc38c836f117e017a05ed099017a4d6a060cc490ffe314205ec68d02fa4264108910f06d6220c9fc93d50752353405e8273044a07ec0fc8df9266902f6108909902fa4f541d4888306d61e0c00c85cb048e02f443c871700be47e4281850b0a3e0464928801327ee1f043e382db05a5017e8f480c1173231445be944300be4e32060c04b23d2478418885990a5e13e406088f1176a0ffc9b840c198062e546168bc716f22ebc10980d319c102f62e591e9018202f434585030aa6449c188d1e923c219cc9dc4273a13209cc39c834884e742640be868d1a9a4f54108827310f23f5418851279862301c6288b7d182e510c38c93bf0b52427a339c8f1224e0ffc3394fd5a3d24cd47ea8553284e0224a3c91db023e0fc4281867326e2) (ReplayFast.packedGroup 6 0x423a443cba905d62f02441c77d0eee0b3c41d47c1a61e2a5a3b0c5091df510c63be91b70eed03ae2c585870eed015602a86d90f82524423988af11ca333c8948b550caa221444487ab0f5a02f42cc870b0e261a9402081e702a214ba05ec47308e24ebc00b917c815711cc23893af1ca2005c0099469237d015605586d50c7e1f0445b80bd00aa33a46ac94a2817b02ac36a87c116aa39949ea40ab90f603ac05587c1110602f436b83a513e6221c6c4843126f903aea6b80eb158a1eb4a4b86d721224412075d4d70ec21954075845d08b6222c95a86d70b3232069fb88888ec322dc3b0488b88b6117432a89f31b12320436b8fbd1115320622d845d27ee166400b888b802a004c78142938caa3384a3c40eba9ae364c84880eb26b504be4458b7c81d7535c6c9909101d60a4c36b92b504f604bc9fa8c80825f22dc0974293a9ae19546c99091269a0a4c945942313fa3932a6bc6551bba535a726ce4d27e5538e5dc88f9178d53862d48d8681d71b6c075412f861e04ba42dc59d0dae216c17084a11a9a1c42a6fc5a310a553768ae83eea46b0b0442a42db85b648d20afc3a903ca057aa1fc72d287d536e4d58e32a9b301ac4ea518f85d6463a445c88b16f1535e5aa93d481d703ac0bc934d086e020a075c089011603aaa6ac47111d1534e16f8854a9a3084c7dc4c858fba2b1e5638b0f169e3212a67cabf160e2d1c642508f808600fc3144d598c8622dc2e186210c46142c28390330b8620f49d18d5908b6423aa66cbb317960bac5d98bcb16fa532e1b88d16990332049f951b597c246d45fa46138c260fb2a64c85d10a60b1417154c5823a4762819c30d206552de5bb87dd16e5528e2e186210c46528c28594b6a97325f410b54b7a1ba479e34591e70d09132e29984cb2379528e2e186210c461334a41d0dd0d1551b615182269d7f0a8c75f54058f5a34629f6c55327da1a22893c8b7224d10f62d4843ca807087c3a945a18b4214c29c6c3011fc63f9c19b821f01c601b29bac75700821d4a70ecaa1002e476473b8f1b1c394c6e8778280a39f13ec9ba492f809224bc27051338f4e335a893c6ef21e711cc474509f807600dc01c910696ab22dc5aa4e5188e211cc8d64daf8d323812075c55501d5329e18391cf06d11cf66d7831e88631f0436d86d71ca227cc36c86c1194e4ad4218873ca13312d416184ae88630a9c4f983a521324a04995844b05e63a544a285a9213e121432a888d0f0610c284fcc3101821c648f944318b520bcc4788b1315962d4c6168b950e3208c44f290f3131a26e45098a3d101e47fc6c387690fde0414081893d0862440c494820b008e096284cc9f3277539461d28ce905fe4bd41b086ff2266520a653c7c10dae221a0afc65902bd02f644187c10db22ed44f98bb3017a220c3e086d7296d220e4418bcf0f821b6483e8ca717c5221e3d68886910742644418a2b0f821b649ea87c10dae1e9c443c6550b4a223402d8d9e910742644438bed110628ac61d4e0991f230da441c7c10db2220a443d09920fa1f0436c94050f821b644a288870e3239424a2c897113a3142443c7c10db24f5484f87c10db21b044a287ad110d25162d4931b128a2fd45e582f313ca26e489349458b5223cc5dc87ad128a2dac3178e08a6372fdc5e6930785e627944dc8e7b1735427e83e87c10db61b5c98c899b1d2942663e086d9176a426483e8bb2a13323cc5d04f3b93720d3a768c8e91da2239272cc8af1e7650c472c94b926353cee45788e9286252e2728d4031861388e5c38c5d17713826179938f1c2924ee23a931a82330b7c40d8854815702ac36c81191c122f645f187190e422f5c5ed8e2317c2394484f87a7127539465ed8e2317c22f8c4798bce9c4722cc8964e098db21b5c36d86c11ca227cc7118c3b07fe19e48d88c0f17fe1b0456282df16ea38245e1839f202611846e88d050965388e4f9886710be1c6484c8655296e4c1c3d58ce919c222341b58f3b289a03045cc88db1c464e3279dc3ff11e23cea983cc31214723c461650998e3242446194e51a0fa1b647288c3d17da23cc61d4e518db21b5c36d93d50e2e0c4c72890990f5a16944cd885d0ea6005414f8220a1331c649838c309ca3266c97e411981561b6408c8bff181e2f6461e85a905da22744b489ab1ca251b45ff8c0f0b522f6461e889d05da25a44d583ff0cf22b145ba904b172139461898bed11f223cc61b8c3b1ca2526208cc0ab0db21b5c08c8be3213227cc5f094b7213d42665f1907d179e329e4798be0823341f417680ab0db21b5c36d86c10626329c84c8119182e31442d4889d13ca2a0432a94b70182236c674944c82330c4c36d86d70db21b0465390990cba531444b82ed298e16a44a48cb710d6267c4b489ab146625dc4bc83ff0caa528c3c187ab121a463408c8b5318962e54616945b04261fbc3f6874b064a400c4988f7d0bba373c85183caa9473384a51888ca98f30644788c12a9470c4c1cf8f3b11e2528aa62cca7296f2b143d69496a9473fb46d5943aa92f19542d294798096367a84ccbf91812301c98c88f11806426460488f118061cfca3c509997fa404c3d3893b19c24262a3cc2df0f5a366c40d8eb2994f51e4653940598322f9c4798c16994f16a49ea9497194e2fd46288c31113a11046568a8111b61fdc9fd85a52809)))) (q (q (q (ReplayFast.packedGroup 6 0x17e02f815d188e50c4040415d80be0574620408180be3c7436c88af1f9602048f38d9c8103017c15980811cb22fca040c05f1e3a3f2c8938bdf0dde2f24179907d0156301460a85a91882020461c8c4d193a26e473d8b968567017c83e93d28103017c83e8c4d18821b6445788e5103a2a6a02fc6d9115e0204159805f24a6239202fc0810db20acca73805f06ee2744701885b1e2322eca604e0393a215fc1bb49d181021b6415994e700be380c42d89d1254e0dda701c9d1252e0dda4e8c0810db20acca73805f13a2380c42dc82310b623aa701c8af0db2274488080810566539c1bb88bb27b202ac47d8abd29862f1c390948b14da380c1be8b949c0702ac601862d2a15274615989d106ed0ace78e86d9115e0acc2e18d9d23ce222a159c3771e3a22bc1598a5d22fe15fe47e8bee856702ac78e86d92896410c701857f14ee303c5de8be70e424dec78887f727862e2c3c78921196e29c44409411056515fe04086d91c063c74a25904306ee02ac45788bb27b22394474857f107210e42d4911722fe490c8d88e7705e632744dc912906fa4062894cca92822291a88bc439230e46b45e78bb90e42070417989e51372445c64392aca22f32a46438b6a9c07512c70150438db222bc88086ef2359380e4578f1d0db20ddc472881d281a45fc00b8013002a462a2bfd31922fe2f92040cf1d0db222bc8938f450102170c6ce88e51116333c821858b0afe1904a414081a24e0ddc45d8f1d0db2020452e944b17de117c47588232981020636c88af22523c741bb944b01022746a1889d08103445c89380ab115e46c453b93191c3a005c0098015235a16a4316845f1c064c6c0ba8081165a00841b98c9d14da22043c7901881031034040829b07cd512e47e8376a8431f8c3f28934a22f449c36c88af29ce239400b8013002a20748c54a5d802e004c00a8a5ca0ef2e1c1c98b6a9d631ee41e44903980218b460843779e3a1b6445783770b86367447291e71116333c2c5904324a615fc345864108de43721bbd07d1886445c61d942127b20ddca1886d9115e2f840558c07182e16a4624935f22022f2c179907686ef41f4a108be127b23c7405591170db2310c61d8721180e305c2d492bf16362b4c5ad88d3237e06b43778bcb05e627944dc8a13147a512c420837717ea240c7888a850fee3ac43c78b9886ef0ddc5be94d583ba321aa25d37b26bd508683e8f1d224e46fca1886d9115e44a49af53a78b3a208c42951178db222bca7388e511d220747994f1d8db222bc78e8c4102ba541c623415da0fa057278ec8af0db21bb4a10805f2a121b6445786ed289622ec47d94d528423c7405593a7265e023479988eb0fee3bdc88b550b9dee2202a6acc37285a461aa25c8af0db21bb4a10805f28965354a84c82511d60b0c6cd54d5a0fa3122a25d421115e1b649d386ed265e02340558841120241f4a608bf5157a3ccc9ec8bcb257e1c843c588eb28960b14535888106d60dfc25981e516f9508645786d929a94cbea108d9c9cc31cac99746ef915e1bbc7305507904a2392a82cbe717de32a438d90feaa0725e430855018e561e6c3bb54f586020cda935c75909b217a28a8c11322a1479e2e188af0396071c8f3857e9117004c445473d9a8e0d0c39e85e09d630bcc75891cf1bde49ac4838237088e040c1a94803900653d2a7fc1fd048553f6118825ca73b310c624878b27393c8600b8f20a9f724d4498890f24d6040c15b54f997de1c84a7854f78e6e2bb214dc29b050153d611b911aa03f00ec01b901f15fd49ae49e8907020610ca90fc593178142b673a8c47243e30b273ace75215a2e5a913c72b244d31661bc8c5887eb0fd44995137a9e64884550832914ba49ac89b54f38f3a1cac2184f21802600547904107806e041a52ac90f14a953c65e793331741518638d9332a8030fc471940ab81561b64a00542386422e028f3d1e70d154ffe120914e9abf20743d1877e8a4f2cac8458b26815702ac2de88af0a4e1a7c36c86491abe3efc340854f26be1c3c0ef93ff08be380ca11521f8f2a2e528d7d1af17313956618901b1731372e6188da71875315e62a8c5717611a1ea30921f16c9149e05585bd115e372c343869f0c921a0438585991caa149a8f3c587099a479aa77cc430e3630c226bc50909ad53b65d78791175153ae0258530a9230afc143539188ce20bc47552e39bde2792291c7230a45461e9718bec9327086c4c94d3da1ba18a25aacc490f2230c2376c83311c902ae3278927015519ce1c08b62815752449c8867316aa34f48c388af0dda239441680aa8ddb1bb405546738c961b643394d3da7221b6469e5391a7221bb445785bd11ca162c34f8680a9d352645ec53918b7a22bc34f93910db2395434054e7915e1bb449f53938f5634928c3c69f0c961b64a4891871c7549ae3d0926a94f329e45764d8797a62f449c98bb71b0e2da2a72c75126b5535e5ee8f47178d49ae40e926aa94711c49465497946e4d6aa3cc2e310ad34c66988014a8d30a64140546790424fd69a68854a6fb16342c88776a6374c6c1f7534d858a0b043bc530f858e0b2c3bc517d98322ed45e68a5b16fd423e670865525ad3ef6604946718313c0e3d0913c9df7173402a4e518b16161c7004e4d88620d1466787789b130b4441d4d599d3601b2445c017002a) (ReplayFast.packedGroup 6 0x20f67df805482bf005400b801320c2007c70e92fd11f246b480c815f011e299a0afc0150026005c830801f107a46c43c68e1d25fa23c453288f9235a06c452e802b165a2a6453b803d067e33f4118836f02be291452389c11945387670e913ca257229450e4e1d907a46c400a8013002e418400f91d915421e0c9f08b2d004238748958e770f564064516823106de084c9e98a65114a21141a1875e908b263451e88449c3b017c5a28017002600549bd833f1c3a287c45191ad27c22cb454c8a770b6220f48d8909120324a7c516537b802a005c0099061003e46b447f8a6527c22cb479891ad1cee0db400a80170026418400f883d2362287c80c82d726f639ea9f0c0150026005c830801f1a4246b447f8a65226f22949a7483d907a44dc97e483d802a005c009804329e6418400f88f911e246b45328017002a004c5169061107a007a9ecc8a7269d4f4e45d80150026005c83093f2a53f0bb494f537b84620054009801720c2007c3c689bd1a4e095c1099091244120f60d8883ca26f005c00a8013008644da95acaa1065220f254cc63f153144ae1cf90f988ca0d9a54cc015002e004c02191d90c4e1b7c00b8013002a2a644379061003e4bf487c91ad11e2287453250f9802e004c00a92fd2256418600a80170026010c01e8a629c4f1e9c6924ce7921e508263fc06b29912c16175886b042226d426c87510eb221b410394011191298e32a8b0482b7056c1598013002a005c31585eb008600f4582415b908217ac0ad8017002a004c9c993f302b6344c53148af842622ba531c62b02b617ac7df8017002a004c44291d900861ff437a86b326ce36d241ec7d514b9056e2f5862b002a005c009803d14de20f453b862f148e298c0d7815a94c700540098017007a010c31585eb14de20f453b8b05003e18bc5238a6306d60ea41d083a7235a39dc596901905d60b5c63f87ab0f4a28b48d8821304621c6412b898d146a0d0c7134c7f8bd6005400b8013007a010c315909123792c163d690f8907b17ac00b862b002600544448885107a298c8ec8aa1245a1eb467387ab003e46c451692b5203223e48d68deb073e06c45968e7718fe29722f5c62b002e00540098fcb0bd6007c582883d11ea48b2582cfcb002a004c00b85eb003e2c144378a770c5a41845374f018b3e3c02830c017002a004c47d8cc314c92c1600a8013002e17ac00f8fcb0c5623d447d890125fa29948d68a9914ee18b43188a6f148e122435981e514324cfc2fa4a8f8d6617da2f5cfcb0c56005400b8013008600f454785eb14de18b453b883d0f52289c9168cd11532005c00a801310de23bc58245eb8c564f4c5478fcb00fa18ac00a80170026010c01e85eb144f169429745eb8c56005400b80130bd6291c3188a7724f22a622f5d1b10c56005c00a8013007a47647868a270b7617ac0ab81e5235a3bf437a88fd26f53c363158015002e004c01e91d90d6617cc8df815703ca325647e91ac944f13643158017002a004c8308b2d144e1ea42928a2d20320e24109901b147226d49b387150dea079401091ad295a0c7c2028f0d14c9289e00a80170026010c8ec8a26951f18ac00a80170026010c01e90f894c718ac00a80170026010c01e878314c646c464a8fcb0f164f62531c7830c56005400b8013151e22145314a8f80262a8400a91d9002e010c3158783151e29dc01e93d30c5a14cc00f8a6f0f2213cc9104a8f951e1df29ecd0f905654f4e00a80170026010c01e85a50f4614d29e1c083010e021447b88fd25fa4dee4c48a64a69b19243599008a63716cc39389e49c9f31d40bf80691c9d33660e681210c363362691c63d1a454c665d988fb175d4bc60d486be87d715b42b8871087cb0fac43883e49d5b1ac47564e139c262f841798bcaa55b187c0e6843099434df421881cd0c49145e17f83030a2e4c4c650524fa49e1df2953c04b0a6d4a5e6c58ff902264bc2929c86907160c82921cbcf11fa4d3c5f04f419b3e022c7a091e78e161c4c7f6c1a303cd33962c785348a034dc40828dc322063392020c1a90e721d5c3a985710992010403686bf053a14027f5cb4300be2d7a6c8c8ad1b2129e613283c887eb0fdc1fa40b395da02cc53c4d69915635a274ecfed00be357674e8d5d17f13c4e7f58f1327c5474660d8c250fba307a590cb211815467e2d194c89d3b357474e51478a12451a8cdcf131e8d462e9a68cbea28f1cac8a39500a28b1b7c3855129a1de47441f44ca1839a18823f4c7e91941449e10f806ca0bb1eac82e505ba28a416a88bc72913c9410e27785fc9e3b4f842f2455981d61562757ceaf00d93b4628484e70a61396624d83369c07306c3f38c209907311c61c8c83188137b6282852e80fb017c03e4d5d8b5616a46054cc78b3e14bc668870c961b006c0934a9b87160bc48cd49d1840e37b438b874a921316142c88712915f0dd41188cc71241216e2d58c268db31adc566469d8e5a1d5c10f821d248a15ac036437780be41f49db40ab97ce18b45f2405f80be22bc36c80ab00aa46ac83e8d5d26b619541e0405f86ee22bc36c805f1da2216a1bbc05f0db222bc84188af0db2017c1bb89090d3a1b649c888af22fe0aca484c05f115e1b6442dd07d0d3a4d7a377cb0d10a90dde45786d920fa210479988e88567005c8cf415d84ea3a62040cc9d1211)) (q (ReplayFast.packedGroup 6 0x2f942d5888101564a5c36f8bed1b8e327411880f51e753b365c387830f1e28545f64e778b4a195c438886f01ce521496685f92936217442c878311ba208c4128881190e07747864e6381ea35d270ec86f17ee33747338d6317ca16ac5c3886f1ac62ee47988bcf05e6229c5f7886d111e39dc6518e1d17da29b43d189e51bce1c6c7314e77970e21b43c187951bce398ea018bea9c3b0f6c5dc886f10da328c4408bed252e02aa6f3c5a529910f6e1ed8bb89ac7039c3268a8e9abf03d46e34ca399fa32e452a4b4597ea2f945f98be7015638343488b452471325644e88a317ee2d1602f8be880431bcc3788020965b00dc01c915315dd2a860b4826a953345fc8e38a7780261b8c8414a6f84261acc54785f5018e1364863441d8d8a1072533c72d114e48ca532c571129d28b645688e693ab11dc00946079d3a25a44d5860717ce27545c3460786260fcc18f86071cc6295a50fcbe920ce2e324eac31317d62f9410985a90fd736aca5a47c1974223e45d746079ac62ff226ac7cd0f96216426a859d0aad0ace7ab8a7b114e232414e86a3102e3bcc0adc8a713121f2c3e686b70e72155a00fd36911ce16444744017811a120200ac6df265d004e0098015002e057c7e5815b003e00ac48091ac80570acc9108015002e004c0218a65007a4bf4452802123621cac01588c711922864212857113a9010e01091b1002e00f497e8013002a010c0ad8ca3003d0ace01e92fd002a004c00b815b003e010c01092b52361056e01e92fd002a005c0098043004246c45508d5e807b00848d8901902be3f2c0ad8015002e004c021803d11a623d447788f7056629948d6802b165a0e243e08a5d0c0e28b43ca82130e3622045368a350e96136424847c182be3f2c47a82b3004246c400a80170026010c3998815152d181e01091b10e56005400b801300861f043cd941888170c8c18f818f052e102a010c15f1f96060c8d6802111ee4bf20c1c183002a005c0098a99036229920c1c017002600543038a1f02be3f2c80c878f02b62a64532802b165a0e244408a71196e008497e91d91542297467e818314cd181e0af8fcb20321e3c0ad8013002e005454c8a6500562cb41c4888114d631e46998a71196e29b401092fd23b22a8444e8a5505da299c64a8a5d0e4237f4656860708720da43f589f314de16ac5a246078b4e008497e880511b6181c360888b14ed325655c8b3514de28b438c94d09533008454c92fc94ab0df411891a293b7219c17782f1121e3e8449188110ecd060e22c8f1b06d1008680c815f1f961e3c0ad91d9002e0054009805f168a00cc4408a6d004216c42d58a771aea29ba019d01902be3f2c8ec8017002a2a84009838f006500860af8fcb002e005400990190f1e056c8ec8aa11c3a46fc0108a71110223f4019cecd2359008600b80150026057c7e58183145a1c6402f8b451c3a46fc44a89e500422cb451a88d32032276c01991d91a4e32dc64a87dd20361f9c52e88ad14aa299c6de906094ab1c643c7837d0462248417b82f500c6356c2bd84b914aa204a64ac017002a004c0c18a2d0e32017c5a28e1d237e22544f28021165a351c0ad82071bce29bc64a82f3143e22c48308017002600541798a1f00422cb4174805f1e42103493e4c9582be3f2c8ec8017002a004c5338dbd1929379e3488de69c3b22941a18017002a004c0c18a2d02be3f2c80c8e1d165a0e2401082130ebd387600b8015002600ac452906094bf227c52f4a9186fa29ac63c82311e8e111c22482f30472347c9b28afc948f29ac63c823106fa29c465b878f0ece219c1a7834b036e1c8c3b5905f1a4e03fc0819103120e41e41564183a032057c7e5878f23b2005c00a8aa100264dec8d68ecd148e060c70e8a64830740640af8fcb0f1e4dec8d680131542005400b91d91d9a291c87c8e7702b622045388cb700be2a444338f211242060c3fb8e4f88be37ea548d15f165a017c5a291d900262a8400a801702be3f2c80c878f26f646b47668a471aea29dc2d888fb0566056c4408a6d1c9e327452e88ad102e2a428afc15b00be2d140af8fcb20321e3c9bd91ad00262a8400a801723b23b344408a471aea29dc2d888fb05662254536802113ca1c5c50650f982be3f2c80c878f02b6004c5508015002e4764766888114da017c5a288d31b7a11945968369004221c43f5910111ce46fc91688fb14ee0acc2d88817193a2972766c36b06fa43e45334a4782be3f2c00a8017002629bc9e191bf11f60acc02f8b450d2222542d590190f1e4dec8d6815b23b222045368a711a8e273c65b85e109b2291c5968dbd1cee393c4338f21124205840c187f72172117c7664e4fa03247646de8e770462057c7e5878f02b622045358c7914da017c5a28895002e004c64e89e50696297438b8439115a205c3ab87cb1c9e0a1a523c015002e004c537805f168a056c6a38951018e1a442d5901902be3f2c3c7803d23b235b48af8a46a78740640af8fcb0f1e4dec89591aca6f7017c5a2901902be3f2c0ad8017002a004c242838f11fa299445293c31e6241843468a7b0d6634ec50f8b2d14de0a8c4518021110216ac5368fe19a8e3f844f25061a35a057c7e58017002a004c47e934f14c93c8600b8015002600841798b2d1b02287a70ec8a51451328e55083291e412a660af88ef1f95) (ReplayFast.packedGroup 6 0x20c10e9020865351bc28b88730b8a171c04184f70c5651bc83c85170862171443790850f460ca44158cdc91db2de43198c02905733ac9db43298c5641e4a37851710e617142e38083210a1e8c43786df1a4620ac19487812592072c467c12d26b520ae11f876f023e072c47644318b8e17140418873086213de3cf895c88631714842886f0f46012c62384311a4617146778c4d19d613dc297859f24c113de27b8cd1198e233c0df92e48863171c2e288730dba1b84009843121062a5c3d18c2f10563f0228bd46f20f218ac3128621039a420c36e86df218e004c969811f0a2e395c81787a3105636240f4839719ba40da863c04b0c5641e4a3786210c4a073400d90c702360c1400c908321f230bc867935711a20b9c21183b0a1f3012c315907928de188431281cd0036431c84193b719ba108c46890cf99a21be429750c7a1061e8c842c04b2379420e395879f1caf4df421845178a2e395a83cc50f28dd419e98985150026103422e81771c79418622e83e6a0331174009500996fe0dfc5e64e5790ee0c0c9f545cb8b96172404147fb86fe2de2043c1cf1cad02163fd8c468107020c043808500253fb688980129f3f4a2c22e84b08c8f0ea43234f779042207c0094f218b4a1c42564cac90c513c363628c249cef408c9a88c6c9ccf28642574e4b8a1a3c7a6bec733219d1e4e61887931731342e14c809c968b18c47254afd97a60bcc5de4ac190de475a534c3991f2d28fe43785f50bee13bc074806c90fb1924804450194be29b21edc81d1ff1043e36f88ea81470f6c5dc886d111e2bf45d082eb01462fdc66e8e671e62229c4548bcf1e262fbc5f4810f17d61c6c2808be70b621b144f289b91502466c46d82290fee20144e28bec8a03028c73388a717de043c5f5871b11522fa457e8ba117720bac1ed888f0a020d0c53489e48a0328fc05186411cce229c5f78cdd1e623c4c5e78bf707b62ee4437886d111e26e45408f8301ea188c36088db100a4a5c5f6410f8146399c4538bef19ba3cc47898bcf17ee28fc57e8ba117720bac1ed886f0a022f9c320887d1372043c6be8f8290fb22a45f488a717de0d0c43e8bed14be29a62d58be50d663ddc840487d90de21b494b450191522fa44538bef17ee2ee4175888f166e2bdc55785b10d8a043c1a189cf1f4a297c4f28bed0e523f0c103831f07e20fec468868d0cc6199429d8f70821f2fdc5dc888f13722a048cd88db04521fdc402922717d9028e51f8afd17422ee41ed887b166e2bdc557805f114a22c44568be917ea4d7c5e78bef2482043c5f385b101461b94371850117da53e450289ab19c6081ca128beb1f3e136443d84f316891406975886d00261e6ca3340a380be2fa45578af7166e2ee41ed8afd174228fc4528bf510f64d7c4588bcf115a2fbc920810f17ce16c4436917b1a1623ac21c80a317da140438d8beb0f3653547264501915a2fbc4588bcf114a2fd4175888f266627944d589b91e8e08a49138b8715e22faa051c88f17722bf45d082eb147e21ec452935f115a2fbc5578af7166e0f6c02f8be917ea22c45e79241021e2f9c8bd8d0b11d610e456085b110e221bc436872114be53e4040886b1372284c51e89ab045202644cf89e719c60c843ae83c90146041410380c702c2098410280c514d212dc638850110fa347a560c87b114a4d7c458917b147e2b04685c82519cf53540094ac181ea017c5f48aaf15ee2cdc5dc83db15fa2e8451f88a517ea21ec9af88b1179e22b45f79241021e2f9c2d882eb111e23ac21c91e313ce0b344dc8c9d13ca2fb438d922717d5043e175886f111e190436f862301ea043c0898ac111d610e44f389b90686271c7d28ce30eba0f240b4816503d6339a51fca3f11622f3c43d88a526be2fd402f8be9115a2dac57e8ba107b62ee4436888f1a1645345f286491d9a39dc5068bea9d9b16947664d0b8b4a2dac31586311d9a2f9a51fcb6b15fa2e845dc8bf719ba399c79888a91e262fa47868be7147e18ac3198be50d6642042d2908521d128fe5dc8afd17422dac5fb8e6719ba3cc478988a917d23c345f388a717de2f3c1ed886f111e3c847c180f50c7a188c31286c109f2143c5f6880511b62a0c51f8d0b1bf93e8674388d09e43270453a88811a17169431e8b870f061e3c0258d0b17d93c3631880ff1f42296a57ec3db177221ec57e8b6b170e0ec47868bf719ba399c83e8f3117d22f3c78982f31e422f9c3188fcb81fe32a47d0c91f22293c862d2886f0c7a3c8479d86e10e2606fc3114f3b80261b748f34f21914e2fbc7988bcf01123c8438a8a7b05ba216442e88210f06328c5f64f2190e219f40f34f1b9fda1c2a786c87b15fa2dac452935f0b4a3c3431e8ecd8dbe3b348a2871301123fb2786c5a5115a22c45e783db177221b44478e7717d61ea4a0194c89cef017c5f48be70b6218c41798bef0e3639dc127843913ca1b044758a6d103a4efc5f64ecd8b4a22c4437863d0dbe45ec3118713037e004a73bcbe70b62541270ec1f504852bf657e8e671c3a41f45f44afd90f622949af85a5115a2fbc4588bcf114a2fd402f8be907b62ee44478b871d9a39dc57e8bed142b1e8c50a4afd94d631e453682f300be2fa43908c9d15fa08c42d58be7069e398c5f24e778cae2ee44588bcf05e622945fa88ad17de0f6c437886d1cee))) (q (q (ReplayFast.packedGroup 6 0x3b45d782ed298622c46fd82cf24f903b6174950506c20d8c62395072a12108425981e503be2de49708b95186e0e4c3c78cd911d60b3c0764cd981ea311c36086ff0df61b7c66c8c1328de300c4ad90b081db4b848d88013048a23ac2c780191a8603b475e8120aa13541c20f92c106c1541e1b084ad05824b3c19a550588ca117c5e382f317b9540e3ca9210a9f30c8c2f28ad91195080643a836504022ab2923c2c3259d2a561808a94a333194c4424fef81ea454a7eccc49112a491c02f8c209eeb039c8b24e3f85d61c641b787891f5922be43588c11c7d01e666d8078891b16ac601407997e2196c5ca8f7523322f1ca8194f91fde30b47ec8c370f121c6421c848d00f237ec5d787f7115d53e6a7c8b951fb230dc8cc8bc704622fc40d78baf080a325c4dc83431c66084c7f78c2caa074db4a7c51999eea53e41d0936d20a322c48cc846f11d237ec37286e3236d31f63328663030e12ec63e4f75972a2f74a818c4b2a0a414461694f9112e2fc432d8fd9186e01e47ba9321175e4e6c94f55058cb63f6403c8fef04e5540e9a094f998923f640d784191fde3cc41394ad191562b441dd54db85d6084c4b494daa9e7117c2574e4d839e39326a5cd4b1ae1417682e8c4aa9d33ddc3bf493f927e017c9aa8fbf1df524fea748f148ddb23a449f86ed292311cc0094f159e2a524462154e99e6248d2a73c2d704621e341b6888f10c6084c66482570fee262c4738c7908723292a6acb8122da2eb2a68cf3123d1532e5d082eb29950b361668248a9972e1c8b68beea95b364c5ee526387de498c1f34f1b9212161478d4673a95a2dac3398b64a95b52b41c38383170d52b65d0838d1701524644f8c24a51f20b44178012a3c74eb428a8e00a283171c7e9886f22fe367431f86df251e45048f1548b98062e246008bff22da2eea941c53d25054d5e45293568cef19dc0764f0586c60d847828019048952163828e66a907231ca33c6b7143105360a68366a897004c088846300b950c621d9078a84b18fc67441f3845607caa11cc1d0b562ffaa0ccc1b0b562ff2a07cb8d0b562e22a06cbbd0b622efa8a5d14b1811500669b8858a7e7374491a89e489ab0a7415084d48ebf0d0c453875ea7d72ed46198be317ee2e6c61e8f5d253d4f8e6068bd3174a2f9c5c5929f181d4f865fe8bd117122ffc5d1929f17c949fe455927e9ed34ccc7b453d38116022441f53579de6322449d89d4a63b2e141768b80a5db26ac72340c5818a020a644d31d236232227fdcffb17514b6647381cf146d181e5d48bd705da181a955c4690961080e0ce892507d2080c140411797c60bb45da403f822e00fa91ad2ab17b6228c60f485b90b63022861c44b281d3ebe8618c1a95cb47a4a748ae5194a508a572cb9d17822b945c14a6594ca231a74dc2cf2469323e7d78b9298cf1ea474d4955a6ae4f745c3810d1e6a0dac6478b9b11de23d45cc8b9525da0bfc211833518ce37c425681df25ea16746f48cc510b229ec96c8f7712a9323e9ab93dd170e3cd4086836b08ca4f0c5ca88fb1732108c64784aca7870bfc2328361278646c447592e9104646dc12281df03ea12cc9cb9191109e1ac438853c3a85a4cbc9bdc70122494d9649d927ca6af04349ab8b8711ee23f45cd913717314d5e0869357173623bc47a8b9925fa2e529abc10d06d64d445ca88fb19da2e629a8c1e5267b4cdc8d88c86a66f0b7c23384b2a41b2e4c3ee8b8e9ccf483453d410d97020e2c5b18f4d03ca3d2c1b5810d173623bc47a8b99172a4cbc99b80130b3a399c9068a7b267a1c42906c42524194cf62ce8591216a29ec96ec8d1093231da733c36b1e963d345c0838b16c604345cd88f5172a079499788ef17324cdc0098e670d6e4b74463533783ca118c73386b7118e21c4741532f85be4cf296ec36b1e9a2e041c58b6303ca23bc5cc88f5172a4b742ce92d2a5bb23149068a7a821b079423284b3191e2e6447d8b9505be49f44388e8306c6004c08686e325b949f6880917f24f9323e23288a5191e45fc47386e326270b1400952fd83ca0e8c21184b525db0b84975ca7b1bd14b4e0f286570e29493e9278776939b0f444e68668a56b1e7c44141d78252075a93ec6e300253e0e07f837b1c2a247c7c14e618a263982930c29f05c5490665c8ca4a443500c529430586060c140414a5394f64bb4a6447f594f6262234eca530fe900366b488a71eae0eec00681a90d39037606e8082a3631b8c8d8521583320cda8f1cccf0c4d47663968f88a3af12bc25a82c301394136453872d0776231c0d4806d054641328d8c6e5002527364bd89cc861f0c3c04151ad8b1a0734009515faa0625da87cc85310aa16743bd94910f9934de40c881b002520ee00c8dff1a6e163c41d50cf8c9218f474e40178116005a863c6431fa6188a842c30107d941e617990ff1e8d40de437887320431f2c2c587d09fa7171c2e28082875b22d423583ac9f831f9c60d4b05a84e1c5c5824fa388e611c400946f38de6004a06fc0df01053c9617594ca92bf18bc4af8fd29b1322d413e8f2499df3a4c91787cc998f1c8c7d1418388d2119c0c14ca190de485224dc49b25c92a5e99b8c4c92bb2de43188c1290571cd4289851799421882218c79f0e560ca4315843109ee1d4c3a8821f09ea01b227bc0e90d6a17da218c5c10b7e) (ReplayFast.packedGroup 6 0x54a488841fb88c2118c009845908ca376c67482ff03f5165ea93932706d64d6c5cc8b7d070e0e341c98bb317ea4e0417f8ddb1b2a3a2423292f508c611640fdd52903f637d44a09397232212642cb85ef0be24e942b941fb85fe088c7ad81fb19ea048431c861700aa22e443c55299bb60bfc035939704322ab486480b29d132df45cc838d17ea4d6c1c38bb306d654a420f8e88aa53549c9938b9916fa0e4c9c0838717664d6c1c68bf506d6376c8885527aa4e2e641bd8b7caa4f48341bd94b6a22343248888f5b2321549695b84af095a078ca91c2e100d954868d888eaaa3f0bcc1be9502aa3b1e8c8894e4f903a393a74dc81d0f363f0c9138e9b1c39546ea8d81c51e85546e05d81c5024554660ef92aaa8e7486c89291b0a8cb15942f453dfa3760d829e0c39d28f94e1e8088a7aa68b40449265123a2b2178480091228db3173436c532d873e2232678c64b19e14ac60e58120a4b33c2c041523783c6477a8f2c50f0b861b5431051e1994a219c49046d9a1221b628eeca77248d3d26397808294c31b7c6ba91dd25611b6689f91e117c21b6466188a727811b665308bb7011e1b6492c4a61a65a015436c8be31e922f645ea8b6917c62f445eb9237179e47945ee91e117c206c453051e5867e16ac5eb8719280a2e7c8f4896913564794792533b940a178a996c6d917c6336c92146d98db22f8489f91e08db32f645eb8bd100aa2f542d588a50e32322c58281b1264a0eec5e78bb707e22e14a6d8b9f0db23d5a92ccbe3248748dc5e7523590ce1d8c1a7512d841a21848734b05a2562c1278dc1e5073a12ca664d21b24b12c166648bdf179e2f6c8968bd31e36017c5ea85b117be2f3c4528c8b269e4d5c2d28b9f176e31548f48b05236220946c38bd70e362e14a8194db0c5a0fc42448bd09b0f1ea44294b05914a4d3c5cf935723d22edc2d2805f17aa16c464588031ac22f445ec862d14be29b46c38881277e195c3c18bd70e161a34582512d914a1b7c09680150c7a44b49ab903f8b4a40fc23c512d99924e1c5ef4cc9999242445eb4cc9a27e4cb2645ccc91916413699d923499932f844a2805f1621322e44781b1179e44b45f184d5264a322c5ee8bb7173e4d145ef88c72356490c35b8bd90fee41345eb8cc917094d16447912d17c606c426a9386a25b223c8968f48a487017c5888be102b70eec02f87f5053a4c5c0ad44d580be205c7ab8a7b0d6e13541dd4e5988ca11a431a871309ee4fdc90d84871cb139be37081131a45361e6c38d1317a1361e452848524864d5c8f48b9f16d2034c31985cf26ae2edc64484391cde1b0436f8bd328e6361a737c05f17aa16ac6b08a3717b2205c91a8bdb0e4225dc6a88e6f0bc54cee02f93de90c3218443288691f714c9653b84ab25bf46c44745237890a48dc47c913f17b94b2696488ea89af21bc43684e709ad29e6179890f1216248c9a28a78a3a721bc436850f0c7a145a8cdc6b1249a1bec16d51478c823e9a82dc8a511cd31f607888788ce7009463e46078ce6181a422c8a123a50016002905a8f0b1e14422510b90ce442a20ec7210839430e00e91469b2322648614ac99fa62b22651c33f23350b9e18282e694d31e3c651482b9fa651922e2c5c51055200e3598efc8b831e1440143ad860e0eb22dfc2ff14d10c2e4138d9082ff017c99d40f18b7e05fa070c30901e1020e070808282e705cc041417782ee020a08dc11b0105036e06d808281b30364041417b82f6020a05bc0b70105030e0618082817302e4041417f8b82020a05ac0b5010503c61858082817f02fc04140a18142020a00dc01b01e1048e00d817e81df006c0914019803203ba7a1c01902fd047e00c811e8243006409041278032049a2e3c6df05fe171c7a18363023a46dc4755143871a450a7a1c4770689171e046932508fe0bfc2e392df06be3d0c12252dfa64a022c23f82ff0b8e4b7c556532585fe29a408a919708ee11d41a293250a16191431345c79fa621dc2e38363164a4eb2a8bcbaf2a2b24045d0551392022fb29c3cbcf1e3724045ee45c78b8e047408a861b0c2e21bc78d88e8a2e3297c61f4f1b9fa611949d68ca1270e2be678d8a3695bf2404601461d980624045f245c78c2e3f4c2dd811508fe2b7c30e811d0b8a171c43b886f10e6017c6118b7b180a2ec457c80d317be228c176917117e60e0c1f983211356123c6ce843906be4eb41e4859904c2081402585350e9e14ba931c387172d2be602f833f08de2be49315511a76e49f625588ad24f92a464518a90aa1f1b1c08290b0aa1b0c3c56e54cda99a301aa85c07916f143ce3488a8a82bf2fa42d58be480430084879815eaa0f22b48e388e511d220b4234815eaa0b047402e4a77915a12ac23b8a76a95b23fc6095277915a491c239847114ed491e45688e911ce20bc8d84b1996323c1c0414f09896a491c25740dda21e037419b4945928a3c245f04d438c7a188a66cc43725f6334a187c30d061d2c9631e898e81db2c940768bae964b0bb4a5640ed81da2c945e38c4705d24ed421180c719d6234421183350d1a1acc53d8c03053e087c10c84b5172a30b40f287050df61e545bc80b30726371c3748c12964b0bcca5640ed988e0ba49db805f2a0a03b45e382f305d6530c5d788b118ea103425783e703be49dc59240eda76e541462382e906c2)) (q (ReplayFast.packedGroup 6 0x75c8ee8c2b074211d423b91b100261c8c51b8c3108321f5c616859d23cd1c8e0eb83a108ea11dc00991b10caa24242c2870b034610640f343a183ae19543918f7307411c8e0eb91dd114a181e0408c308743075c4748d9d221246c449d81d723ba37441b6805f1836506447f88d31b92181c6898c3086db22c423790511e8a37ec6ce83a10dca46c437182cb2755075e89f949d186222945308c2d11fe2f04443805f183650640eb8f4124ee30a4615916d171d075e02f8c1b283240c4a4e8c31114a298447f888717d62ea455f8b07168e1b6490f801f07e6075c61588c70d1a3e4436088e9146e17348e241d78db2017c60d8beb283240c44e488ff1752487c9f3816902ce05941f989df0caa22246168bc106da2afc58391ab185252443918725121625bc9e783ab03ae1252a48cbc118522fac47f8ba9293a30c44528a6106da017c60d941922ca2e3aa0cc93f114649dc6455031a93a30c44528a6111fe221c8188f4124ee37444b5503193761b6481885cd185144ee8d5913a94c3017c60d94190b62298460648ffa26e30c432a8deb17d644fc47f8c2ca8ff0dc4839545385da0fcc1c189e2a8633cc49ad53ab91620c1ca6e925ea6ff2eac60e8bff229a2dd2993c24716ca0dec5ce531197022e345c4914d16c548368fb9520a3a3077c25784b3083e02728bccb7101a62fea8b2c2312861442694692de9e8322c4376c6ed294646c2421d49111d1020645d91092702020442194b699cb339441f40818252372445d910927021eb4040913b0b4a195467d804b1e8145462d886c701fa183a89ac6f324464544009510981024592759c6dd24453716370917899e7163c41f4b4f87324422010ce6b116239a401046f38de21bca488d24d1df922f685a924c87b3493441a40819176298c9c088ef26fe372445e82df23620b8489d927101020f6402f91d1117e1694a0894b712221c2c92691351d6524468678649122122f645d8a63270244ec938808107b223bc9bf88bf1b9236dc0a491b10086077c45e8713219e321c32494b7122335b475948bd8b4a37220a4c5a52249020690688bb14c64e04477937f1b9202049938465072e0bfc6de952527860d8403585a31e363d6ca3981492901020645d8a63270244ec938803311de4dfc45e8dd11b92244404082f3275622c422f8d9d26222d3c65b8a71110218b43188eb328a652da5a7cc29124216943fb91252a41020689d8c29046230ac93888bb0066017c8e88dd101024c442d889e5137228f4536834f0ed21814440408184622d3c4f28081147a10e449087f7021d2d3e36f805f0b4e33cca0c49119176298c9c0913b24e200cc477937f00be474445e8dd10fba30d41188911169e27942d385ab0b623acc98886df19e735d431a80f50c420d3c27c8dc513792d3e89d87dd186a08c493888bb006637444dc8a3d14da0d3c65289211ab6220421c87f70c0a043c9884911a27622ec531938124e200cc477937f117e0ba417993ab081a22c422f83e71b3a265c98889111d6651fc37449119176298c9c088ef26fe0bcc9d588b108be367498882e9081a0f9c4cb8d8122761f7461a8b4f161e00cc02f891128a60ceca5b8cf30c6202249df95210fee291aa95c78905d6084c18f89b1135632dc63c95299242235c652552785d636ac8c7513b9b9222ec89d8f03270154764588e6b288346c447253e5a4e63fe29d2c1df109e168c7cf4ccb8dca332a9bdce0102360d7c39a8780a50f0b0c00951bf903e54728b2c8fd288144ee6e485a50f46214c45d8dc9103a4dea88bc8712275444e37586e70025444642a8dbb107d298e2e688431b92012c73287ad0b4a298c149858f10a5210e4218dc899eb0b84926438d9eee444c1c64ccb88d24ba22cbc6dd0dc20e367bb94d300850d9e17a911683f74adc24c9286806707ec1b3920d237e4e041be9327071a444417f836b1d064d6c66584651b7a0d842cb841f1eb645949978cf5006545966de814322c9165e25784ad02860b842cb4ccb86ce46fc665537b91de4dfa97ac65721e946fe88881af03f544461b381fb071a48341ec838919b64e021b3c38d03f64d6c5cc836717660e24888436797320e340fd935b06ce4c9c1be9111958a4e021b3d35b06d607ec1c68367135a04448df8e8983ca4cba659c46108c6004a4d6c2ff27c917be97a85be86cf17bc0fd838d035e4e047c989ad25764d6c8888366935b17bc0fd838d035e4e047c980f5022a3a221b3cc1726b6166c9bf935506d606bc9c082ff29de310ca8e885310b230ec9fd807d23a21b142d889ad04520d9c21c849923e6236c8848a83180e4afc50483490d1a4b4a4d6c36b1be628f443f8d4703ca4b4c32b89ad0d1a05646598c069d13305c9ad859b26fe4d541b581af27020bfc888951d10a6216474493fb00fa08a48e883610d8a10e424c88db22122a0c6038457216144462c894109d134d6c2cd938118865474429807d187647446f98a4312f221fc88a45efa6b60dac0fd838d05fe119474183610bde37d60468cf5904654822f7d1b7237e23ac9bd93368b2f3d6c19e438d83f60e345cc8bf5071e0e049c081af17650e360fd920d0b2e0e345f54597a41a07ec3ee8bef071b0e3c1c09381035e0f620fdc597241a52dc1c694412a4e4c9c2cb94b7241a0e1c1ec839327020dac9ad8ddb03f6) (ReplayFast.packedGroup 6 0x4bda531c5cd14c5320682294951425298e5318c8100362a6211ec8731fa61ddc3bc85150479298e5318c818b9a512263dca0504724452631c68d1d712be651a8d471e3a1d2a572c5b106e20bac83941bb81fa06ea54cd1cb1879298e00d8c4a94c322c49cf474d8e9a17e250fcc3b18921fe462140c1818230ea4efce0917d926fe1ff918e924f136c3a5490d921a184c34286890b12004a486c179195d23fe23292c891bb1e3c52f89b6813b11941ce81e51e3612bc15092c1013a45ac1b088712175233e2118f090669217e02f8c2110ca217c601900b106e30fc4528c490d223e3a41bce8525bd1bb69af86bd917605422b6c87b26be344c66e452b8d861b1c491451f916e418c77d436d8d7a10a435e821f06da0cec43a8c6306090db635e821f0be61d5c9dc8f488227362c322811321061882195c8fd1765075e45586ec82b746c44214157a292464c415415180364f520a5c8f917d502f60d283e4803719547ed801a816f22b454c405b80da4934385856d0be9006e02d801b236220bc41280bd243a052c36c865511120dac4428783016e016c00d91b11066209446e815b0fee075c6ca836d269e20da05ec05f02b602f46ae805b003646c4417882511ba330c9ad40bd817a1954444836b016e016c00d91b1105e20cc6e8893f104a23740eb814b0db20bb4391935b118e1acc0a8841904260c4c6e889690faa4f844d58d1716ed054617689e50faa26e4a57414b80b6006c8d8882f104a50c205ec1d700b6006c8d8882f104a323a05bc05b0036237405b88c9084a1fd205bc05b003646c4417882526b5006e02d86550036541c444913f124e0cac9fb85992389006e02d851f11be0b4421c814b02b6075c32a805f11a62214444913f124e0dac05e913702a21b6446791dd077611e41d583f1038209cc4c087130d721acc2958e9d02ae031c00d9177016e02e443c871711fe228c64a8c1d177e2e34a738ba691ff47a44f28969137226ac57248cf8caa4714a52936908322be20a8cf31017b1954493913f1112147c02d81d7119e0ecc23780bd08e61664484858f23ce05440d780790a5e13643f39378919f1954444836b110a1e0c493913f00b6056c3fb81d70db24d6c8ee836d106f2fd45e58c3b17321c6475a414b80b6052c16b851fa48e0cae47488a5106d0b5e1688cb48297016c32a808b0b3224248f3814b1111056e02d86550dbe22240ad808b0a16166459289090c42052c8a091e682b71b7c67d865502b6371c6b990c711d245049d793ad24b5056e67d87a50caa016c0ad82d700260b4441788ce85af52940e5924682b71b7c41288231096004c38981c1037e373202dc15b0caa22241b588850f0636540d78deb08e21b640eb913f0f4a147c1b688ff0d82016c923905b17ea30ec5cc8c49179610ec486405b88e219540ad8deb1b2a22143c18889227e1e940d7851f03ae0dac1b688ff11c2016c166d34f1795016e238865502b637ac6ca88850f06222489f87a5035e147c0eb836b06da23fc470805b269e30ea02dc4710db20bcc21c86551bd606bc6ca888511120dac89f851f00be1c6402d923d1842542c4b78c1280b71c6423886d905e619546f58d95110a1e0c444913f0f4a06bc28f836b06da23fc8d882c911c20b349b484390d82016c02f8a1f14c208c463d89bd137e26ec6938cb712f2277c6ad84f9269e2fd460b8b7d184a0b5c8a18e1f29c203fc2d88207180e183c09b849507e20cac2978eff0ef60c143e9833b0e76020a195c6f90a4a17f42fa832b10e608140784a618caa22241b581af00be2e345b18b8b283225ba50fc6d905e6017c49f890d171a2d8c5c5896f8b6241ca486c93f0db20bcc02f8c7b137a26fc65b897918ba307c6088b77188616c4a708d13291523fe51b88e518762e646248bcb115a46d41188c4325de26f228fc4710caa1b7c92d88eb230647e46e3851f0396479a1b6c05f16221b641b68439291e516492388ff08764ca247fcb8717d22ee45f38bef0b624fa21b6cb1106da2e1c5f48bed17722f9c11885b10e3241e21b6cb11295a1f9c6108bc7172a30dc2d8871922c9056e32a888906d622143c188ff06da173423886d900be234c3d68a61114a416c98b8a3725b210e400986c10dbe119c139815b127e3744463868d0d663a744b4886b27e64f8c4b58a33131626ac4e08a3d12de24342938a1f293252bc5968e2307e63e420adc15b14c3195444287ad11120dac47f85cd03ae20dc4568a99075601e48d79247115a23948d882c90dbe2a6423886d900be1f9c3e58c251876305c5fa8bcb0e2e50642d89164906f195441b496f97562e9c5ce8baf0b62535247fc65523ba0e8441bceed11091c8e5f88b95253e30da1b6c47123d20e841b64471916237ec472847123610db60eb91dd06da1b6417688368b0b239485d91b08743229498b92d92176004a0ebc1d70742491c391905b0b091c8e3fb83a1248e075c47f8655110a222466d8ce90f060dac5b9888717822e3c3918d9d221230346148dd101fe1c96118918112411c8e0eb83a1248e22942c2ca6318610e860eb805f1836506447f8ba90caa10e422f846708ca11a48f491b11782004ca8383a111be24242c788310b0a29840f28cc91ba22dcca3f8c0c8743075c1d084672362541ca4b43a188ce11a400991b10caa167464041d78caa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192c1a18b8715e20e1c1b78f79177103260f88cf10c9607b44e38343112e0ffc176831321923dbc2eb8ce30642081c063909701922bc47138c1b05162c1c64c8e91089607ac9b9428b998e3e9461491d9186907ae1a190c91ede175c19080a5030e082406382071a36232c48789990fc642bc15882b5069626ec54188db0cbe279438b8f890c96425c7328fae81930d0c1ff82ed0bae0c846718d1b03da271c44b8b8316c62b9c5c88b8d1d22112c0648cc726e60a2c0f58f71120e25f43f682168baf0c4c9938b8306e22d8a0f8cefb11e6175c0f8815f17d22f9435e87a70e861cac5f547a791e62abc57b826a83e3175c1a183ff19b61e9c1b58ce3040e223472281f0911b0ffc176832119c60c4c5788fb314ad1e9e2eb87a707fe28bc0f887e71bb6300c5508acb162609aa0f8cbfd03e2428a3d3c3430f4e0ea46708a2f0f42380a3d3cbfb07fe0bb456145d791e60d0c1ff82ed0bae22345fd8c1b17d21e9c561cb7120962e323d3cce10f4e23c4610488d8bae23cc1a182ed111a2f945fe8bff213a1e9c8098bbb19c233ec5b68d5d06e2297c6718c01040e4762446c8f311a60d0c6a386910b5623c465687170e861af4a8589bf1ae22f1ca1294c68e870ffc2d586910e862fac0f8c343111a07c45e0488da31e2b145b9474387fe0d0c6a387a70ea21d4c26c82070bc2391c315836b1119175e2eb8ac317fe2c2c60e942304d71f743f687ef03da271c1a1889707fe0bb465690e70e3a1d0c7b8826b2006485a2ebc8f3112e0ffc176871913ca057c5508bfb281e0d0c51a82130f12175c1924aa19aba0d0c1ff82ed062616ac52b8b891c8e0c941b78387018e2eec7da8b6c87830dac75d41ed83da2d5c1e08b370cb323cc3f843c187822cec0f68b57068619646718b2704264e4c5a34a4f96a621fe47887f180362d7a32ccf6f20a22c8a0f6c34300a201340388073009e01bc0f694cf25aa2c9a0f6cfdb03da16c459f83c1167618d42d3834307fe0bb432c80c72091196632c832083db225c17689e50e7e2b6c039807100de0144549804d009e271c1a183ff11f62d4c32c8ce3040e07b47e18b4b198e297c3f88a4f132a2a84483465987122c9a1e0c89707fe0bb41e0865916ae23bc47d8feb0b56279443f8b471b1a2d1c3d48b5290ff0d0c73e887f1a21363632c8b57112e0bb41e088ef1fd616ac4f2871707fe0d0c3a98751040e1364723887f1e81196632c8b430b560f0444b807300e201bc028804d009e0bb400d8b5f11e623c459b8b531b1a2d2c52f89e50e322d1c3f887a72026294467d8ce1165e36c45458b3e9b1b006c5af88f116a623cc59b834307fe0bb43d08ce11646412c59346598b9e0d0c32e80551fd623cc4788b3716a636343d080d319c22c8a1e0c5cf06861a445a1903116ae01546c680d31646196482a83c1168d415632c8343164e2bc4574836f166e2cbc3d2932c9b1b173c02a807300e201bc028804d009e0ffc1768321064a0dac8288b230cb23634a678213164d41461c38b26a0631a447edc8ef1fd53d066a385e111de16ac7f54e1b89e6192482a44bf897a12fa148c26705212a4616f81e5279212ca17ec06b00ce1afa0a2cf41249214946288c3d189e493442d82fd25e2386c9db81e5081a2f8c17981450e2e1c646338c32828b2e6c1188525189e1e3c4f289b9147a29b41a78769110203d4302862b183205140ac42fda49a30247a08c3d184e1a345488c190c82051419e833704460c1443a84e705fa1d4437d87a923ae4f520a2cfd3034e036403685710ade141c29781450c492a462928c4f17361e3c5af8ad7163e18b43748881018e2a44a7a8be29e830dac5cd8525189e0e245da837d07260e3c5fb8f41179a2dfc0f282ff0a4a4edc997824506c232cc24c8c77190d3d065cd8525189e0df45e68389176a0bfc1b58f41034e01b49db8335173614946278389176a0e4c5bf80d904461cbc6334f419736149462783891e822ed26ebcdd722a53dce3198b7e9ebb1e3c5cd417f80be05fc7ae86a324713d7602f852482ff05fc3cd8f5c82ff017c625805f02fe3d127aecd4d05c235527a4c52517360e246274f458a4a313a7a0c36b066e0bfc78ecbcd06fa2e6a776c79b00f93ad66a48595039a047a71fc2ff2729388e45392a89c131c7c17c89689237246c49a8967121e12ec8b04d4183d2524c1b1418f916e1a7c0bc86db1a81062e0c5818f0281373606d85f89b93007439d848c9b2b0a8c0d2806c9b173bec9244d73aa16300c6108bc721e6304a66ec59f09e214da664cb9516f22f1c7c18c12996b22d418788788ec30bfc3b08304991f38fc51e4a8f81b617da4efc1df1f3d14968488c33227a1eb46258c8f0a4a2ed49ec930a8fd7071c7a1472386023c8c58c45258b9a424489e87ad0a4a4eec64788a71e6220f41898cc31991149689e87ad191e06c482e8c50891b1f2c3e8858b0aad053e32a86b3118e23444378a8f0bea069429290e9029e1c52139d13f227a1eac3d286d900363d74246836b04e610643f589de891b30846168baf091a1c8a3f5c8f902be2fac5c38ba10e32084c17687ea84e73d741398cc90f8232d41f883f329c60eec5f6815f2995332642d93ea996b1f0447c94e317d62e1c5f687192a5511ae1f3846d08d6004a4cdc99b002532be07e80f918dd323e6228c4b2122) (q (ReplayFast.packedGroup 6 0x7b44e789c706860ffc1768213041e34441b5839d06422f240638e910896061c9b98c2f03ca311c58b88970b4a504432b87a919f643d470d86c10d1a217416f82e1007a35343708c231aba198c6ab855f1a5d3446064826b11c2222c4778c47042630bc0f2834307fe0bb46888bc906de0c840638ce30b4a50443d48cfb1522073401e4d11819209ac44588ef188e084c61787a911c2032444588ef188e0c4c1d981e51176195c67d90f519663c6c25782e121a123863a180c911764edc135888b019207b444b83ff05da23844778d1b16f6081c1098c2f0686412c1c38321018e436c7648d770fc634426bbcc05042630bc1078b17004e081c4658d77184639b460a931b1a5d35de663903a9a3703244778b969a2328ec62048e191de03245cb80c904d6084c3d48c2e84d703241a183ff1c8e2dbc135926316f509ae135874301920bb41ff83431c8e0c9406388e116de313c99c836b03ca2e5c671836f17924cbc088803d0f5233ea67bc59d19ed33ee2ce941119ef1644429426b81920ffc1a18e4716de09ac5e4836f172d09ae17680c90e860ffc1a18e47064a031c4708b6f185e313c58b9339004a0dac5cb838716f607947da932f19c6044401e859d25a61f746208d37216a09aa671c65702b109ae6a6924d184630146ae826a96df0c4c52e4ac182360312470c74301924c0a445c743019222ec42093b690971cb49ba4743819222ec0a4874326bd1d3636f93910e991d0e06481490bda311c3eb87428f4f22b4413888c8e8703242f68c41008722b48e380428bdb1d0c2f68043915a22348bf882d00851d3645691c922fe004a2f6c1490bda3c423a1c1490bda22eca6088ad238d17b60a487d70bda0e245ca45ed82920ffc3eb8acb1626017c610834319c60bb419080c7040e1ec40f6889711761f8c9ad82b113ca16ac70d8c02885f4cdc8d842b1912e1ca43f282b0856b222c58b42498e3230320afd29d01e1052602f80c905da0ad40a4881d02be30e43a68c9d00be308c4118825002646c42d58c051aea18d40df8d7682bf052441188250026207415a805f01920bb447e824905ae11a45f6815f193a35d467d424991fa052441188250026207415a805f05da10bc2d382491b3a17b40af80a30c6a37122f6c8251046004c0ef8cf689db1904560442f8292207415a87b100be0d0c1ff88bb05da0c4c1d98c9d27e6461c1e0820714ba391a1e0c825236225f441180130ea617b43ab424991fa052415a805f019233ec41188250026077c8d8897d00be234c1a183c1281a0dcc86682488783234c74e805f0782283421743c18f6216c41e042498f6209221e0c823104a004c0ef88d323620d0c9b286bd10da2dbc1c58ce3040e0926867871310961d4c0404149856a017c46980c906860ffc17687a710de092427687432a42043c470874d0292327474e83c119f731542d88be6829322ec0a491868e9b1d3461148e1890a23f43a68c548e87017c06481ed138e0bb421c846508ea11dc47093730eba004c13282670aea167462a816702d21d0c9908cf18c7a479a0afcbed02be32723a1c8bb1f4a31bc47e91870e862f9a637cb17159e31ba62acc2311fa2fa2445c8fd15ed1bf636f93e484930ad44e38249021e10e49b9826304ce1d7402f80c903da0bb437e8b17159e308c7d287e31ee11bf6124810f0dbe1e9c43788fd014650b4234888b1b6e16742508d0c84931e9c43682b50f62017c064834305da0ecc1248c9d09da4fcc6788c3889db0ad43d888cd0f360202124c05f0492233406483430f3610bc2d88c1517164b54606442f81920d0c6118b8d25aa306a124c8d31d3a1e9c437805f06860ffc17682490782303c2d88c1c8493234c74e87a710de0ad43d880c9138e0d0c1ff88bb05da0c4c1d9842f18aa338c1908207018e1bf4475843926e61d7413081611dfa21c4437886d249a52a4a1c808103961d5c27682492762031237ec8d31d3a46c432485f70df2484c92643c199f646c489286f90dfa1c042fb83c1266d1e9e15a80c9112e0bb41d98e5d0b0a22343d34cfb91d6060c6db859d05c21284926871099e32f0c1b98ce319c3081c660c7a90ea5223644688e68f4f017c66088fd17d22f9c2d88c9d13ca2fb438d8d990f4e2faa660c05f184630542d88c9d13ca30e438d8d99185e1e9e472801f039e0d1491342b580be03241ff82ed0f4e15fc45688171cba0ad46118c1517e616c42c280c9138e225c1768bc913ca10ec38b92a126e50ad645688171cba225c4e3805f11fa2fa45f385b113ca1c5c15a87ca8aff15fc62047a78f4e2a840404c9999960e32550c8ad102e239c456888d88ce51023d3c0c906860ffc189888d040e391c3d38aa0958722b439688170f952a861898c4114bb0e24086488d911a11a4233802b0b3a208c6c3488d91762234a16946b11d6208c52e8aa10bda25f43a945ed83be0fac02f884d1096546438887130bda4bc2550c75712fb21b4474488d829246c23d3c8ad0e5a205c56a87ca8e9b305461c87438b62327235ec39d08ca50b488088eb10e2208c8f542b1938e3e943dc82b08cbf22b43e682b584c238bc1e442b19ee20f3a145d37d1c99032606481f1803614920f5c8730e9903260f8939303d603241a188f1198230b20f5c1f10c96258a064c1f111e603240f58e2717d507ae0f888f30192) (ReplayFast.packedGroup 6 0x23f44778b3710432d7c3cec81d1119146e415825510e221d4027807300a201c4026806f03da2b1c24ac7d50fae2d1c5ad879d24650db612a836d16ae0dac027807300a201c4026806f03da2b1c5178ddb0a36533a1b6c38906fa2cac17f8b2e84ab013c039805100e2013403781ed158e0db4a67851b13c22d6c027805100de01c4039804d06da533c4108b570f2a095410381ed092a2caca368389211626344c58d2714e2224c31588c9115628aa24ac9e116b6013c028806f00e201cc026836d299e20845ab879504aa081c24a8b3708462a9c15c8d2714e2224c46892fd0d660ca2553c495166e0e4c97e8b2293c3013c028806f00e201cc026836d299e07b4642482183da013c028806f00e201cc026836d299e013c039805100e201340378ac7227e146e3ea8b5286db0db412a851b1e061cac3cf877d1e3e3ddc41081f5103a2d7c70e8b5711ee278459b8b5b03be118c69a894193ba08821b6c36d0a372d4c848838196ae23ec48088f512822d6a1b6c3810e560954633879f154e2d6c3a885190a360db47c2806c86db019ca6481e314f643d212ac04f00e60144038804d00de07b4563825516b61f745a3804f00e60144038804d00de07b4563825506da2d6a553c79b0e5627862d288ef11fa2d7c59b881d1996147e8c58aa684ab147c5ab8255165627845a98a518712013c039805100e2013403781ed1f86533c1098795057226344c58d2714e2224c3158f311457013c039805100e201340378ac70e3628d43a584d906862ccc82682ed26663ee419185a71f562cea4f0c90111ea250659b887fa2562d7a28fc04f00e60144038804d00de07b4563913f0a3d20ae7818b5284ab09545ab8f0316a621fc5ad8db108463ff228fcb530faa39145a3425583da09545ad851f01011e8604980950726050228fc25516b6013c039805100e2013403781ed158e0db671c879b0f41095628f80c704aa024c04a882b092a2cdc211833507462c8c0a089591bc6351c5398893168e1cac5158b4306da2cec44085ab0f063fca1b6c36d11a1224e3ca888090570dac1c7833508462cda28fc495166e147c8ba8b5a8a3f125459b851f16460e4c12a804f00e60144038804d00de07b4563889311de23ec5af8feb16a6332c7bb8e4f16660ce44a09481072e043c42a8b2f167e1e6c17985b12a06533a28fc51f0fe32cdc24ac8fd092a2d6a28fc3a30671095628f82548f431f5c5a9451f94a22cfc315851f16b623bc47d88fd16be2d4c59b8ccb103a1b7c8c1942d25ce188228fca51167e18ac43d8495166e108c19a83a3072e0ca435990590a1e3ad4272882a84ab09545ad833b08462cdc24ac8f7226e2d7a12ac62b10f623ec47e8b53166e0ce419d94150746107c25290c1249a0ca20f6c7a10fe209540f64405a56e1ac4821425596b6095459b86ed11fa0e067818b5684ab34646978b5683db1fc45ad807300e201bc028804d009e07b45a982550fce533a12accef0f421ccc3a941ed99de07b47e18b4683db375468d8b2b102a1fc45ad87a10e6635f4987822903fa090c12a81ed166e10141c041ed8fe22d6c3d08d7d045209544c681ed16660c1c45a87331c9e11649598b5f11de2d5c28f839f130a3b7ca8d4381931a07b45998d2713c2025c04a8381092a23cc21c8dfb16bd375668d829d0f4235f47f888b507aa37546cc8b5e9bab1e843f88b5b102a23cc59b94df2515346e027805100de01c4039804d0f42372ca67881516561fc45ad87331a3608a412a898d03da3a6459942558426025c049825507020e241c38b3716ae2b145914d1b8f4235f2677c7a10e6601cc038806f00a201340278ad51baa533c112822703ea01ac68d8b53102a33bc3bf4d1b8fe2346a6e5cdcb19ad375656a8dd50f421ccc3a84dd58fe22d6c3d08dcb16a623ec43f8b569b971ccc40a8e930f9a15a49178fba8fe3372c5a981b1166e240447c87f116ad372e3d08733102a229c3e587c910aa214c37782bf0ace4c041714d2f8f4e23bc5af47a19a5e2d5c3d08b53009e0144037807100e601343cf94cf0fce2d6c0d88db1966e363600d88f90a4935de14e8a7a9aaf192c2fc4d2f9a5e1e8c5a94d2f920223d459b87a716bd346e3f38b5a9a2313942fc4a518c6218b45284cfb91ea2d4a528cb3b01ce2c8a4e8c8ef16b5238662893fb1b95225e2fd84d913a1222e39694028e870bfc80644ffa0be08ac6ad857b09fd1a5639990be8abf077c383940085630e8ca3e426b84ea0fb2104c06d249a3752064c63d23c900f62d287a909e621741709230800b0ffc176834301921d0c1358207007a313c5cd8f4925aa0c8461980c7000a3f3c70d8c08800b23841a183ff05da1d0c01e80c9189e2e6c96a8c3304d608247ca888b18962c7c013820703da273c44b80050abe24d47b289e5056234ba2afc65d1e920c8406383130d2a157c70d8c0910b650ec331884b8d825042002c3430e8600f40648c4f17364b54619826b040e309c00287e310963112002c743007a0d0c0648c4f17364b54619888b1896309c77683ff05da3d2419080c704d608247ca8b1f004e081c0f688971262001460490970c6a1d4c60c871725c50016013893914a224c41048fb7019a279400288ca91c303243a19338841f192487a403d8e86032499c80c911de2e5c064888b11de23841358027040e))) (q (q (ReplayFast.packedGroup 6 0x5f43d68b1283d71b140f8417d807600e43c181eb160e356c5218979001a2c5c01b801b163e1f9c58d907d02f907ae00687ab162d05f658185b10d8a185203ecb070f0600e401a8ae7269242341c38af719b62b8a006c7830eb600e401b803b10f601f458185b103d618ac316863115f62b8c0068b071ab6290c4bc86150d8215b443d875b0f5d00360f5863115c618b457d862b001a2bac3ad887b00fa2c0c2d887a909e605f429341eb801a2bac3ad887b00fa2c0c2d88783092a0e24573400d801a1d6c43d807d160616c43c18039006e00ec315862d0c622bec57181eb160e356c52189790c2a1b043d7856d8b4a200c90d854d856a2c6a0f5c62d15f618c4571862b0eb621ec03e8b030b621ea4279817d03d500363ad887b00fa2c0c2d88783007200dc01d9107092a1c8438c8b0f160e003458d88fb11de0ad45898b1f04e62b9c1be8aee8a4f1d6c43d807d160616c43c18ae7071213cc24a862b0c622b8c3ab851b90e61cc43978dcc892b220470c907a83d7039c0f5875682fb1e0c103817d15d6087407380f10bf105f65738b13007200d401b803b0712096c4c58cdf18f208e471a8b2d0c2a23d458786c10ada23ec58f8b3502f911ee3d1918b197e21b41618d98874f2eec3168bbc802300f4306843d14261a3c6a3834300210e066458b11114630921b6c27d04ea05dc0b7854d00d90ae6453872d284d0956800810318f507e6610913f184507b67868c16837f1a5c7aa415b81fe0d3c1a8886903723852089c50f022505264398f8b1fa504e635890c0812b22945328f7e8127077438a407391625474735882302b501c60b9806c80df1634659403d807a2c9a028c8a7264900f60fc8b57007a0e4c591838f166e0dac0a481e50cae23d44778b5316b6013673390f4807b05240fc8b57009a00f44e8404f860e49ea026c14903f233ec5ab403d829207e45ab803d11ee2cda01ec149009e01cc0288071009a01bc01e8b2b269e229c56381f916ae07b45a58f31166629a4597880520fa2d0c438886f111e1e3c0498095276a0e5c04b80c7040e0ae44c589911a66337c6f18df304520d841b2843901ea236c09c86c10d8a2c8c8a38b3e812f0bfc2119394807b01bc038804f00e6013402881ed169607e45ab878f012e024c18981bf14da29c45358a731a4e08e46f1825d0572149c12a8207165e07e45ab8313029201bc038804f00e6013402881ed169641f47988b43166600f41b68b3f07022c8c3d080c701a6420459d43818292234c0f6864107010db62d88ec50ec632b201ec14903f22d5c1b68b3f11ee18b459b803d16750db60fc8b5706da2c8c315814911a607b41c0c1150b4a1ea44c78853147611ea1b6c6310c662cfc8348b3a837f07e45ab8313029201bc038804f00e6013402881ed16961e3c44088f70c562cdc4f981b11e622d0c5638b3305da29a459781bf0572149c1038a1d044b21b466041bf829201bc038804f00e6013402881ed169607e45ab878f012602544c6898b1322297c66f8de30b4e16c42d58dfd167e2cec27c9081191a18940638b2301ea04e20a4c1f916ae0db459581bf166e2d7c1128b5302922d6c0378071009e01cc026805103da2d2c3c793571e622cbc59982551bca39ea1b6c1f916ae1fc40dfc14910fe2d6a0a4c22516a62d7c0378071009e01cc026805103da2d2c0fc8b570f1e23f459b838116560e240a48881037e0db4591414987022cac0fc8b5711fa2cdc1128b5316be01bc038804f00e6013402881ed16961e3c5368a710292349c599825511624d94597436d83f22d5c1c08b2b071223f459b822516a62d7c0378071009e01cc026805103da2d2c3c78adb15260db41ce8b2f04620bac12a898d1316052466f8c791666454c1a588b108be11546ce89d9167e442c3028768870307e45ab88fd166e08945a98b5f00de01c40278073009a01440f68b4b0f1e025c0498273165e0df4118825d1a4e29c444081bf16460e8c1b641bf96ae18c43198b3f167616946ba86df24463434a1681bf0bd50db60fc8b5716be08945a988fd26a22cda139c39727861af474491b0848f0bfc8d24225870207e684881f8829f053c13941f980362d7c0fc8b5b00de01c40278073009a0144a67913f16a623e459b81b10faa2b1a0fcca4f0cb22cdc0fc8b2b044a091a12ac06f00e2013c039804d00a207b45a5809701260dbca7e424780de01c40278073009a01440f68b4b012602543d68ac51cca34ac5918247167e2cbc07f82311bad08963158ddc83f31964a028b3683db07b428d8b5683db089459b81ed12022d4a0f6c225166e07b447e8b5a83db09540f6879b10ea1d444388a6483db0db45958255009e01cc0288071009a01bc0f681f9158d08961b68b2b04aa013c039805100e2013403781ed158e146c5ab882b16a60e9c0fcd4cf0fba2d6c52881f904490e9e4158b530f360db428d8b5704aa21c443a8fc303f208840358821129e2d6a1b6c25510e221d4027807300a201c4026806f03da2b1c1b689e116ae0e9c6ed849516a527863f8825510e220846758b5a904323ec477882116a50db61b68b531057146c1c046af89ca17d21b6c51b16ae07b412a8301209a0db443882e9009e01cc0288071009a01bc563882b16b64aa448e88c716760ca43578b430b56540c3b0879b168d20ae5ab825510e2) (ReplayFast.packedGroup 6 0xa3e287863d0a6900de01b878300422c5c3ca8b070f2e2c4c0068b0b0e56015c58f8c6711de2c6c50c85a5270e23420f5c2e114f505f6741807d9eee4b4203bc72b0ec2319ca019014806f015c58f8afb00422c5c01b8aff0c5a16a424a88f511de23dc1c9838916262c6c57b8ae325fa2baa01bc021162e0034585803706fa0e4c1c4838f15de2b8c5758af7022a17bc8cb808d0a2a08fc5644037801a2c2c02b8b1f15f6008458b803711ea2204589862b0c6623dc28787a315c62bdc0f285a51dca504473785c521ea420c6684037807200d45388d2704b6081c01b8aeb211a00345858057163e008458b88f51f862c4a01bc03715de00d401c8a711a4e096c1038057163e008458b807715ee025c293407780ae2c7c03ac02111ee2c5a01bc035007229c4693825b04ba0b545398de314d631e402b8b1f00420034585803723fe454c1a7835115e62bac1748439088a2bdc206807506520e8c5524075840e2bcc57b840d006a00dc19d90df018e04f4571405780422c5c02b8aff001a2c2c36f8c731a4649cc43783db162620ac4a982d711c9015e57d8021162e01d457788210bfe008458b862d203e286c4e0800d161600e401b834f06a2015c179843915e622c494691b080eb2bec0108b170c5a017c58185ab00ea12543c1807715ee0ad44808b1b26ae2c4a03bc00d1616008458b8465106e21b4452920d1636207447d8b1280eb2bec1b585ff00422c5c316901f14260034585807515ee119441b8871114a22c4965836316362bcc8d888ff0bda4ba48e88aea80eb008458b838f15cd015e2ff8021162e18b480f8a1b138200e401b834f06a20bcc21c8af3116223a201dc2730139008600685cd1615003600680750f5d0036006871900ea2c1a006c03b001a2bfc01c8035231a29140858075160e0084573807d211a4d241c38af70c8e2b8a010c03b15d64634522800d15fe2b9c01082a915dd00860068aff0076015c57189c1021600e401a803706f60d3c1a8825b05e6081c36c8ef115ee387c2228b1300422c7a03ac03b001a468457f403b962e003457f817d163e1dac42087ff15c600ec24281eb161e1c84473891515de2b9c03b8039006a01d401b878f231a291408589c104ba096c14782d91342275c1a8834f05e6115248ac39d0d7a11943798f9710e224ea473c00d15fe2b9c1be838915de4614575403b95ee1ffc5718b170ed6003457f817d163e00e401b803b0dbe4c840398aef15e610ec5ac82b5137a2c6c65b89148fff2c5c3b5817d163e239c57b8073129e2bcc577843b0ffd253e58b817d163e1dac47393570a991ffe01b8b1702fa2c7c3b587ff00720d444de8cb711ce003457f803b0dbe0ad458d8915914a28dc26a87f7161e1c843b648e782fa2c7c3b587ff00be2c0c0068aff007200dc0f58b0f113e1c8436f807315e6239c21c846503062bbc7348ef3194216741a8907910e22c6c4dc85ab000a2bec72c8aea91cf003457f807315e607ac5878721007200dc01d810f19121fdc58d876d147a291400289c115d609cc8d38aee90ff1bc477441eb915a205c0f547ff87262b9a3b5c17d163e003457f8b130ed62b8c4808af70ffe20ae47d812d16351ffe3c5800d15fe00dc01d843908ca060c22f8aef23922bcc1bf8b0f05e649723b5c17d163e2c4c0068aff0c8a003457f88fb12022c6c57b86df025a28dc0f28909030507ae8e4818311cd05f62b681eb15de16940be876b0ffd20861be8ae68ed700e401a803b1a4e32dc3b587f710b20b54573837d04b91ffe01c8037137a47fc57988ef1e622c6a3f8c8f715ed1e862d28d868bd71b844c041eb83d623bc47a88f716362c4c57b85a503ca0e7473392d283d72b8c57383930bd62bac0f5863315f623bc47b8b1b15ee1d8e3598de883d71e3c01c8035007622045388d27196e09740f58d5b0ed60b545898b070fee18563d488548bd72b8c1c9878f007200d401b85eb11020f1c5388a73042632dc6f18b0703d6463409e8b130e2e034c5068afa8bd72b8c1c9800d15fe18ac3198afb24f223bc58d90691e622c1c57982ed14dd0ae631b904883d700e401d878b293d00360f5800d00362c7a0f5cb1703d605f63c78ae6801b07ac0be8b030b6200e401b803b0d8a185450b8cb71bb22c3c0068b170f161e1c5898b0711de0ae458d400d807600e40be8b030b6200dc3628615142e32dc6ec8b0f001a1d8c3b687190bd61e845834763807600e40be8b030b6200dc3628615142e32dc6ec8b0f03d600343fb87ff16261d8c3d7cb070f122b9a3b1c72d2266476442990f90b3a22d43bd87c88bd700ec01c817d160616c401b86c50c2a286c4e0800d10ce1c6458388f111e62c4c57b901315de24541a741eb82fa2c0c2d8800d007200dc01d85eb162e07ac30a8a17196e1dac3fb801b163e1ffc4668b128bd705f458185b1001a17fc2f58afb0c5a407c84f8a130e421c646a38b0f160e1d8c3d0ca6716351d8e31686911bf238322f5c17d160616c401c8037007617ac58f86c511de185458d8a170d663d5c65b8dd9161d17ae2f5887b02fa2c0c2d888fb056a2c4c32c8ae715c618c41c984948cb319342d294728bd7344c58d452791de2c6a0bec17d162e017c58f8527163623dc4f98af68adb23d4589452782fa2c5c02f88ef163d05f6006875b1a4a0152006c00d162e)) (q (ReplayFast.packedGroup 6 0x244c1e84a6f8f5e14aa533c16512a529461148246949f21cc94880f0948f25b47bb91f700251a7602c869c8bfb19442fe4a3f8c6a305a042ca63010928ee397873101b128de5b98631181928be7f18612810b021462049a186ca0d8c11489a0945722dc2e5817b0d11286e3f287e30c75285e7a58b97294e2f22483c86714d631e41be8939120e3b2c3b54347868e18424f9c7af0ed5259e3ff896693c33b045ff42498492303a4d0c4391341276e66f8c7923c1276647c81f893af1e7431d49d18ec218ea4d0d451223500465ca88f1173100360068010807b00f4637491b801a00f448d452b801a00f42954991801a00f46574981807a00348914955801a00f453c4953807a00349414673801a00f4339494f801a00f4a7c43f5807a0fd23f4c03d0fd124f601e800d1ced232e01e800d119524e6006803d148d24d601e800d13b524ce006803d2241102e01e840a9263003401e94fa8da7003401e86d28e7b00f4006873c924700f4a10491d807a370a083c03d020d245e0068dee922b00347b347f3807a1fca37bc00d0ded1a6e01e869a8c1300f400686089227003401e8f70921f003401e9162921700347b2402f801a00f40174065801a00f40324907801a442a47fc00d007a41d2473c03d2205233e0068ff490bf00347db4837801a00f4811482b807a00347be4821801a245a005c00d00151ffe00689128fe3003448547cf807a00347c847af801a243a3cec00d120d1dce006803d18d91dae006803d12451d8601e800d1279124e006803d092501ee006803d00f5197e01e893880b300f402c4647807a24d2322c03d126518ee01e89308bdf00f463845ed91e214922f5c5910de915b62069060878f30bc6028c390e3216ac1e3454d916a3bd42b58dc88a4f2094087451f8f46474a255c65729d512561e38c38891b0d949588360891749343248a3e88ab205c2558a772a411116926907e880b16c41edc6c51f050f1e5ef8bf3172e14a45e443779e522f7a17ed489059b3fdc9d140dd881a2d72026c069091900d61d1803500fe013443d80dd00be4eda06ec03510f6037203fc64500fd037602681e50c8a18ec1d180dd05fa01fc9db91d71a1a167c95b42bf8f1e30da01cce6900710ad68ab82228553191494b850f14fe189439b8ea4824f108c46791d710e2247201ac12719da00d20a2c2bf1a1500d6093805f059a0ad46ae83a3006a271c4e781e50cae4d440a2838129860bcc4f282a907e24adc20f933f0b3e486c96986c10dc615ac79984b322d6197ca60871b0e422af442f88fb1efe30c2154c05f23ae3c2425782fd287246c43874145881a53ca01ac3a30552049c15a8a6d078e284c02f8d5d03ca4d441bb88810f06051401a8ef9157900d6887872b006a493c06c84f91c6e338a1e3d35106660dde95f88fb06833d8c609433390f6220473a8b95112630b215ac65101ce101415a432d8ca20ad20a2cb8b0f2e304a093c04d10f64edc02683770b3e4b4c2b586b10d1a195c0f2933f0e2601ac1a082cd05520e8c1ed812710da21c445c8c67028a1e0c24a87cd132e122c19c414587461114346804d0cae0794429852d102a46b478b927102b20074063814511de0a0e60b86e9180d049e1d18341009a0ddc2cf83db078e1114969856b0cae079499f871300d6049c429852d121246b437a8159050620542688f17003a4912141c32d06660a0c9e985090ee61dd410280d8824f0e8c02683770b3e4b4c35881e50cae1c4c34682a90f061ea422a80c702b20734586812705cd125669b884d039e12ca1edc3a3088a01341bb859f03ca195c38992d30d621a34154840d095e1174009859110a61e0c3d483db0917031c22ac4550dd2120e60388ef1811115660c88ef182d0f6e2a2845486ef195c95b82b5068207941d193cd0b4a43d41e382fd060240521a0c65703ca21ec1bb83db28224adc1a093b688ab0c0419e8159132e1f3c1f64377874621ec36b86db00260ddc222c5a515210b361d1804d05990ad615a9382859b0b345e5404d8846195c245804c87b7167c350870c855325541be82a90cae01345e583a3059b079447788fb179a4cf45e342a992aa0df4438865705522f3447782cc85530794182887107460f6c446815912120cb415443db90e2341c8bf8b0c878f195c0f2921b152212bc03f91b10906073c37a42b5860a21dc0738d10855321c48bf84b5250e12ba06ec1e507461c3c2f592d30dba167c00992b7213101fe2d2921b152201d636e86e1002501360f283a3009a233a02bc68d1bd100d6397879f0a12493a010c1e525e900360108b17006a2c6c02b8af7001a2c2c4778b1f11f62c4c03a87a30b4a2074665886d0a3d01d601a8b1b00ae2bdc0108b17001a2c2c477879d163d00e6a168012806f0c1406e4035806e1acc4688035006e0034585805715ee44ac58f8021162e28646d4856c806b2b9c02b8af7006e1acc75c8af3160e2ae4587871b05522b8c01a8de915d500d60108b1707262c1c3ca8037007200d4176821300ea0f1c4c6862b0c6249e403f42a9960e008458b879500ae2bdc01b86b31d722bcc55c8b0f0e363efc581889f0c9a0aa4575838905da084c03a904113190aa601b86b300ae37a457b4075960e008458b87952119015e03a8b1f090a00dc0108d130a9900de5738057163e008458b80370fe1) (ReplayFast.packedGroup 6 0x1b2553c0f1154d2c2647e8bb895f7032457d88bb227e4caa57dcb1f17962bec5848e27178d2c7e45d80c8961323c400d8bcc95f72eec56dc0790191146e328851a8f9f227c4b587ce9537360c9a54a93911e1fdc7bb91f30d821b142768c1494ff3f0c3cd821f14a5298e954886f1ac5016660285ab14bd001e9ee90768003001c000805893b733fc4854443846e110c1a5415582aa191a203c38b01a6345c54d832705de1e74203863a8b8b18f42e2499b83ca0e642068459095d171628787a31bfe17147e9811b0c4907c60f880c892c7119c2348963002612846db496388ce11a4009859d104646c438888bd12c62e424ccc8711119258e00d8c3908ca2f0c1be8bff08ce11a4009859d23621c4c31587111046117c5ec805f183a2164429938509321e0ca428881187629b44b18d471756254406385451119258e31583130cae4dfa4a6c2e11f3d221e17582b6910b169432486b30e2a200c84a86a9163e078c8a4806d1e3229fa421c5a50c9244948d889110e260b840ef8db7002520f63d484f30c92169495347ff8a761a3c33147c1872e168c2ce8cb32a491e962d2920721e918de31b93528f27291431189c11fdd1d7e4608b128e8322d4a1f40d98e6e1cd406c94f68ddb01ac8cf465b8026167436e8b388c873ddc9fa80128b9b0c8c4d589b312d235443a085e680f3424403c4293a20a0a4c36e85cc80f3006c2e788bb1df601e489f94570bda190c8f7808f003621ec34885cf0a4a35cc3f38c0d17822a2c5b9465584263c92321ccdb0bdb006c89f93410a490a4e3d685a51e064414847858d052501e673280788b9b1b844cd40798b9a006c2928079284a4d0203cc8bb0b9e190c00d91ef1df621ec2d58d8b265601e400d85ec80f30bac61b807916f230b45ca82130e3236ac792464380363994a2b462f82ca035c3ff894c8baf26a485c44e19162132e7358e690de6210a02cc05909c1123691586f28833478c28a8fd326f618a21d5c8bb0dd907e64588afb27e107b6052818702d506be3598cc5152617d20a8cba51822304c5de8b8b181e175c246414f940a26ac7c6414b8fe220dc46d40c980361494006913f0b9a195444288890f5603240d783a9083201e40a5913f003614943e0814f11120dac1098d8d17722fb411882eb19261f5451e875f17dd053e00d852511f22e1a064c655001a015467490e5110a22242e6883d00361494798814e81831ebc4cc40558caa22143d5801b0a4a44fc02a81b10182364c36c844b2525030689f85cd0caa006c44287ab11120dac02a8deb03622c243c18525018230fc5ca8bc7175e33f411882eb1c21030689f85cd0caa22143d5888906d601546f581b11612298c3c180c117262f146158bad13b608c4109898b1092095a060c655110a1eac02a909b227e173432a88850f5622241b58deb03622c243ea888715b62f0202ac01b0b9a1954444836b110a1eac3c18525227e0eac6b493d90db22c24789805511f230fca588b9523b62f1a02acbef17e22ee45f68b8705e62b6a006d13f0192301c00d800d00aa07e42d586431892362c8488c3127aa3f7c7ff8c3b1732413c5d981ed0e3208c44b182eb13ca1e12006c0c91df6054400d8c17189242446188b9928ae1e4c5d9865b16fa003432a80c103db33a45e540c1870e03fc17580c0801b032400d94571766301c32d8b7d01a62e648488c3103f2305ca19862f18a207b41c3800d09f2012c0a887a50caa4cb48de84cb003a493a32dc65b1ec205420bbc17707d11c9626e868f1c19032672180c916fa4244618801b27aa192c86492a31a4a22245e58bb30f060dac1758b991696305c07f85cd018330ec06087190e492d2e00d93d50c962e64692878325462ecc8648bcb212230c42dd85cd1876030438c8c8f12412d1e2c68365039e0d12064cf6f2332006c3d693d480ab032402a4b438e66209c45687790f960b1e16394fe83eb07d41224b3f89f2369a181d0a7095d027e181809e967701b495b81a70a892cde0cd951a9667033406a89d6965f4dc44734b2d94da29ac6638c7912392cae3c7893911012c9e106831e8a23144474f4a37946e25743ea8c110c622dda591c86705de0bc43a5800b280d146e279851b141928b640b8a2c963f41bc5144b1b90e617da58bc7f71b4d2c2e1a786051ab52c1e286859b0a692bde45583ec93b3308c5f48c5511ee30949ab8c2688e311c4924487b803607e60fc8c2516162bda0fcc9d92122306c43d8b0703f127664ec852496271c641b7c36f2a55277e42c859d0b46277c0094b11916a01ac17082751b924ff2587c7dd18352c363b087e8961742447e041f191e607c2583c7d50362307a100c7310e5608024eccbe910f62762581c76114352bfe3ce8a1a95f711bc6fd859112764a540e681c9194d2bde89f8c2088030c04200434790d2218c66f8239068d2bce3cd8dca95df0dec6524aeb80d213d4a6c91930bf516567fc8d490b2a1e8c40f92ac95cf4dbc6c849f18f523e6a2c0c4f721d112362258ada80b301644f8430986121232299c0e102362ab2268c4f30a6614dc2c084d118c12b8e180827d18f92b6e9208c5c8de31bc49114ac98b76415a100c72f27420802563c30326ed2b1617f8b4e954f020c2fb4aa58e6620a43e94a9389ea286253fc6bb09de511a53cd127272d275623a89d494ef)))) (q (q (q (ReplayFast.packedGroup 6 0xc43468425184a16944278ba7080e29b46a38343000a2f542658389249a0b84207885d0f522c4404044cb884a309443d8c230b4a195ca398b0e87132fec43d8c23171a0e242d28b71009645e46b686330bd221a46ae84d91a2e18f429b82130f52306a203c425184a21ec611884f174e2e341c485a511de2204613862b108651cc5fd863316e100c62128c2510f6308c4278ba7171a0e242d292d316e219c401888ef1102309c319884317f500c62a48c1d0ce216949698425184a2e34161884f174e29b40028bd5080e00c4421820f1dfa077c2f5403196e2213c5d391790061101e2128c2510f6132c611403190f6308c5fd863314e6378c535823914e232dc5368343109e2e9c1c482c30fee2aec6058d5d239e1ba401886970d3203e446584068a931094612887b184615241614671884a30945c682c310f6308c213c78f0ce1109643d8c23109e2e9c5c683890b4a109435488d125a60fc4209842716e222145ea8bfb05da18cc825834314da22044498783183635644368a1c884b21ec611884f174e2e341c485a505861a343598a7b17f61094170885d0f061ea43d18c1b183a31b444086330c5a2dc460581e5282226642584c6d8e32213c5d3821310f6308c1c482c30fee29b45388861196e35b44908b7127822efa630ced92609266616880748ce330742a4c81d161d132e47784ca86db449438088e285870db461085a506da30842a48c25058621ec611885905be5484587454986da30842a48c1b0f5248122a4c2c306da308433885490ce20db45ad8c208ce30db4610887b1846213c5d383f1082628645ea86b70b46214c42c8783094e2e3438a8389042618ac338496192c2286435b85a30e22129c42c496196b615262d19205260a2144898436d98c2309443d8c2311ea44ac613407184f609d41b680130a923cfc03842c390f6308c4278ba712c20b0c6368c7b133231bc6134c6d9332309c63785a518412d5e22d901893330b0c2348467002644ac6128db718d90b0e43d8c23058612644cc8b5708d2004c2ce8c211a7623ec6124b57984e266443d8c23191a21449028b56991b3084637c87b11ea308a4ccc999184221ec6118c6f184a287447a926498df2664636cc61184126664cc82c32362309c24c887b184623bc6128b5ba40e23425abc8ef184926665c684a1093a21ec611884f174e1c4c388862b290a30944cc8b0f91de309a4ccc43910f6308c508845f177e2f5472d8005137229b46468ca5112608a460e92271835213e43d8c2316b631b461088ef184e09cc4278c1d0f4e20744cc8c1f16ae119c637849d09320cd470e9227161d31be4278c1d10f6308c5ad88ef184e31b46108ccb1912363a5abcc6d184221ec6118b5b11de309c4278c1d19963224590c81d08f65482427cc6d184221ec6118b5b11de309c1398bbf16ae2c843fb8825102e208c8d88c1f00261c840ef8b8d0f1e248465b8a71110218ac38985a3109e4adca8c4b2198da308443d8c2316b623bc6138273177e2d5c590846908ce32248d88c6f191a270453a8c8f09422e34389878f0c562202647c87b18462d6c4778c2718da30842348c8910b131be6368c2110f6308c5ad88ef184e09cc6498bbe964331b4610887b18462d6c4778c2704e62efc5ab88eb2a42043c36082df181631bc6478b710c6222045358c7904722c84649c2311719323e1d181e5266d2c866058bbf10f6308c5b88b211d8e3bba646c43908be3d1c5ea4c898b3a168c00992b7285a119c16f947a990b118ca924c7b90b23082638c7ed0c8931be3c18c6d10aa3082636cb5b18c321ec47d8c22989f06649594b5f9d0a45fc5af888c933321c44cc8e8522fe2d7e418801296b730940d88c1f16b6306c3ea8c25189e025c5df81b1183e2d6c60d887b1846108c610934f25fa3cc49328bd5171a29a460e887b18462dc41bf8f3117aa4d3c5af9264989f30945ad8c1b0362307c2118ceb10e223448598a7b053e08643ea8c2125fa313c5df83970f8202cc85a885d06ca1dbc5564c4f8362307c5ad8c1b084621ec611934f25fa3cc49328b7117aa0dfc5c68a69183a2d7e5af8c79291a147c6054b5f94d6224c662832896b706c460f8a1d24ca2d6c5aec21f25d52d6e6b48bd510f6308c04b8bbf171a29a460e8fc311ea30825acc0f11a022a9a196c1e50c9a04e495b832c96af2d5c43d8c2311f623bc62a8c21184e09cc5df837d17192d5e5d3887b184625861c48b8c89970ecc6138e7f0995224608188e6910f4aec01a47e9932a1fa242dc4a709520cf21dbce6f1eed05fe68a8525189e30245da868710b605fc74e888682ff05fc5e682eb0f3e1cac1db850f0b861df411482cf222618a407a90dd069e1a146bf89b91d02001462848878cba2dfc5da8bcd183222446288b59110e2d5c4dc4887979a2dfc60c80ff0a4a313c3438bb522fa221c4b04b5994262d5e6a383431ae2230c8c74961979a2dfc2928c4f01fe18cca2e843303721b4a448c17f12c1216e5da8d1518122dfc0698525189e18cc5e682eb0d0e1e7c395885b1122053c11c8b57183203fc1a78ee10c212d5e3cf8d1518121494627863305d6034c448872b076e143c3be8229059e0d3c07a922d1a45224663c814e861b0c344484b4f969e0f925a9cf77244d2d3e987828086bf0d7c8dd4b4b81e217d42fb84ef01be) (ReplayFast.packedGroup 6 0xffc5898c2c811f017c018404d90ea0362015c1670799005e064801701024e4c0648079005604942f6808f15f60bac0268017127e3bec6ae948b21220a4a092c01b0a4a032447881c71a4244fc5d740df83ee0a6a062c64f0f561342026d13f009a006c9b680c8809b364c026801726b501369c98017019218fc03c8c9f1dc500ae0268d1500550136026800d002e0202026d27f00572b6c0158f03002e30046018d930fae0032015c1f117c9005e00b80c900f2006c292913f2139005e00b802b01e210dc2de89fd03363d0c0de80df02da092a015c02b002e22d4097830f196a1f0c1f3804d24fe493420780c4809b22d4819812f024a02d40268cb4825f049400b88b51e0e1ce41f187d1099204bc4929028825f049445a8f0707c61ce43e884c90602192c14285f8824b22d400b802b031e3c1c09283d51aae13a4097806c87ab22d400b802b031e04947838301050b45247b781c78bda0322092c0170056063c2728124831f22d41878d67196904be43a830f09924f1a092c64b163900ae79e802b04ea049432585ea824b00ac13a924c817b16c49c7860e809b192c58d402b802e3cf445a802b009a3c1c05a83ee809b013401580171e7a03c445a887506020c3c3e984c90bea194c8a4902b01790136015801701723cf445a89830f963f8c942928b10ea1ce405a91288057013401580b98ad61f32015c017116a0134492802b2516260a026cf3d01e2193c2fb402b9e7a03c445a802b196a31a46ab402b802e01b443a92af0189005e04780b90056006c00b402b8172023c45a802b07c20f7c783804d01e205ec05a81c705921f342ab877b0ad617ea05cc8b500560f7c0268c7d0e2e3c1c0bd803101e22b7405d80b507ae10e40478afb15722d5c22f9445249204947218525001a47bc05c9280824b18e44c740b985d616c443588f11382296ca85404d916a00ac1ef8f0707c240cc39d85bd009a1faa015c8b5005602e4819873b04fa037c6e48ef513b24ef481b856725f6004c0e0828481bf09f42a640b995a202e4062c5ed001902e606280b9092e38ea062cb57116a3c1c39c855107ba1f4205cc08f15f6117c0158ab908ba2d5c07880b9116a0c3ca868cb507da1c5c13a87c701be03147b784450249037e92480310872037c9d180db00da04bc2c1924d0ae617c49e2412f99aa390c8f7812f15ca4a0205cc8b506023c1c0c7840d288a362405c9258831f00ac45a808f031e21cc0788ae31b123f8c39192fb059207042a68ef50ace0a16325870c831f22d41808f07011e40cc54a8b2924b203140e5818f05921f3413a83d505090b26947842c831f22d43e390851fc615ac2b485fa805722d4047805f0b7a063c819802b0902134c16490851fc6153c925402b8b7a22d45ab93ed0aa61a9c933868b251609d401583ed10ea3f12269c8b50b7a40cc047869f0d121554269864b0ea9134e0788653151d023e04780c8861b1cec18641f98e7636e2047c08f219217b2047cb1f001a006c29288f31df6023c45a81f90ee22c7c006807917ca0e7c027898515764e8439c8e971df6023c45a81f90ee22c7c006807917ca0e7c4c28abb27420c1c39c887909a63a0c50a4abb963e003403c8be5073e26140278efb011e22d40fc8771003614948ae83ad048a376c84e41f9963e003400d8aba811f2c7c0068079011e22c42378b0f180636640fc4b0f80f23a8255dc52500f223cca128be4811f149458f800d00f223cc0478be48ee3024481a44cf899e1dc405f8368954f3b540364a15a5e61f224ebc2ed02ce25aca5d453b8db22f7a1e9c53f0a76275a1c2c38507a5279e17f836522d22ab24ecc73b1e452666398872b27420e6455649658a16004a48cd2350c21221617887ae90f729ac63c8a6d05d6279c4f280f51231213e3ec863a8de722c401c46af881a0c0414246718e721f22038c0710f9100e601c94430de500e667c80388a930e5c17f836082db27f421b81c903363d0a018c87b184600c45f4890102d906de0db81b9216105b643d8031184205b44ec8bbe884f0a1c7e144258b4a33c2203c7e10fbe18ea0b6c16d174e00c45f4887b184623f447b8c25226e309a0b6c87b184600c45f48379067e30842138425157623f447b8c25184e49946b08c1d1e622f5426a8c1f209a1c840b684070c5a18cc6058b71025a0054a0b8c86880f21ec611803117d20de4203888082db10ec1f982eb14da29ac1a189c718f2100c6ef8e79064202641e580cd036605b44f289650b5a1eba213c03110f615245fd84271a26309a0abc15720fd17ae07886af169514de2d28a14884b00c45f4887b1846109429b44cb81e21abc55344258ce22efc43d8c2300622fa41bc84cb2362169423d8b8d183a08c42128a6b18f239e40398bd4884b21ec61191b10996169423d8c1d171a1e3c0188be90ce22efc1bc85eb1816220447e862d084a3092338c4cb006221ec4ec45eb80622fa443d8c230dbe14da2f4c30708d62cdc1f7454998aa309229bc8f7184d132e610887b184600c44808be8884f00c45f4887b11ee308a203cb8d006221ec61187830f2a1e3c60d8c1d0b4a3f0c7c294c88057164416881cf005500c62038c27006221ec6118c2111f644ac61244259a262fea203c03119190e261ce83071a810b0e0e78591002500c6161887b18462e342128c25084e)) (q (ReplayFast.packedGroup 6 0x5e4018454b8a9600c2356c6ad00611bae37580308db71b6c01846d78dae00c236ac6d500611a9635280308d471a8c01846a18d4200c234fc69f0061154e2a980308dcf1b9c01845478a8e00c22aac5550061153e2a780308b97172c01845c38b8600c22dec5bd006122a64548030916f22dc01848b3916600c2476c735003a144c927429390ce0a4a450c025123513fe45089548013002427f486385fe542239ec73d21c102be43180ae91970df459543c1a2560f0244ac08923a120ee39b883a9123517c1cf488d820a22420ddc6c703750a0e141838082fb1e8c0be48899142547a43fc39d2895080e0d4820290eb227449e441d8b621072439c7a32185205e9ce83808fff18fc6f04071916a01c2104c64904110d7e2d587fe86bb0d741af452d804a2cca255c4ab0a59000e00189908adf15bc63f4813804e232a3f5c02912651f4e01489148e730c144cc46378bfe18da1c4ccb30711144639c85108f8f1e8c583456d860215b2235c30708d51f162dd91348f870e5c4d647ad903e392a3d5c6491d591e363cf8ed08ef7192478042db80d60b6a3b8cf3308dd1d9e2e28b30857316ec15c4755903a489a398c6bb21ad0e9e1d383a489db1b8427647239e5a3d12268c4d108e11c7e476839e8e1b4c6415946d9a9da0aca055c0ab078d1a2e5aa83808d074afc1c0467fa98614ea33ccabd04ed194ea6083ae8c9f51d47a2464b9f260e0231fcf2f1e8918e662f82b28147028c1e3449b8382126a086c10d07ad17ee4d383d48bdb1a0c01845e98d1600c22e4c72f0e62046a2bfc78b0ecd125e1cf827707ae1e3424b400d801a2a4a2b4c00d201d159e0068a9a80b3003402c4551801a315a2a6c00d142d149600690ac86ef00341bb403d801a00f2274c00d0afd13560068e4889a7003481c44d1801a5442076c00d01d913260068a96865300341944431801a10c224bc00d19051256006934a892700347e84481801a3a8a238c00d26bd11be00693b688ab00349ac4445801a504a216c00d28dd0f8e0068e2487c3003491c43df801a48ea1eec00d20d50ec600683b087af00345cb43d5801a2b3a1e3c00d17e50ebe0068c40875300341d743a5801a2f221cfc00d188d0e060068c4c8607003460a42c3801a3012159c00d17610a6e0068b7a84ef003461c426f801a30ba0e3c00d18a502be3318669036a02ba056cf4f0b6202b4802897712f619920c7c00d078d017e006818f102e22b402f803108aa397455082b3018a071c0398d99049609bc5f98bcf17d62ee45f382f30e321e1c2d889e5137228f4536867b170e4efc1188b0a84df205c0c78455115a397455082b3038e01cc6cc824b018a017c018827705362f8460b8bcb186216c41bc826e853723f413bc00d102e063c22a88ad1cba2a8415981c700e6366412580c500be09dc018424b801a0a6a0e3c00d038e205c550824b0537461c61c42938e3a1c7c498424b915a1ccc6b791cd2361071e0068aa1102e22b472e8455031e017c018875b038e3e8c26a80c5049609de60a8c2f0b621c6424a424b9542071c7d188ad09aa092c5f088fd179d092e40b8aa1115a135472e9299031e11545508439115a135402f80310b62031412582f304ee2fac38c89e5137219ec142cca5170d09de062837911fa30c4137c71922ca2e62125cb09179507e63b087ef03e3059431d41c7902e22b4554418f902e22b444688ad0e5a205c3e48ac300be47f42ce877b145a421c009847326b905de02f803111a6169438887130d1a1924867817717b62eb46008b7714ba45320bbc05f006205dc5518bab173e2d945d28ba317020e4c3c788dd11021ba417d82f914e2034465b91cf15fd05de0bb8b8517b22da45e8878f1ad905de52e82ed00be00c49bf88dd262104be0978089011a11bc18388b100be443492f82cb0bd105b6006938082a3167c298412fa3624fc2092c00d214903160628f1500be4d5206cc30f02ed031600680c50062225492480d9189a205c7ec928f111e24048bf8bf481b30314238838080e301c43e540c99026124c52c40c580be251406480d902f609f439d8e990192017c4a280d902f60c3c0bc8175018a3bd433f873b28ee401c03680131d7e3caa06cc88f0192031413b40c980be25140648da30192223c2e485551a9a1a22064c05f128a223c18780c907da362413a85cb1a9a2432064c00d00be251406492392516153c66986a114550326006805f128a0c3c44780c90aa61f141f78b572471032602f8945111e032434581f90b950326447805f128a0c3c0648cd91a9a28aa064c27521de0b443e8887305861a2a062c05f128a223c33a80c902f61ce43e4888f00be2514064817b0e7219d40bc826f00be2514064817b0e7219d40ba858f0189032633a805f128a223c0fc40c595c215c49e3806c80f3226c3354055821e21fc4128012803718cc2f085e301a224ca00bc2f321fe37da008c303096500368488011002e071c69587ad163e003200bc011038e005c14981c6802f003466d8054801b003403c8e948023031400d80171fbe42440084017a272006c292864f038e390c0648deb002d03268489280802f005ca4381c70db22ae47b78ce902a1031689c864f038e17fc44483a90096031400d8011838e390c3278889073e005c1d28afb07521b6429280c900aa47bc33c801111e2) (ReplayFast.packedGroup 6 0x8d499987351356035410b919c831f063c48a429f852a364452c86c90fbe1d84a5c418f81b60b0c2d5853b078e003415983f3074a10ec1bb904d075e0f5c0c7829f04ee3f0c1038e331356123c7589332853f1c84294418f87ae0b0c2d5853b078e0fcc82683a504de134ca6d400d874a14ec1e3843b06ee413406d82c3075e0f5451d816d04de134c1ab913712364d3c3ef87e11e8a16ac4b589e513922a0c4dc8a5907e2234453d8375031e328c114800d053e4822006c87110da16ac19a83b1001a271252cc3cb0792059c0b287b504ca18ec46d86c90ec128ee29d904d01b60b0c1d78a3b14ba3f0c52c83d694bb04941c0913709a928ee10f8a3b024a0e043fa84d494770f5c29d904d01b60b0c1d78a3b14b30e941e382770e4214a42d5808f12360f8251dca7f0a6e0f82516c51f1c2d28ae394879c92ff13646e94217842e25fc4914a17887212c425681e507511dbe0f186b509621c3c21c8d84840b0b84428924d153a078c38a41c38f36326206dc649142e05b413783571006330c3598cc51e621694436886f10e236d438a85f7034a14ec27784e5038608249828acd1b2a079c14e82a1078e0acc06d83d7040a217442c876f0acd285e324851b09e604941c086b31b6928566339403257928468a682b293b305940b38b0291db0ec419b45598bd21a142b5855891bf0c3c45b80131a624c3c46f46eb91da2a343758a4693a3172c34049ad87460cc40cc875310da31d24d3c3a507ae0dac1bd854d05361034180938d066e28ec6334999889639ca0fbcfc30f36264c0fb8d3100da05bc1f24991846252f24c1c761109d25562dd8f9c920f1a342f048df82f60fba427c7db109d209e3c1879b104d175e2eb8a04907b11641f3804f1e4e12b40ff94689067421430980de904f33f413b42a98f460aa239bc6eb0dce004a36cc36b070e3e5c14d46ad9152232446386ad14311a1e1338686841b1c6c133820d0d0f08d44a14667870e0a6a32cc37723e918e634094550061183e39b9398899f0f741eb44c79132202c40687b30cce12360b3816513a100ae44c87b50056243a23ac89f139e119c29f866288d313ec26d8c8088cf273c4f290b905f2244a185c9530f7d09e62338ecf04f20c2c43688a508ce11a49ad881d27fe5482234c32b08ce11d44198013061621b423488a5091a1524238448d90661dbc3a992cf08e20e5c88c8dbc88eb0c2c436846708ea004c3cf91f688eb0224a904469903a1d54a80879b23ee08fc3a894030026131c01f85191b7a51e2233c9d5061611dc46f8475114a09e494491bf26b510664ea8831091a10621abc3af073e1f54137430ba21227544188584809b0e64026427986560bfc4568733104e1f2c18591f708ea40bc13c84cf19350c2e39988ad104e1f2c18582ff261246c48058013258e161c728923f050e1e0414e835706690cae19584690a6e2eba04ac79f0e560252195cbab02ee2e8415984670c1e18e4195451b8a3620f231ccb9f00be2eb4390808f113e05dc5d088a526ae2e746618ba30b5614a45c0460f82ee2e841598f31065502be4e7889f06ce297c17b83d3015d11a615981772a29119e15981772a2d029639487271a8e273c7028e0d06ba42e405287d282ef119c93e8177225648620bbc46726ca21bc23486e502ee04746a1417788ce119423480892a421fdc9b282b310e23a0c5b28ccb03be1b949ab8bb3025e49f45d2863102ed11a6234846708ca4d944aa8b81025e2e7c436927d175a0acc551808f00aa004c5d282a7285a209416f85b10d823c6c5b293630c6222045368a6b04724544307860d01f213e48178bab14be0be4473446988ce11949b28b8110da0acc3c78bab229e332c970446797020acc23389830a9a19643c78bab0b4a2c82233c2b308ce11a490789070d0e19644c886390db220c494449918f064e9c907490788ce46c490785990cae486a32cc983173a2e0432c8a6d14e229ac65b8c79120e01cc8f44907811e017c5d6889f1702241c21c8991174a16c44f28a5f0e2e3fec5d5879b103a332c9748e572a42462c28c87509323017c5d686df021e4ba43fb91a91755241e047805f175a227c1a5834d194a08a407a8bab0eaa3fec4f285ab0b622e8c6ba8ba48cb30acc44082b30c562e744838baf13222e94318862d16ca19645d1499180be2eb401c84e10dbe21bc6e38b9f0c4203d427c898f17564ba428a920e931f08c4a5f8a30920f44ac420870c820b04144834983a2561c324aac4651be9253e4118a1086eb31641d2837507ad25161a28b52927f21c4437811518ca2d1c7d3493d90de18ac36e86208e6b0bb492a404d8e5601321acc7a305fe24cc1b2836106b21cac39a82e692671cdc11f93de924b017c040491b91524d3a48ac6a3121b22a446348679152330a431cc951dcd1ce62d4894e8527219414940098f1200221afc39710c50d1e31e8ecc815f21a405741d590ce0d1a0ddc1d503750aa67f282a880ef1e7c03b420380ce080a038cf3d00e10d7644f835e86b30d641ae46f58e5e1ce232ec65d0de922e632e88b88d7f197435f46898cba3d0a091c65d0245024632e80908aaf19742ab455b8cba156a0c0c65d030100c634480308d031a0401846858d0a00c20bdc17b00611a9e35380308d571aac01846758cea00c20b8c171006105d60ba803082f3))) (q (q (ReplayFast.packedGroup 6 0x4a2c03684af02de0ea44d6809f169d0dc61d783a5076616ac3488f4507ae0d4c1ea8277079608c4057928b147a238c6ec89a70f4220fc2c88909282218ac31e829b06061b14305435387aa1e6c4138277015e28f210bc12b030e04940408185042e0d4c03683710f520f2e2d1885d10a60b7c9e980130b22163c1f584aa86e3168c0ef81e500961ea427887a110ba054416f858f00250d4e17082d18b4a394a10bc185024a061c040800d0f360e340ef8217129a01b210bc125010206d63958c668313049404083af07aa1fdc2b4879b071a215442981ad05c2168c487806d030a286a0c3c12b11760f820b8c2c30d221f8c3f285ab113e28845048fd712d61ca429682d082570494039800c8213500c6f3400d81b60b0c1d283af07aa413429d8377001a085c095816d0702042404781c30d2216ac13b872100b225dc51e897b02e20b0c04785ab07ae08c46b5876d0f0613e42d287a10956449441184d92362004c108941103be34342164171900e20243d989d9257104261d7812b07021f8c3f283770a76413406d82c3074a0f547a2844b02121a4424a88c102a904267a2812b070205b410b800d06ee14ec82680db074a0ebc08481890f360e340c387270e521ee4395879b071a1b6c0ef87e30fca0b0c0da89c9117e282416880c70a5a0acca01875107d64adc03686a502e206aa168c2c312fe179a0c3c44b10d6267c0da87b5030e47ca0dac44b11820f220c3c96b150621ac4cf8969140a1b6c3f187e50f6a099446088bf1d22061c0cdc5c318e50626084853b074a3d1422583af02560e043f187e5042e00341bb904d01b609dc2b48721193a47cc4b4886b118222fc51e8a81140a267c74883c9036a09940c385ff0c1215e43b6823107ad061e36082c307aa0c0c36688750c8a061c2f19411085904267a2812b070205b4006821706ee14ec06d82c3074a0ebc2d385a90606066c436887106e228b413b856902121ea43d09275031104262d485af10ca112c1ea87570ea2081c3c183d70462209c4cc8ae7147a29141bd88c1138e27043438e9106a6233c0da8108831309dc36a853b1e8a112c16183af0ea60b440f2829b07961a8469f85ed094e12a40cc8189066e0aca1e5c44b00da0f5c1e58aee85a30fac03682e113ba2154168911086e3036c16185a906061b5400682170d4a169480b419b81b60b0c1d28f45025605b410b800d06ee066c1b843cb937226f40028cb70566209ca0143718b520c0c36a85a706e217a434286a10d4a01b40c782e10c52188464886410e0647eca5990b486e316a418186d50b4e0dc403481e30d4a1c3c3408641031e34f21b8d1df1a85066e16185a906061b542d3853b08960e0482683f106e205840cd91df079627244dd86290312188c15986411cc20a6c13b8aef07ad0dc636a853b08960e042f486850d424adc0c782b3000a26e41b844cd904e0f5a1b8c6290c42190407a829b06e20d320c7c4cd2079062629d816123be1d7431189c90c8226bc4df829a8257003410b83770a76413406d82c3074a0ebc095826f09a61ab40c785ab03110a5e4528038831f112c8958f44831321ac4cf87e10fbe22ec420848507aa063c1e883c9031219145438904831f21ac4e088bb108212140c78f45114a44dc01c82b30606296c14d828d8b4a195ca39418f8f6a0a5a095c8bb001a085c420848506ee14ec82680db05860e941d783d50e7e44ac3568f450b56112c330812b0536079414682330aba15942b193051cce0e8c159818f0f720a5e8f986cb0d9214820c7c44b0b560a5c1e8816907aa15444828a4b031e2a1214bc9c91396282452685e7019a1542146c289052e0a3453d83c918c2271c36091f0825714ec1d2800d22563d14225821711761ab439f884106ee413406d82c3075e0f54095823305120a5c1468a7b079237a44e482b3135e463a095c00d042e198429d83a522563d1422580db058622ec35685ab108212141bb904d075e15942b183d706f619a45418a091376179c2f0812b069919a61bd844b0b560f5446d86cb0d9224145428a890ec208b47a3907913721c9c3948d471042032c2f34661a2563d143fb85690f3648122a8c3d51f92241439387290f3a2a12290c2650ec22a1448242338b561a743498165092a272451083d10f7619a210bc00d06ee14ec82680db05860e941d783d506ae04941cf83810fb61f6450e912b10da21bc43888a91e8a021422582171bd2108c3468a7b0d6e1ae424a821f28065054541833511b60e8c36086c529123fdc18193a30a41085e29d83a5001a04941c0912b1e8a112c04280db0586287445485ab075e0e7c3ec87db06ee41341ea82b3046626ac2a68216857b1ca42964233891e4ccc39387290f7229da10bc44b0fb21f6c7e7884f042e0fc4468868d092a27245258a8311b6212436586c90ec209941e882bd0cc208cc3df8727122512562d58fd712d61ca43dc87b71226273210bc5ab064203340aa818f9fae28ac4b5415593922a0c52c400da09a036c1d783c7001a15440c78357024a0e7c1c087db0fb2135439f853b05660fcc1d2843b05860f5404785ab012a09dc390852926661cd483c89ab01aa08d40aa8e32831f00342a882b30a760f1c06d82c3075e063c0b6838107c2023c2d5800513721f9439f83f3074a10ec1ea8c9704521d5413b84950e42) (ReplayFast.packedGroup 6 0x129c50c8d3f12c24d9c2c58572840b00b40d482030f52519c0b642038b3a36ec42982e10b1e01b42b884aa83ff167440f920710a61e6c0b6402d815e0ebc016871709a61c8413b81ff03521e6c7e190f70a0507fe3cd81fd0b464c141c08353071900b618181ef0b5200b20f7c2c303de05d6359817483df0b0c0578efc82eb146c0b6402d801a02bc01693f104e614ec0ba82b2805b02bc006802d0566108c3e092b702da07bc0fec711094e394a0f7c5711ba61ea469f885305be20fa016c30307e202bc0ba853b2516104c0b683d728220a6c00c80d3070e1a342b88d71141e1ea44da802c82eb0c4c1f8800d196602bc1d783b305da4ccc4d581ef02ea0a6c0f2839d1e364cbc1708013086a044476f81d083df0fc450c85a30d6e1c440f2829b02eb412c1eb40af801a0ebc057816d09a605d4a4188d114f61bec37c920705c216440f5ccb3096105d643881eb00ea118416f8175260a23442d181c506c218f425290f483d74d5c7a2889903d60a6c455853b115221c413783030b6207bc659865d07ae077c0e68d3506c60acc1b582ed2666084c4d5831f1a2e0fc466282c283df0a6c455853b0b3a164490383d71bd2234415983f12666084c1c392ec83d722ac29d88a910e21b0497e81e5073a3a0c1598e67265e0bb498280750026430418192dd0c560d8c07a80bc815f02ec05741758df6231425840bb943a21b42d287a918ce21740f59304815f1ea40068cf7070202bc05d801302430b7c6aa40bb8dca4f4c3d040af8e560e3414581df039a35ec74789410ea50066006830708b23ae40b68019116e02bc16a92b307ce05d405d806d05c209b413889df0026172c2c8858b0d0102ee22c8307116e02bc1f392b305aa01ac2d181870502004c0ff86d70a8e0da438586810c2e4572057c8b7025e1164183928b0b4602ec1f78179015e457436a85c303561a040e28547002502be2d1836306d2128c25281c502421c4200cceb9001a05b400c928b0b4602bc0d581c500ea50220e2c2df059e21620d5d28b0b461164183804f06d2129486086190e2102be94580af05be1ea469f40afa516168c75c812f070206ac38881df094e02ba0d5d28b08b20c1c09084a3130a3c140e681898f360e32090c5a31a7e216463b879b107d02ee94585a3081e11641838187050202ec0fe830906d2129409081cd0e21061e16f82cb10b102ee207828100ea07f438884a5009d00660068eb902da1164183801925660f9c05d82e105be0a040ff883d06d212a40e2915d002601d469c40bb88b212c40f181df0d1202ea00cc00d1d7205b422c80190962078c0ef80bb0d120f9413881868177116425881df03c602bc30a808d060e46dc165836907ca048c05d40af80261ea46dd401990da003475c816d015e116418382e105be062400c822105021d4c7e183e510a2091480b836900ea457200cc18903c60b7c43680af08b207bc009816f07ca06ac06f80190ea61d5c2f8820483df167480b85910f410626170818790da036e633806c815f11641838397081a105c4ba84af095a0cdc10f821d03be0b7c140840107ca22dc09180b4801b003405788b7030e080c50e8381024a036c20687a903121a84352952303dd06263d488b706e216943d0885d058a004c36b858b0d02443c2e540db830e003405788b7040628741c08125011e3d140c483a5075e0acc175854d01b61a84352928b00da0b840f787830f3609dc1eb8231142e39c20f7cdbb10ba2d5c89840db874a0acc057808f1e8a061c00688b7040628741c08189075e1f9409288990766036c16183d503de008414d918f136232dc5268371099a0e3413b87212a4e169c2d483030daa1a1406090dd078637621b8c6db06a7077c790434b8b3a1b5c38842d5916e0d2a0f7c0af011e3d141d281ef08a6114421c82b3030e003445b8a1d070204941d783d507e2102450d87610aea0b540f288e300260d2e0bc86db07d221dc34242d585aa004c0ef83a9095d0b5616f83a9095907be0068187040602bc45b8a1d070204942a683a50566023c7a28189075e036c16188c105d622dc50e83810fca07bc8c782bd80420a6a10bc727057907be45b8a1d0702023c7a2889907660f544d889ab149a34cc63c88db06960d3436080f5018225a439082770f360e340bc81df08ba0742060c5a710ca16bc2d686810a721efc87681ef0181080e0c380af001a05b43518eb8830f02bc0478f45001a061c0dac8f3078d02be00680af030f3cc41c041718826234453d82e1240a21746dd93a50e0e04ae4718012815f036c16185ab001a0ecc1d283af07aa020409287e50d2204ac7a283d7030e085c50d8dcf06a605c40f181df071a09dc11880af147a376427c85a510ba12ac170934682e30ebc1d280db001a0ecc16185ab010204943f2869102563d141eb821707aa286c6e78353030e227c1b8838d035a05c44e781b50536080c18186c50cca198c0b587b71975080e1c688bb0b2e080a0b8c98d02e1080e22e80891672190427685a30e1e080c35f4171830e04941d783a501b600341d982c30b5602043f2869102563d141eb821707aa286c6e7835306e20e340d6875b124627a449687dd0fae227c2d289a70f32217416a81b50536011c03b941104ba0acc360822d05d6254c0b88662836b169442e82e1071a04a40da845d0e56)) (q (ReplayFast.packedGroup 6 0x122a0aac1530586330c454800d003200ac4688f3110da165418185b126ae3d141e3853b08820fc428d82b305da0ebc44c83d504de134c3ef87e112d605520a9c02b02a616ac48641538056234400c83af02a6106c15184290a763f0c159826f09a60f5c7b483c682a7169400c87a329910536388870b25ca054c0a640afa86e2162015c02b237e067435186b3058629ec1d781751e8a00ac3468019078e003413b8569015e07f436281db060507f6390828907aa035c0f8cf310a75035e2d588990882236c54089cf06ba11d2057c3af04ee1c840ba8f450ad2067435186b3058616ac53d8289113200ac3468019078e00343608c770dba02bc14c82a101ae0ba413787df03e22a0446d84390882370429d41f18b560f544e78475217214ec0b08af6833b05d40ce41eb9ae20a6a0edc08b164a04542124175805600349ab88230f4205b2015c01900561be40ba86b3249a0f8433691b083131e6c7c28fc282eb00ac37c86c10d1a00641e383af07aa0b0c0c486d50dbe01d4370889f0b563d140ce8a7b05120b7442c885d0fee3ddc13b87210f5209bc3ef8174833b00641f04189805600340ce818926ae46c440e816d0482489a0c4c3af00320f1c01586c10312227c0ce82c3060616a437c868d07aa3d140ed8a7b01ae0a2413784d30fbe3cc429d844108ea2a0446d87f70f46214a0cec02b0df21a3400c83c7033a062604786a303123d120cec3af04ee1c8416183030b521b0400c83c707aa227c0168f450cba15a49e988530f5205b413787df0fc205d6798853b088211d48f8402d801a4d5c8d8816d104a1e82015c00d005607ac7a289d512fa319c0ba802d0056035c0f58f45001a4fc400c808f03de27544758825002625f429d82c306061a341e3806d033a4a9414d9453056604263d4810883df01ac03386be83d705d4016802b01ae076e1c0801903690626479838081af1cfc16183030b521a3400c83c7108200341d783d511764d5c3518a7b1e623d1444f82890a761b1422080d705660fcc1768233015e0d743dc8a25133e0f2206bd34f043e0892015c175058600b418185a90d1a00641e3800d075e0f540b6826f09a64d5c3518a7b0fbe1f847a2889f0d8a02bc798853b088211d417682fb05f22a0446d87b5101a202c2638a21144a28244cf80d7079a00ac0f840d78b520fdc1fa86470fd61dcc4a585e70376035a057c89f12d62884332866302c21ecc8f98439088214ec18388ab21dd00b60ba82c30d1a00641e3800d075e0f54016816d04de4d5c35187df0fc23d1444f80af10de3cc49a788c90a760acc1f8844105da12540aa40af815e048631e8dc4815f451c212402d801a00b405785c526ae20fc3d040af801a006431e808914f602bc8a3811510ee3f4c0908627277214649e440af8b4a479a016c00d003202bc009802d07c104861b4823b059e0b047e986230e062162057c00d003205d4057816b07020f1c044811d0242062435f857107c227544be88e905161d5a0c4c1db033a074423b88f31e890486006811d02ea006409081db033a074420c83e082431e6c39580af02d643dc35f40af80d6019c35f808f07c10176395879b148d00b64ea8526803307bc05781211e4200b409088d102da0e04057800d03be079400c853b03120174232846109421ea4888405d83ca078c2e7805d05660e5c17f833514f208743a18ff727463dec633405d875e09dc39081e5053623441c083ff07ae017418185a904090486016800d075e1a3409086a314f61adc35c889f0b560b840f581fd03ca1c1c14d8b5b03fe12b41b5839707ae0acc06987a904de084c2e682ed1b2614ea0ffc1df1eee09dc39093570fee079414d8f450b9e10e422c84611966127c667853b03fe0acc17f93b5012e29e4a4481f501660d920ffc5ab113e0bb4069933323e6281436285e3060624f446441fd824229ec17086a30b560034346802d015e0ebc2588df1096a116465982b3073a14ec2ce81ff05361c4c13b80d30c561c84999933a83d721746dd870703d50486346802d0b9e0034062816d070204840ff872b0f36070c1c68cb31e8a077c25884af05c20dac1ce839702d60a6c15980d30b8a0c0c21686c51ae2453421e8a050a7613e44d48dff217205845a7416b8d421a94036412184ee0e040b6802d0b9e02bc00683af0b4a1ea43d0941110ba0a6c02582df00ba0c0c21681210e0a05ac659883f095e023c9f8827306d6284429d416ba8220a6c3fb85a50e420e043f187e5018a1a341ea8575129e163c7a284ab040613640c286a51c1a286c32286c5140a373c69982391352236c8a880ad217220dc0b541218a6a163c6cf405d8f52169442e82df2822012c3d082c50c7a3392016c0af005a0174a33816d0b4a1ea431e885d094e1c4a02ec00d005a171413681fd005a02bc00682c500ba118424c911080bb09b4006802d00ba214c42a859d05be128ca82801280bb003401681fd015e0b1413693d3024207f401680af001a004c8ca801900b90b169b2846511d60154a1683c1051707d488b426d8f5207f202ec53b05360ebc13b872107ae0fc4046894f0b3a405c388870b09361294253805d10b2477c2e486170b1617b42d582050566108c45c8b50840b034c1c3873483fb00b4057816d1432168ca04402d815e00b42ce820503fa1c440b694110936) (ReplayFast.packedGroup 6 0xd8e239812286a7039c1a943619e0e496419d435b8736188a1abcbf7071e2e6a1a9c4ef0bf90c2e1ba867b078d0c26477888117660e2c5be42dd804233d478d41b983722d8216ac23f06110b2e3598a29260a21bc034806b04110b169ab8c4485830e9432c853a80df3ea455a806f1c590a862a9868085331cb439d911e84db1a840b592b705c2157c25a423b9166153c3e840dd80e203720fec8b7081a07f48b78b57002605e471e417b844a3cf40bd422591661554338421b84ea4f1c5ab86751d5107ae45a85530e823bd40f54205a51603620fec733105207f20ffc8b30f9205742a7806c83fb154c3e441f18e5625b20f5c16b0b9607a62a986d70d0106d61d288fb11ea2f2c5e68165914a2d7a0a9c69f0b7a21f206bd34d10de2872042cbcb025e2f8202cca99189500ae5ab83e8801b00ac1ab8125070200341618d13036a344c7a286b3073e21b443780591a263d14359864d010a23e41e38aeb260902166898f450d6607f202cc5f509ea4c140f4400d875e00ac1cf87d90fb60d5c0928381001a0f5402c83030b52021406b827703d63d140f888ab115214ec26a884702a61b1444c87f90e4216a4176884512d647cc27e8a2110561a4c0b290b883e30034015812507020ebc1cf87db00b20c0c2d4808501ae06d40f5c3af04ee1c841ea808f22563cc44c483a1160a229489b89d5113e0f1c3468839056623a415383f305da1b044b587cf144210fc85c8a670cc5035e0158059001a0d5c0928381010a1cac04a879f1efe220c3a984d909e2139c27c80e101ae07ac45485cb10f107ae04a8f450606173c36284d519664c143468a7b190227740f2842c81af086c53d8204810b01640158357024a0e0400683af011602342ba826d1e8a021406b872b0a1a11f43cf8f7f210608fc3a980eb09b213c4273823b01be4b3c07081eb0a7622ac5a6928501860fb20f5cf4506061b1444c85a90b9e0e7c3ec87db07aa07ac47c88db078e10e44158f1b085a09020f5cf450d8a22642d4839f0fb21f6c1ea8a81139e1354982868d1f1e11d206bc02b024a0e040f883af04ee00ac1368f45010a01642cc857506060e7c092838101ae0894390839f0fb21f6c45481eb03fe0aca145c79d109d07ae7a286c5113216a41ea82ed266647cc50284d510564b4c34981ea81af0ebc13b8721005609b47a28085113201642ba83030b520e7c3ec87db024a0e041ab800d07aa1a3435186b70d721b1406b8475078e28f45408a1d14f2236c43883d7092e0acc4238439089e1134415822904560bb48e78369007a059406a897701ea24da136c57500b20c0c2d483af00560e7c3ec87db06ae04941c083d5011e44ac79889890dc62c14452913711d2025444f83c70d1a0acc21c827705da0fcc24a87211392275c9f383c902ca09944c142418d2605942eb85e084771a8c45489d0844b28740f44205a60a135202cc00d005604941c080590a161b74046808b0b3218f45928621022a21bc50e8f3a83ff37a426a41fd9bd207a647c83c683031a348b386a282a70acc079cb5d012d01660158357024a0e04006805901e6054a057c1e9015d03ce01685cf075e141c0c080f310da06d650e84d48303143c13b87210c7a13e47a287831bfa28f426a8a1d0d5a3cc443785ab0a7637146568b15056503ce31e875109e213540708a1d0d5a40749828f3110de29ec35c8dc52806264c0c080f31581054e006802b024a0e04016835702a61cac95a4153801a00ac1ab81250c7a0f5c02c8381005a3d1404283af11320e7c3ed83d504ee1c840da8a1d0d5a3cc44378d530b5614ec310829b0d8201d415381530a920acc176820523e625241fe83b5089e293418541538c7a2874437862100ea1894438835b0582054c33784b2836b00340158125070200b401584d482a740b41b08533058213ac50c84ac815f53141b14059805600340928381005a32cc26a402d93aa04b2015c00d005607f401680590c7a37148a280550b3a275202cc153001a006401581fd03fe01641f0402d801a0064015815303fa07fc02c83e1005a003400c802b02a607fc0fe805907020ebc11d853b036a3d14112886d0606023c2d883c707f209dc39083d7015e0acc17683dd266626ac670831e815f02bc112423b80b204bc1f0422591d2161441189d4815f21b40844059875e09dc39083c726ae23447988f45118e413429d856910da22a4220851b058616ac02c83030d8a08948f94059918e22a41d782770e422344798904d26ae3d142b480590a360b0c2d5853b07e20f1c8a3829b046602bc38885a3159a0acc1769250815f4d5c38492e501124f4c0574233a28e3714972870e80b34d5c7a283c71e6214ec22082770d82236c540851b118e22a44368f310a76234402c822585da495c15941ff805600640b688d103fe023411282038b22080a112c59d01161c44385865725c907fe0a9801902da00ac46881ff001a4d5c41f82038b4a02ba0ffc00d02da00ac00c814d81123db446893570b4a4f240ff8859059e05320ffc5a5279202247b688d126ae0b040a6c14d121a197431e83690e2a045497241fd803200ac437800d033a076e46383e0833b21bc650893b13aa4b7a0a9c019078e054c1c088f30a6e3d120bacf7723ee004c2ce926110ad05563cd872b00f9054e01588d102a60b0c66181550852))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cc448a80e517ca16ac04c809317da2fbc0ba8bcf17420bb47a6818991ba2e1a0bac7a9269e21b491040939e6203947e1879b0e56374c53f820702ea136453288a91e9a024c47b8be517de2f3c5d085ab05da06245f384ed16d652d4069909283132e846e984d9040e1e6c362830b14263b1427c8dff044216940c4430b8b56351c1a189cf195a1794723835d07f6085a049c79b0e56374c532886f0c56371404941db8132135442080e503b6374448a8f3111ee2abc5f28bef17d62fb45e785ab0f0e0c2c5d08f4d29e2262c4d58a6b0fbe1f847e788810c8a18cc49589a3008e2e1c10982aa861703945f2934f061618ac055863305262daa185d34f10de0bfc5f68bef01ca2f942d58beb155e37440a58be706164efc31e8293000d0c2e3c388050b562abc538829f196e1b046fe84f90c7a18820a5c787100a226c362841d09fa13ec14f93bf06d6268407a9115017a115c17c82fb1506052a14fc89b14da29ac52489e51a66382446d844d089e0ed2149c5bf073224fa142c8050f0e16ac44d888114da29c46a38a4913ca44b465b87e1046e0a141788df307a626548768ccc850b08dc0cf83bc846f16ac349942a83b7026426a85c5122a3cc482680e503b623dc5f28bef17d62e845e78f4d015616ac176842a83b7135404c89151e62413407282ff269e21b447b8aaf17ca2fbc5f58bcf17ce02ac5c386c503b610e411b836b000e1eb46a04237889e11342d588932a0629b417c83bf139e292433587b30769076e5f584d501324d3c5c387950d8a1c6c0728be50b5621b411b836b050a2be45098a8103b50a1626c85a50f460d644298775095508de36285ab112629ac699823903b7236c30687f709f23c7a04cc4d50132076c4538237118e04cc3514237914e4d3c15983c704de063c798853b0ace0f5a0edc00d0133039404c88a7269e076c48a8133046e2fdc6048c3d176a30cc2d58f3117c6098e451929f173504ce453934f01ca3cc439683bb118e04cc743826314f501063e885570546010211bc1db122a226c04c88a7269e153407288f717ca2fac5dc8bed174216ac38c82eb13ca26e47988f130509076e26a8099031f229c40a87330f9604ce7ab8d77077502660728f31209a04cc48a809917ee30245e68c4517c630f42d5843c8133063c1858133122a3cc48268f1301ca23dc5578be517de028c5e78bed0b564d3c46482f314d21c8452f94f117420fc44359079150226ac4eb831f0132267c11b829e831f23dc5dc41339e62413478981db09aa0394099818f17ee30245e68c4517c616ac1498c330f361cac6e9851f14c90a4e1bc871b002e41e407a82290f46143c69186e129d1063e149879b0e56374c0c78a64852704cc07282930ece153482683df11ee490c5f28beb0b561c6c83c82290f46143ca74877d0dc249ca149d34f031f23dc05141339152246c35185c30daa04cc3428fa1031e506a130c71b0a81076e07281db114e4d3c1308f310e5a0eec4638e8714f61a8c14e8263854640843e880410aad098626a81db114e4d3c2a687b11082039445d8f3123d2098456b8bf7181230cc74e8c1917c62ed41f987230c5a220453683430e7a100c1c285650fe509860ed88a7269e3cc48f48f130a9a039447b924303ba2abc5f28beb17ce02ac5dc8ba104c252ac220426189aa229c40a87330f960984131829311021e0c46642938b5229b45358d470686271c4f28c7904721c947e783c92a1e0fec14942638d463d5a0edc0e51e62413413181db17ee3a745e68c4517c630f421ec721260d076e1318f31209a3c4c07288f707be490c5f28be701462ee45f6872105e616a40ed880523e61b14351426389aa10f4798904d1e2603947e1879b0e56374c10384d914ca22a4051830b012623dc6048e9d179a31145f182f314fe2ed41f98d9721f626ac4d9848f12d235441e487290e4e1784131868f0a59024e315842d0b4a1e840c48f7714f6024a220c0e511ee490c5f28beb17ce02ac0518bb917da0bcc2d4934f0f0e27942a689b6887b0394798843d181230cc74e8c19179a31145f1862d087f22245cd443d81ca23dc05580a3269e15345d0891511ee0f7c44d8be517d62ee42d582eb0857540c5c3442982f21b6c34241498c7a1e7c287872b0efa052428b441b91361b242bb86628827170c36a862087f3158c2b28e0c87ef1c7429643f58d8229021d6c3ad0025079e36d801283bb2274645419f8b561374836414384fa0362099c6d50d46170c34040e59a26079c26a8f310b4a067c359864903ba2554564871501ca050c6628e5f02661ff21f7c2ef11090fb602f800c871f2f746098c37178e0e3c4518d1f198e24721eec5870aad0f365ee9461187d0f2e2e08cb908850f0e31086230a26183c75242038a9e00c40bdc17b02f234da0eec8670c9a1acc40185a50e2a077432e8cc5011a080a0cfc6b30c92067a1e0c5bb0c6a1b7c1ad41a19146322a0cfc5a521d21c540cf81a120e10d4e175929283cf1acc71183c109aa2294244943d06a6079a1e0c6490d66298c9a785a510de16021dec7e10c750ed617d83bd199a14fc29e89f287534fbc625439ba09a30b45ee8c3f16f22f1c60982f30e3625ba1c7d45917b9079e56686bb085610a427786490412167c5ac85bd003a15cc2ad85890116079c3d5438d9ca22a921bac4f91461) (ReplayFast.packedGroup 6 0x234c52f85a71d3a1b7c867835a80a345c461b4041812a07b4049832b1e9a021c452808f01ca01045f28bed17e216ac79888c90f1606845e783f111020bb453689e514be351c1a190eb17de081c0ee40418126010404a81ed06563d34043873f114a023c45d8f31119201441f88b0505da05d42d58901159630dc61f872126661cd450289ab01aa034c18f8b7926420a5460983f90d39010604a81ed01263d3404388a5011e039479888c923d23a1c0ba890104c630fc013c72d004e26243fa882d053a0102131cc370b56092646e8b9483bb3f1c4c484d9120d05d6072861c812b024c04a80878126021c0ba818f80a200320bac093011e039404382c30b5609bc1e383d503da0cac1d2854d05d605d43d8805f23563cc41cf82770a7606841e5871912d225ac21d83f31356272472383c908061fa48574175810e003200bc3f3113e0e9417585ab07aa0c0c00b87350c06176c3e74087812607b40728f4d010e4d5c0c781c702ea2204016c02d01f505d604981ed0656021c0288f31160a0bb40c78dd126ae413404780e514da27942d59360810f024c452808f01ca021c315817500be03ec36f812d1cba47241ad82c91fa60704694801d0e1e155c99a8a7a82eb021c31581750126229479881dd0dbe04b472e8015003e40fc8e241dd82ea021c798904d03da47a46e880931e9a234c0728e9d13ca26e49f0862d169103ee055861d0c5a2404609408782ea07b40498f4d114a023c46980e501f6017c0e3888114da29c465b8f3123d20684124812d1cba0b243fb81dd13ca169c2d5808717fa2cfc5ff41dd83ba1c641318c368493071c4408a6d146a014c535823918f23a741c78a6b047229b44f2824904c62f0461485931a3e2cb2131c7192a25075e4f08b0117a103ee0ba8093114a075c36f812d1cba005407d801f08f247140e08d7881f7024c0eb812d0872229472e86df02ea37440f6832b1e9a023c07284e11f46071c2ba858f110229b45388a6b146a351c65b8c7900a6098c2d5823706a6279444f8c3f178a30ac61a834d0b822c3407a80fb0c4e19045bb426398022eec44f887a83af05d46e881ed01263d3446980e51d3a3cc48f4904d13ca29b4938888082eb024c452910903ae4da4131817503da024c0eb82930c5a023c2d591ab209a2c1419580e501560e9c6068fdd07e6536c5c5429381ca2f94049853715bd098e36f8e5d05ae348a0bac09304c646ac0eb8b0503da14dc04785ab06563d340ba8bef17d62fc438d879110c6280a0bacf4d03ba0cac04785ab120241340ba83cd14da26ac44087451b2d098e04991ab03ae07b48f488d301ca098c74e932326c1098e0728bfd012646ac60081d7209a07b47a69503171108ce27c84aa805b18ac04988a5025a4c84016801508ee166479d41338e4204ca110c71b14da351c0cf87e108e907b689b809283bb2fac4808c2c831f0e844529109106227520bacc3f178e1c6c99840c98afa0322014c5ab1a8e00a20a6c7a30a1e1dfa099ca6d13ca29c465b8a6b03aa32ec1b38b2e8053273c2f181ed2171009e45388c7077606a439687cb0f920a74658806c804b00a40128027208e2a8a04cc5fb156d024e07284d50132024c1e38f45058605344538133269e09bc159818f04ee3cc429d81dd044208cc2d58174846718f41194221914e4d3c159853b03ba09dc18185a902eb4a7c1eb414d801a024e04c84d501ca024c453934f026605346198bf718122ed40ba862b0c5a08847988c19187a2f8c11985ab04c505d6049814d026630cc39188a7269e2ed43278bf7110229b41a18f3129422f8a0a6c0930266229c9a7809901ca0534149862b02ea3cc447b8beb17da2f3c5d08f4d01561c643c382ed170e084c11985ab10c638a2119c6a30b861b5411988d08617249c49a42938126053409988a7269e05d479881dd11ee2fac5f68bcf17423d343c38719277e0bb45368fb904262e1a0bac4d5031e024a0a6c0e511ee2f92099c1331229024e04c84d501ca024c604814d02ea18b4319822118320c2c5bf417581ca024c60489150b563cc462281750c9e045c1498c3d11ba2e6a149c09309aa05347988be317ee05d45da80e5181224542d58fc30f36374c10384d91b2e26cc6a885e10d1a23441518de682eb13540ba814d812603946048bf7013230cc1ac8c3d029a18ac316863318322dfc798904d17c60a4c5da8b9b218a174494f429385264d3a0a6c09318660d6461e814d06ae4efa0a6c0e50126302426a8c4518660d6461e8f31209a0e1448d85ab269e21bc5f187870e362b5c04c8a6d14e229ac5398a351a8e273c4f28cb71c120bec2d28b9b0fc24d0c0c88c190c7a0a4c6e291e716fe3cec36e801b0d1a05320c8c7e10f0e1f7c2d5871b07321d2c2f285e103221c6c01783d309f6251a1ccc4db0fd61ebc48986930a5642e21c2cbe30f0e1c6c56b864f022e2ed49df8a6d0686279489683798fbe1f847e7885f0c750d660498c3301ca30245fb809909aa18fc1ab8b9b044222045368d4706863cc45f18ae9176a0bfc2d287a310ba1bb45298acd293623440638180844318b42e28c1883b7084c44f85ab0e362204a818a6d05de0bc451a8d470fc21d2c11b87ea8127026426a80e503b6024c47b8be5044202ac3198b6b061716943d487a1022a21749e98b252625088647b84d503b6)) (q (ReplayFast.packedGroup 6 0x2e6a076c017003e2cd404a8a1d11523cc404980ed01ae23d46018c3f186e2f745d78b950b560bb45b788dc81db005c00f8b35012a3cc4060c0c111ea2f1c61f8c3714d22e52060c8f517b9025600f8149012902c617985ab02d203dc06580b0812b005c00f8a1d1152024c04a8c090b563cc45f18b35188a312c56b886d111e30640608b9b01ae1e5c5da81171e9222045368a6b1a8e0d0c4e7931b13ca08e411b8f950e5204040a7895301d9053e3cf82a710760a2c3a884e701410406363835d1e9e085c080873881db23fc361876b0ee61ebc322868f2001030604a8c19002e007c7988be3166a3114625809318122b5c50e88a9111e2f34060854d176a03ac4408797173503ae17985ab14da29cc6a3931b06ce08dc14581031a39030600f8f31012a2f8c5e682f3012630246258b9b0f2e0df44408a6d0182005c50e88a90b56223c10f8de90d1a3f82060d2eb002d025600f8149002e007c50e88a91e622cd4049812d012a030406b80ed11ea2dbc19f875b10da223c5658c13187e2f745ca86c505da03cc5098a6d15023b1488a888109f21e0c44187771bfe15d407587f709ae236c05081b9089a041c3b580d313ee053c261933281e70bb43628d470686271c4e78cad263608dc7ca835d0e5223fc32289130a7a1ef441b83d081db23d45d740d781e6005a060c0170126007c59a8a1d11520254096886d111e3cc447a8acb178e304c61f8bdd0182112c362837301ae22043c180ed1506236c3fb87770ef213e41148ec5123e535a076c9bb08ae468c7708ec481af0dcc362844b05d629b45358d47138e273c1b3931b1a6631e411c823706ba236ca8780d71262202c1fd84fe8183005c50e88a910e23cc46098baf17ba1b142118de914f6332410f942e812b23d4601401f802e06c400f4027978e2ebc61b82eb1ea5007e97f818f11ea009c00f80931596300c61f88990e3603b40e39449186e02545d78b6f277e06a45368a7110d216ac2d68343149244b465b88a90d461b543ef87e110be0ea42968407204e0302076cc3f0e3622646018095175e2dbc07d81a8812b005c48d93b5072e16ac06380ed12d228140c08de8804f4bfc47a8175289237440e3801f01262b2c6018c2d178e30dc61f8899004e15345d793bf05d629b45388fb9012a0d0c5248cbb225a32dc10a85ab0b5a1f7c3ce83a90a5a18ec45486a30daa03041fe8890804f30fc0138bc682eb23d40ba41dd9a8e005c21189e500ae0d220bac01f0126300c6168bc7187e009c2a68baf05d6025407dc5a70b561b54639409581f630b2013c0931806246c2d58d6917ba22245ca401f802e06c497f8093004e007c47a8c2d27362ebc5b781a8803f009c00f8093002e246c17f812d1b2623d46e88acb185a304c61b8c3f02962f72013c01f038e024c04a854d004d025600f8093002e025447a8bc706fe00d45bc4095838e22045368a3500a623d4535823918062f1c9cd8c13186e30fc01a889916f24354099401f802e007c0d892fe803f077400b81b1031e05d4049812d012a007c47a81a9802e300c5d78c3f03521a3407d80ed073a2de42928d6c82eb05d40eec01f11ea2dbc5d74175831e024c00f88f50d464e6c5d781a902ea30fa0d4c01701f60bb475c8bdc831f23d461641898e92383c4684095802e06c404a41758362005a096c5ab1db5025604a801f0a9a024c00b8c4b185a2f1c9cd8baf05d603ec0d88c3e81f72264a818b9481af040c88a4027910229b490e88f5189630b461f8bc727362264130401f8126005c211801f276a025c1cb82ff1e12078c0f294891fee012c0598de90f861c143838cd10a1a14ba00fc0170362024c01a80410d4635a400f904d004e035c6228bcd1d3a30cc80482f30f22484206bc8f5003d025647a92f88127005c06b80170d66025404940e58d66005c04ac7312609024e00b8485012623d497b8f6a812700b448a801715721acc75c904d185a30fc5ee8c13175e1c6c17685b112d229ac5b78332810f2dbc44040419bd2005a016c763002d007e5e387fb003d009e47a8be2803f312c5e38bdd08960e6a00bc0870126005c69d8989035207b47988e5f05a1005e049801f031e005a00fc017008203940164017810e07b404988a5011e03944648f311d0e009c07d83a5078e3cc429d843b012a09dc04980e5058607b42a680410656229404783af0e42007c00b40fb9e62021c0f68093114a023c07288c91d0e009c79880950126010445280e501f6007e0968e5d003e4712014cd47005240044b34041810e07b404988a5011e039479888c91d0e009c006809303da0cac04780e51e9a0254020805f03ba05d45dc8be517da2fbc17585ab031105d6020817503bb4d5c04941758126010402f81ed1e9a023c0ba85ab03ba098c1498bc511ba2e0a149c04104c605d40ee8087012626243468d3b07e2017c0f6832b1e9a023c1498a6d11021e0c3c78b930b56227c390821110d613644da8fd50eb10a4e13181750126023c2d5808713121a3469d83f103da0cac1a18e33040e3cc40d08fe084c707b4a6841dd8126023c2d58087008234ec4c481a90d1a017c04a81ed06563d3461a8bc3113e0bac7988a7b1cbe0a8c7f08a6d11021e0c6aa41758126010402f809503da0cac7a688a501ca2ffc6008bbb1e622c149c48175137243c20bac2eb011e) (ReplayFast.packedGroup 6 0x3fc88a40ed885a224c5398de3004604b4826814f2a06311460886c501d9053e09682f315fa2eec5e68bc50d8a08820a6c6b9269e21c400b92fd012e4ed41cb87c1196652247fb82e7240e207c55640418082009208bc78323a649c2012c0250596005a012c01703620092049cd4b1a2d009604980170362009208acc77002503ce2af84b0804b0034012891481cb1c6c4408a6d068644b41bc8cac804b005c01280f316de053408a8b9b17262e240728ed302ca227c2d58b8b263a045a0a6c02501e62dbc00b8c2b17fa30cc44f85ab01ca3b4c9ab8165181a47a408bc62d0225045601280f316de005c08a82eb022e300462285ab01ca3b4c0b289030342044a08bc2eb0f2a2dbc00b889f0e3604046048ab301ca3b4c0b28e9d17f22c145ff81d710d608c41068d6b137228f48a987691012223208ac0f316de045c08a82c51789045e00b8c09177622949b24115913e1e5407981db0c6604547988116822b2d9c9ab8b7e81e70cac5da4025802e234c44d8025067e15340798b8f17262e045c4871b05d616ac2d280f916c607940108657022a519c53d920705c2242441f93c9096103e631980d30e8d03ce012833f0a9a03cc5d48c2b17fa03e47988bd6824f2d5c00981df095d03e62258a69185204540258b7300021e0c2d291c3051e3032079cf31002e009407981e5067e153444d91e901f230045d68bdb0b56112c093862b28221e9408a86c10fee37448f94127842616ac3ca889b112629b46a38343225a32b40cf8f9507ee0c8a07cc33f23d203cc2a6889b01f204045e88a6917fe045600b80210b4a1e8c9c340f98e360cfc2a6889b11a62e8c5cf81150b56112c44490790c5a08a45d283b7029903ce07c8f3101e503e619f854d18022eb45bb86550c660d0c536889281e70cfc8f4804b0a9a226c469871b01e604045e8914b16da29a44b78bff17f216943d1828e81e72e8c5b28b9f0b5618cc4444025802e00940f280f301f22e0a079c017004a079407980f9178103ce7988017004a079407980f9178903ce00b802503ca226c08b836b01e5045e00b81e5024e045c0a780f91775053e080862d23d2521c0a4c39d00fd049e38d8795002e07944498a6d146a0d0c08b821303b61d2c5dd8bd1073a0bb47338188822f005c0f28b9d01f30e74079ce670041009644d801701ae00945c78b9317022e245b1871b0b5618cc0698747263a049c08b8b62804b035c7988025185630045d68bdb16ee1e54319821305da22046818d16804b3cc406b889b004a2db45b28b7316d20bb408040259e62035c025889b004a2afc5d48bfd17ae16ac31980d305da044c3b38c0d0d8a03cc5098ec51e9e13e407c849109b217941208a05141e26a499989b506ba1c9c409832280030bb406986330b5635b444086930d1e29b46a383431f4a17947ca83230002204a012c0d70096210400b84850f2a0094315842d0c661d9c5598ba317a2295c5ff82ed029216e42db814f146628e4148810b136a276c7ca8323134a04d4155414f85da1c6c3a584d90fbe289c26f84f913d637f43ce8a4504ce08ac4a1414997a20bb45ff871b1136075c4b48a3d146637f43a584f909b2289a012c71b0f2a226c00b889314da29ac51a8d4706861f84012814917462e7c2d587df2a06382417482fb00361a3434986a90c8e18ec3f583d3044e1ebc25b84c509f2231c4368169173a053c5d2416994d608e438d86c522a2243c14f414f9b66169400b863d2816189403a811b1e56414a0a4c795112629b451a87e106861c6c10981db0e962f443ef82ed1b4a3e944f78646824f1e0c0b84117802e318c6b64115976a2eb45ce8b81173e29a45d54113a4e2374463541018b56084c3ca871b1c56076a04bc017072e025c2118549095a0b847ad40f78b562372076cbc516ee112c8c440bd91361b1405e40e5852e005a060c1df08c612ca057cb570961025600b81b10127004400640879776006c5b34011802e44ac008406f9b3a397421c87f71ce1016665980ae803f1cb410d85530e81004600b801f0c560044625806f143a2cd4798808710de22a46228c090b5618cc3168b7f1832221c0898117187a01643c5872123aa297c27c8a3d1aa615fc5e68231173501be00b81b125fe004600f862b002e004450e8871010e024c0378095073a24fc80e4093803e18ac0088087002e3cc459a809302920302043c017143a21bc0d74011802e06c40438017002201bc07281e5073a04545928cb31e3642a498f40e5803e004404ac8f50e3d01be049801e8023021c00f862b002e1acc48a809503ca0e7403788350e2a160c659865d0112004204ac0170d6618ac51b85bb012a17d206bd363021902562779304810f005c0d88095010e035c47a8c2d178e30fc61b8b9518060c445d740d7812a35a4060408781ca021a04ac0170362007c043809501ae23d42a685250c5630b45e38c3f172a300c5d788990e36084c175850f082616ac71540d7802e0ca41d181e5024d0256043801f0c561acc2dd90810bea031c26c802d11ea15342928c2d178e30fc5ca8baf0e36084c3a58d450789021e00f8087012723d41a040878d6623d400f862b002e25740f287150b3e4c1200fc0170126007c50e8b351e6222a404a80ed1812312c6228be3187a16ac3c5872101ee035c5da933314d6021a07bcbcd2796))) (q (q (ReplayFast.packedGroup 6 0x9bc1c0814b02da0f840a087ef00910506008863d0b4a0e040ba85ab0daa502c389816b001a0b842af40498022005c31e85ff0b4a0e041ea814d0b5616bc2d686d528221c4c14d81d30fda034c3228647125627d43d7912d12b228f40a08009009105b6008826f0566052c13b8719070221a417582ef05e20e941f081490536034c0c4816d03171fbc3f5416d88121a640b685e281cb1a3434880e4831304ec2f2414b802209dc1c083030b520f840a581750fde05320bac4090d320354870414d802e1c644b48a05135605d40a688c1164d05d6066900111860c820a6c0170e321fac45f82108297004438c838107aa0bbc0a584db07de1fbc26e84db0c8e14b40a6840902db283c4da9172829b191c2968dae829716a40a5829b00421a3489783d68297419409dca0b19561d2c080c21307ad01960088065180e03e44928c0881f300440a540658022019402f860700ca017c040801700220194047805f0656310c07c813b09c22f841768101173104ee008806501f2017c62180231ba2023c2d5832b0d06053460b40f996de0caa032c01100ca045a072c6d528150196011926f0022005c01180bb00ca039409d85a511de30f438c83e12822052436a8075179a16ac16f80f9173504ee00880170b4a30ec3c3871907c250440a486d500ea2f2c2d582df173203e61758e411ad5039605d806516de008c07280f90f0e23bc61e40f9802e00444778ad7187a306474e862d277e29b46a3912d07c2008434687ef1301039605d8b6f002e00440118c3b0e321e1c60b94330d06314403280bb277e29b45388a6b146a279465b823905d6516c5e580e50d9e0f8485881e500420e7407a8ce30d1a031c14140e580221c645698b99209e0c2a032c0bb004605d4072854d24e2005c03288ef15ae30f45bf8bcd0e3218cc06982eb277e1d1c53685af0b5a21841a1912d0f5e08543f68ec90c8d0196008801715a62df461d8bcb0c66034c3c38719258a0bac5368a7301f23ee46a38343225a32ec6f185ad24a6217c10982150f5e24a4024818b0c8e0194a3240e5802218f42d280e518a230f45bf838b0c66034c9df8a6d14e6351c6f189510daa05c438980f503a604ea072c8ef002218f45be8c3b071618cc3c383e101ca0604346816d1ad9060631e85a528161c54682807481cb004400b8c3b277e29c465b87190f0e2b4c4708c4309f20394142841282eb004400b842d02ea314461e8b7f1d3a1e1c38c838b01a635b407c93bf0d320bc453688c323da0d0c032832682eb23bc0088017085a2b4c5be94331876305c1c580d30f0e1c649df80f90dd229b45388a6b14e60bbc1788d47196e08e46f18da128b6435426d893507de1fc44b8892b11ee0124368814082db169c2d5841302e222cc2839035023505a600884c88047008c157800c804b005c2d492c321fa0842011c5370022120c1578025004603ec008862d12064a6c341402380462dbc012816901020044628816d188505c636a85c30c4505b600b801118622b4c320864b173203940ed8be10daa170c45b83c282d302040088023182e310ca77943316de0536008801718622b4c3258b99209e22040ed950314da1f7c3f082ef146a351c1a189810e961a6c2ef81931c4103ee73787a305523ddc11e4025804a017c006802502d2017c07d814c82d3207437e842c81f7023c039805f065616ac0408011002e30c4a778b7d17c20e2c06982ed0e8d0096012869501f600320b2c017214103ee00880fb09050536008931481f7009434a80110c0e02ec0a6854d004a020400b8011179653bc5be82eb01f603e20a7c6d5033505362e28024815f1044057414b91de301a08bcc3101af23bc61940c59166205439987a30b4a366ca6f86ef05be01b40b581e3202e0d2c0f340bb80222ecc04bc8ef17690096012809580220f82012c025010f0abc02bc01102d90106808816a805b22dc0bc837121de05aa012c2af0022008c98a801101ae00940408c42804b00442d287a3085a02048df944f10ba30c43258b9900260b840ed86db03be05ac79040238022288a00bc0c50023025400880bb002d004601293d9001a009448d801727b200446b4913725fa4d3c826802d004630ac5fe8c3317ae2dcc02b80411781015e3198b8f072616ac55f82f308960f6c6068117110229b4535836701623e946998c790f5e0c748d19155045a1daa011c017004a4f640088d69209a4d3c97e891b012e045c0208f3500462e4c5c48b8516c62e0c38d85ab0c66482a020c14b002d008e0128011002e4f646b4904d25fa246c0118bdb17a22aac5b4871b0b5618cc4498a6d1a8e07743f08397176e0d9c65d80570035008e0128011269e025c00b93d91ad2413497e9137123601043468a7b029a0a2407680230b56300428f808681db0ca40768c010c662dda076c0870c662dfc5b38a6916e9021e6048bbb14d22ffa011c89314da29ac5398d471c12378c011808718022ddc5e280b10035021e4498a731bc6008c5368d472a06222417d8086812f0094008801725fa025c0768f35029705346f44097804a246c096801700224bf4216934f10e221b49ec8d69226e2e6c5c98a9f170a2d8c5c5871b0d8a093c5c18097029632cc3d68b9081db009400b801125fa10b489b8d6912364f644498a6b04720104346814d01da2edc5f18b6917a6) (ReplayFast.packedGroup 6 0xcac0478b9902d2169c43485b10b6e305c51f86df09c2281c5f084f91f5a2ba41f98a3d13561f7c3f08da7091e0a4448987b5079d05a6008801717322fd4195929f00e62f8208dc0a91086008a067c011187646cc0088925187502a60088137004649c4054811b02d211bc1f088ef187a2e6c38c80cf147a29b49df862b0312306493c81570fee34dc4908dc5179906263188b7f0b4a5044010924d216a1fdc69b8921039e0b745e640cf8022005c4778b9b042630f41f0846f146a0d0c4e780050fde406c5f188bf11821fb409d831f1c4221a417782f1114219cc06781758d8250445bf41719a6e214c42a859d008905a604b80a8827716f434f80af1dfa083c36b8d050025046e04080a9802204dc9388023176630ec8278c5108de0f8447a80a902362f8409d814b8302493435882e102ae157c7cf8d368277004461d87191732305c09d89b9147a29b49df814b17960baca94413b8022305c61d88f502362f8445a88f717322b4c51a83432036158c20582eb179611640a593bf14d608e409d411b80221ec45cc811b137229b452a93bf179618ac0a58c1724f205966e28d3702af169445e8180829700443188b7d026b504401082dd249a32cc1708c76823700445698a350686406c7ca8e470ac60ff43f940a98022005c62888f511ee0f84237904f026e30ec5d9927100464fec0548be1026a18d408d8a3d15022384a0e911b09f23f341148a0700ea466c16f81ab0ede055a08dc011002e02a409a86350b762f846218c5127f62e6461d8ad324e2173c51a83431492406c3f087df09b2102c17482eb05de2f2c22c8fcd1b8a012c59185a51d66289c25b84bb0026333415381c5030e09a41b4899d0c3e046c32f8efd1222061434f840f0d120f9209ac01117c2310c62893fb187649c460b8135147a29b4a0e93bf08b2052a09ac01117c22b4c2e78a3506861f7c20582eb1796116409a8cb714e24efc0a5c63105ba2df209ad1cf164502a60088c4318a24fec61d871917322b4c93882ed14d22f2c0a586350152263451e8a6d00c6238482f93bf09f238b4209804b16fa289c26c8e55223a28cc51c8135266626d412f890b1f2a05064d282d881530bb438c8a35068632b480d87e11c8e0c8c25e87df07fa02a40a0414b8022005c6218c51187629a45e593fb15a6305c0a58a3d14da2a0447093bf0c6218045be88db08720b720a5c01705da1c641a1931b195a1f8472385b50fbe0ff40a0c64703e61eba09dc011182e0bac5e584d915a6173c32482dd1646012c5be84b70972289c3188ec505ca3c5c2de869f054104de008813b235604da09dc011027614dc9ad413b802204de1f0846f0203011c01140d9802e004406c8c4281cb11ec5af8ccb2a4221b493440d994da29ac4f29333010b0bac04240d58d8a2d12066c01126b502be45b842880cb0364009404fa86a01d2023c7a3008e16949a2404983c602ba023c7a30c9200849e8804b1eee1f1c6cd804585be004a011c0110046115400880231d2a0044011847100460114616801111f630c2022c011008a008c023854d23ba4d6a023c011002e008c0238045011e16ac19580490fce30dc032802714da4efc027834080cb0044268935a8093005c008808f0b5630ec38c804917960bac4b48a6b277e1a0c027c74d26b501260088c4909a24702023c011004601143d3935a808b00442378023808a019415984cf008e0114024806505860acc137802307ae004400b836b04ee1c641c082130f120e1c14d807f060616a44b48a3313561d2c2ee88c10649011e02280650566133c03282b3008a153401182ed0a7611642d2836b07ae0e1c14d92d303ca2a44257928b0ad6011c77a800c808f0914027404580ca0fb400b804500ca008c024826f04ee1c6416182b3008e17442ee8969135604041914047808a008c024806504de09dc16182b307ae005c38c82132036447451985d312d10116032802304de01240a682b31e8a09dc066801105de0bc41ea82c309b61e7449483ef134a17642ee84d905d60e94176853b05d216943158381108200343f787490fd6102419389b1135e349c65b88f3078e0f5c11782ab05b2011402382570a5e04a409b8229085a0654986850b02c20eb2066c2b3058609dc38c80cd10d203940b480210d1a0352072c01110d20b0c1c0842d01ca035609d85e6819b004417583a51e8a18ac1c083d51082031c06a80d306320a6c3a58a39021623cc3f787ed07c2191485e89a307ae0114155404980ca0fb4011806504ee0b0c159826f1e8a01241b5854d029603342d385a90b560c0c31e86d51b8a104c0b88fa70a0e142c14d811b00260e0c8168461078d0336008838102821fbc008801707020b0c38c8969140a06fc4d58a3313ca28f44c6854d067e0acc42080cd02ca178c3468175090217520bac02102db0a6c1c383d6819b004438c838107aa035406980cd063619143a5892b1346270c3f5804711e60e54117822b05b209620a5c277029605360a082768297004418b831505e20bbc434871905860e046a7818b0022005c1ea871910d20c5418b8d4f09b60fbc4ff84dd05da14ec1748f4507021a642f18a0519be26a43ee83e108b20f5c36c838706060a6ca2d941100423c6c2a186c105c2198c0b5404980ca008c13b826f058601240a0c78907ad012600882770566)) (q (ReplayFast.packedGroup 6 0x19602b851b003e052461e8bb517c630242d58095032a0ffc28d8c090f5205c462287210e6a034c5bf80652821052602b81190d1a007c47781af02d2025428d81a90b560bb40cd87a902e2075c52f8a3d04be35b40d5814904b1046604a811900ae146c3d4801f02e2008405d8179885a05e40ca81eb97c62dfc8a68c0882f310b4096812b05da23bc0f6819b032606ac0d4826303ae1b14069872104821cd410a830b09fa0ff41fd8a2106ba20aa095c8ef02d1046602b809501df18f42d2870b00cb01d416f82d0805b0464032812b03be1b6c22e8179005a0744187830701dd04ae3cd8f770256078c0f5412b8f363ddc09581eb90a621542d1952282571a94208834b0255046645b879b0e561b542e1896d0dd604640bc80af0ab21a9440a81fe82331e6c395894511bd007e00f809500ae01063cd872b0b4a1eb48c5801303be1b6c020871080c31e6c5798119084d007e04a80610426015c00f801881f30bac4c840618426040402b80f9176a02540ca8c09187a1cfc00f8c450e422e6c3c7814d18323a74316888114da29c45358a731a8e327465b82391bc60bbc1789343130e3a7460c8195181201945bf8fbd01a6419434b80610fa61b4c56c40f9841a03e404a416590360d5207cc0f911de066a07cc1010426015c00f80f902ca1cfc032842d11de06ac0c982d70312098c0eb80d30f1e1c84141888114da29c46a3834303e632dc122902505e2473c2b087d280cb50440f280210dae1b6c0b582db0025007e45b872d02f607ac5ab8065086e34dc2e580af0d42007c0b542138202015c1098c3d176a2f8c04a8c091e8a06540028a6d029a0b6660c862d05833d7444042138426025402b82250031084e1098101012a015c47781af03360b5c0b48295044a075c390933314d6220412fc78f031108963d485a502e20b440ef86db05c205ac388421382ca0252106c8ef035d059602b814d8daa502c16882e102d5040628d8056819f2bcc56a8fc280cb05ec21b88b50f961f240ff822504f6154c2088064805722dc0bd85e90aaa154c187802a80af009c067805f00ad033e01180cf008e0252067c0cf004e053413740cf819e0252079c8b502ba2a9a067c2610202009c006802704de09dc38c8f4504c2033c0dc82b300460f5c0b283030b62083429d875f074a116407981138c9216949e880211dfa012c32e858d1dfe044a106c2ed15e226d4106416582ca052c29d41658c6a16ec1eb826f04ee1c640dc83ff06de05941d24163811a20644ef40cf804e00340118027019e04ec0b180c504ed058e013826f0e3206e4159853b000a28f4181945b131a0bb4478848507aa008c2e787ed07ae084c5788063136226ac655848f0406406c2d982c102c627b426f416383720acc29d83ff106e1dcc0b1825e85832bc44d5848f04261fb43f78005131a045c415863b13464dcc48b82d92155083e22c8e3083d322cc0f440f3a49a0b8420780f28227192477e85a5041e4f440108f1703c634dc025877b283d033e31a85bb0d3e1b5406788b30e1e1a1491b8622802f005c08940eb802e03aa014c017005104ce00b81328323005c0c841ef802e0b02008c01103dd0d6600b8466861300441844357802222e2052c01701490d4e00886be815b005c056434d802e0d9a1a4c0171ad50cce0088a3e864f005c7044325802e12fa141c01105050c8e00b90728643005c2944033802200ca18ec011143d0c6e00b86728633004426843178022533218ac017198d0c4600b90788617005c8f942e7802e457a16ec0110e190b5e00894328597005c98d42c98022432a162c011102d0aae00894ee8553004472a42a7802e148a125c01104950a8600891b4853f0044345429d80225392108c01704210a5e00b86f6852b00443414293802219fa148c0110cf10a3e00894628517005c24942858022194a13ac0110ee109a6008847084cf005c6d6426380224fea130c01108dd097e00b844484b30044a0e425780223d7a127c011289909160088da08483005c961423d8022192a11bc0111c2508b600b8cba8457005c8b64227802e42e2110c0171291086e00b8976842b005c4b5420d802e21aa101c01712d107ce00b89e483db004456941dd802e19920edc0170cc5075e0088c4283a7005c46d41bf80222f2a0dcc011070106c60088bf4835f00445d941ab80222df20d4c011180d06860088c488337004461d4195802231420c9c011182d063e008843483170044618418980222e620b4c01117c1033e2dd88b302d205ec5ab86e7019d045e3f78c70804f00440138c31022e23ec61641178022009c61889250022009c08b4169916a02a40bd928b1d520fa413a830f00da15543558030815322dc054411b82f60fa43098b570e6e033e2a985e881531a9c10140278022046c23881690152009c3a68080804f005c0b4811b026e02a419580cf0e32023c0138a6d277e23ec5ca8c1312ba084c2d8809d178e0bac457402782d202a408d8137011e03348ee80270b6246e2013c0170fce009a0b4c0a90236008c09b80cf00220cac0428c490e321e1c0478b99209e05a42d385b1182e28fc36f874d140e13e47d68a3d2195021600882ed010905a600b80110e321f544f28c4323ba2f2c1188784823702a402f8081023602a40118137019e004400b8bf500be310c56987190f0e) (ReplayFast.packedGroup 6 0x16c428d82950149007e00c80730202005400c801f0656017c047812d11fa092c27480ab179e2e1c17688dc802b006400f832b00ae1b7c2708015036202140b483f3004a2074395879b0eaa25b408788e504520d1420c84ed039608dc0d58d7513723bac0d4402580320cac00f8015036213840b483f3010a017c0eb86df011e015c0cd8721020206a42d593330e6a26ac069831f03561ea4a058c87040e00440f08eae802b006436f801f002a0094049c5a5068e10940a481c11b39009600c84e10dbe0cac047819d0202009447e8be5179e45345b540258c56371421240158032138400f86df264245ec47e80a3002a339a00fc01907da007c01280190656015c0498193037e036c74d819a81b7023c2d8808500be075c52f89b9051a062407c81aa8127006402b81c3003e009400c832b00be023c080812d051a10b406d8c0f17fe2f0c5ba8b910d220bac06980ff1ada024c126825312ad036e216812d01c21c8406d80ef05d62374048821b1712034c6a8869122b103be5dd8b6721122e0a06dcbbd01b62e2a070cc0116ee42245c940db85d6237200fc01f0032015c067c03910da023c2d280ef18ce34340f18352818700e436f942d10de18ac310817912c9007e02b801f003102fe276865a804b006402f800d0032015c0128065903a1cac3cd95010ea2146442940258032023c0808025025a017c097832b00ca066c0b4829503ae0bb4052c8dd03110196047812d00be04bc014842d00ca0bb4048914d17fe300446e8b8881232dd45b188dd16ed01965ec8bd116d242245c240298d7a0e740f2842e804b0064232817900a9007e4f8803880330254048802900ae00640bf8019176a007c03281c9025a02445e68c091832015c014879b0eb6033c622884b032a0bac7a2862d0d222b5c0128a131e9e3b0c08184f90b4a12ac26c8e0d0422281439489a90982076a012c69105d602fa00cc0910392019400f80570e7e006401281b905660a6c161830321e60e92012c42d02c223bc46c81af032606a40d581bf05d603fc0698a8b29c2257c3478a1312f2351c1a18a73048a0c5c184832504a624ba00cc091003e01940e4802900ae033c00c812d00ae1e6c3ad873f11de07b40d78193052a06a40df81d70d8a0bac2d2865700421a3401282550e4e1ca4052800b142627e476284c309f2106c2558a2109b2480a05fc9cf03e61edc0ed4091812a015c014815503be0244067846301161e6c3958c671f3e4a2c170806d02de07dc5a740918b4a015c014818f00961e3407080650392055423181df085a007c030835701b60614048819503d62ed2048c5a500ae012c3c6879b0e5610b443c8091017e030c050875103a2136436081cd11de069429d41cd885a04b40f681af02d2064c0d481d7031206ac12282ed27ae281410183fb13521c9c39483d311fd036e02b80290e560b4417080da834b0acc14d914d0585063e0f2839d265e07340458463022203042578ce305c206941c4818e839b1e6c7bb8fec82c3058447781af05d606fa0e4c0571a2a00a20d6c195049e0586477819303563f2c0df406580ca025208cc5a50c7a143c96b406580ae00a40bc879b03e21cac3214029812a00a4032801f00ae06b408081b905861a447a283030d8a0acc3d48119053635c40068a0502e226a40ef822702c2073208cd41103ca04640e4800d039b11743d488b5086e25043ac84f109ce081208cc7a9023100a60148094836f23f45f64029803e015c0148c3d176a06b460c8b9b0f1e16c40ca85a50f52146c60486910c5a4ecc6b6888109b22dfc53584ab282208e41fa41ad80ca007c0d38056805300a410641398dc2077c31a81390e1e33d47cf402980ca0ecc00f80570b4a1ea428d88ef03da066c0d481a703260a5436281b702e21e840d681890fee1e3c4408a6d14e229ac6a38cb71f62417c8e784f9005212ac34684d9004209120dbc057034e064c362851b052a06a42d5819b03da098c0eb81890f1e2374440841d14e229ac27e84fb196e34cc11c8935036e074a0d3c1790f5203bc0d3804b00fe04ac94584a305a5069e077863d0a361ea42d2853519ba142c1a9801305be0122095d41103ca238c03a4065812a04ac7a28065003e077c29d81b9056600144dc83ff05da09dc02b851b02f20b0c181869113c60a6c0109411002207340e783d71f0e0e941ce8ce3095e069c0c7412b812a019402b812b032a2ed45f1800514da30f428d817905b23022095c12b041905e60ef85a5029104ae032801f00ae04ac28d88ef035216ac0cd81ed03be16940a48193052a1b140bc868d0f4206243fb878f11961ba46b681bf018e06ac088839d19c505e617681ff07f60ff40ef85a50292064c0cd8295054e06a40f6802102f206ac3d880d303121e3c37488810d1e29b4535863b0686273c11c89fb204a23fc68f854283ff077c2d28149052a064c0d4819b03da07fc3468fe913c6031c0d587a10cae50440c487f7039a232c0ac839d037d07fe0ef85a50292064c3d481a9004205e40d5872d1c0d05263708cbc80cb019402b87a9012a04660b8800c812f34dc85a406582321a3400f80570b4a1ea428d8065012e06bc0a48171012905260b482ed032a064c36282950352066c0bc81d70cae1c840124097812e019402b851b11de30f45f18c19181200143168a6d0581)))) (q (q (q (ReplayFast.packedGroup 6 0xe5c17f8067084219f48eb407997b21e3c5c2400b812a000404e80a3033605a40ca818b03261e1c00581bf01b618c4687948c80170004051818b03361e1c38c809d032606540b481ed072e03240d482d7052a22045368a7114d6351c4e78a4903e632dc6998239064e0beca2d826101b2002c3d787f1140220dc06b86c5033e074c40888050ed6150c0b3807881af00040cd81930e32516c0f687f1001628043d7829505ae03ac13680d681d7098c0eb887504ca099a06bc71928b600840d590d501ae1daa06cc4fb239e235482240c98002028c0c5819b0f0e1c6404e8193032a05a4130832d035618c44408a7114d632dc11c945b019216c47629115064e13ec00180d7845e0622064c00105fe0e5c79c85bd0d3e192410480cd0bee01ac9d440a38002027447788fb187a2b5c60c8be318661c643c380a3179a035c05dc2f30c6203fc4408a6d14e229ac0f98cb718f208e42da85b31952469c15b8449046a17bc47387651e6e201c06440a3800223bc6198c3d0f0e1c645f1809d183209841cb80a31d3a3024316888114da29ac8f683270fda136c05d868d01b21fbc0f982fb1a8e2b5c00d817506b10366000826d010102ee3c3862d110229ac38c832715ae136c14b8a6d03e60bec3f68d4700422dfc3f7863b0d32006a051c261013a02ec0518080817700044778c33187a1e1c04e8c1904c20cb45bf8631110229b451a80bb0101033600086490995028e00083970f82028c170924d022502ee00085bd0d3e07a4659839705fe549400088b30b7a1a9c2a78639112e0ce204ec09d01760254066819b02d2062c0d480d901c300049df863301b700d40d540d9837e066c0ca8a6b18f229540c440cd812a02ec04e88ef187a30245f18c33179a1c6417980d914da03342d581f281b300049df863301af00d45bf40cd84c2033404a40d380021b540f283a30c8209b438740cd80021b54040863d0b4a05e40c08713019a12a413640bb80020274069819b031606a43c3809504c20e5c03f81ab0c6622040c5819b0176000453685ab072e01fc3e087190c7a05e458a804b0a5e136457c40d3812a035c000809d24e20e5c13088ef00fe302456b8be316fe18cc4408a6d14d6351c3f780af0c6616ac3488951064e032c00d40cda802020205dc0010b8618f46e28b15082502be0008081072e09b40c040a38182500204ed271013a066c0b481950316062438c80a3037e295453488f5137a075c0d08095196e2484052c7f702ad028e04a808504c1027600092710b7618d427b85ff012a098447e88ef11f601bc1968c3d15ae2f8c6198b9b16fe02145e682f3013a4efc1048289014608c438c8a3d148a07cc08589c1069e04c412e825b0416242c65282ad0281028e5e68c3d18661c645cd89210fee055c787409d979a0bcc61e8c330e322e6c56b8a6d14e229ac18a81f3196e31e42dc87ff1242329415d857b08921dcc3b587f1001327dc0044085800216ec31a84f71b8a021465984610dba274c9fc805b0d6208649cb408580021f041cb85bb0c6a13dc2a4952500d6016c0e2807480df1a7c36a8efd04c1014600082ff116640d4783808326d500561898001802a00041344027881e3b5a000c001002a06e4092800100a2010c0dc400584e20f92000c05102ee2dbc028802716be22c40bb87a7011e005409b873f050a0a4c00281ed034202140d4806f03260a540c48797000222040d580eb013a06d2002c02700a21e9c5af886d11620054149817711f601bc609808518060d040478691000a29b44408783014a438c14287e30145029600a8a051c1a136414e40a38b620bb410187e5042d02160138d15026d01be028802700af2d7c43786df18e5014600a8260804f005402881ed035e066c0d0878b04c202140478057032616c45b78189004e01bc0df822b03ae1cb445680a311020a542798af50eae1f2c810882f04ea46c40528631035502960f289dd07b1028e1188a6d14d624e40f98c79100204141a7406f80a206240d78b6f002a09840478057032616c4042819b0632027414281ab0c62237202bc01504c201440d780850342066c3c586df0e9a0a1439080570a9a06fc03788810c5606241158c5d0462169c3c9406f8dbe023c0d7801514e2036465b85ab059206a427c8ebc80af01440cd801504c21d3414280230526023c0d781a10f164c840d5838b004e1cfc0c4800100ae06a2028c01504c223ec16e829100a22de45ca878f00de29b4535800518f20a4c0978023178e03e4609406f802a2de41c580271102257438f80578c6e0ae46ba86b5216d014600a88fb04c2023c14882dd00ae304c2d88b6f172a02745e382eb00de010c028406f8462005416e878f11f6304c13089b9147a29b48a988810c0a28c40218c3e80af005414882dd11f6098432093210dbe1d34011854d178e47a41428293000a26e45ca878f0462454c6af806e8053170c36a9146804b493432485ea8047117c755401f815e07a40094019a4fa033200ac0150032017c00f8f4d0019007e00c832b002a1534014810d16de199a00cc01500320acc0b68095002a15341b5801f0402006400687a90cae008428d81e502e20894088801102b2319c900401f802a153409a8022803302ec5b78015802a0fb400c4015803214dc00a80190656017c0478057003e064c0eb80850336) (ReplayFast.packedGroup 6 0x9a400081a103361e2c047874d063a075c03381a90c66220402a8a7105e632dc0df8a510589019e000874d0dbe18f40cd8d750de2281c07a828f09f223ac16494a5148a2c544e08189037e08c48d340438072002c0298268803300e41d588fb001600e4021801900f2019c04788d3186e2f745658c030e3e2de42d58bc705e602446098ef701fe220405d8a6b012731e411c89188123023c2d5874d049230fa033c00105fe0e5c23282471b7a019c1af85c721a629e46b280c103ea13c4914808d059e0b9433788ea80f3014c005401980720eac01c800b00a6006447d8039038e010c005808f185a30dc5ee8c030e3e2f1c38c85ab11020bcc0554053800200ec01a404380720eac01c88fb1596014c1488ef90526002c46980790c92010c5ca8b79050a1c840488bc7012608c405d89bd182632dc36f8375140d024600080791b7a019c53c806b0121024e61b8bdd178e2de45ca82f3046226448d38e631825014e000800b0072071c00c8291052623ec5e380350c92014c440895d0dbe35d43a68a0701ea30fc27c898f1729014e0008649006a00e40e38a6d146a014c5388cb70016234c6168c3717ba2f1c5bc87190176304c36f8eb3140e060c27c8b1711d50246358859f0c92082430d870a80f3000427980e70ca2293c8244039801601e40cd8169007202fc06181ab03121e3c0d8805f03ae1c840f6808f0b4a024c3d4851b032610b4048888105f20bec5388a75196e06ec9a188e71f021d92061c079017e00e40058169031606ac0cd81890f1e06c402f81d70e4207b4420808f11a6169404981930b6218c405d8017277e06fc17482f905f629b45388a6b14e629d451a8d47139e32dc11c81bb268603bc47381a91ab618447618649045203d4360836908ee479a05fc0790312002c01c819b00be075c390808f017e06c40b4851b00f606a40df85ab064102fe03c819b03121e3c01c81b10016017c0eb872102d2023c05f81bf05420c844de85ab0b6232dc0d480d9032502fe0c5878f00be075c0f6808f01d64c840d4829503264efc0488a6d14e229cc17c82fb146a351c4e78cb701dd01560d48055110102ae1018a6a80ab16ac2804039800201e40cd800b02d209cc0df82f30312015401c805f03ae023c28d80cf085a024202ac00103121e3c13981bf05e600e40d5805f03ae1c840f68841011e234c05d819300aa030c04840398002017c0eb808f065a00e40c48295012303dc0d4407980f2024404cc24b0f1e23f45c340918016017c03c80910156040428d800b011e092c216888114da351c04c8a6b047229c465b812d0a3a1a442f188fd17de2e1c5f38b6b2686347c8a8810a8157024403c800b01271b7c049819d01f1024603c81010016017c3d4851b00f602440db800b011e04b40558881017e29b45358c79295e297c1798b08815723f405540918cae169404786df228a321c2b781a306a501ee00086f5021101e600081010016017c047848502061e0c03c810504e6146c2d280cf025a10b4048810d17222f0c5ff8c0f05e61a4407f810f12b226e450982b7069e3d64219807b04a225cc09e813f01a20762087c08f0a36033c0968d4703e6178438b8f98821b04b43c1878f17262e0c5c48b8b0e420bcc348821101fe136411982e6820b000406b8034820704040058103000209cc5e1810516ea023c3d4851b0b4a2ffc067812d0d224f6c607888101fe4ecc53584d9047236fc255410580020e8c0f28963266e12cca9291b12a420fac4be884d0ea1040e000800b04e6040c080805f011e146c067812d085a22045368a7114d6351c65b8c790472026405f8091020a1c8452f8afd05e6261c8a88bbb17061a448ac934302170344581409196ce0bcc0484105978a2e4c60882f3132102fe5368d47013204b405f8bd282070a340054101924a002a049c6df012503e6090842481df4d0c0c840d98b4a16ec3e293c901b103ae00080e7033a3dd456282a3259902fe5358239176e2f6c5e8805baa1e04ca01cc0010746079499b80bf0071015631a800102be13dc139832d0dbe35d4683805b083e0b84a8c8c8900aa121c08f93f715d9036636f8635021e382c310400b812a098406c819502d2066c00581890f1e03ac07781bf14aa29a44e081d714ea220404e829481b3036413040ed80021a443a180c712a245643198c1901462dfa06cc0d911de2f8c56b8c3d00162e6c0758c0901de2f340768c190c5a232c3fb87a081db2e6c0008bcd05e630242d58887013a311407688dc81df01a400540eb8a36002a06cc26111de2f8c61e800b17361e3c06c8bcd05e6054c604814d18323a74316888114da32741128c4481b30364005409981322aca034c0010f820e5c3d480d7009603ac0348421006e54942738cb30a0a14c2075c00101ae012c3d487c114f21e8416884f105be14c466b8cf281b3036406dc001072e01a40f186a52a4a0d2c65940d98002035c02580d90f521f0453c82d10f421a8427882df02a215cc2c3883e81b300043d4910f0b961cb44598b5081af00041cb87a905fe1bd450a40c9857e2e52051d2bb000102763d4817902e1011600082ff072e1f0403f847f13ce46447e98533023a172443c835702e234dc3a788590a220112014c0010daa0e5c01487c113ce464423f8533043e05ac80b8a7923be152c2f640678002)) (q (ReplayFast.packedGroup 6 0x29c46a391ed03e632dc3f787ed12a2034405387eb0012191a085c13b012902a645a80bb0b7a02a40bd80e90216265c0af413b800e052c09d4129815a22d4094845d028504ee00388b5017604ec089924d05c2009c0b18b56825b02b410789970259032602f826880b322d422d827b026900c602c80c8802b0054018826880030a640004169906600020b0c26d0001057e1b0800081bb0374000415991da00020abcb19000105564f3800082a7216c00041518d5e00020a4c7c1000105064cd8000827f3224000413d865a000209bcac7000104d6200800082631d0c000409f813e000201bc037000104b671f8000825315b400041219116000208fd525000104760fd80008237298400041199b020002041c083000104561828000822313dc000410fa0ce0002086c3290001042e8428000821310c400041078a8a0002059c0b30001041662d8000820750a40004101a716000207dc3e3000103e695b800081ef405400040ef88fe0002075d191000103a67f1800081cf105c00040e59fce0002071cf0b0001036e71e800081b30e5c00040d781d20002067c2ff0001031619a800081870cec00040c1867a000205fc337000102ee18080008163105400040ad881a0002051c32f0001024e19880008117087c000407b843a000203bc3a3000100c60038073006101763c38b2e8077000401985cb165100d60008fe306023a34912401f82d6000445b830102f600cc00f4031802a025200fc5cb0062007c2a78a2e806700040bd827d1b121cec11d8fe2804307f400040158002001c4cd8034801700042e188b7081a0c0408d400780160054003801504d2002c010801500f619ea010c015006609a200ac001002a002c01d80451e6a09cc47d80208077000401a800100760052019c0150016017c0194015802a098202cc78b25b500865bc83931729005600a800b1e3a23bc0104019837e0dfc0d54015812a005400580590032014a02cc00b00b223bc022405980320052014c00105fe01fc04280290116207c28a86dd00ba38047e980b3012500a600082ff00b1005604a800b00520054022c1ab07260622010c1bf06fa062200ac02900160dac0b48001025206540cd81ed006a035c19f818903161c6419681e5110e504401080770352064c14a82d70d821a342348015142628f468f80ad222a08bc07a810719c606cc0638f5103b9005600a8d47139e07cc8ac822705f60be43174029801601140058029014502ae00087c10c9202ac92686b1083e54949cb8743196608642f98ded010502ae0008efd019a007478b877b256e4ea43a14029800202ac014832d025a0794643810500421b0434688ef187a2b5c5f18c191866302438c862d08d20004005836b016218b4196802100221a340f28c870d82195c08287c105fe00cc3f787ed015e0d6499f856b142642c482280f509f212ac42687cd1fe20d92058c1e5190e4cbc0608114815f0004196801105fe4adca92835316760a6465980e32042265c19e40ab80160114005836b00ee028e47780528143000403b80db05fe0b7c170807502d601b47908371094e004c2a392150bd901de00087c103ca4cbc03a87110d4205ac95b82e1056101d636b81e68053002c014804591de3c72014c00b06d60214014804500af0004051804b010a18f40bc8b15144e015c0088571256e0d4c15a947080af000431e8179162a028c0258a272816274c03a8cb3205a5494271853280a72e6c1c98b7e8053021401480ae809b1b5434f940a80870004659887f0f8640b49d040418f523a9a01fc59b1032215a005c00b009a05a401f80410326010c13487a703ae068404785b103da014c0d5863100ae34540d4818901421e5c0df888105e629b453582cb069a31e411c80aa80af023c2d882ab053e220453681f305e602840df4043807e14dc0054041801600fc058805704d100fe000804d0176064c0ca809504c205a40058047052a00fc03b8043031206ac0208405037d00fe000804d0176098404a800b008e0b5c14a8193032a05a401f81bf049e00d417981ab035a0c8c06282aa807f011c01f40bb84c202c6005805581f60152055c2f319522d14058844714dd02860508000813716ac45f809a81430e5c2328247112a4b82049c001072e0bfc1b28d7b0c52118c5584091a356098203ec08f04c1013602683ab00020134005807d011e024c3958d150f3e024401a8b4308620a4c47d82851596300c5e382f30d2216ac14e87e50fc613642f08211140a1ca43db87271352244c95c409380fa44ec0054091802a09e203ec261009b002c29b804c80cf00043959402809b02542d2800b009a2074072404d8002002c02385a50f46013401a832900aa23bc56b8be31d3a30245e682f300ce30cc39580612806319c0258c4500da1e340c28001117e286c6e98fc309b2087410880a10e4e28aa033c2af087e311202ac7a30231013600580398072010e00083970e5605546338c84807f00043d182ff072e24cc00c80b3237e1f0a01cc08100021e8c17f839712661ccc7dd87ad00fa142401f87c28033000417f804d02f9002e00c804300aa064c005803902d209a40d58631011e16c40d0819b0f16019c0df80ff05e601e64408a6d14d6024c0f94067800206840cd878b048e49f4114831d1a5a0b1202ac019008606ac01c81690016) (ReplayFast.packedGroup 6 0x1c270800a801f006c00782688037008c003800b00ba0014003800f0036007c07484f50046066c005812f037e062411880150096075c39081ab011e16c431880ff220e13e43d485a0803700ac007c023033600540d58007001622c4002845f001e04d40c48045028a006c0eb812f063a1c840df8921196e29c444086310782064a019cfd30235008e011802f84d2001c039800a803f001c002800b025e00541d8801f1162023c05d815901f6035c03d802f02d20d8c05a402f9162023c05d83e707d20a0405a8089024500ae064800a8047001c00588b1011e001400a80bb015a046422f81350096003c0a2802f0332027c06181050056037c745808d0112008c02484b111d6048c03687010dfe1bec2ad90d91b3d00ae015800a805f0014003800b1162117c09a800f028a0464056808f2a3212c40cb8689024603c40418105249a0ee4036401b88be0464056872d01ba4a3c0de92aa801f001c00588b108be04d408c80ad000a005405d805f001e066404f80c3020a3a2c06f836d11d5003e005805f000e22c422f81350232023c002800f032e06f43448123027e061c14080830209003e05680bb0962238c1708eb701be030c06b8a9c8017098400a800b0356003c0d48633005e00644408a6b047200140198095002a06fc0d58195003600b2019c261012a005400581ab001e06a4319802f00322204535823914e232dc0df8195000a001c12c803b01aa069c0c9402f801e00140138094801f001428d82608017001400a88ef012a0984029851b1812002c4408a6d1a8e003c61e872b0f36026c016c02d000d003e4778015000a001c04a805304c2146c005888114da351c6048b9b015a2dfc01786910b5603b42f08bcd09b208c43d481a719ae003c622402f91de00540028007012a014c130851b001622045cd8b7f116e005c0048c45179a08c40a6800f94d608e463c8c0915ae306474e800e80530dac00a80ef000e02ec05680bf1e6a039c7fb93a302a9009e00380ad002a0364073813101de0b344c24021916a1cac579879b102a0b1c66b80210f921dfc76e8c6907b9007e035808b01c9003e0ad81328013001c0568015189e04c2002c009000a003c00f81a104d2062c3ea8015000e04640cc845f015a22c405d81d713fa009c0a8401f800e01cc007c00f0129005e00f80b1002d003e004804704ae00240238033032a00540d58005035218cc0c580070176003c0c48045112629ac11c802f037e00a406c898505aa02ca017c009002a06ac00dc0d500aa064a007c0090556075c00a81ab000a06a4319818b000e22dc01781bf003222045368a73045a378c3ef87e1029e351c00a81ab035218cc0f6819305ae0d3400d869b031a0344007404784c200cc399800700b222d40568009032a00540d58005035218cc0c58815002e00bc79e8189008a06fc121889314d608e406a8193021e1e02019c007015a001400a82610066036422c80e7005e047c083806b0cee03aa019c009033609840198195000a06a40c58015003203845388cb704b100ce00388b50012062c38c80ad032a00140d480150356005c01781bf003203845388a6b196e31e411c80d50326013c0c482311242356c46b84f906a203d4684402f800e02b40514017916a02ec0bd826b003d00160048005002e068448081b0802f001c00b8033004b22c45af4017805e001c0568009002a02ec0cd80331162117c0978023037e00640c9801703ae009c4fe802480670014130402f80fa00160038073012a011c004802f03ae00540d58007033600cc00281b10722025409781bf002e01762708192802f00240c58015035607b42d8863101fe4efc03c8a7114d60bd40ea82f7196e08e48a8805c800b00cc004819b005e0aac0eb818b002a06ac0f68007000a04bc37981bf0032064c0c485b10c6203fc11880171196224c88382f505ee202453588e704724542002c007015a00cc004819b005e00540d580bb032a012c03781bf04b228f45218a3512f203540c9927906660444104800505c2136427282a9040e030c1528271010501be00a804b010a018e06c80aa8067023c04a8009005e023c0ca8263000e22dc0cd818b002a06ac0f6806f032618c40c48045025a224c49c81be805f005400481ab000e02ec45a805f032a018c0198075005e06fc00c81930c62256c06a403380be042a004c081006602440044033924a23bc7878007012a02b413088ef0012005405d8733102a0574029801f1e7a088c019810d181222045368d4712a2031c06140a3802a001c959820f01b206644cb80c080eb001c05d88b5005e1ccc00a815704fa08fc16a838d061a028c23540638152001a014c0d9005100ce0ae80dd1e7a2d5c0a880d701e500be39985bb026e055a004c009010200ae47d8015000e017c1d5831905222e54565845f00b2008c5e3952112ba304c3fb88ca8013002404040058222082409c80ad144e17e4283850b01062d5c344800480170054005400984c2042c004802b11de00542168c09173630cc56b8c3d16fe014c60c869127661ba4449871909ba136c06880cb14e229ac0178d27196e08e40318f591a3e045c3b9402b812a001c01985cb015a016403a802a8013002404a400b9ee63022004c5ff02160054003800b11de30245cd8c3315ae30f45bf80530b561c64319888114da))) (q (q (ReplayFast.packedGroup 5 0x1c00286c50d220bec17c8003007a44540b38a13139e089a00dc5a525a60044067801b1d0634da00dc0d903ca4cbc06780af017209fc1438ff1003a010c08080c5023a051a00cc00507ae005400b82c30b5614ec13b826f0e323d1400c83a5089608c4188836b06f601fc14d401981b2015a00bc0050a76005413b826f0e323d1409e829b002e0c0c2d883d700320e941bb844b06f60c8a00cc13d0096018a00bc005027a0a6c29d827704de1c647a28085074a0ddc22583d70f122bbc4de8cb719fa248405283ae802b001400b8005002a0b0c13b826f0e323d1429d8019074a0ddc22583d70f1208c400d83030b520d24188856906d60dec0b082bc8037001413b800d000a09bc3c4844b0e32034c14d8aef137a32dc49087f70b4a060485a816a8033001400a800d01b205240b083710142500200ac005002a005e00b800c802b00140268303027a0a6c34f8f4504ee14ec00a83a506ee00641d7801b1b222a0c4dd899107ad006e3608efc80331a7c2de88b301c6033200ac005001a16f4028400b800a0032004c00507a9001e0dc8005800a002c00381a10f2e0622003c00700e6025400c80050f060024033872b000e319c03680ad002a012c68a80270b4a1e3401b81e311c63f0c168807b1c3a12740b980348033002c11e80048017002c1348009000e0094130800b8012001c00c8e4f00150066002878300320024033872b18ce01b400380e9004600541d88873006d002e002878300320024033872b18ce01b400380e90046007c00a8109009602ec01480550b4a078c3c688e3006e23bc5bf8bcd1812306434880ff003601ec04f81030016405c8ad8a048037006c002878300320024033872b18ce01b400380e9004605cc1218b4f24da2d5a014c019005a002200dc0230032002400380210035008e00c801f000e009c0978094803f002468a8019800a1494492800511de18fa004c005003e001404c8019000a00c402f8007116200243c18015017602b408c845f026a146c0cc80c3013e041406f8e8b29a500660028019003f097c0cd401b800a1e0c00a8007116a1cb40908c67008205943a982e301d201b403d803f02e600dc00980db08da0ec200cc00511de3d7461e400f8e5e0102005c0050f06031c049926a801349c4002c02f000a001c012800a800b006413480230032068400a81ab001e06a4319819b03da001c00588b1000a02b408c8029001206640c48881037e027c5388cb718ba075c396807100661fdc46581928033008c005805f0032006c0c94019802a008c0d5800f035218cc003800b025e00644408a6b047206fc0eb808f0b56066c0f6805a8037) (ReplayFast.packedGroup 4 0x1b408a844b006e03dc1b5829b085a4622005c005001a02740004009800a0034000872d1419000e04a8005001a0894000c095000a09bc7a28277002a000c1eb878900120b0c00583030d8a00041d7856900220a6c00983a519fa2cf4a704013815a03640738013020e0bf44c24011800a0f5c056807703ca050425783a50872008c67e4001800a001c18186c505861a4413785ab0e3222d400983a500020a6c21694e101fe02f450982f505ee351c4e791ed0fde1fb418d85e28003016445a85a5015a02ec03b92d32822049c00885910b1200043e44013815a036422c8141041e4acc25684af132e06640a9400b802a00240018005015a04ac025800d0c7a05e42d280ad00b2013c0c080130e26004428581e300da15c45134009800a00540018009001a169405d88b502263c1c9268129012d0026002814b0019000e00280070012005413b826f0e323d1429d801705861a442d583d700320c0c362800b0006006c1bb81ef0516203c4088a210fde1fb424682268007001c0028f4506061b1413b826f0f120b0c2d586910e320a6c2168469003e2d0427e8025003a088405e8cb720be000a012c44d045e008e53e81d2803f0014003800904ee0c0c7a286c504de1a4423485ab0e32203c408801d051602f41088a2101fa13740fc8226803b)) (q (ReplayFast.packedGroup 2 0x40038005024a02dc13080018002000c0328095000a002c004800c8017001c01c80008013000c000802100c1000e0028087000300141f68095000a003400180010e5a1e8469b80410251000e04a8005001a001400080030012002c3968f4506061b1416185ab0a761ea40348c67001e04841d2837701f2) (ReplayFast.packedGroup 0 0x104d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2463063 : (runProg 6 (evenMask 217) (s2463063,get4 s2463063 0) p2463063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h54 h58 h59 h64 h84 h100 h112 h122 h123
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u48 := (R u112 Z2435 112)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2463063 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2812,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z834 65),Z3670,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1492,Z4118,Z1492,Z1492⟩,Z2175⟩,⟨⟨(R u71 Z303 71),(R (R Z3076 u58 58) u59 59),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1053 u69 69),Z3882,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1585,Z2323⟩,⟨⟨Z487,(R u64 Z3282 64),Z487,Z487⟩,⟨(R u121 Z1249 121),Z3960,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1769 u36 36),(R u112 Z2470 112)⟩,⟨⟨(R Z630 u69 69),Z3493,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1386,(R Z4032 u84 84),Z1386,Z1386⟩,(R u71 Z1991 71),(R Z2646 u123 123)⟩⟩,⟨⟨⟨Z35,Z2839,Z35,Z35⟩,⟨(R Z892 u84 84),Z3737,(R Z892 u84 84),(R Z892 u84 84)⟩,⟨Z1519,Z4136,Z1519,Z1519⟩,(R Z2217 u123 123)⟩,⟨⟨Z368,(R u57 Z3123 57),Z368,Z368⟩,⟨(R u70 Z1097 70),(R Z3906 u84 84),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1621,(R u112 Z2357 112)⟩,⟨⟨Z522,Z3335,Z522,Z522⟩,⟨(R Z1292 u58 58),Z3978,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u100 Z1833 100),(R u57 Z2499 57)⟩,⟨⟨(R u70 Z673 70),Z3545,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1411,Z4050,Z1411,Z1411⟩,(R u100 Z2049 100),Z2678⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2859,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,Z3789,Z942,Z942⟩,⟨Z1538,Z4159,Z1538,Z1538⟩,(R u112 Z2256 112)⟩,⟨⟨(R u65 Z411 65),(R u64 (R u54 Z3173 54) 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1142 71),Z3926,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u1 Z1653 1),Z2382⟩,⟨⟨Z553,Z3385,Z553,Z553⟩,⟨Z1328,Z3996,Z1328,Z1328⟩,(R Z1874 u5 5),(R u54 Z2547 54)⟩,⟨⟨(R u71 Z720 71),Z3579,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1442,Z4070,Z1442,Z1442⟩,(R u121 Z2100 121),Z2738⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z2924 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1004,Z3837,Z1004,Z1004⟩,Z1565,Z2291⟩,⟨⟨Z457,Z3253,Z457,Z457⟩,⟨Z1204,Z3942,Z1204,Z1204⟩,(R Z1716 u36 36),(R u112 Z2415 112)⟩,⟨⟨Z580,Z3441,Z580,Z580⟩,⟨(R Z1370 u123 123),Z4014,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u6 Z1923 6),Z2604⟩,⟨⟨(R u112 Z778 112),Z3617,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1468,Z4088,Z1468,Z1468⟩,(R Z2138 u58 58),(R u54 Z2760 54)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2819,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z3710,Z847,Z847⟩,⟨Z1500,Z4122,Z1500,Z1500⟩,Z2183⟩,⟨⟨(R u71 Z311 71),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z3891,Z1057,Z1057⟩,(R u64 Z1591 64),Z2327⟩,⟨⟨Z496,Z3318,Z496,Z496⟩,⟨(R u121 Z1257 121),Z3966,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u100 Z1775 100),(R u112 Z2479 112)⟩,⟨⟨(R u6 Z641 6),Z3503,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1390,(R Z4037 u84 84),Z1390,Z1390⟩,(R u71 Z1999 71),Z2651⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2844,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3746,Z898,Z898⟩,⟨Z1525,Z4147,Z1525,Z1525⟩,(R Z2222 u123 123)⟩,⟨⟨(R u1 Z377 1),(R u121 Z3137 121),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1113 7),Z3910,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1630,Z2361⟩,⟨⟨Z527,Z3351,Z527,Z527⟩,⟨Z1296,(R Z3982 u84 84),Z1296,Z1296⟩,(R u100 Z1842 100),(R u57 Z2506 57)⟩,⟨⟨(R u70 Z679 70),Z3555,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1420,Z4056,Z1420,Z1420⟩,(R u57 Z2067 57),(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u64 (R u54 Z2874 54) 64),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z949 u84 84),Z3803,(R Z949 u84 84),(R Z949 u84 84)⟩,⟨Z1546,Z4163,Z1546,Z1546⟩,(R u112 (R u100 Z2260 100) 112)⟩,⟨⟨Z424,(R (R (R Z3206 u118 118) u122 122) u128 128),Z424,Z424⟩,⟨(R u71 Z1150 71),Z3930,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u65 Z1673 65),Z2396⟩,⟨⟨Z557,Z3408,Z557,Z557⟩,⟨Z1339,Z4002,Z1339,Z1339⟩,Z1881,(R u54 Z2560 54)⟩,⟨⟨(R u71 Z727 71),Z3593,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1450,Z4074,Z1450,Z1450⟩,(R u121 Z2107 121),(R Z2747 u118 118)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2928 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z3854,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1570,Z2301⟩,⟨⟨Z466,(R (R Z3260 u123 123) u128 128),Z466,Z466⟩,⟨Z1216,(R Z3946 u84 84),Z1216,Z1216⟩,Z1724,Z2420⟩,⟨⟨Z599,Z3454,Z599,Z599⟩,⟨(R Z1374 u123 123),Z4018,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1938 70),(R Z2618 u59 59)⟩,⟨⟨(R u1 Z795 1),Z3629,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1477,Z4093,Z1477,Z1477⟩,(R Z2143 u58 58),(R u54 Z2765 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2824,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3716,Z858,Z858⟩,⟨Z1510,Z4127,Z1510,Z1510⟩,(R Z2194 u59 59)⟩,⟨⟨Z315,(R u57 Z3106 57),Z315,Z315⟩,⟨(R u6 Z1071 6),Z3898,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u64 Z1603 64),Z2335⟩,⟨⟨Z506,Z3322,Z506,Z506⟩,⟨Z1263,Z3970,Z1263,Z1263⟩,Z1783,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R u6 Z651 6),Z3514,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1394,(R Z4042 u84 84),Z1394,Z1394⟩,(R u71 Z2004 71),Z2658⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2849,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z907,Z3763,Z907,Z907⟩,⟨Z1530,Z4151,Z1530,Z1530⟩,Z2233⟩,⟨⟨Z391,(R u121 Z3144 121),Z391,Z391⟩,⟨(R u7 Z1122 7),Z3914,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1637 u128 128),(R u112 Z2366 112)⟩,⟨⟨Z536,Z3372,Z536,Z536⟩,⟨Z1309,Z3986,Z1309,Z1309⟩,(R u100 Z1848 100),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z695 7),Z3568,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1426 u84 84),Z4060,(R Z1426 u84 84),(R Z1426 u84 84)⟩,(R u57 Z2076 57),Z2700⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2904,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z961,Z3816,Z961,Z961⟩,⟨Z1552,Z4167,Z1552,Z1552⟩,(R u100 Z2264 100)⟩,⟨⟨Z434,(R (R (R Z3210 u118 118) u122 122) u128 128),Z434,Z434⟩,⟨(R u71 Z1156 71),Z3934,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u65 Z1682 65),(R Z2404 u48 48)⟩,⟨⟨Z570,Z3424,Z570,Z570⟩,⟨(R Z1347 u59 59),Z4006,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1890,(R (R Z2588 u118 118) u122 122)⟩,⟨⟨Z735,Z3598,Z735,Z735⟩,⟨Z1454,Z4079,Z1454,Z1454⟩,Z2119,(R Z2751 u118 118)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z2941 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1035,Z3862,Z1035,Z1035⟩,Z1575,Z2305⟩,⟨⟨Z472,(R u64 Z3266 64),Z472,Z472⟩,⟨(R u57 Z1226 57),Z3950,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1731 100),Z2425⟩,⟨⟨Z610,Z3471,Z610,Z610⟩,⟨Z1378,Z4023,Z1378,Z1378⟩,(R u70 Z1949 70),Z2630⟩,⟨⟨(R u1 Z806 1),Z3641,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1481,Z4098,Z1481,Z1481⟩,Z2158,(R u54 Z2776 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z876,Z3722,Z876,Z876⟩,⟨Z1514,Z4131,Z1514,Z1514⟩,Z2203⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z3116 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1086 70),Z3902,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1615,Z2348⟩,⟨⟨Z513,Z3326,Z513,Z513⟩,⟨Z1277,Z3974,Z1277,Z1277⟩,(R u100 Z1826 100),(R u57 Z2490 57)⟩,⟨⟨(R u70 Z664 70),Z3521,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1404,(R Z4046 u84 84),Z1404,Z1404⟩,(R u112 (R u100 Z2042 100) 112),(R Z2668 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2855,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z924,Z3783,Z924,Z924⟩,⟨Z1534,Z4155,Z1534,Z1534⟩,Z2252⟩,⟨⟨(R u65 Z403 65),Z3155,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1129 7),Z3920,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u1 Z1644 1),(R u112 Z2371 112)⟩,⟨⟨Z548,Z3378,Z548,Z548⟩,⟨(R Z1319 u122 122),Z3990,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1852,(R u121 Z2531 121)⟩,⟨⟨(R u7 Z706 7),Z3574,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1434,Z4064,Z1434,Z1434⟩,(R u57 Z2083 57),(R u54 Z2707 54)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z2909 u118 118) u128 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z974,Z3825,Z974,Z974⟩,Z1561,(R u112 Z2268 112)⟩,⟨⟨Z450,(R u64 Z3221 64),Z450,Z450⟩,⟨Z1187,Z3938,Z1187,Z1187⟩,Z1693,(R u112 Z2411 112)⟩,⟨⟨Z576,Z3433,Z576,Z576⟩,⟨Z1354,Z4010,Z1354,Z1354⟩,(R Z1901 u69 69),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R Z763 u48 48),Z3609,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1459,Z4084,Z1459,Z1459⟩,Z2128,(R u54 Z2756 54)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1043,Z3868,Z1043,Z1043⟩,Z1581,Z2315⟩,⟨⟨Z478,(R u64 Z3273 64),Z478,Z478⟩,⟨(R u57 Z1234 57),Z3954,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1746,(R u112 Z2463 112)⟩,⟨⟨Z622,Z3479,Z622,Z622⟩,⟨Z1382,Z4028,Z1382,Z1382⟩,(R u7 Z1976 7),(R Z2642 u123 123)⟩,⟨⟨(R u65 Z826 65),Z3651,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1485,Z4113,Z1485,Z1485⟩,(R Z2167 u122 122),Z2807⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2813,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z835 65),Z3680,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1493,Z4119,Z1493,Z1493⟩,Z2177⟩,⟨⟨(R u71 Z308 71),Z3098,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1054 u69 69),Z3883,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1586,Z2324⟩,⟨⟨Z490,(R u64 (R Z3288 u48 48) 64),Z490,Z490⟩,⟨(R u121 Z1251 121),Z3961,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1770 u36 36),(R u112 Z2472 112)⟩,⟨⟨(R Z632 u69 69),Z3498,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1387,(R Z4033 u84 84),Z1387,Z1387⟩,(R u71 Z1993 71),Z2647⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2840,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z894 u84 84),Z3739,(R Z894 u84 84),(R Z894 u84 84)⟩,⟨Z1520,Z4137,Z1520,Z1520⟩,(R Z2219 u123 123)⟩,⟨⟨(R u1 Z370 1),(R u57 Z3124 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1100 70),Z3907,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1624,(R u112 Z2358 112)⟩,⟨⟨Z524,Z3337,Z524,Z524⟩,⟨(R Z1293 u58 58),Z3979,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u100 Z1836 100),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z674 70),Z3546,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1413,Z4052,Z1413,Z1413⟩,(R u112 Z2051 112),(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u64 (R u54 Z2861 54) 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z945 u84 84),Z3791,(R Z945 u84 84),(R Z945 u84 84)⟩,⟨Z1539,Z4160,Z1539,Z1539⟩,(R u100 Z2257 100)⟩,⟨⟨(R u65 Z412 65),(R u64 Z3174 64),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1144 71),Z3927,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u1 Z1656 1),Z2393⟩,⟨⟨Z554,Z3386,Z554,Z554⟩,⟨Z1330,Z3997,Z1330,Z1330⟩,(R Z1875 u5 5),(R u54 Z2548 54)⟩,⟨⟨(R u71 Z721 71),Z3582,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1444,Z4071,Z1444,Z1444⟩,(R u121 Z2102 121),Z2739⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z2925 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1013,Z3839,Z1013,Z1013⟩,Z1566,Z2297⟩,⟨⟨Z459,Z3257,Z459,Z459⟩,⟨(R Z1210 u84 84),Z3943,(R Z1210 u84 84),(R Z1210 u84 84)⟩,(R u100 Z1720 100),(R u112 Z2416 112)⟩,⟨⟨Z583,Z3443,Z583,Z583⟩,⟨(R Z1371 u123 123),(R Z4015 u84 84),(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u54 (R u6 Z1924 6) 54),Z2610⟩,⟨⟨(R u112 Z781 112),Z3619,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1471,Z4089,Z1471,Z1471⟩,(R Z2140 u58 58),(R u54 Z2761 54)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z3712,Z849,Z849⟩,⟨Z1505,Z4123,Z1505,Z1505⟩,Z2185⟩,⟨⟨(R u71 Z312 71),(R (R Z3102 u122 122) u123 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z3895,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1595,Z2328⟩,⟨⟨Z500,Z3319,Z500,Z500⟩,⟨(R u121 Z1258 121),Z3967,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u100 Z1777 100),(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R u6 Z647 6),Z3508,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1391,(R Z4038 u84 84),Z1391,Z1391⟩,(R u71 Z2000 71),Z2652⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2845,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z902,Z3749,Z902,Z902⟩,⟨Z1526,Z4148,Z1526,Z1526⟩,Z2223⟩,⟨⟨(R u1 Z379 1),(R u121 Z3138 121),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1116 7),Z3911,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1634,Z2362⟩,⟨⟨Z531,Z3352,Z531,Z531⟩,⟨Z1298,Z3983,Z1298,Z1298⟩,(R u100 Z1844 100),(R u121 Z2516 121)⟩,⟨⟨Z682,Z3563,Z682,Z682⟩,⟨(R Z1422 u84 84),Z4057,(R Z1422 u84 84),(R Z1422 u84 84)⟩,(R u57 Z2070 57),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z2891,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z954,Z3805,Z954,Z954⟩,⟨Z1547,Z4164,Z1547,Z1547⟩,(R u112 Z2261 112)⟩,⟨⟨Z425,(R (R Z3207 u122 122) u128 128),Z425,Z425⟩,⟨(R u71 Z1152 71),Z3931,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u65 Z1676 65),Z2398⟩,⟨⟨Z559,Z3415,Z559,Z559⟩,⟨(R Z1344 u59 59),Z4003,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1883,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z729 71),Z3594,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1451,Z4075,Z1451,Z1451⟩,(R u121 Z2109 121),(R Z2748 u118 118)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z3858,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1571,Z2302⟩,⟨⟨Z468,(R (R Z3262 u123 123) u128 128),Z468,Z468⟩,⟨(R u57 Z1220 57),Z3947,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1725,Z2421⟩,⟨⟨(R Z601 u5 5),Z3467,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1375,Z4019,Z1375,Z1375⟩,(R u70 Z1940 70),(R Z2619 u59 59)⟩,⟨⟨(R u1 Z798 1),Z3632,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1478,Z4095,Z1478,Z1478⟩,Z2152,(R u54 Z2766 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3718,Z860,Z860⟩,⟨Z1511,Z4128,Z1511,Z1511⟩,(R Z2195 u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z3110 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3899,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u64 Z1607 64),Z2336⟩,⟨⟨Z507,Z3323,Z507,Z507⟩,⟨Z1269,Z3971,Z1269,Z1269⟩,Z1786,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u6 Z653 6),Z3515,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1395,(R Z4043 u84 84),Z1395,Z1395⟩,Z2005,Z2660⟩⟩,⟨⟨⟨Z88,Z2850,Z88,Z88⟩,⟨Z909,Z3775,Z909,Z909⟩,⟨Z1531,Z4152,Z1531,Z1531⟩,Z2239⟩,⟨⟨(R u65 Z396 65),(R u121 Z3148 121),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1124 7),Z3917,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1638 u128 128),(R u112 Z2367 112)⟩,⟨⟨Z537,Z3373,Z537,Z537⟩,⟨Z1312,Z3987,Z1312,Z1312⟩,(R u100 Z1849 100),(R u121 Z2525 121)⟩,⟨⟨(R u7 Z697 7),Z3569,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1428,Z4061,Z1428,Z1428⟩,(R u57 Z2078 57),(R u54 Z2703 54)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z2906 u118 118) u128 128),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z967,Z3817,Z967,Z967⟩,Z1553,Z2265⟩,⟨⟨Z437,Z3211,Z437,Z437⟩,⟨Z1158,Z3935,Z1158,Z1158⟩,(R u65 Z1684 65),(R Z2406 u48 48)⟩,⟨⟨Z572,Z3425,Z572,Z572⟩,⟨(R Z1348 u59 59),Z4007,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1892,(R (R Z2589 u118 118) u122 122)⟩,⟨⟨Z739,Z3599,Z739,Z739⟩,⟨Z1455,Z4080,Z1455,Z1455⟩,Z2121,Z2752⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u121 Z2942 121),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1037,Z3863,Z1037,Z1037⟩,Z1576,Z2307⟩,⟨⟨Z473,(R u64 Z3268 64),Z473,Z473⟩,⟨(R u57 Z1229 57),Z3951,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z1733 100),Z2427⟩,⟨⟨Z612,Z3472,Z612,Z612⟩,⟨Z1379,Z4025,Z1379,Z1379⟩,(R Z1952 u118 118),Z2632⟩,⟨⟨Z814,Z3642,Z814,Z814⟩,⟨Z1482,Z4099,Z1482,Z1482⟩,Z2161,(R u54 Z2777 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2836,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z878,Z3724,Z878,Z878⟩,⟨Z1516,Z4133,Z1516,Z1516⟩,Z2209⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z3117 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1089 70),Z3903,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1616,(R Z2353 u48 48)⟩,⟨⟨Z516,Z3327,Z516,Z516⟩,⟨Z1283,Z3975,Z1283,Z1283⟩,(R u100 Z1827 100),(R u57 Z2493 57)⟩,⟨⟨(R u70 Z667 70),Z3522,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1405,(R Z4047 u84 84),Z1405,Z1405⟩,(R u100 Z2043 100),Z2674⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2856,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,Z3784,Z935,Z935⟩,⟨Z1535,Z4156,Z1535,Z1535⟩,Z2253⟩,⟨⟨(R u65 Z405 65),Z3158,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1130 7),Z3921,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u1 Z1647 1),Z2372⟩,⟨⟨Z550,Z3380,Z550,Z550⟩,⟨(R Z1320 u122 122),Z3993,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1860,(R u121 Z2532 121)⟩,⟨⟨Z709,Z3575,Z709,Z709⟩,⟨Z1436,Z4066,Z1436,Z1436⟩,(R u121 Z2093 121),(R u54 Z2710 54)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z2910 u128 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z975,Z3830,Z975,Z975⟩,Z1562,(R u100 Z2269 100)⟩,⟨⟨Z451,(R Z3237 u59 59),Z451,Z451⟩,⟨Z1191,Z3939,Z1191,Z1191⟩,Z1701,(R u112 Z2412 112)⟩,⟨⟨Z577,Z3436,Z577,Z577⟩,⟨Z1356,Z4011,Z1356,Z1356⟩,(R Z1904 u69 69),Z2594⟩,⟨⟨(R u112 Z769 112),Z3613,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1462,Z4085,Z1462,Z1462⟩,Z2130,(R u54 Z2757 54)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3052,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1045,Z3875,Z1045,Z1045⟩,Z1582,Z2317⟩,⟨⟨Z480,(R u64 Z3275 64),Z480,Z480⟩,⟨(R u57 Z1235 57),Z3957,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1760,(R u112 Z2465 112)⟩,⟨⟨Z625,Z3486,Z625,Z625⟩,⟨Z1383,Z4029,Z1383,Z1383⟩,(R u7 Z1977 7),Z2643⟩,⟨⟨(R u65 Z828 65),Z3661,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1486,Z4114,Z1486,Z1486⟩,(R Z2168 u122 122),Z2808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2817,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z840,Z3707,Z840,Z840⟩,⟨Z1494,Z4120,Z1494,Z1494⟩,Z2179⟩,⟨⟨(R u71 Z309 71),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1055 u69 69),Z3887,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1587,Z2325⟩,⟨⟨Z493,(R u64 (R Z3290 u48 48) 64),Z493,Z493⟩,⟨(R u121 Z1252 121),Z3962,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u100 Z1773 100),(R u112 Z2474 112)⟩,⟨⟨Z633,Z3500,Z633,Z633⟩,⟨Z1388,(R Z4034 u84 84),Z1388,Z1388⟩,(R u71 Z1994 71),Z2648⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2841,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z895 u84 84),Z3741,(R Z895 u84 84),(R Z895 u84 84)⟩,⟨Z1522,Z4138,Z1522,Z1522⟩,(R Z2220 u123 123)⟩,⟨⟨(R u1 Z373 1),(R u121 Z3132 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1105 u118 118),Z3908,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1625,(R u112 Z2359 112)⟩,⟨⟨Z525,Z3339,Z525,Z525⟩,⟨(R Z1294 u58 58),Z3980,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u100 Z1837 100),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z676 70),Z3547,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1414,Z4053,Z1414,Z1414⟩,(R u112 (R u100 Z2054 100) 112),(R u100 Z2681 100)⟩⟩,⟨⟨⟨Z141,(R u54 Z2863 54),Z141,Z141⟩,⟨(R Z947 u84 84),Z3792,(R Z947 u84 84),(R Z947 u84 84)⟩,⟨Z1541,Z4161,Z1541,Z1541⟩,(R u100 Z2258 100)⟩,⟨⟨Z417,Z3194,Z417,Z417⟩,⟨(R u71 Z1146 71),Z3928,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1661,Z2394⟩,⟨⟨Z555,Z3390,Z555,Z555⟩,⟨Z1334,Z3998,Z1334,Z1334⟩,(R Z1876 u5 5),(R u54 Z2554 54)⟩,⟨⟨(R u71 Z723 71),Z3589,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1445,Z4072,Z1445,Z1445⟩,(R u121 Z2104 121),Z2742⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u57 Z2926 57),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1019,Z3840,Z1019,Z1019⟩,Z1567,Z2299⟩,⟨⟨Z460,(R (R Z3258 u123 123) u128 128),Z460,Z460⟩,⟨(R Z1212 u84 84),Z3944,(R Z1212 u84 84),(R Z1212 u84 84)⟩,(R u100 Z1721 100),(R u112 Z2418 112)⟩,⟨⟨Z590,Z3445,Z590,Z590⟩,⟨(R Z1372 u123 123),Z4016,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u54 (R u6 Z1925 6) 54),(R Z2615 u59 59)⟩,⟨⟨(R u112 Z784 112),Z3620,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1475,Z4091,Z1475,Z1475⟩,(R Z2141 u58 58),(R u54 Z2762 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2821,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z3713,Z854,Z854⟩,⟨Z1508,Z4125,Z1508,Z1508⟩,(R Z2191 u59 59)⟩,⟨⟨(R u71 Z313 71),(R (R Z3104 u122 122) u128 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3896,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R u64 Z1596 64),Z2329⟩,⟨⟨Z503,Z3320,Z503,Z503⟩,⟨(R u121 Z1260 121),Z3968,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u100 Z1778 100),(R u112 Z2483 112)⟩,⟨⟨(R u6 Z648 6),Z3509,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1392,(R Z4039 u84 84),Z1392,Z1392⟩,(R u71 Z2002 71),Z2654⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2846,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z903,Z3756,Z903,Z903⟩,⟨Z1528,Z4149,Z1528,Z1528⟩,Z2226⟩,⟨⟨(R u1 Z382 1),(R u121 Z3142 121),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1118 7),Z3912,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1635 u128 128),Z2363⟩,⟨⟨Z533,Z3353,Z533,Z533⟩,⟨Z1301,Z3984,Z1301,Z1301⟩,(R u100 Z1846 100),(R u121 Z2519 121)⟩,⟨⟨Z686,Z3564,Z686,Z686⟩,⟨(R Z1423 u84 84),Z4058,(R Z1423 u84 84),(R Z1423 u84 84)⟩,(R u57 Z2072 57),(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2892,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z955,Z3806,Z955,Z955⟩,⟨Z1549,Z4165,Z1549,Z1549⟩,(R u112 Z2262 112)⟩,⟨⟨Z431,(R (R Z3208 u118 118) u128 128),Z431,Z431⟩,⟨(R u71 Z1153 71),Z3932,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u65 Z1679 65),Z2399⟩,⟨⟨Z560,Z3417,Z560,Z560⟩,⟨(R Z1345 u59 59),Z4004,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1884,Z2570⟩,⟨⟨(R u71 Z730 71),Z3595,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1452,Z4076,Z1452,Z1452⟩,Z2112,(R Z2749 u118 118)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z2939 121),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1032,Z3859,Z1032,Z1032⟩,Z1572,Z2303⟩,⟨⟨Z469,(R Z3263 u123 123),Z469,Z469⟩,⟨(R u57 Z1223 57),Z3948,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1727,Z2422⟩,⟨⟨(R Z602 u5 5),Z3469,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1376,Z4021,Z1376,Z1376⟩,(R u70 Z1944 70),(R Z2620 u59 59)⟩,⟨⟨(R u1 Z802 1),Z3633,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1479,Z4096,Z1479,Z1479⟩,Z2154,(R u54 Z2770 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2833,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3719,Z863,Z863⟩,⟨Z1512,Z4129,Z1512,Z1512⟩,(R Z2196 u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z3111 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3900,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1608,Z2337⟩,⟨⟨Z510,Z3324,Z510,Z510⟩,⟨Z1271,Z3972,Z1271,Z1271⟩,Z1789,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z656,Z3517,Z656,Z656⟩,⟨Z1400,(R Z4044 u84 84),Z1400,Z1400⟩,Z2011,Z2662⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2853,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z913,Z3776,Z913,Z913⟩,⟨Z1532,Z4153,Z1532,Z1532⟩,(R u112 Z2250 112)⟩,⟨⟨(R u65 Z399 65),(R u121 Z3149 121),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1126 7),Z3918,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1639 u128 128),(R u112 Z2368 112)⟩,⟨⟨Z542,Z3375,Z542,Z542⟩,⟨(R Z1317 u122 122),Z3988,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u100 Z1850 100),(R u121 Z2528 121)⟩,⟨⟨(R u7 Z701 7),Z3570,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1430,Z4062,Z1430,Z1430⟩,(R u57 Z2080 57),(R u54 Z2704 54)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z2907 u118 118) u128 128),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z972,Z3821,Z972,Z972⟩,Z1558,(R u112 (R u100 Z2266 100) 112)⟩,⟨⟨Z440,(R u64 Z3219 64),Z440,Z440⟩,⟨Z1163,Z3936,Z1163,Z1163⟩,(R u65 Z1685 65),(R u112 Z2409 112)⟩,⟨⟨Z574,Z3427,Z574,Z574⟩,⟨Z1349,Z4008,Z1349,Z1349⟩,Z1895,(R Z2591 u122 122)⟩,⟨⟨Z745,Z3602,Z745,Z745⟩,⟨Z1456,Z4081,Z1456,Z1456⟩,Z2122,(R u54 Z2754 54)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u121 Z2943 121),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1039,Z3864,Z1039,Z1039⟩,Z1578,Z2311⟩,⟨⟨Z474,(R u64 Z3269 64),Z474,Z474⟩,⟨(R u57 Z1231 57),Z3952,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1736,Z2434⟩,⟨⟨Z616,Z3473,Z616,Z616⟩,⟨Z1380,Z4026,Z1380,Z1380⟩,Z1958,Z2639⟩,⟨⟨(R u65 Z821 65),Z3644,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1483,Z4100,Z1483,Z1483⟩,(R Z2164 u122 122),(R u54 Z2779 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2837,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z880,Z3733,Z880,Z880⟩,⟨Z1517,Z4134,Z1517,Z1517⟩,Z2211⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z3118 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1091 70),Z3904,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1618,(R Z2355 u48 48)⟩,⟨⟨Z519,Z3328,Z519,Z519⟩,⟨Z1290,Z3976,Z1290,Z1290⟩,(R u100 Z1828 100),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z668 70),Z3524,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1407,Z4048,Z1407,Z1407⟩,(R u112 Z2045 112),Z2675⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2857,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z3786,Z937,Z937⟩,⟨Z1536,Z4157,Z1536,Z1536⟩,(R u112 (R u100 Z2254 100) 112)⟩,⟨⟨(R u65 Z408 65),(R u64 (R u54 Z3160 54) 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1132,Z3922,Z1132,Z1132⟩,(R u1 Z1649 1),Z2374⟩,⟨⟨Z551,Z3382,Z551,Z551⟩,⟨(R Z1321 u122 122),Z3994,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1866,Z2537⟩,⟨⟨(R u71 Z714 71),Z3577,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1439,Z4067,Z1439,Z1439⟩,(R u121 Z2096 121),Z2719⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z2911 u118 118) u128 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z976,Z3833,Z976,Z976⟩,Z1563,Z2276⟩,⟨⟨Z453,Z3251,Z453,Z453⟩,⟨Z1193,Z3940,Z1193,Z1193⟩,Z1710,(R u112 Z2413 112)⟩,⟨⟨Z578,Z3437,Z578,Z578⟩,⟨Z1360,Z4012,Z1360,Z1360⟩,Z1905,Z2597⟩,⟨⟨(R u112 Z772 112),Z3615,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1465,Z4086,Z1465,Z1465⟩,Z2132,(R u54 Z2758 54)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u64 Z3069 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1048,Z3880,Z1048,Z1048⟩,Z1583,Z2318⟩,⟨⟨Z481,(R u64 Z3277 64),Z481,Z481⟩,⟨Z1237,Z3958,Z1237,Z1237⟩,Z1763,(R u112 Z2466 112)⟩,⟨⟨(R Z627 u69 69),Z3488,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1384,Z4030,Z1384,Z1384⟩,(R u7 Z1978 7),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z830 65),Z3663,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1487,Z4116,Z1487,Z1487⟩,(R Z2169 u122 122),Z2809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2818,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3708,Z845,Z845⟩,⟨Z1499,Z4121,Z1499,Z1499⟩,Z2181⟩,⟨⟨(R u71 Z310 71),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1056 u69 69),Z3888,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1589,Z2326⟩,⟨⟨Z495,Z3317,Z495,Z495⟩,⟨(R u121 Z1255 121),Z3965,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u100 Z1774 100),(R u112 Z2476 112)⟩,⟨⟨(R u6 Z638 6),Z3501,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1389,(R Z4035 u84 84),Z1389,Z1389⟩,(R u71 Z1997 71),Z2649⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2843,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z897 u84 84),Z3743,(R Z897 u84 84),(R Z897 u84 84)⟩,⟨Z1523,Z4139,Z1523,Z1523⟩,(R Z2221 u123 123)⟩,⟨⟨(R u1 Z376 1),(R u121 Z3136 121),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1110,Z3909,Z1110,Z1110⟩,Z1627,Z2360⟩,⟨⟨Z526,Z3341,Z526,Z526⟩,⟨(R Z1295 u58 58),(R Z3981 u84 84),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u100 Z1839 100),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z677 70),Z3548,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1417,Z4054,Z1417,Z1417⟩,Z2064,Z2684⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u64 (R u54 Z2870 54) 64),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z948 u84 84),Z3795,(R Z948 u84 84),(R Z948 u84 84)⟩,⟨Z1545,Z4162,Z1545,Z1545⟩,Z2259⟩,⟨⟨Z421,(R (R (R Z3205 u118 118) u122 122) u128 128),Z421,Z421⟩,⟨(R u71 Z1148 71),Z3929,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u65 Z1670 65),Z2395⟩,⟨⟨Z556,Z3403,Z556,Z556⟩,⟨Z1336,Z4001,Z1336,Z1336⟩,Z1880,Z2557⟩,⟨⟨(R u71 Z726 71),Z3591,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1448,Z4073,Z1448,Z1448⟩,(R u121 Z2106 121),Z2745⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z2927 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z3841,Z1022,Z1022⟩,Z1569,Z2300⟩,⟨⟨Z463,(R (R Z3259 u123 123) u128 128),Z463,Z463⟩,⟨(R Z1215 u84 84),(R Z3945 u84 84),(R Z1215 u84 84),(R Z1215 u84 84)⟩,(R u100 Z1722 100),Z2419⟩,⟨⟨Z596,Z3446,Z596,Z596⟩,⟨(R Z1373 u123 123),Z4017,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1935 70),(R Z2616 u59 59)⟩,⟨⟨Z786,Z3623,Z786,Z786⟩,⟨Z1476,Z4092,Z1476,Z1476⟩,(R Z2142 u58 58),(R u54 Z2764 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3715,Z856,Z856⟩,⟨Z1509,Z4126,Z1509,Z1509⟩,(R Z2193 u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3105,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1069 6),Z3897,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1601,Z2334⟩,⟨⟨Z504,Z3321,Z504,Z504⟩,⟨(R u121 Z1261 121),Z3969,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u100 Z1780 100),(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R u6 Z650 6),Z3512,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1393,(R Z4041 u84 84),Z1393,Z1393⟩,(R u71 Z2003 71),Z2656⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2847,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z905,Z3757,Z905,Z905⟩,⟨Z1529,Z4150,Z1529,Z1529⟩,Z2227⟩,⟨⟨(R u1 Z385 1),(R u121 Z3143 121),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1120 7),Z3913,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1636 u128 128),Z2365⟩,⟨⟨Z534,Z3359,Z534,Z534⟩,⟨Z1306,Z3985,Z1306,Z1306⟩,(R u100 Z1847 100),(R u121 Z2522 121)⟩,⟨⟨(R u7 Z691 7),Z3566,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1425 u84 84),Z4059,(R Z1425 u84 84),(R Z1425 u84 84)⟩,(R u57 Z2074 57),(R Z2695 u84 84)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2895,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z958,Z3810,Z958,Z958⟩,⟨Z1550,Z4166,Z1550,Z1550⟩,(R u100 Z2263 100)⟩,⟨⟨Z433,(R (R Z3209 u118 118) u122 122),Z433,Z433⟩,⟨(R u71 Z1155 71),Z3933,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u65 Z1681 65),Z2401⟩,⟨⟨Z565,Z3422,Z565,Z565⟩,⟨(R Z1346 u59 59),Z4005,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1886,Z2583⟩,⟨⟨(R u71 Z732 71),Z3596,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1453,Z4077,Z1453,Z1453⟩,Z2117,(R Z2750 u118 118)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u121 Z2940 121),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1034,Z3861,Z1034,Z1034⟩,Z1573,Z2304⟩,⟨⟨Z471,(R u64 Z3265 64),Z471,Z471⟩,⟨(R u57 Z1225 57),Z3949,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1730 100),Z2424⟩,⟨⟨Z609,Z3470,Z609,Z609⟩,⟨Z1377,Z4022,Z1377,Z1377⟩,(R u70 Z1946 70),Z2627⟩,⟨⟨(R u1 Z804 1),Z3635,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1480,Z4097,Z1480,Z1480⟩,Z2156,(R u54 Z2771 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2834,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z3721,Z868,Z868⟩,⟨Z1513,Z4130,Z1513,Z1513⟩,Z2200⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z3112 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3901,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1614,Z2346⟩,⟨⟨Z512,Z3325,Z512,Z512⟩,⟨Z1272,Z3973,Z1272,Z1272⟩,Z1798,Z2488⟩,⟨⟨(R u70 Z661 70),Z3519,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1402,(R Z4045 u84 84),Z1402,Z1402⟩,Z2040,Z2665⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z916,Z3780,Z916,Z916⟩,⟨Z1533,Z4154,Z1533,Z1533⟩,(R u100 Z2251 100)⟩,⟨⟨(R u65 Z402 65),(R u121 Z3150 121),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1127 7),Z3919,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1640,(R u112 Z2369 112)⟩,⟨⟨Z545,Z3376,Z545,Z545⟩,⟨(R Z1318 u122 122),Z3989,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u100 Z1851 100),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z703 7),Z3572,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1431,Z4063,Z1431,Z1431⟩,(R u57 Z2081 57),(R u54 Z2706 54)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z2908 u118 118),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z973,Z3823,Z973,Z973⟩,Z1559,(R u112 (R u100 Z2267 100) 112)⟩,⟨⟨Z442,(R u64 Z3220 64),Z442,Z442⟩,⟨Z1181,Z3937,Z1181,Z1181⟩,Z1687,(R u112 Z2410 112)⟩,⟨⟨Z575,Z3432,Z575,Z575⟩,⟨Z1353,Z4009,Z1353,Z1353⟩,(R Z1900 u69 69),(R (R Z2592 u118 118) u122 122)⟩,⟨⟨(R Z761 u48 48),Z3606,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1457,Z4083,Z1457,Z1457⟩,Z2126,(R u54 Z2755 54)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u121 Z2944 121),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1041,Z3866,Z1041,Z1041⟩,Z1579,Z2313⟩,⟨⟨Z477,(R u64 Z3271 64),Z477,Z477⟩,⟨(R u57 Z1232 57),Z3953,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1744,(R u112 Z2462 112)⟩,⟨⟨Z618,Z3477,Z618,Z618⟩,⟨Z1381,Z4027,Z1381,Z1381⟩,(R u7 Z1971 7),(R Z2641 u123 123)⟩,⟨⟨(R u65 Z824 65),Z3645,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1484,Z4101,Z1484,Z1484⟩,(R Z2166 u122 122),Z2806⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2838,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z3735,Z889,Z889⟩,⟨Z1518,Z4135,Z1518,Z1518⟩,Z2214⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z3122 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1095 70),(R Z3905 u84 84),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1619,(R u112 Z2356 112)⟩,⟨⟨Z521,Z3331,Z521,Z521⟩,⟨(R Z1291 u58 58),Z3977,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u100 Z1831 100),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z670 70),Z3539,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1408,Z4049,Z1408,Z1408⟩,(R u112 (R u100 Z2048 100) 112),(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2858,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z939,Z3787,Z939,Z939⟩,⟨Z1537,Z4158,Z1537,Z1537⟩,(R u112 Z2255 112)⟩,⟨⟨(R u65 Z409 65),(R u64 (R u54 Z3172 54) 64),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1139 71),Z3925,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u1 Z1650 1),Z2380⟩,⟨⟨Z552,Z3384,Z552,Z552⟩,⟨Z1322,Z3995,Z1322,Z1322⟩,Z1869,Z2541⟩,⟨⟨(R u71 Z717 71),Z3578,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1440,Z4068,Z1440,Z1440⟩,(R u121 Z2098 121),Z2726⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z2923 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z977,Z3835,Z977,Z977⟩,Z1564,Z2289⟩,⟨⟨Z454,Z3252,Z454,Z454⟩,⟨Z1198,Z3941,Z1198,Z1198⟩,(R Z1715 u36 36),(R u112 Z2414 112)⟩,⟨⟨Z579,Z3439,Z579,Z579⟩,⟨Z1365,Z4013,Z1365,Z1365⟩,(R u54 (R u6 Z1915 6) 54),Z2598⟩,⟨⟨(R u112 Z775 112),Z3616,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1466,Z4087,Z1466,Z1466⟩,Z2135,(R u54 Z2759 54)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u64 Z3071 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1051 u69 69),Z3881,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1584,Z2320⟩,⟨⟨Z484,(R u64 Z3279 64),Z484,Z484⟩,⟨(R u121 Z1246 121),Z3959,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1768 u36 36),(R u112 Z2468 112)⟩,⟨⟨(R Z628 u69 69),Z3491,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1385,Z4031,Z1385,Z1385⟩,Z1979,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z832 65),Z3665,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1488,Z4117,Z1488,Z1488⟩,Z2170,Z2811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2463063 ok2463063)
