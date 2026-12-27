import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2462028 : Store4 := (node (node (node (node (node (node (lf 141839281733636) (lf 1089543) (lf 141839281733636) (lf 141839281733636)) (lf 102816082665643) (lf 128107668906183) (lf 68727060930661)) (node (node (lf 1187857) (lf 16912449543) (lf 1187857) (lf 1187857)) (lf 1387141674337476628) (lf 101553901350691461298487312) (lf 1085498367650955440)) (node (node (lf 120407194820755) (lf 138549740404776) (lf 120407194820755) (lf 120407194820755)) (lf 1414164371881811994) (lf 8389369933) (lf 3482023)) (node (node (lf 55528088969251) (lf 15302574180) (lf 55528088969251) (lf 55528088969251)) (lf 105015911309471) (lf 13134568226422339960868) (lf 3408201))) (node (node (node (lf 1122437) (lf 1753221) (lf 1122437) (lf 1122437)) (lf 7315234853) (lf 120410282221763) (lf 139104396091597)) (node (node (lf 3557007381) (lf 13422362641) (lf 3557007381) (lf 3557007381)) (lf 104465954168982) (lf 761877) (lf 2072701)) (node (node (lf 12684894365) (lf 102266795671606) (lf 12684894365) (lf 12684894365)) (lf 68723570860085) (lf 69825498701903) (lf 3293455)) (node (node (lf 1368103) (lf 15033221216) (lf 1368103) (lf 1368103)) (lf 106115691389105) (lf 57731273498697) (lf 3277151))) (node (node (node (lf 110512261243017) (lf 17046683653) (lf 110512261243017) (lf 110512261243017)) (lf 4228243499) (lf 7315628109) (lf 61030076833839)) (node (node (lf 6715326495144419672198) (lf 16644186232) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524816023605) (lf 8120901705) (lf 140203706269886)) (node (node (lf 14966595743) (lf 14631256122) (lf 14966595743) (lf 14966595743)) (lf 106115557138605) (lf 140202699612319) (lf 3244331)) (node (node (lf 819750800901554310) (lf 17046683750) (lf 819750800901554310) (lf 819750800901554310)) (lf 111063963566275) (lf 132506789388489) (lf 3359083))) (node (node (node (lf 1679533) (lf 13422878792) (lf 1679533) (lf 1679533)) (lf 91882494649641645491191824) (lf 5302214727) (lf 1974385)) (node (node (lf 101715631349897) (lf 136349643374616) (lf 101715631349897) (lf 101715631349897)) (lf 136901614297257) (lf 1117012018962432152) (lf 8389402689)) (node (node (lf 123705863938201) (lf 131954281152576) (lf 123705863938201) (lf 123705863938201)) (lf 69823216705591) (lf 123709890896033) (lf 3211577)) (node (lf 101716705222793) (lf 118210990497987) (lf 131407546245323) (lf 3473785)))) (node (node (node (node (lf 1204359) (lf 1187973) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 128106595131529) (lf 110016382146554406048989228)) (node (node (lf 663569) (lf 10200743953) (lf 663569) (lf 663569)) (lf 103915996881045) (lf 123709085573321) (lf 2039989)) (node (node (lf 981871590655615122) (lf 105565196386356) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399583387) (lf 139103322218715) (lf 3178761)) (node (node (lf 55528894308389) (lf 16644751480) (lf 55528894308389) (lf 55528894308389)) (lf 140200551833775) (lf 128108474179749) (lf 3162443))) (node (node (node (lf 73735) (lf 15033475168) (lf 73735) (lf 73735)) (lf 12684992683) (lf 129206509461699) (lf 9298240007368016167116)) (node (node (lf 810733704834072708) (lf 1785873) (lf 810733704834072708) (lf 810733704834072708)) (lf 1515577) (lf 122610110881943) (lf 16980484285)) (node (node (lf 14832607389) (lf 14631223350) (lf 14832607389) (lf 14832607389)) (lf 68723570810909) (lf 123710025195727) (lf 3408153)) (node (node (lf 56628540153895) (lf 138553498501216) (lf 56628540153895) (lf 56628540153895)) (lf 106115557171361) (lf 66527500755017) (lf 3514795))) (node (node (node (lf 237585) (lf 10201653272) (lf 237585) (lf 237585)) (lf 12819243183) (lf 15906480331) (lf 140203907735787)) (node (node (lf 84628054252200188107210772) (lf 17046839422) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35737953443865) (lf 66526963769369) (lf 8523849793)) (node (node (lf 12819095703) (lf 128655343566906) (lf 12819095703) (lf 12819095703)) (lf 139101174472861) (lf 9371954918371161129118) (lf 3326257)) (node (node (lf 89464347826477860678582308) (lf 139653681234026) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 6778626117) (lf 136905372803273) (lf 3539307))) (node (node (node (lf 647185) (lf 1785991) (lf 647185) (lf 647185)) (lf 106114751783081) (lf 14027448519) (lf 132507192107185)) (node (node (lf 7969822190145161576596) (lf 100066832859176) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184565) (lf 121510733373595) (lf 7584096321)) (node (node (lf 8264866511433774596240) (lf 14362935368) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216672799) (lf 1013431976714764448) (lf 3178813)) (node (lf 8560118009301034123428) (lf 963883583311200390) (lf 130857723322538) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 12080685108) (lf 1597587) (lf 1597587)) (lf 129205167022243) (lf 8560226109437932765320) (lf 132507057873069)) (node (node (lf 1712273) (lf 12080021521) (lf 1712273) (lf 1712273)) (lf 1396149973103861798) (lf 132505178579145) (lf 138555109966004)) (node (node (lf 4093911069) (lf 123157382692916) (lf 4093911069) (lf 4093911069)) (lf 855787295844155546) (lf 139103322218701) (lf 3195149)) (node (node (lf 95119098552483) (lf 15302606948) (lf 95119098552483) (lf 95119098552483)) (lf 9371810785588483047582) (lf 1612349146718330950) (lf 3178833))) (node (node (node (lf 1122439) (lf 1089638) (lf 1122439) (lf 1122439)) (lf 15906250925) (lf 1053962173398221003) (lf 1957999)) (node (node (lf 1252030385236402182) (lf 15301640209) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 66524279136309) (lf 122060287959190) (lf 8523735103)) (node (node (lf 2080595991) (lf 128655075131446) (lf 2080595991) (lf 2080595991)) (lf 106115557187757) (lf 140202833862871) (lf 3211553)) (node (node (lf 88858040197222780681601030) (lf 131956697071716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 869299194305118384) (lf 62129454227529) (lf 3457381))) (node (node (node (lf 1286289) (lf 12080701492) (lf 1286289) (lf 1286289)) (lf 16040452267) (lf 14832738501) (lf 140203907735727)) (node (node (lf 88520954929301) (lf 102264782405656) (lf 88520954929301) (lf 88520954929301)) (lf 94300641436780481776779288) (lf 123709622509721) (lf 8523751521)) (node (node (lf 1318945) (lf 139650460008506) (lf 1318945) (lf 1318945)) (lf 9298010295745849426076) (lf 106389051217826615441096736) (lf 3473717)) (node (node (lf 128104447402149) (lf 138555109113976) (lf 128104447402149) (lf 128104447402149)) (lf 8412634141899923931268) (lf 1117024664621449416) (lf 3309935))) (node (node (node (lf 1695889) (lf 15301927012) (lf 1695889) (lf 1695889)) (lf 132503030833321) (lf 14966972619) (lf 132507057856721)) (node (node (lf 1269787) (lf 14362673192) (lf 1269787) (lf 1269787)) (lf 106115288604825) (lf 122060556427418) (lf 3219847)) (node (node (lf 2886000675) (lf 13422608456) (lf 2886000675) (lf 2886000675)) (lf 106115691405471) (lf 1876069) (lf 3350935)) (node (lf 8560118009301034107016) (lf 99135754527527676485877828) (lf 1941613) (lf 3441021)))) (node (node (node (node (lf 73733) (lf 12885426181) (lf 73733) (lf 73733)) (lf 1417261) (lf 1663051) (lf 139104127639725)) (node (node (lf 84672462880915) (lf 12482723857) (lf 84672462880915) (lf 84672462880915)) (lf 1396149973036613654) (lf 8855378520966094717072) (lf 16712016057)) (node (node (lf 10537361557) (lf 131953475846196) (lf 10537361557) (lf 10537361557)) (lf 35738222026805) (lf 1135030266232520860) (lf 3162383)) (node (node (lf 8412490009117514285188) (lf 16644784248) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 96716463925156082222497824) (lf 1612349146650951718) (lf 3473749))) (node (node (node (lf 1122313) (lf 16643981317) (lf 1122313) (lf 1122313)) (lf 8707709976289488486564) (lf 6241755211) (lf 62129856897103)) (node (node (lf 118208171548823) (lf 15704662122) (lf 118208171548823) (lf 118208171548823)) (lf 66524279136297) (lf 1777753) (lf 17114710238)) (node (node (lf 6375858207) (lf 139650191573046) (lf 6375858207) (lf 6375858207)) (lf 103916399665309) (lf 122610245099727) (lf 3211559)) (node (node (lf 100617059360931) (lf 15704342630) (lf 100617059360931) (lf 100617059360931)) (lf 869298094524989600) (lf 57731139051561) (lf 3408231))) (node (node (node (lf 1417349) (lf 12483354682) (lf 1417349) (lf 1417349)) (lf 8781505959783715651750) (lf 1695823) (lf 1144046262788374702)) (node (node (lf 119307817394327) (lf 14630977560) (lf 119307817394327) (lf 119307817394327)) (lf 106115288719529) (lf 136904298930377) (lf 8389599329)) (node (node (lf 106113677910169) (lf 123158187999296) (lf 106113677910169) (lf 106113677910169)) (lf 69823350956091) (lf 123710025179297) (lf 3408183)) (node (lf 128105521160359) (lf 1630279) (lf 1925227) (lf 3375481))) (node (node (node (lf 1433759) (lf 16107044871) (lf 1433759) (lf 1433759)) (lf 8855234388183685070992) (lf 16040845519) (lf 1085498367919587536)) (node (node (lf 120407194837147) (lf 11275124776) (lf 120407194837147) (lf 120407194837147)) (lf 9150418326558640242840) (lf 1810525) (lf 3326211)) (node (node (lf 11476983971) (lf 138551887888456) (lf 11476983971) (lf 11476983971)) (lf 140200686117047) (lf 1603340847951945796) (lf 3211591)) (node (lf 58827831894059) (lf 114912455614661) (lf 59930565189709) (lf 3408255))))) (node (node (node (node (node (lf 1204357) (lf 1106053) (lf 1204357) (lf 1204357)) (lf 129204361732267) (lf 128106595147913) (lf 62129722662957)) (node (node (lf 139273) (lf 16912539772) (lf 139273) (lf 139273)) (lf 1387139475112755220) (lf 114912858317001) (lf 1085497268139327664)) (node (node (lf 120409073901723) (lf 139649252048936) (lf 120409073901723) (lf 120409073901723)) (lf 1414163272302936090) (lf 8389369885) (lf 3514795)) (node (node (lf 55528894275619) (lf 1753190) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866551) (lf 15906709733) (lf 3424585))) (node (node (node (lf 1220741) (lf 1785861) (lf 1220741) (lf 1220741)) (lf 7315365933) (lf 129206375243971) (lf 139104396091565)) (node (node (lf 99516071190675) (lf 13422960712) (lf 99516071190675) (lf 99516071190675)) (lf 101167352037526) (lf 565269) (lf 8389500989)) (node (node (lf 14832378013) (lf 105565330604086) (lf 14832378013) (lf 14832378013)) (lf 68723570860061) (lf 69825498701855) (lf 3326223)) (node (node (lf 30239321546787) (lf 128657893703776) (lf 30239321546787) (lf 30239321546787)) (lf 106115691389089) (lf 57731273498665) (lf 3318163))) (node (node (node (lf 6198790635083801870468) (lf 17046741118) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449468967) (lf 14027432139) (lf 69826438291535)) (node (node (lf 7895918115861830975622) (lf 16912449553) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339638497305) (lf 5973286937) (lf 8523849849)) (node (node (lf 10671579287) (lf 123157785346106) (lf 10671579287) (lf 10671579287)) (lf 106115557138589) (lf 140202699579599) (lf 3309867)) (node (node (lf 1384489) (lf 131957099724906) (lf 1384489) (lf 1384489)) (lf 1613893) (lf 132506789388457) (lf 3391851))) (node (node (node (lf 918828892453732484) (lf 1753095) (lf 918828892453732484) (lf 918828892453732484)) (lf 97318524526761) (lf 6375989323) (lf 111225344864161882050265136)) (node (node (lf 119309428072601) (lf 138548666662936) (lf 119309428072601) (lf 119309428072601)) (lf 136901614297241) (lf 1117015867454455960) (lf 8121098337)) (node (node (lf 123708011454621) (lf 136352327729216) (lf 123708011454621) (lf 123708011454621)) (lf 69823216705583) (lf 123709622460577) (lf 3359035)) (node (lf 128105521225897) (lf 118211393167559) (lf 130307900137643) (lf 3506553)))) (node (node (node (node (lf 1335431) (lf 10201636888) (lf 1335431) (lf 1335431)) (lf 102816082649251) (lf 128107668971721) (lf 132507057873125)) (node (node (lf 1187977) (lf 10201735192) (lf 1187977) (lf 1187977)) (lf 12685058197) (lf 132505178595529) (lf 2072805)) (node (node (lf 1286173) (lf 109963242962996) (lf 1286173) (lf 1286173)) (lf 105015911211163) (lf 123709890977949) (lf 3211529)) (node (node (lf 55528894341157) (lf 16913186940) (lf 55528894341157) (lf 55528894341157)) (lf 140200551833759) (lf 15906676901) (lf 3195211))) (node (node (node (lf 188423) (lf 15301640197) (lf 188423) (lf 188423)) (lf 15906218155) (lf 129207314800843) (lf 9298240007368016167084)) (node (node (lf 810733705035423876) (lf 1786001) (lf 810733705035423876) (lf 810733705035423876)) (lf 35737953558581) (lf 119311441649815) (lf 16980353213)) (node (node (lf 1302559) (lf 123157516910646) (lf 1302559) (lf 1302559)) (lf 95507501207548606221221916) (lf 140202833862875) (lf 3473689)) (node (node (lf 30239724199971) (lf 139653010145376) (lf 30239724199971) (lf 30239724199971)) (lf 106115557105825) (lf 66527500754985) (lf 3375461))) (node (node (node (lf 368657) (lf 11274616839) (lf 368657) (lf 368657)) (lf 16040468655) (lf 14027432133) (lf 132507192090831)) (node (node (lf 84628054252196339615170568) (lf 92369177608216) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524816023593) (lf 66526426767385) (lf 8523817073)) (node (node (lf 14966579351) (lf 131953878499386) (lf 14966579351) (lf 14966579351)) (lf 139100905971885) (lf 9371954918370892693662) (lf 3375413)) (node (node (lf 89464347826474012186542088) (lf 136355548954736) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 112713432342723) (lf 136905372803241) (lf 3178861))) (node (node (node (lf 9961593105864873607174) (lf 15033171975) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030849705) (lf 14966989007) (lf 132507192074449)) (node (node (lf 7969822186296669536392) (lf 102265856147496) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973658265) (lf 122610245001371) (lf 3162371)) (node (node (lf 8265006124671624773776) (lf 14631370824) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 96114251527134608856825886) (lf 1013431976714698912) (lf 3277117)) (node (lf 8560081976655523119240) (lf 1646665) (lf 1071986469458493610) (lf 3375485)))) (node (node (node (node (lf 1597603) (lf 12214902838) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 8560262138234951729288) (lf 130307900350669)) (node (node (lf 10134659219) (lf 12080783412) (lf 10134659219) (lf 10134659219)) (lf 1396149973103861782) (lf 132506252353741) (lf 2039929)) (node (node (lf 4093878293) (lf 125356405981236) (lf 4093878293) (lf 4093878293)) (lf 103366643761306) (lf 139103322218653) (lf 3260685)) (node (node (lf 99517145063587) (lf 1785958) (lf 99517145063587) (lf 99517145063587)) (lf 9371806279240076607646) (lf 1612349146718330918) (lf 3375445))) (node (node (node (lf 1237127) (lf 15704563818) (lf 1237127) (lf 1237127)) (lf 12684992677) (lf 1679437) (lf 62129856929895)) (node (node (lf 100615582834835) (lf 15302008932) (lf 100615582834835) (lf 100615582834835)) (lf 35737953558569) (lf 118761685827734) (lf 8523604031)) (node (node (lf 6375596059) (lf 131953610063926) (lf 6375596059) (lf 6375596059)) (lf 106115557187741) (lf 123710025162911) (lf 3424547)) (node (node (lf 96218610196643) (lf 136354743648356) (lf 96218610196643) (lf 96218610196643)) (lf 869299194305118368) (lf 62129454227497) (lf 3506533))) (node (node (node (lf 1417361) (lf 12214255623) (lf 1417361) (lf 1417361)) (lf 12819226791) (lf 15906480325) (lf 140203773485263)) (node (node (lf 84122774184073) (lf 105563317338136) (lf 84122774184073) (lf 84122774184073)) (lf 106115288719541) (lf 136903762043081) (lf 8523751489)) (node (node (lf 53328528777241) (lf 109964048269376) (lf 53328528777241) (lf 53328528777241)) (lf 9298023808193998979228) (lf 123710025212121) (lf 3506485)) (node (node (lf 101716705222823) (lf 139654620758136) (lf 101716705222823) (lf 101716705222823)) (lf 1026930679425286276) (lf 1117024664621449384) (lf 3457393))) (node (node (node (lf 1302663) (lf 835591) (lf 1302663) (lf 1302663)) (lf 132504104607917) (lf 16040714443) (lf 132507057856689)) (node (node (lf 32437673631771) (lf 14631108648) (lf 32437673631771) (lf 32437673631771)) (lf 136902151184553) (lf 999920078253801626) (lf 3227907)) (node (node (lf 1306066984232058915) (lf 128656283091016) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 140200686117051) (lf 59930430971941) (lf 3408193)) (node (lf 1400875) (lf 99135754527523827993837576) (lf 62129722712165) (lf 3473789)))) (node (node (node (node (lf 172037) (lf 12885991488) (lf 172037) (lf 172037)) (lf 3020251173) (lf 58829174317131) (lf 139104396091621)) (node (node (lf 1220629) (lf 12483436602) (lf 1220629) (lf 1220629)) (lf 105015777091735) (lf 8855446076609906966672) (lf 16711884985)) (node (node (lf 12684861595) (lf 136351522422836) (lf 12684861595) (lf 12684861595)) (lf 68723839311931) (lf 1135028616763637916) (lf 3211535)) (node (node (lf 8412526037914533249156) (lf 16913219708) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691421881) (lf 1908841) (lf 3490133))) (node (node (node (lf 40134926082057) (lf 16644087928) (lf 40134926082057) (lf 40134926082057)) (lf 1433647) (lf 7315497035) (lf 62129856897071)) (node (node (lf 118209782161559) (lf 16107044881) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136281) (lf 6510288969) (lf 17114710206)) (node (node (lf 10805829787) (lf 105565599039546) (lf 10805829787) (lf 10805829787)) (lf 139100906021045) (lf 140202699612375) (lf 3408169)) (node (node (lf 783718705347707014) (lf 16107044966) (lf 783718705347707014) (lf 783718705347707014)) (lf 13356277955) (lf 66528037642281) (lf 3424615))) (node (node (node (lf 1679493) (lf 12885426183) (lf 1679493) (lf 1679493)) (lf 1450033) (lf 5436465223) (lf 1080995317913600174)) (node (node (lf 88520954912905) (lf 123155503644696) (lf 88520954912905) (lf 88520954912905)) (lf 106115288719513) (lf 123709622395033) (lf 8389599297)) (node (node (lf 123705863954585) (lf 125357211287616) (lf 123705863954585) (lf 123705863954585)) (lf 69823350956087) (lf 123710025113761) (lf 3424567)) (node (lf 128104447402121) (lf 56630151028807) (lf 1630363545496281162) (lf 3408249))) (node (node (node (lf 1695903) (lf 16107233392) (lf 1695903) (lf 1695903)) (lf 8855301943827497287824) (lf 8781650092566125297862) (lf 1085498367919587504)) (node (node (lf 120407060603027) (lf 128654135607336) (lf 120407060603027) (lf 120407060603027)) (lf 9150449853405299277976) (lf 6510321741) (lf 3350935)) (node (node (lf 93469629776035) (lf 139651399532616) (lf 93469629776035) (lf 93469629776035)) (lf 140200686117039) (lf 1603340847951945764) (lf 3227975)) (node (lf 58827831861283) (lf 128106595147973) (lf 59930565189677) (lf 3441023))))) (node (node (node (node (node (lf 1335429) (lf 1187845) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 128107132035269) (lf 68726792429645)) (node (node (lf 270353) (lf 17046683655) (lf 270353) (lf 270353)) (lf 1387141674136010772) (lf 123709085573325) (lf 2072825)) (node (node (lf 120409073868947) (lf 100067638165556) (lf 120409073868947) (lf 120409073868947)) (lf 1414164371814563866) (lf 12839492374438441746460) (lf 3547567)) (node (node (lf 29140078370853) (lf 15705227370) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866543) (lf 15638241477) (lf 3457353))) (node (node (node (lf 1351813) (lf 1785989) (lf 1351813) (lf 1351813)) (lf 11879686315) (lf 129207314784459) (lf 139104127590605)) (node (node (lf 99516339658901) (lf 1753105) (lf 99516339658901) (lf 99516339658901)) (lf 855785096552431766) (lf 5973254165) (lf 1711436585126035516)) (node (node (lf 12684861589) (lf 109963377180726) (lf 12684861589) (lf 12684861589)) (lf 35738221977629) (lf 1576312652513787934) (lf 3162391)) (node (node (lf 56627600613411) (lf 131956428636256) (lf 56627600613411) (lf 56627600613411)) (lf 106115691323553) (lf 66528037642343) (lf 3342687))) (node (node (node (lf 7379382255801213173892) (lf 1187847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702699) (lf 13758980293) (lf 69826438291503)) (node (node (lf 7896026205551422750854) (lf 16912621692) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279119913) (lf 8120901657) (lf 8523849841)) (node (node (lf 12819095707) (lf 125356808634426) (lf 12819095707) (lf 12819095707)) (lf 139101174472885) (lf 140202699579551) (lf 3211569)) (node (node (lf 31338833174565) (lf 136355146301546) (lf 31338833174565) (lf 31338833174565)) (lf 5167980613) (lf 136904835899593) (lf 3441003))) (node (node (node (lf 253969) (lf 1753223) (lf 253969) (lf 253969)) (lf 106114751783085) (lf 7449731143) (lf 132507192107241)) (node (node (lf 6789122479188201341064) (lf 139648178307096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288703145) (lf 122610379350219) (lf 8121098305)) (node (node (lf 123708011454617) (lf 138551351017536) (lf 123708011454617) (lf 123708011454617)) (lf 69823216705567) (lf 1013431976714764496) (lf 3391803)) (node (lf 128104984289417) (lf 118211393151171) (lf 131407411765419) (lf 3539321)))) (node (node (node (node (lf 1597575) (lf 11274616837) (lf 1597575) (lf 1597575)) (lf 129204361715875) (lf 8560262142083443769540) (lf 139104396091627)) (node (node (lf 1319057) (lf 11274616849) (lf 1319057) (lf 1319057)) (lf 846777897163456660) (lf 132506252353743) (lf 2072757)) (node (node (lf 2214830107) (lf 14362771508) (lf 2214830107) (lf 2214830107)) (lf 104466222637226) (lf 139103053766861) (lf 3227913)) (node (node (lf 88253503491431971867082756) (lf 17047404670) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7084410014100092207262) (lf 130307497435301) (lf 3244363))) (node (node (node (lf 319495) (lf 15301910628) (lf 319495) (lf 319495)) (lf 11879686309) (lf 129207314768067) (lf 8855504637150434525356)) (node (node (lf 1237015) (lf 15033171985) (lf 1237015) (lf 1237015)) (lf 31339772813353) (lf 122609976533143) (lf 139104060407996)) (node (node (lf 2214846487) (lf 125356540198966) (lf 2214846487) (lf 2214846487)) (lf 95509714830349899919622172) (lf 123710025195679) (lf 3490073)) (node (node (lf 56628540137507) (lf 15301656676) (lf 56628540137507) (lf 56628540137507)) (lf 106115288670369) (lf 57731273269289) (lf 3391845))) (node (node (node (lf 630801) (lf 11275395112) (lf 630801) (lf 630801)) (lf 11745452199) (lf 14832771277) (lf 132507192090799)) (node (node (lf 84628054252200188107210760) (lf 98966247473176) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524816023577) (lf 123709622509769) (lf 8523817057)) (node (node (lf 14966841503) (lf 136351925076026) (lf 14966841503) (lf 14966841503)) (lf 139100905971869) (lf 1843297) (lf 3391797)) (node (node (lf 89464347826477860678582280) (lf 138554572243056) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 125907840311491) (lf 132506789159081) (lf 3342701))) (node (node (node (lf 1302673) (lf 15033491552) (lf 1302673) (lf 1302673)) (lf 132504104607919) (lf 16040730831) (lf 132507192074417)) (node (node (lf 7969822190145161576584) (lf 105564391079976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280873) (lf 122060556427466) (lf 3187075)) (node (node (lf 2617548835) (lf 123158724870216) (lf 2617548835) (lf 2617548835)) (lf 106115691405495) (lf 1013431976446263456) (lf 3309885)) (node (lf 8560118005452542083208) (lf 44535120453701) (lf 129758144315562) (lf 3391869)))) (node (node (node (node (lf 873787397950718084) (lf 12482723845) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053937981860438178) (lf 8560262142083443769480) (lf 130307900350637)) (node (node (lf 10403094675) (lf 12214255633) (lf 10403094675) (lf 10403094675)) (lf 1396146674501730326) (lf 132506252353737) (lf 1693419987324829752)) (node (node (lf 6241624093) (lf 12080431156) (lf 6241624093) (lf 6241624093)) (lf 104466155389082) (lf 1135030266232520908) (lf 3293453)) (node (node (lf 99517413531813) (lf 15705260138) (lf 99517413531813) (lf 99517413531813)) (lf 1581121) (lf 1612345848116068390) (lf 3391829))) (node (node (node (lf 1368199) (lf 16107044869) (lf 1368199) (lf 1368199)) (lf 15906218149) (lf 5436448843) (lf 69826572574827)) (node (node (lf 118207768879251) (lf 835601) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023607) (lf 999917878962077846) (lf 1720444884026638398)) (node (node (lf 4228112407) (lf 136351656640566) (lf 4228112407) (lf 4228112407)) (lf 139101174472891) (lf 140202833862863) (lf 3522851)) (node (node (lf 100616656707747) (lf 138553766936676) (lf 100616656707747) (lf 100616656707747)) (lf 869299194305052832) (lf 66527500738633) (lf 3539301))) (node (node (node (lf 1679505) (lf 12214919222) (lf 1679505) (lf 1679505)) (lf 16040452263) (lf 15906611405) (lf 140203773485231)) (node (node (lf 88520954929289) (lf 109961363914776) (lf 88520954929289) (lf 88520954929289)) (lf 101717107974313) (lf 119311441666201) (lf 8523620417)) (node (node (lf 87046201075363972919820304) (lf 14362869824) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1564735) (lf 123710025212113) (lf 3522869)) (node (node (lf 97318121824393) (lf 139654889193596) (lf 97318121824393) (lf 97318121824393)) (lf 1026932878448541828) (lf 1080992018976014504) (lf 3482023))) (node (node (node (lf 1433735) (lf 1106022) (lf 1433735) (lf 1433735)) (lf 132504104607913) (lf 14966972615) (lf 132507057660081)) (node (node (lf 155033153011739) (lf 123156577386536) (lf 155033153011739) (lf 155033153011739)) (lf 136902151184537) (lf 120960977551514) (lf 3260675)) (node (node (lf 11208532131) (lf 131954818023496) (lf 11208532131) (lf 11208532131)) (lf 106115691372719) (lf 57731139018789) (lf 3547567)) (node (lf 58827831877675) (lf 99135754527527676485877768) (lf 68727060930667) (lf 3359103)))) (node (node (node (node (lf 303109) (lf 13422862408) (lf 303109) (lf 303109)) (lf 4094042157) (lf 181424653697099) (lf 132507057823949)) (node (node (lf 29139004497941) (lf 12885426193) (lf 29139004497941) (lf 29139004497941)) (lf 105015642742935) (lf 729157) (lf 136904835801273)) (node (node (lf 14832345243) (lf 138550545711156) (lf 14832345243) (lf 14832345243)) (lf 33539064504365) (lf 1135030266232406172) (lf 3244303)) (node (node (lf 8412526040113556504708) (lf 17047437438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691421873) (lf 62129454243941) (lf 3539285))) (node (node (node (lf 79790579942186610048679940) (lf 16912449541) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449485359) (lf 6241755205) (lf 69826438324327)) (node (node (lf 118209782145171) (lf 16107315312) (lf 118209782145171) (lf 118209782145171)) (lf 35737953542185) (lf 8120967257) (lf 17114579134)) (node (node (lf 10805829783) (lf 109963645616186) (lf 10805829783) (lf 10805829783)) (lf 139100906021037) (lf 122610245099679) (lf 3457321)) (node (node (lf 819747502366670982) (lf 16643981414) (lf 819747502366670982) (lf 819747502366670982)) (lf 13624713411) (lf 66527500509225) (lf 3457383))) (node (node (node (lf 1417373) (lf 12886007872) (lf 1417373) (lf 1417373)) (lf 91880723694654925561987088) (lf 6376005711) (lf 1144046262788145326)) (node (node (lf 101715631349909) (lf 128653061865496) (lf 101715631349909) (lf 101715631349909)) (lf 136902151184567) (lf 136904298930329) (lf 8389533793)) (node (node (lf 123708011454623) (lf 12885737536) (lf 123708011454623) (lf 123708011454623)) (lf 34638576148527) (lf 123709890961617) (lf 3473719)) (node (lf 128104984289445) (lf 1468216364308684806) (lf 1630363545496281130) (lf 3424633))) (node (node (node (lf 1695919) (lf 16643981319) (lf 1695919) (lf 1695919)) (lf 1482805) (lf 1712209) (lf 8892402629997261095088)) (node (node (lf 120409073885339) (lf 131952670539816) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 8389402717) (lf 3416479)) (node (node (lf 1351717) (lf 1786070) (lf 1351717) (lf 1351717)) (lf 140200686117023) (lf 1603338648727093284) (lf 3342663)) (node (lf 10994520702001000833058) (lf 119311039013063) (lf 68726792478797) (lf 3473791))))) (node (node (node (node (node (lf 1597573) (lf 1089553) (lf 1597573) (lf 1597573)) (lf 129204227498147) (lf 128107668906181) (lf 68726792429613)) (node (node (lf 401425) (lf 17046757502) (lf 401425) (lf 401425)) (lf 11363464596172608667668) (lf 132505178595533) (lf 2040037)) (node (node (lf 837756402579759250) (lf 102266661453876) (lf 837756402579759250) (lf 837756402579759250)) (lf 105016045559963) (lf 123709890977997) (lf 3383707)) (node (node (lf 55528357437477) (lf 16107880560) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866527) (lf 15638241445) (lf 3490121))) (node (node (node (lf 1613957) (lf 15033171973) (lf 1613957) (lf 1613957)) (lf 11611234469) (lf 120410416439491) (lf 139104127590573)) (node (node (lf 702645114753925252) (lf 1753233) (lf 702645114753925252) (lf 702645114753925252)) (lf 104465886920854) (lf 1531274456746983444) (lf 16980484317)) (node (node (lf 14832345237) (lf 14362787894) (lf 14832345237) (lf 14832345237)) (lf 68723839311925) (lf 123710025195735) (lf 3375385)) (node (node (lf 56628003282983) (lf 136354475212896) (lf 56628003282983) (lf 56628003282983)) (lf 106115557171377) (lf 62129454243913) (lf 3490145))) (node (node (node (lf 7379454313395251101828) (lf 10200743943) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702695) (lf 14832738507) (lf 110621361578709332567638062)) (node (node (lf 1253401) (lf 17046683665) (lf 1253401) (lf 1253401)) (lf 66524279119897) (lf 66526963769417) (lf 8523849825)) (node (node (lf 14966579355) (lf 12483084346) (lf 14966579355) (lf 14966579355)) (lf 139101174472877) (lf 8265145767599913156766) (lf 3309873)) (node (node (lf 22542605918217) (lf 138554169589866) (lf 22542605918217) (lf 22542605918217)) (lf 6778593349) (lf 128108474212521) (lf 3457387))) (node (node (node (lf 385041) (lf 1785863) (lf 385041) (lf 385041)) (lf 132503030849709) (lf 14027448523) (lf 132507192107217)) (node (node (lf 7969714099905612644488) (lf 98967321215016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288703129) (lf 122610379350171) (lf 8120967233)) (node (node (lf 7084274890716363292816) (lf 139650862661696) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216672815) (lf 8302034753247350751392) (lf 3440955)) (node (lf 6789194545579406164104) (lf 927851487757353094) (lf 130857723322570) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 11275378728) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 7969930299079227113608) (lf 132507057873101)) (node (node (lf 1450129) (lf 11275477032) (lf 1450129) (lf 1450129)) (lf 1499191) (lf 123709085556937) (lf 1876149)) (node (node (lf 1946378261) (lf 14631206964) (lf 1946378261) (lf 1946378261)) (lf 104466222637210) (lf 139103053766813) (lf 3178765)) (node (node (lf 88255274378863047984037892) (lf 15034171488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9371810785588751483038) (lf 1062977070777794724) (lf 3342667))) (node (node (node (lf 581639) (lf 835589) (lf 581639) (lf 581639)) (lf 12685025453) (lf 1053955576194228418) (lf 9298226494919463764140)) (node (node (lf 30238650343447) (lf 15033573472) (lf 30238650343447) (lf 30238650343447)) (lf 31339772813337) (lf 122060287959238) (lf 2089087)) (node (node (lf 6375612447) (lf 12214648886) (lf 6375612447) (lf 6375612447)) (lf 106115557187765) (lf 123710025162959) (lf 3244315)) (node (node (lf 56628540203047) (lf 128658162139236) (lf 56628540203047) (lf 56628540203047)) (lf 7121298999747529801888) (lf 66528037642341) (lf 3424613))) (node (node (node (lf 9887797121271134814212) (lf 12080021511) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226795) (lf 15906513101) (lf 140203907735759)) (node (node (lf 84628054252200188107194376) (lf 100065759117336) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524279021593) (lf 136904298930391) (lf 8523817025)) (node (node (lf 8191210140627843104918) (lf 138550948364346) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084401006900703232156) (lf 6510338129) (lf 3424565)) (node (node (lf 89464347826477860678565896) (lf 139654083887216) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 918844288368394372) (lf 136904835670185) (lf 3285391))) (node (node (node (lf 1433745) (lf 15301640199) (lf 1433745) (lf 1433745)) (lf 106114751766697) (lf 13893198023) (lf 132507191877809)) (node (node (lf 7969822190145161560200) (lf 109962437656616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280857) (lf 999920078253801626) (lf 3195139)) (node (node (lf 2885984291) (lf 125357748158536) (lf 2885984291) (lf 2885984291)) (lf 106115691405487) (lf 1013430876934635680) (lf 3277119)) (node (lf 8560118009301034123400) (lf 57729259970569) (lf 130857655943338) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 12483338298) (lf 1089541) (lf 1089541)) (lf 1053944579064422562) (lf 8560262142083443753096) (lf 139104127639757)) (node (node (lf 10403111059) (lf 12215001142) (lf 10403111059) (lf 10403111059)) (lf 11437260579666835849238) (lf 8265082710607389065360) (lf 16712016089)) (node (node (lf 10805813403) (lf 128654940913716) (lf 10805813403) (lf 10805813403)) (lf 1548349) (lf 1008927827197264028) (lf 3326221)) (node (node (lf 125905692598437) (lf 16107913328) (lf 125905692598437) (lf 125905692598437)) (lf 35738356260913) (lf 13208364209916567142438) (lf 3424597))) (node (node (node (lf 1630343) (lf 16107217008) (lf 1630343) (lf 1630343)) (lf 15906349229) (lf 5167996997) (lf 69826572574823)) (node (node (lf 100615985504407) (lf 1187942) (lf 100615985504407) (lf 100615985504407)) (lf 31339772715033) (lf 122060220711062) (lf 140203773386943)) (node (node (lf 6375596055) (lf 138550679928886) (lf 6375596055) (lf 6375596055)) (lf 103916399665325) (lf 140202833862815) (lf 3178789)) (node (node (lf 100617059377319) (lf 139653278580836) (lf 100617059377319) (lf 100617059377319)) (lf 869299194036617376) (lf 66527500738601) (lf 3359079))) (node (node (node (lf 1286277) (lf 12482723847) (lf 1286277) (lf 1286277)) (lf 16040583343) (lf 8707854109071898132676) (lf 1144046262788374734)) (node (node (lf 101715631349911) (lf 14362542104) (lf 101715631349911) (lf 101715631349911)) (lf 101717107974297) (lf 136903762043033) (lf 8389599345)) (node (node (lf 123705863954589) (lf 14631305280) (lf 123705863954589) (lf 123705863954589)) (lf 35738356244535) (lf 123710025212065) (lf 3359031)) (node (lf 128104984289447) (lf 1026932878649892996) (lf 1117020815994978472) (lf 3252619))) (node (node (node (lf 1695879) (lf 15704580202) (lf 1695879) (lf 1695879)) (lf 7084346957107568115856) (lf 16040714439) (lf 132506789224625)) (node (node (lf 102815008792731) (lf 125355600674856) (lf 102815008792731) (lf 102815008792731)) (lf 136901614182553) (lf 122060489179290) (lf 3293443)) (node (node (lf 11476967587) (lf 136352864600136) (lf 11476967587) (lf 11476967587)) (lf 106115691372703) (lf 59930162274341) (lf 3162439)) (node (lf 58827026554915) (lf 99135754527527676485861384) (lf 68726792478821) (lf 3383707)))) (node (node (node (node (lf 565253) (lf 1753093) (lf 565253) (lf 565253)) (lf 4094009381) (lf 120410416455883) (lf 132507057823917)) (node (node (lf 3556974613) (lf 12886089792) (lf 3556974613) (lf 3556974613)) (lf 104465954168998) (lf 729109) (lf 136904768684216)) (node (node (lf 10805813397) (lf 139650057355316) (lf 10805813397) (lf 10805813397)) (lf 33539064504349) (lf 1826911) (lf 3260687)) (node (node (lf 8412526040113757855876) (lf 125359358771296) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691421857) (lf 66527500755045) (lf 3342685))) (node (node (node (lf 79791760605864921497911300) (lf 16912523388) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3154468903) (lf 7315497029) (lf 61030076833871)) (node (node (lf 118209782210711) (lf 16643981329) (lf 118209782210711) (lf 118209782210711)) (lf 35737953542169) (lf 6510288921) (lf 140203706269886)) (node (node (lf 12819112095) (lf 14362820666) (lf 12819112095) (lf 12819112095)) (lf 139100906021021) (lf 140202699612367) (lf 3522857)) (node (node (lf 819750800968704134) (lf 16912449638) (lf 819750800968704134) (lf 819750800968704134)) (lf 13624729795) (lf 136905372803301) (lf 3539303))) (node (node (node (lf 1679517) (lf 13422362631) (lf 1679517) (lf 1679517)) (lf 91882494582086001678942224) (lf 7449747535) (lf 1144045712696787118)) (node (node (lf 119307817394325) (lf 131951596797976) (lf 119307817394325) (lf 119307817394325)) (lf 101717107875993) (lf 136903761928345) (lf 8389533761)) (node (node (lf 106113677893785) (lf 128655746220096) (lf 106113677893785) (lf 106113677893785)) (lf 34638576148511) (lf 123709890961569) (lf 3522871)) (node (lf 128105521160357) (lf 113812943986883) (lf 1630363545428901930) (lf 3449251))) (node (node (node (lf 927837191354318982) (lf 16644104312) (lf 927837191354318982) (lf 927837191354318982)) (lf 1387141674337476644) (lf 101553310987325458780586000) (lf 1085498367919390896)) (node (node (lf 102815008776339) (lf 136350717116456) (lf 102815008776339) (lf 102815008776339)) (lf 1414164371881812010) (lf 6510321693) (lf 3449251)) (node (node (lf 29139809902627) (lf 15034138720) (lf 29139809902627) (lf 29139809902627)) (lf 105015911309487) (lf 1603340847750348836) (lf 3375433)) (node (lf 10994736874783114616866) (lf 128107132035271) (lf 68726792478765) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p2462028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc3c35e82a7012e139c0844ae785820c6413f47c18122022c2bd857d146a17cc1e188a3117a173420846ed80a61a1446085530d9e227a375c0530d0a230434688930d1622cc2a9889f05820c5c25c86a915ce22e4422880501021baa2a9c0530d1622cc34688930d0a230425c8091011e01c40378553062e1aac354833511362b9c3e088c90d9622f432f867e8dd71a543ed86fd0e9a1eb4140827f094602840c1818b000215e437585f90dda1fd6387804e8f832ba4047808d15d61f6c37e874d0f820d543fa4aeb95da0de457582b1112d2bb6047808d076e0aa434a4ae78122023c2cd85af0dfd1f06047808d0e9a1d9418080f10f821fd61db82a9050209fc04f818911160bc444747c18d6e13c445545539172014c34588b30d1a1a1446084b9011e02342a9835507720aa457687070eae1edc3fa8aef0fb61bf4578837306f22ba444b86310d6e0a4c3e080ad15ce0f6425b88a695e322e434288c10122023c046807100de232436586cd117a22bc45b865f0c7a19fc35a86a70a3e15aa577c68b11661a1457588c095db0aa425c87d915d72b8c34a4ae98d7222ac29d88a695cf024404785f10be622f4341859b0b2222da3e0c7ad0e9a230444b88931156229c3e08757011e022c03685db15c2106445184d51116027c1578291050606840be82f903d6100455f4553811e02341da40538aa622bc46280530d0e1b6446040538aa622bc4628091011e0154029862f15ce230434b86830dba22f2573c8c50aa62b9636c88ae95c7167c45b4ae18b6a2b761e385788aa7154c46084cf114d154e2a98091011a15ac46288a70a622b2636188c88aa7231402a805109f214742a68553159223042c188a3099a229a3f6cadf112d1bfe34188bc8b07160c2d488b68b0722e425c85830dfe22cc25c86870d1e23044498add0fda1bf43ed808f011a1a5415482c105621b0c44f889711922b7e1bc83b695bb023c04686db113e1a943618317064223241da83731135160e45c8091011e17c42fa88bd0d0612e445c8091011e01c4037869711821bfc459868f0b06170c45b88930cfe223c318865f058a1af434a87d90fb61c1c37e87b70e9a164c0d48897114e0de41c184d1113e226c445831b15b7027c14046ff811e02342fb83c70af21eb43d786fd0dfe1f6c3f886a50db60c5c44f869505520ee23c4c7e70f112b661de844507a92a4e2498a928f370d243cd4ad785b20a7a56ac1630a2615a2569c6b90d7a0df45174ad188aa018c289862e959f267c2678980959b2b344b684cf12d12b3626984d912fd2b2e22883d49593023404888a7115e133c2b64ac780a60154048862f0d052b16161803b019d2b0e56089710b7223e2560c5a10b4623ba55fc4f709da12dc04b850f020d2af625883fd096d2aee09e81490769284e2878a129573193c2458680956f0de435e4ab585e205940764ab389b615b2530c16514c12ac613a83b0955f06cc0f647858faa1e12556c52f07c612d2555c795094d2aa63d586370e0e1fd435a4aa78c921ae2552c7f70f551dbe51b87aa803f007c415471f8e3e1f3c3b74aa385ca29923d2c2e514c11c8e3d286fb80d61bec3914aa186420c0254fc7b70fee1dfa54ec755050d2a6e1ec84b695330eec1f3473f8c3a018a382c7050e7d2a5e52b87aa803f007c00e857c952b18843414a938c3a1a0a53fc62114fd29a61bc8a68952318dc2c84a8f86da0a82546c25300fd1da63b4832c95171fbc3a64a89899a12c2543c5a90d292a1629384b0950712542e682750d012a063f787ac94ff188c0314a7d8fc61cb63d4872c94f718f42cc47dd8dfe1f7253cc33b061d29de3278a75891a19fa39ec75103961c06380873c94e714e421584f694e30cd41874a6f8a621af2313c62700c529b63f787ec94d727fc3a549f786e627da534c2d30541299e24a856c94cb09d41db4a638a7a12da530c2750771297e17082a28eab1c143aa479b868e018a381c7030f3529761ec84b28f2b1fbc3ca4a5b8f621d4252cc7d914af1fdc3fa4a55946e1f62529ca290d29294629d84b6949f0f6c2c84a4d8f0a1f543f04a4b85fe1d8e383876294931c1c3ec8694948f1f8434a47878e061e1a3bdc7d70ef529161698a3e94871334298856c94831a54513ca270e9928fe1a283b8947b0c8413f4a3b855a06a4141859514731d2c51bc7f70f6d28d61e3857c945f11dc5174a338bee176a518c7f70f8128be12b807e945b11cc2764a2b8c9e1ae2514c7ad144f1fbc3ed4a258522164c511c75d14431f543de4a1f88e61ae250ec3870a8a1b0250dc10509e128661b8830e8f631c043d84a1783520a4250ac6fd0e9a0a02500c00103162802509c50d00c528461c28314941f0cfc4fe471b8bd217bc11b844900c51c4638d86f1809e1bc43884a0d8c66164a505c6ed0dd60002504c42d0bd9281e3728958940b0284501c0011403013c37587e70e1d27fe3fb875693fb186430b806293f710ac4fcc53f09d927de197830e93eb0f1c4b649f38d8a1b2c4d48685134d27c60d681af13df000403586ef0fd21c6a4f6c71b00d527ae37f87f093d30ef42f349e787b216524f2c0bb0965278e160892293c3277c49182c11209277e15882b5121127764ee89b3137a16744e549dd93ba26b42d289b093bb167c2d789ba93b726244ecc4bd12fd275e083800300c5) (ReplayFast.packedGroup 6 0x221c00a47d790ee00523e7c86100291e8e42880148f17212400a477590ea00523b8c87100291d9642680148e93216400a473590d2005203ac075002901ce0398014806f00dc00a4035806a005203bc077002900ce0198014809f1dc402740018ee20002399c7710e9101ae3d1806a8def1e8c37b46f98f9e1be237ac7cf0de91bce3eb86f28e1b1f5c38647258fd21e2a390c7e70e4905ce3ef81728e2f1fbc3b247138eea1c4a0b9c73302e51c4e39a817280d71c84035404f8e2e013a37cc713009d000637c80008def1bdc00046f58dea0002379c6f300010dae31b836a961716e458549f1805a27c22d3c5a716612b4e01b8ad2958f023c5634b0f85ee2d9a23fc2db168d09862d18b0e84bf021c1304155810e097a042c08502a90976043825c831b00740c6418f803a063a058c02b016106c601681b087bb00bc1ee403d811211fa00cc019007912060448480807f006401f4b45844e2d8a565c09116892a6601b8a9887d3009c56543e7806e0fa21e9c03707cd011e01383d2806300c402344978122125a24dc091093512660488498814f008c05340a9804602a213cc08f04f109de047827684f7023c13d49f38da227ca0b3c08d02cd010e0188042808b00c40224169811a05a2517c037145d030601980c0818700cc06141bf806a06fa062c03301890f3e01383ce8157008c055419f804a067a0b5c08d02d506f601a81bc838300d40e041bb806a06ea1eac02707a90f4601383d087af009c1eb419d804a06720ccc0250331066e012819a96b302345ac4b6580462d9257ec44515f92b660138ad886a704a428e806106a52e2602080ec970f10ac2764b858906103a5c1c56b0aca05942704b8182be0ee25bfc47908d61a025bec67b08da1a0a3eac42b08f51f1e3ea87c696f701040774b79832e07c22f1c5e309e91d3e3ef874e8f871fbc3e14b77822e0eca5bac147061d2dce249856a96e3183c30880628e331c640354b6f8456085238ac04f0f461c522b1c5630d052db633d844f0d012dae0b183b48ddf1bbc0004b69841e0c325b3c5cf09be1a7a5b2c095023202a25b1c17703392d8602080e496bf05e4186471f82fa06840f44639835a164a1b5c6390c7601ac38f836a96bb08441864b5b87c212ca5acc13b022e05a25abc117061d2d562e784d30d3d2d4e2e7869e96a3150c35e4b4f892a1a0239fc315061a046c38d462b8c3e1cfa314c62900c218aa3bbc7e70eed2d361b083009697144428980629693017c030834e968f0ddc05b82a0968b113c24b4b4386ae0a425a0c1a90fee1642546c03515192cfe32883850d752cf61358b3b8ca21a0259cc5450d792cde0c48b2b161d2cd643f807e965b052425b47198fce1c62595ca5b04fd2bf61de842e95f7164456fc76f0af11bae15486eb15be225a3fbca2305211e5e3ef87968f5f1f7c3d745838b0623043428b030122023402880550fee15b428e47f78b062304453805100aa133c28e47838b462c6a3afc7f10fbe1e0a2c1c8a70b0623243af8afa8f7b18f4588475f914e160c46488ab0a122c9a3abc7750ebd160e59588bd11562c0c2c1850915fa22bc45b84bd0aa61ae431886bd06f2225c37586950fc21f643ea87f70f7a1d5c2c88b2d15cb0f6405684b68b0723145728b2b117a2c0c048808d09f215b435c84cd0c92160c4514b338db22312598c60115b92cae59586d711892cbe17883ae965722ac2848b2a965b1af4375835505252bfe2cd85cb15fd2cae37188ae8fa71f543e94aff95fe164a594c5f30af528fe2e086828dd70aa43758a3f11251c7638e806a948b0b3415d82c7113e225c522889295fb0244047859b15f92c9e36688ae949318c433f47a994921d5a3d3c7a90f4d2c96047808d06f22c8e16e83b696430e0c35d4b1f9172192433f4adf811e023456f4b1d86aa1aea578c3d915e12c3e0c4857a954b2a943ab4b0380aa01444538b030a6214ec28b4b0396062c2458788ae963706242be4b0f91921b345874b198cba179a58bc5f10af12c560be8b13813e0a0a588c1a90b252c3e34288c08eb71f7c3ad4b0d8ff61eee3ef87ba9617062413f8a5b14692c26453852711552c1e34588b2960b02ec16d80ec947f023c04682a9056a28fc44f4a45811e02345224b03914e0154028851d0a4e146a580c6e311792bfe0d4888e95fb1a0c30d88b70b3e22ca57dc6c311892be61ec840e95ef0b3c57ac5bd0d292bce048808f0c92183433f4af18c621642577cae511811c3e027841d0f121c3a576ca290af52bae21784ec95d310bc27b49eb8c7a164244dc6a513d61eba3f6c63d0b251f0616983b88f6f17dc35247ad86ae0a4a3a6c1a90b291c9e27f8a028e2317e41e485788e0f1d5c3fb87268dff024404785f10be61bfa37ec5f30b5e15e2377c7e90ddd1bb6388806a8877177c2ee843b08391bae047808d05820ac43f6889e813b027414045538dce227a029c4b911720244047808b00a61a14346868b1182224c4598553113e0b0437588b70b3e1a543ec87db0e0e1bf43db874d0f5a1bb4464889b111e1b9c37288af117a1f040be8ae915c2228c2e6868103d618c40d0859295d317c43568ae78a1222aa3e0c091011e15ec51a87c10be2228c20086829137167c048808f00da01440c4857b0be217cc45e867f0d5a18c42c981a10352225c573889b0706)) (q (ReplayFast.packedGroup 6 0x321e17a8c1c9873205c4eb8813190e30e44088c890d1220ea644c9d70d86210a61cc843000e00140018c3918b71b0c3f34c399872133c4104c399912210c1b08c39000e001400182f30eca3224343882d10ca1d2c4ff8c5a98730c8434f8c391086001c002800318753076011802118393226011802105520abc158880b1076137460e4c8793ae210c59cc6c71051275e4eb8b39188a208259cc9d70d711dae36b80148df30e8c2b4432b8df21dac19549d7800e001400189d706fa2ce442445e58206179427b4c85901e09d40f545e58bca0c52641c5370d7931be1be86bc93af275c1bd86bd000e00140018c6e99030dcc63fc3350619275e03f847913ae1af263ec32f0619275e03f805b00b211cc23c880900ae0dcc4eb8007000a000c27b873498f712e434a4c79849609e263bc007000a000c284873498eb13542584c7383061bba638c2f1171931be424853b0e6930260b285690ad6136c6044c6d8a561af2635c1b706ea0a92634c35b0521317e2db8c5e98cf316434a4c65895a15b2631c2830aee129a630c6cd1051317e16281890af61ed43d887550fc20a0c24f869498bb05941db4c5b852206a44184c4d804200946264c598b3e20c262bc53514553156011802102b605240724c538d761af4328864f18a314dc03f4c4f8d9e1f9a626c27503e1312e36187ee98931944327807e949306a414887590eba2a043808785144215e40e683f70b2617c412d847d14912f260c48bc90505311e55587b88f07001c00280030b961dd43c18764988b1aec2a2854306f601fa5e9c02300422f4a621c52709e230845424c4182a215aa61cc5bf187220b261fc60d0bcd30f61b986bc98771b1400a4c39800e001400185cb0b921d94585881c986f1b7400a4c35816e0392619c3d3096d18560c5857a8c2718543098062953f2a7c1fa434d8b92105a1a5c34b069a018a618c3bb07cd30be24a856e985b0c3c114831486d71674130885103521eac1938a3713fe164c14a8291026a0daa0fec23f02e207f2615c14102cd30a61c1830c984f22bc00580090fd1309627884f70252111c0314a0183062802611cad3095d30860a180c0983f002c0068032983b05940774c1b94b62f7260cc4930add305e1da85610d05305613983b4982709cc33f4c058a4e3012513ca27050116be2d788f6982329f40644c0f813e032a3afc75f176d2eb60b282db175930360b2856898170afc56d4c0988ce1262594c3fb07760f422d9c5b316511c8e3918524980f15a42b7846b09312ca60c48b289807023404885830ad5189e3128626810f021c0c488b09607300c0468091160615ba582c16509a22c12602cad50a123004278815d020e025c5424c03811a02442b64c018a12149c2b44bcf863e2f3a5ffc5f30af12ff60d2859297f70ef422283d0916b0b0c56d482f905e22d25fcc46f085d2fce5f984ec97ef06a44d04bf580760fca5f9c14709e92fc60dc829e97df0c7c1404bed877e11bc1e94beb82fe0a0a04ec31f01392fa61b2836313d92f9e0a0854a97cb110c24b4be391260024006800b0f452f862d5899297bf0b6c5d24bdd8b4615f25edc74f0ecd2f66005876497af002c3f34bd584e61a0a5cecb9d13892f4e05d80ea97a309fc5d1817f1405292e525874a979f02841424bcd89ae2ea25e5c63d13452f263a887b117892f1e17a84d708fe02ec25882a1054614e41ba800b0375073e4b383571271021e0418087039d2f162dc8a34848708f412181c897871ab4278831701e20c025e0c3c7094d2efe18f8bbd81420a025ddc14107692ee6006800900692ede01d83f6976b18f44df4581831216025d9c47115f92ec61628ba2975f0a0c251c4a30af906160bf818514052eb605d80e8916b22d443986ec975716ac4d64ba9817612c25d3c1a7034a27ba5d2c0bb05412e8e18e818504fd2e861b08292973f26bc31e89ac973b18f44de4b9b8c7a24525ccc4410fe922ae455800d0012002c39a4b978eae0a42165cb9705960b044734b9791da0b144844b95972a0ae41628904972b239c15888e890c30c644304b9388d611d420a4b91972223a416788ce97230aec15c88ca971f26dc2db8902971b05040b44b8b84a209540bd4b6784222dc42f44b6396e2179a5a3c07d08e217bc42a8212968b00dc01984b2966f11d41f34887910e2cc64e485f7136d2a4631985da94e3051c08348878af226da441c5f70af121fe2bc877090e321c44e185f713611d3648189c10e9a24e243dc0790a9521de03b80730a9521d60a580c28b7716cc2dd89b28063022c01848718bea18044d7486d817a0a82434c05f020d21960c48a3c90c30af442ec18904fd216621683c090ab179c11585ee90a3168c59b484d8b3a2a4200ac837002921264108850907f206c4264825902621223f7c83f0fdd1fa641487e88fcf20ec3f347df90861f7a3ebc8330fad1f3e40e87ce8f4720443d1478b90161e2a3bac8310ee91dc641687708ecb203c3b24749902e1d2239ac8250e69200e1b68a7080ff202403f4045804a2d12018c0210061010e0108042807f0084022401981060062014c083007d00660148018807f00a401f407f900601fa006c00d00fd002e005807e8013002403f401590f60052428c8650029213642e80149093215400a47ef910600523f4c86d00291f9e43f80148fbf) (ReplayFast.packedGroup 6 0x5c41f8b050f160b3c621882d0b6e008c36187ef0d2a1a343ed87a3151606245894027800e000c002801700ae20fc01184cf004e0b7421f869e80af310c4168007000a000c02b87ef0db620ec26780270d1220743d1832710421d94508c2bd1615208600b82e11017172c34f4057942229bc62b8bc48047005c0038005000612e402b880b10421f9c4248bd305b6206c37286e70d9e20dc41480231085208602b880b002e0b8c628882080af12e400b8007000a000c06384c3098a12fc42487cf107620a4013801500ae20fc34287ef0d8a30e202bc007000a000c00a83950da6210c2988a6f0d72015c3298bc4902330e441f43f380762edc40883f298b3050c0614c558cce15aa627c017000a01e405f8b9893af1734626476d8eda06ea3c1c01706f22adc3c1814b05411e0e00b8379156e0a7c35d8255189d1db612a89d6887f310c41680050006001c34487a3103a1db43c583c7013e1e0c3d98703094e13e439a88490a4e133c21f84ae8f07001c00180050d121e8c621882d078e1e0c00a87750b4e32225e2cbc5002d314e32986b898a3005c26b8bd2989f11e403f4c43800e0014001868b0d0e1fbc3f38c430ed5312e27684790bcd310e003800500061a1c3f3868b0fde005c36d86d90d8620fc414884306f2314a61cc84306f229ba60ec2db01762a3a5e4c0bb09a22a125e2c389071601fa02cc017000e001400186e50d961b8c41f884310522adc1bc80590a6e14c435d8255053e0a9c16d80c280af005c02b86b90d7a095c32d838b08da059c2b64bc184a606ea5dec2db02ca0eba5ccc1bb054d2e5e0ae856696730de435d481382da09fa408c45b09011c5635f80598a6a3142011c007000a000c262880b1092008c2988b96802f016440880171036001c00280030d1a1a2438a87ee80b3000c003800500b220a400b881b0dc21fbc404c6e71671016602c880b002e206c00380050006212440487ef1026210c29880230dbe20dc5cbcc490d71008e26880230042056c05c80e69027005c40d8003000a001c404881296731a1441d4aeb83522e5a404c01710362024508c8430006001c0028685189d275e12685e89063083c2f7480980b2202c0018007000a212426885310d721af412b86850fce275c40480d7017220c42b6480989a22024011802101ce12d40ad8a2e93af01644058003000e001400b881b18aa312437280149067083c50848138d921fba192c32517791c5636d87e680b7289c34a4059800e0014001873500060014003801710361c543f386db0fde204c414827d00b2015c28486e50d9e20dc421852b00b60d3c4248a6f060e13c202dc52b0a12001c02d86ad0d7218343278aea906311b403f4813800e001400187150fce005c373881a8e2b005c40d8003000a001c34287ef0e2a1b8441447159042031c00380050006133c38a84f918861cd238ac0171036000c00280070d0a1fbc19388130556027c14087530e061c5400380050006088c3e786df106e009e2e480268447130c5e04017800e001400180171076088c6444807813e2f22111c0171076088c38ac687105910fe1e984690ac9088e0028003000e005c41d86890f46275c421881304461ed43aa843f0eca0ab40c48283013e202c3b68b38887f001c002800305e6201a111c0050006001c00b883b0d121e8c4eb88430446202c17a8715103a10fc4078807865a30ea3b6c4dd190d1c5617a8007000a000c26f8c3b0e17172434f4223902600140018007002e20ec34487a313ae210c1118830887f06245e242238d8a20dc111880f05e60cb62e58c4c8447027c15781890352168c14187510e9628844ff85930d620a4200bc9d71086001c0028003002e20443468c4a802f204c4eb88431732001c00280030e16312c003800500061d9461c82fd0d860ac40c485b70d9a1b2c4148837065a1a543ed8a811516088c141801704fd0cb6262880b02ca3192111c189150215ea00bc113072a201c00b8223065a1db438a843f0af91c2e4eb88430d861c2a400c369015e0a4a013c0270042125426684168e17070c40982b11732275c4218007000a000c3f78335183a1e2c365883719161c2c2848c608e17027c26288071002005c356868b0be21834416883318b21a543ed87e315022a2c3968ae10c2a15ec388828103061bbc505870b18ce1fd2645c007000a000c39a4c67805204440674c398d1620b260ec9d710860bc46308b99066a008c010800302ca30741d980e509a20dc40624b999026275c42180230042001c0028003102e0d8461c87ef19161f9c34687a317320ac440586cd10520594345882d18ce203c1788c1d01ca12e426d80ad103a0a4c2da87a898cf000c00280070fde1a2c4168b991016210c3f3868d0f460ac4366882902ca16dc0c48c6718ca1a54642c7db175f2a045458bae98cb009c0118021000e001400184b90982039c42487cf092a31942074b99800e001400187e70fde2e644214c67800e001400187e710861b2c00a4b998576001400180070d1a1e8c1b0868b105a131404f86cb106e2e6414887570fca319a5ccc021004a06845cc828315161f6c34a859b0b6e32125ccc1a1100e20040108017004a05b40c58189101e09d40f5859b0b9a1a5440e87db078e2a043ca8a8b094e15e45df8a0b1731322e0018005000e30e4644c6850fdd))) (q (q (ReplayFast.packedGroup 6 0x22e632a86ba91671a14459898b0d7a22de29d899a91671a144e688af135222dc4c588b91165231612b865a9183150c45ec3e3095d22e6028837d06f6229c2a186b915a6308c23984b709ae1bac27b899a916f0de4459c6e912c922be34288931315229e028800b001a00243f748a387ce227e209841508960f52449c89314dd225e2a186850d72193c37489cc91270144267853109621ae4257888f829228ba445c04103e1211602081ee9037095411e4807817e12c211ec051047920162fb8601130a19244c346598586201a32bc5fb0c29146632b807d0cb1145628a805f0a31008e00e8022804f00740134185803a06123bac02d174d1cf623c8b468dff0b6463540b1826202c2375c0971841160e028800b001200343ba458180a2002c004800d107d154e04b8c58899324dc3428934852f0144546423d8016206a0e5c36105210246155827e80a301444598687108a23140288b06811f02ec16b82a2811700ec39e8b12810300440834053813e0abc140405180a60204445805109ae229a028c0530116023c462808111162b24457805105ea1b8444f408f8d12014a045c68500a501c6156818916561602037c1770331014e4608ae311822b244578b3311822b244578053160101b60da829e80ab003c0544053916e2b2445784bd03961f6c3f08a81144208f44518b2711922bcc2b88091011e022c037806d00e20154346805317c60a5c1ec88a707c216441ea8631082e19fc2e685f110090a5e048808b082a103c2e683c31636223a11ec1cb0fb62a0459388c915e602044458ac9115e01bc03680710d1a014c5f18051146a062444782f10aa5072e59388c9159222bc34a86eb0aa5020645b84c90102166c2ce8ac71179020659388c9159222bc45b85830992231436c88c10f6a1c143d589ff146e1b7437088bd113e2b1c59285cb0b92225c44788a3056e2b7457f803b0b2a18c423281cd039608f40c08081163a0a5a08fc601023d13262c187b10fc222dc56488af0d0a2304264859f148a1a522c1c583159222bc25f8c03117a2c9c46489d7116e1a144608a450b3e1a543ed8a8b15e602440458aef11461bfc2bc80530786105c2e6888f04c21a3444946ff964e232457988b900de01b403885f10dfe1ab42e6868d062e223c5f1818915cd2bbe56488af097e275c45b8685118229142cf86950fb62a2c037806d00e22b842f886ad0d1a0c5c56d8be293af300c45e8b27119223144228b1f158e166c2e489d70af12b1e59388c90ae2024404786810c922b1a422cac915dd2016130888e810321140408805015e27ba601cac9115e1b8c36e8c1111812c9e60188c115922c9a601cc0318231a144624c0395921b1c4574bd38186001a5e2c34d18621052143ca8b050d2d160cf817a960707c40f7817503390236007810680a30234045805101de03b404980a895cf027c1434ac9914e2b2458188c095932b9c4628b4515912c2621684ec95cf02440468ae7161215aa0ecc2a703b20a825e0c10506252ee62fb857a93af0f1c45145b18b62275a5b8c10509e92c7e048808f0be217dc58f4b67855a21425b1c2c310a12c0e2678b02969728a45704b45914e14c46014add811e022c0d081a9111e0bcc2e581ee95a303bc0768093018929fe20a8c31082d284e13a867a941f0d241214a018be6176a003c007054527f610885ec86730cdc19c806293af17cc56e487788aa04a40314843822e042241dc54518dd209644b800b00120034412483784ea1a0a416c82912ca1b3c4ea48298d861b6c4b347cd809e1f343044821942e260a001c00318490d2e001834a903b000c60f46278006189a309c0030c25206e0018bb8902f000c5b34075800601d2408c00310ed203e0018b6280e7000c0394033800600ca03bc00300ed00d600180349013000c5a24037800600da315c0030c551e6e0018b4a8e7f000c39f478380062dc239ac00315a11c6e0018a7e8e2b000c3cd436b8006284a031c00300c50cb6001871a8487000c4fe41878006283a08fc2ad06d501fe08d810680b3047c1da4057824605a2013c3c9140100960d382430b25008e0c38181140500860c18282802f0b64152400797820a82002c4d90e15000e00b8007000a000c42480211052008c41b80250fde1b6437086c7107620fc42182dd06f2208462486ba804b000c00380051092008441480251012206a012c003000e00144248023106e008441480170d0a1f9c3668843156e15146248c44804700844148017000e001400186e30dd21b4441d883f10860b743c14021802e001c00280030042005402c883b0d0a1fbc36f86c5102100860118c43105a005c0108007000a000c0128057107e2c143c58027101e0b6413a832d189a275c0f387e70b3620740db882100fe14bc38a835506da0de440b88430d861fbc34687a3058e1a543ed8a810e2e2b8463b87350be22f0a38ac005000e000c02b883f002e009c40782d910420084012827503ce06dc19687e7178a1fbc361884318921c525e2c005000e000c02b883f002e009c40782d904ea0edc0a882a1015a008419687e7189a166c582878b00461a343d182c70d2a027c6084821802e0ddc21fc0bf0541009e0038003000a015c0e180270fce208421f884290430014003800300ae20fc00b853106f2313c62486be887f001c00180050042) (ReplayFast.packedGroup 6 0x1b444d44c6b8da62592109c5ed0bce0944109474980a2002c004800d0e9120b641689d098cf24ec367894c90170bcc4054c658a1613c2630c051084a018c28580f909e1316605e82a69593050c5644c51829a313a1f8c4c10b6a0f1c1f84c4f828a13c2608c0fd062521162e6884497c712742be4b3385762412595c1a9035a063258ec1650ad92b1e2f7891b174e247c563891d0db61b5c36c89091232244458e837d06f6315c5f14ac7974e247c5998c11158e1ae412b8b2b123228ac5f1814509e2243a595cc11174e247c56386b904ae2ccc2f7891b0dca24241be8b2b17c52b1e5d38ac7123d30465d38c11123d2f0e2e68682966717bc48d8bc312321b8c5994bc38bde246c5e189090dce2cce5998910989b099c33f4b1d974e247c35e8b1d0d752f0e5d3891f1786304656386bc97872e9c48f837d06f62f8c5638a2a974f17bc48d8a598d861b2c36686cf123a24644888909122a29640e282a9174e014434589130bde246c2cf85f10e361a9c0b18bc30d2a1f6c5408ae1121630bc266890c978712e42608c2f121507160288a590d16244c2f7891b122a167c5e1851f18221ab42f8860d0e36245c0b1863d07720ecc13a867506aa239c2b786b509721fec3d787bb0fba15ec2c981c50d293046028879b0aae2f1613983b8978729645e180510e361a9c0b1856b0cea0ee25e1ca59174f1ab4599c509121d2966028868b122617bc48d89150b3e0cd435586a90e2a241c2498b3302ca05741cf83ab0752233433f84c514b22e9c482829f10362cae2398b2a974f17bc48d84c50d16244c2cf82bb06c21a543ed87171786243a52cc6310bde246c28f847910360a7c48282bb06c21a5452c86b49667014419a89070e2a124c35486ab0d16244c2f7891b122a167c2b5856f0a3e12e45d3867f0c6211e460882a907361a543f087d91442295c2c986b5166606845e24c11876e304412b8be2974f014438a84930d5615ac1368ba7121931260a6856a982301440ae83b9076e1aac38a814d16e52f161538c48974f14bc2998be2966712a44864b0180a21a9c609879a94cf014433d867904e6124c3cd87150d591d7e0a480988bdf1a242f7890c83c32f1402881e1008517be028868914ce245c5d38c4d12322a9c48f89150d0a247434389130d8e1b244888909099e2bfc25884af1602242c1ec8bed0be21e0c5998afb02c618c42b685690bde123433a81290ebe2aec6084be588ce2f92580c6890d0a24745338917174e313448c84b1095e2fb42f38b010c962f8c0a184f7121d31363448685123a2434362891f11261b744884c4986c22412622c3610531310e16e8c2498731b1c48f4b018caa19345804c25829605341504c038d320eda5d3c6890d0a24746018ba7123d1d7e343868912260f1c342891d076e0ed434c82f305ea0c5c34088e7119a1a9423e85b909861d7a611c0510ab6058c3c1867e983f06dc56b4c11849e2f8a601c689158f243429d890e94cf1a24486868914ce307c608891118062464342891d0a8615145f186510d760dec5634c1f8d12300c48c8a670d721af4327865117c605240a2890d121e12c425b84f71737134c5f64a678d12243460f8c2317361a24601891909a612c425783e317c604f46128a6712213096344891f0d0a1b1c48e4c1f97361a2448f8685123a1a1c48985f71216245431e8afb07b2243425784cf183d308e344891f0d0a247460f8b9b0d121a1448e8687122617dc6118631122a30944858afb07b22434618c4cf095d30963448c0312322e6c48f8685123a1a1c57f86c91211308e3448c0312322e6c48f8685123a1a1c48985f70bb2243426784af07b2245431e8afb121612542b285c900a21a0433c82670e692bee1e38afa97371a245cd891e974f1b1c5d34b9b8d121a1448e8b9b183f1b1c4884b9b8d122e6a601c5d90cc2300c28c86891822307a610c4191465307e48886890d0a1b7448e4c038d121a1448e86c5123e1ae43448685123a1b14601891e98231a24449890c98071a24342891d0dbe1b7435d8909122205341bd853517c52e9e4888b9b921e149c4864b4788ea0a5a599c68909f22cae276890e964f2e6c48b4b258d320ec258fc2dd053d2c7623c85370ca22f8a583c05109b21b243628909123217243858b4f05ea0bcc136804317262f8a580c9190d8a247a57fc0510b92125426c870b0aca0bd41798043069b0d3420a83bb07d12bee2d08afa95e7111c21747ad85561eb2475c94b128a23ac4a388991242215c08f4aef928a06244754ae789ee13b408e810695c712bc44784b095bb017428e4ac9812e041a447c0510d7a223c35c4ac78dc22422522c05100122072464c4fd131d22de0c18a04916722cc27b84ed023a113428e48b388ce110c24d48af95b213dc276811d08a2147244bc1b7053d1cfe028820f0e7d132634288af137e22cc26486bb0ca223244c544c98d0a1a2448e84c9148a22dc4b2837b112d22de5228319129e0e1444bc8a70c9e2b1c35c44c98d121a1448e86930d0e26d44d48897099222dc35c863104ae193c453837d02922594155898b096212dc26b84d307b2238c4bc809f0b420a0451c8590958f150c4c548b7916e262a44bc68507160de41c488a712ca225c4c54a8d871222e2522c37d070e259418c894e93af150c62948c98d0a1af45a88545114d)) (q (ReplayFast.packedGroup 6 0x11c1eb801110d13496202844b07ad31ae6928c6b13a934966928d4a99ab26dc48f8939120627044b38b31055a0c9c4284b458d86335250fcd4d06ea354a438c8711ab626d232eca1f002634f45a285891ab235840058103029a13bc57e842504220f3c2f485c10cb935861298d5f841605ea6acc385070e002a5a2cd3d143e004c1e1859b07aa2b64023806113fa13b40a6800b052e082c1b7838506fe35642e785c91abe1a345a24d5f9aa635766928c6b98d62732692c6c51a49356e4e385f3139935660a6800b070a0dbc4168d5789ea355618386ac9aa7240c4ea89c11392273c49c888703521eac51b8a0c9a7b161469e4d5184ae093c2f44d4f8a560e5a69ec01307aa2b6402f8d3c9a9b27546a5c9670dbe273a69ecd3d1a9305340a284ee9a7b003c69e4d4792a21b144a54d458232041a6a1c8871a723506363899e987330e448840719386252c4d889cd11fa24cc2fb832100e1287e2c28a1e97ef2fdc47a4c779a4e31da69fc40707f612ba50fca1f00f62b64007801307aa017c69ec10709e934ee56c84f49a7315f44418917031223ea69bc5291a5d34b629f8a2a943f287c0098d2d1a6b17242df80469a5b1614696482d99d220b2696ca1f00260f5456c804700c2112c2e68d2c9a6727444d486e712c934b603e84f509da0c2c294853f08f234b40bd819f1a631a34697cd2f1a5734ac4e886cd135134be4d589d30db22752696c1bf06da348a690cd211a571b0c36389a69a53271444189b29a4709dc33f4d2193561b644e94c87936a220446189bf120224dc012891c823f231c4428903136e270448f811f1271287e69086871a42287c00983d515b2011c030844b07f6173c691852909ea0c2c694819f0d1a349c64389cc9a5301f46944d279a4e273c36389a49a5305ec0df836d0d0a34a463bcc77139934a66928d2793e61b744d54d25939e1b244b04d218b0a3482691c9fd0a3211ea54bca970af1348656c84ed09ea14a418386ad072d347e4e689d50d96274268ec9891302261c37e8984943f14fc50f84ec9a372b642764d19939a259437489a89a2f1b7c36e8958872f0e5c4e689d10dc626a268ac58507a9344e22583ce9a2311441e04d0f80c610944074d0d8bd2183c3c183391821342e0a48143062934260a180970189341e02f806106a1341625e89ab1a07149c4c64d0186ba0d7c4f64a87858e2a1a67fc1a70c82164a666c16509a20b9c66683b90f4a09b41398cff0ad215b455984930062018c09380ee99ff14cc2978cce999b0b9c268816506860d042498c190ada21dc299852f199e09b41db8ccd0cfd333e0058cce99fb112c228856e99f709a467cc375076d33de35680610d0a274c4bd868b136e16d4346891f135612ec10c84f9110a2104463849708da11ac23484670bce272467987db138216d434a8caf058e24e44c688e519eb02ec25b4cf3878e2a043ca8711116f28d445b84a699e30dac1a3850f0a12200c1b6810307620ed416d816899df1a2c4ea4ced8c9619345224ceb8cfe19e412282250b8609da674c82912c61b244e94ce780f201ec32d4a5594aa1a52559c495156533960ca828c99c715142a1823c99c302ec16d82a499bf194435d4cdd807e079a668c26903cd235626284c111a933366668cd099b702fc1bb82a699b30db41874cd78e2a1ab266ac6d7139d334e124867e99a3053423c8257199f002400687de999b11e40a682570015332e05e84b699930ddc14b82d306ea331e52282a2998b259c37289ce998704840b34cc1801a32fe004800b109132f637385809977309c004800b19731b8c00a4cb792aa1b9c4bf4cb58db626fa16ac2d5112d29f653e80ca845b08b413c4cb387061b02630c52d18c132c6178816501d132be2cf82b10d29023e26d808f01762e9423f8aad052d0d0e1a1834100c532b627884ed01fa10940314c2b8ade30ac2b24cab83e617a2410c927104223c2641c37d190532a636d8954994f010c207420d841a002a652c39f0d6e15aa651c3330662018a634c33f067a018a159c36d053d068e15981a318d12eae325864d0011283e5078bab11ed283e2cf85b711f101460288a0e90ef014443b400380a2000a1a5c05106952076028881c8c4f0144313461380a2184a5e3c051178d205e0288816901f0144407400b80a2002a004c05100110036028800c8c570144315479b80a21e6a3c1c0510f051cd602887348e37014438d4ad380a22b4a38ac0510e290dae028836a80870144021403f80a200fa517c051145d018e0288062865b0144196424380a2090a0c3c051030d328664f89b50d0a26ca64fc68b0d0e274264ec5ef12361a3c4d94c9b8b3e15e264cc2330339325e16f8ba497af01440068bd6966b014429f85411669325635d881b054d2fde5fb892a992715a42b6844d093132461ff856c8673014419c4c8f846e08d41464c8d80a2090c2f44c8b895e12dc26a80c097b30144031836b084213b2279c051067e0cf4183806306d610942794b7580a200345ec476988e613dc52884ed0e0b04745644397872e1b5c36c89a4872f269c36e89ca843b1b5c36d8960826b05345ba4025855a06a42d181890afa1eac3da8a3713fe1c143aa85930b2a0a4414a8025039209fc1418465026a08741cb81130e321da2644c011001e0f54030819c990f14fc2948c7793aa) (ReplayFast.packedGroup 6 0x18d44dc411d937618f44e14007823e366c35b85c507760ef40b5800708a20f5c69285c90b9e047428c827b00ba1a1428e8c6b06de003469bc52908f509ee1b580630a1631da08ec013070a0dcc69b827b09ee0474185830700c608e4344819a9aff16fc2e483d082d716140b54d6d849e092411c46b7877a17b46a889e9061613dc0a686b682d7001c22883d7080e05ac6cd83bb023e35b428489f306e6367465b86de9adb047c0b58d1f06e6349a69bc3850a7e00325e9c92d0562244a0b5cd9b077a047c0038d3706d605ac1c8c2090bd905ae69b811f000e0dac19e850f0a1211441eb85cd0812101c6928d9b07760ef400985c502d60dbc609800d0d1a11e40cd84f7061636320b5cda319a636841c8801300220e040b5868d015235b417d8bd29a6f001c22883d7023e366c1de83bb1a4a368c2e684070786166c69b88af09ee142c081830b060e018c50484af1b1a05f4416836d1afe26cc4e989c511fe26f449a857d0ede1ef26bfcd7f1319363611c8cd30cda11ec0064d37823e366c1de83bb1a4a368c0a68d371b1a00326d1c385070e003429f864f08f517160a685c49b4336841c88149029a12d26d0c381095e14e468bc00b1a2d367e29d8d9d145e1ae2699cd331b3e258c37089a69b3f1b6436d89589b3b14ec2574d9b800e36662c283e89b2f05245224d9585f20ee265cccb90fd11976008842d0cb9047e2c2811e9b27364c6ca89a50da625626cac6d10daa25826c9c9ab139e1ba44b34d919206247c45a88e49b1f1b3c36589609b17142c0314d7b8d862632513c6c31382239448f897b013e0b1c5138a86955301ec5544d7984ae1ae26b8c3a30ad9358e26288d68dbf269c4e586e912c5087610e86de9a931b5c4c34d278e7a274436fc9cb0dbe258a39ec21d12ca1b944e646b788f2003208fc11f000e1adc2728d89029a0fa4009873d00193466190831b1211334e12b8cd297ff2ffc4d486d512c92ffe36486c712b12aa603e839290d321a468c4a1f914e35e459a45c580f6051457e84f6823f001c56c8d2507d2004408f85c509ee1a1450f814d0a120dac554800d071e11e460989f29553142412b82490cfe27ca50fc14d0a1214ec29f800d06f61a1465b89888b8b001c22883d707d2349456c83c30b8a1adc0a68a1f1ae2003250fc51f06aa166c6c685c90b9e287c69389cd17fe2aa44df4d279a4e1b14627c527130d1ade0038ad907d2004432ec11f09ed1716008811f09ee053435b853b0a7e14ac006824906f619fc6b1411f823a051408340078b0a001a00ac11f139d001e00a800715b217b418584f4802b001c6a48d510cba313c0a6873d001a00246bd85c50b8200546c5868b114d362e0a680090dae2f5a627c0071a92354432e8b091af617142e08c4f170e1a2c6c54b87970e00226c5c7ef0ed61f9a6bdcd7b1b160f3a6a4c0070cba35226bcc00d1af1363612482570cfe347a6acc9d31ab227426a4cad91a9236246c6873d09d9363656c8d6a9b1701841094d8984ae179a6abca1b1aae13b26c3c00908e22dc26c2cc1300c5360e4e38937137e1ef44804b41855a2d026c0c4b7095e135c3754d7f8d86262a6bec5271a5d35ee22283bd079d2ed62588bb5095d35e636c8c269ae70c044a640078b0a001a6b7c319060135b6073829b01dd359e36387e89acb18f435a4d5795fa0ef403b4aef95de241a69dc7af0af22602694c9390562247a68bc539001a00244044bb5817a0f9401b4b75812e030a506c6c31a51278e5da89c690d3345c4b086e113492096202844b092d001e56c88691aae278c4348ad91a9219744128a0d16ea346c0038d3b05fa0f0c2cd80470b9e1a246a98c77190e14a43628d5d80120052003c825141a346c56c8d49000e34ee006852918ed001e56c80470b9e13d408286990066001a62dc7ef18761f7a5bac65d10d2278c506882505fa2b646a48d25078617242e5804707ae003403084ed0a7214a423c867f04ee0db43448c87160f35a44c64a0d904a2b646a48d1b1a6e333c00488a70d862f5a43fc7ef18b61f7a412cad91a920f0c2cd838306e627e44128581001a002445380470fae1dc42fb887f0f5628dc36d8bd70b92173c00a8b750b0606a450649e390d22b6412b836f070a092427a84ed060e1ab458342ab93c624d4155896293c7277c4f14b079a4a19fc6b38d5d131921a656c8d491a4a2c1c6b78d6d071e34ec69e8869080e359427684791ae61a144f9cd7513e6272c6bbc6cd134935d64e789ab0dc6274a6b9c67f073a1ab26b6cad91a9235b26b7cad91a9235bc69d8d3d10d213b46b8c5291a6e172463b4d6f95b235b64fc8d6b89ea21a6006800910d20f526b4c6c712fd356e69b800d001235366678c5b114d2c1e6928ad90cba01e412b8253049213d469e8409160e353433f86851ab53596356839f0add356e2e9868d0d5a32641cd81e69a9b01e456c84f5160e0206356868d1692046c04083d4960f01e456c84f51a7a13b412b83c30b3635346b28d5b06ea347c2e78a1f18ee149c344807193161b140388b069a8b02546a24d678a4e31da6adcad909ea13b46b280791a7a0f0c2cd8d5b105935961bd852b0a76358e68c8d61930e1b7c4aa4d5b8b9e357450f4bff936a271c5ff89cc9a3f347c5a2cb4513a6356636289ca9a9b095c1248d250cfd352e44389d49a7b)))) (q (q (q (ReplayFast.packedGroup 6 0x34fc11980470b9e067a275c8091021020600380711a4602045b88c5a87f701c400383fb09d61adc68a8d4f0d1620ca6a7cd4f1a3d1ade3568b771a3d13ae68a800700e20fec27586b710672b6467546b7800e01c41fd84eb0d1620cc675882d088a328a275cb5d0d5a13ac50d87e70fde1b0c35b87de89d72d742758b7117e61f9c3f780750db2356c29587e889d713ac1874d2393fa13ac4fc4ceb89ea0c242f64833989601c4324852b0bd220941048d0f066633aa202c541020a20cc6c343fb80e221fc2c28d57080a34545d98bf307f61ab419e8335008e34942e6819f143e01f423c8d2287f734541fd8d939b5234ba6b5c1b304b1320647c863d11f510161fd80711aae161400385d30ba214642028d1f0d5a0cf419a8dd31b262b646d7852909ea002c18481b304b207740bd41df836a0a7c0ef817a87f7355c0388afd02060fec640853f167e002a640c0071ad50fee0388afd0206355c2c2887f000e0f0c2cd85d30ba2101c1fd8d9d1ad614fc295800b041636b46408da3158e0aac6d586de9aaf01c46ab8bb316e22fcc3f380751bae1f7c6ad86cf0d5a0cd441f4dd780e2355c5d98b710a7621226eac46b08f219fa6e9c4ed09e2111407e80629a2b13b42228d149b9f08140bd4dc9918e22144db8903123e009449c4d5f93761b144e04d3f8d7a1aec29f8b8b0cb507460e88258937326e44804b7798da0e5a4fcc211062921fe6cc887f080e1614023487f8d121a3443f89f91a5d287e0058b771716091c33f49f9800e01c4040868d16e221fc69f89f9143e002c105830d065e34ca69fc7e70fde1b643f44b198d1a0e5a43fc58507aa0184038868d1a4a011c0038d3f0b9a2c6443f819902ee0c34197882c90ff01c400380810d1a2dc42c283d51a7e011c6928b1910fe017c6af8c2f065e0594577830d014e14a414683ad0cfe094432f4d5f963220b243fc9fd10fd34fe2c2868d1a4a2c6468f4b779abe002a58cc52b0ac902062c28ad880e30204342807090f701f443d40718b0a372404080470b9231dc6ea80810b0a011c2e785c9080e0f5402f8ad91a4a0fa46e480070786166c6e78d3f16ee2bbc6eb8dd3163214640384dd785ba375a6e7c0810b0a011c2e48dce9baf0a8456484f49bab1a240404dd39b8626326e8c6c51315373e6e48c6a963327ec6258b189b933724342808091d723ac4834dcd9286372e370893a9837062460d88609b93001c0408c6d0b0a0f54023805f00c217242e78dc90d121af435d8d070a8231e41d883b505ea05a26e4cc6d10d10f461e8898a810316140404dc7895e0f644f54dc59a92262a6e1c52709d9370634a87e1144236fe3618d829b7b01f40dd4dbb8cee0eda6dcc23d148a0a9269fc5271a7d36de04b8032839f073c4a84db58d8e250a6d7c52d1b5e13ba6d9c55b07692e663268bab173133ae67585e89b5f04ec2b54d6384de0ed2625c42b189534761018d1b84ca08e200bc033006a005a66ec91f0582259a644c2d9001206dc37f8269016633725cbc42b0a5213b25bbc52d172d2bf627884f50a7e2bf2503ca07134909066b1898883ff0c0c180824103fd287e2a080070d791ade32486be8813046c5bb4059824a01621e8c4fd12fd084e1d883b505e22d62040c3e901022b645f9408184260202049c0930065084e1f483d515b2017c03084f5020e003c109408187a20fa435b80070786166c68d84090a52149c57e84f5008e349420385d30d1a368c563856f0102059468e87db1312233c50f440987a20fa468d86b7000e166c2e885d308120f5456c805f09ea27cc08383c30a7e14ec08f868d1912020435d826904aa079c15489891b57276c34a87db1a3b2a0468e43d18d6e36ac6d983d11a3d27ee2f382510bd9233e15882c7119d0f461f4852b13f60f4427684f1080e101421285670276045c08f8daf00c536ce35b839698770024453800b1876333a6d8c93312320ac41404daf8caa080c2f44dab8d6e001c6d78d1e9b4736ac6d14daf87d236b66a78d6a9b5706dc14f82a705be2dd26b5c6c11ad613b26d0c6c5126535ae2398afc9a9b14b46974ba78d8625425ccc00b1a99083610685e89637081c2f648e985420a7c01981b914891ade35b80070786166c6b583e91a36011c20384050b9a0f5456c805f09ea2b2407881471636149c2b786ad01020594346831707520a846d081c513122e5447487db143f358c34a48e995022a2c38b8a1f04fe2d34496818911d12c6e6b583e91a36011c20383d515b213d402f86b70b9a0fec00383c30b362e646d08dab13b61a344c48b950d2a1f6c54086cd174e267c58d88f49b572b242594da1918e210444289b712a2274c4e08903127234140d482b90d2a1f6c3f087d9150228844ff857d0e9a164c14881810dde11946804b9987d22b6427a83d500be29c40078147159212cc2a5807d173135ae35b8d6b1b4236a62938da7931a36964c586c313112c3658686b49b47002440e823d054d368635b8d2e9b37269c25f88e093bf277c15589049b1b253c1b089369ad71adc1e88d2f07d22bba523c9d31272352c47287b10576291a577c407080a159250fc94515de15f21e8cbfb07a2114427649b98312247235bc00707d21af466f8ad90a8214fc6b545c58ca209ee136867e82d714fc2a08a1e823f002408340078b0a001a08ec11d0c6e) (ReplayFast.packedGroup 6 0x141c28580630b82170c13184af17da02042c3855684c7141c285806304e6328c626855f09a20db46ca408189ee04141028201006e0f94023407f937a27ac4e24047801a040c27b400780fe001c35e8a070102011c22884451765020603f80070d7a161456c804708a20f5403f8a0709ee1424287836b0022001c04081070276098c2e986d50e2a358a131c58515b2011c22883d500fe281c27b80110a1e0204083813b00f201ec284836b000e098c4f48a090cda08a41de42639a4a197c60986d48103161456c804708a20f5403f8a0709ee0dac6928b29000e0cf41c88103080e174c28c847b001a098c04044078b0a011c228807f140e0dac19e82fd0a121a841eb84071652001c1e185cd0d1a12bc18682250daa33c4563869d17fe37244e0469d90fa22fc4de88ff0d3a26ca5ffc6cd12fd281e2c2807f000e281c63688ae940f281c02384510b0a0f5c1ea8011080e349456c807f115e13dc2858d14940f011c228858507ae281c2e7844507aa349456c8b2900fe001c45784f70a16040c03183910a3211ec5ff800c940f1614023845107aa00441eb84071a4a2b6403f88af09ee142c68a8007008e11442c283d500fe22bc6388a6f15b213dc0818a071b8a2622503ca07001a194435f4d15820e04ec2b64c719b4e011c228858500fe0f5c2038b29095d101620281ba989b142c2af8c03982a018a5f3c8f113062c444934bb38a1220425c6c56107692bf64e486c912bd29c61398ca3076a0ec40b282f8940f193c35f4961806e00cc25a487f84e6282411482128337328c1048b5d0336155e1398ca3047101fe023845100fe1114003855718da16141eb85cf0d0a1474434805d024604a45d94557808e114403f8445000e2044284850b0aae31ac031858507aa0f441328c0290231a1463b44458b7e17241eb426799460c4203fc267008e1114284850f06d601fc22880070d16174c40889a713961ba44b1826f10e920464128d750a7e15040068263102221d638a83b518e20ec2412c6cb1aed1b7e36f8811940e1b9c35bc6e312c11016126840484cf011c22285090a1e0dac03f83bb08a2001c35b881116e2099c36a868b104a101c1eb48258e2a0ed41d88b8d01ae12ca408c6b7008e1114284836b08a2001c36a871504e60ed46ea8be68d6f011c222850906d601fc29f8541104a00343288c4c8d3b009449a44458d3a111403f469d9a9e14ac02384510aae01fc29680070b0a20b443f83430d211116697854108890ef61da86d480ff3664023c047077a2044342807f09d90f3668d891c80ff1adc02383bd00e220440088007079a1a746368afd0a8229c403f805d022e161443a85cf10d22ece1da8c790d7521d657e8a7100be0f5a34ec3cd0d6e011c408800718ee0ef400885851a4a31ac27a8a7110ea045c34e856e96e314e429e800c87a314a4296800c879b1adc02383bd00e2204400383c30b3613d45f980fd1a2a31dc43486bb0a7e14ec00683cd16e2092c4388bb304260c5c4c58d230af21ec43f983d10d49348e4cf86dd1361346e4bc8901136a19644714bb3879a004c5d94d158d6e001c6368527198b2634625cdd1130d30de0b288e497ff31ac1e6801316e22ece0cd835b079617525b8c32f05d21626186824507610f362c483cd06b7328c1ad80628d6f1adc40885c90b7e011c1de801107ae017c53884f4964b09b41da4875881229c235bc8110d0a011c1de8bf316e221d435b8b1f97fe27544d586e112cd1ade40885bf008e0ef40388bf316e221d400383c30b361adc4e489d5135626dc44385f709fa1ec44c687f30a721a94006831704da2c9235bc8110b9616fc02380130d1234941de8bf316e201c417e8875000e0f0c2cd8b1f0a72003413686990cfe206c14f86b6963f0bf42a5807d037635a458f8c8696e314fc59f800c90eb20443428047077a14b440885c90b7e21d469e84f490eb011c1de852d0a5200344fd8527000e204463685cb0b7e00441e1859b16e221d4419c98d1066262a43ac55b05fa09b40b286890cfe21d440d898d054e2ecc6434bfb92d2130c46b4bb3930234e43d58a37130a23c44c187bd124d2dc62df8d250d2e15ba419c6c912a9204602383bd09da011c1de80111066204427a8bf300fe1ab243fc529076a09b40064833808e0ef400384f517e603f440885850d5a0cd4419887e8da72bbc4e989cb0da6258a577cd8f198921fe43f86d595de274c4b186d5134d2bbe57786cf0d9a2562577c9ab0dce259a43fc52713122634424c6cf12a920ce29f800d19be17441e58063067a1ab2408c047077a2fcc6c984459a9e14fc295800d1a6620942e24405848e08e21fdc33106b7080468d41d1926a0d6c4b141b9898225b2040c20103a208e2038cbf3189627ec0064047800e0fec342804709da11146bf86bd18ee2bbc2c28bfa808f01c41fd868510fe001c0408bb316e22fcc0dc853f0a762124005820b167e011c18641b980e20fec342808117662fcc5b882fd10fe001c1e1859b080a20446358c770a3214a4293800b04160c346518585106617542038cfd075609640dc8c871aa61b144c3483384d235aa408cd3507f51ade64386b70ede350a35bc6c713462fdc3f689a0880b1fbc3ef86c70fd2149c4244081800e01c4691808118da101435d87e90fde192461b408187f634d404040478b0a)) (q (ReplayFast.packedGroup 6 0x4145d98a73062a14f410780088fab125429384cd147a1f542b6864d02ba2f5a6d3cda3033536266c4814517ad368e1b7837117ad1f56325848b07c61f526cec38106fe2f5a6c7c42d1a7936163c18d849b170c3c18680fd1b1d332630780071b15191616983e307c2332443688e8834f069c3228592888311042bc4d99892a364c6cac6111825364e031816315b9363e10480629b17183c212850708ad361e017802d0b2935de1b58cac9adf183428484950d5a0ef42b2812109b613c4276813b084a1c540b34d35884a115a58bc59b07862c5c003406f844e01ba1e4c3c90c0a15e266dc4630839332e0b28ab297a30cd43564ba389b62e6609d811702cd298e24a84cd0ac928f624a84cd0a4e304c61985648f4306245dc4747817a1bd61f080368b2f26ec3f689c28b0f33241504525897234d42b4856502c61176249806282571a2c09543f59ade1eb409889f084c710642ed412b8256347a12fc8a510c61c8a0e7c4b7080212c209bc90b05622492095c26302561a3c4ea89510b8225ec2e1890313a6166c48f8d2f06420b1409b84c10d2a2f443ed41cd963a239209bc903123e0b144a8832112f6270401889390352130434a87db0fb22a2c4ff82811b220a54148809b015a073c0b280e709a22632095c68f025503ee69786c31866149c3f780fb09e104ae13185870c1617042e1859b026e26f44e88977123625341908d2f105a04ac12f8989123625dc47f852717920734470874b0ea600ec16184c30ec61cb46b9809f01e2032c27b80ad1649097e48d894d13a20c84358898906aa246c47f88bf10fa20e43058a0717920734470875100761e145108bfd04be165c0d084c307ea11f466d82a717ae33b413d425f87b61bbc5f4412b929a34bc2a6891b13a20c8447f89bd10fa20e4503893503520d8415682910eb21d743ad8a8b0e2e28843fd8a3d05fe05fc0f98a090bd218c45cc85970d6a04ac1ed85250dea1e820e6cbc9116a238209bc2630b0e182c50385c10b8619842cd8d2f158e1b3436786c3137e253c4808979058a130434a87d913fe35fc4c582c50d2a1f6c5458ba312f226fc4618881107a149c5e488e3026e18c432186450bce07342168bed025612dc6658d76826f00ec16286950fc61cb43ec8a570fc228843c288c3110220f412f86b50e8e033439183db08ba0fd2066c13701991d1e11d81a7114e165c05f83d914c5097e16286950fc228843ed8a8b17460d8c1b28a4f039b00ec16286950fc21c04035874704be1dd40e64d7f926e363450b4d7d86420bfa6bbc20d0065161e3478586819b04bc0664d6b83420a7a6b4c94d11fe27144de89350f7a06a41b087bf0eae0a4414c82a9056e02b4470816501da358e268898895d710cc03145878b36098c2e185c11a5e161c5754bd1951626345e48d9095d7275448f8951064225ec4e9859b105a34bc5e8898d0a4e111447284cb144d161e2c38aea97a32f44697858713a625444ea897b123e263419084c11792289a2c3cd63107a220446189bf13a2253c4e3890112f2247431e82c509822bd43f087d91442295c4f58cff17fa1bbc4c583db17d227b45e486b5026e161a6b1c6c311fe25dc48d894d0642358c39487b900fe0f644c48527179212bc25b88e1097202b401d809f0586032a6b1ca8b116a23845e4898897a313e457588c7108222144e9895113aa2724481897b123e34a419084c115ea1f6c5368a8b0d4a2efc2fe8bd095d71fdc5ca8dbf0d861efc4df8901126e363457547f7937a271447f891b126a253415687bd03520d843fb426384c6347a6adcca319b1355e198822b0619098e131861f0c56364c07e84f1186634ba0e8c1d113a5354e328826d04b13536327867e84c71a2c1314d43862a0964081800a9a7f35440a68bd684c7098c68f4d3d87c20f0269acc33037131c627884ed01fa10840314bb3820a286c616830f09ee30cc09484470a39102e616840a95bb30cc1de45e586622d7c6e7440b80060c3a1dec56b081615a2131c263140e2ca41de8ccf1a9a281c5948ccf02062b742f284f1061e30b40948d0e95bb0dc441643bd877a098c5038b291a9a002c6ad43bd84c617042e18c710d1e281c5948bd702062b7427884f7084a34bc4168c3306e20ef256eca0716522f5c08184f717da2ecc5968adc97af00245eb4c718d1e31c268acb090fdd31c61318b29140e17042e18d2f105a1b0c5638979114e040c1b8815d029e02b426085870172262a632cd5116d130ce2838d8a981b134458e4bb3940e2ca456c810309ee2fb425784b70172138a594cd510e7d2c965f684b695bb1cfc56c81030bca31946168d0e8e7f193439f4ad9801a29146194a078856192c2f3426384c6281c53ecd031a5d29c61b78b24940f36946be826293d3109c006469d80c22b720dcc4bd0371161647a89a30f7a24aa131cd2f1b4e20b413185c10b860bf42cd8dc3088a10645f684b7095e02b425c868f158e1a744e089d3120625ec2c288e48d3b161c41c887d137a23fc4bb89d1138a238431e82c30076027c06587290e561f0c51085db0bbe1fb45fe85ff03fa1bcc3a045878d8626fc480897911c61616162803b150e027c53e408b855a06a4045444589a23032131c82d04c6369a203c6c312390ef61398ca314e20ed45de815d185a0c345ba8205044e101415342638d1e) (ReplayFast.packedGroup 6 0x166c6e988e3040a058c03184931706285448e823984722a1c5148656942b09d417283b10ede11262248dc28edf124c00384570cfe334c20f865e840b09d46e988e3129e230c440883d07721e94154891d0d2a08e404f87db063a285207dc1010d8604ac4168d2f004a3324584820500c6175c0b18ddd0ad219c433580fb042f046c27840fb905a09d46978dd309c2179c07d8c6115e10406361819b129e04ac4da89bf1186220441e882d1a5e00942cd821900c204044e382870b9a25e426082170686247411c858591c611144c5421792f2271c1398219129e26fc4618881107a374c01f88e3047224746e78c4d042e06842f887ed0ede372211cc09f150e0b1c3ed8a8115161c445df80211405085e13980611bce06546268d6d072608e40da8216850f1b0c09589b5105a34bc57c85d68203018409589b5137e166c30882050bae25e46ec84c1123a0404114828702ba37f42b542879612184457887ef175617a2080c61104e6374c2c288e3150e0b1c27887db02022ebc5c3817d1a3908161de8d9902ba192c32688a683371b0c4df882d1a5e009450d819b0b9a09d44bc84c1040a29742498b830ad6370c0ae8c710892107c3f7867f114e082c12b881b061a111418b832f075200fc471891d03ce027c54382c702fa0a1c3ed4a5d9b56018a102c82d0d8634bc0cd85cd12f2130413a8025143604ac4da89bf0b360cc46e98585138e278c10285f10ce237245c187ab1b8628c41314205943609d41988585138e238c0308205123a2a1c3ed8a810f8628d44c5817d1b86155c20c81f30bbd161602e8783032234520cdc6c3025634bc01285d7092a066c2b2402582561b342cd802509ca33d4286836b0a1e1424311868d0daa267c4d08911000e09cc6ea85850b9a21d424b814d19a6363a2c2c8f503120b145d787b90fb61a5425c89db098a14f446d8c27134616144f580bb14b9309e4fd8207184d363e0068c2699eb0094623c6c31a5e149c4c547e999460dbc1da402589f204ac366859b004a363c2eb8c470a1a0dac284821904e21a3436a81b9133e26844b68827115a21ac4888715078e370446d82f107620ee409f87e9134618f467987b90fb61644657897f07b233d449547e98a1a1c541b582710c4614246f781910cba2eac3f44c478256363c2eb802509f21b0c2cd8d2f105a20f444088c3137e26d44bc8507186609d426083c7043237e44e38c47068624746e088e319e61f6c657898b179224da623c9791ba600fc4718dc1123a0b940ca8c4d051a068404d8c470fd937e64bc84c104ea30cc28589bf09f21e0c6fc891d1b82238c6e98229131637fe2688b1d1bfb19ac2f44df98a161e0c13a8c330a0e379c1a187a50cba06446eb87ee9b1f04ac366859b0b9a37e4286836b0a12188c34686d511ea267c4d08911000e09cc38a8189058a2ebc3dc87db0d2a12e44ed84c51b1e12c446d80bb0b09363e25c89db098a12c46c788db016a2aec57880329bf304ac3618d2f105a26d46fc89c715f3066c57c4df98a0e12543618d990c961934453815d0ada066e266898a804b13e409586cd0d86166c0cd80250bae37e41b58509043209c434686d50372267c4d189a112da209c456886b122233c44958dfb995e33cc3ed4df98256175c27c8d2f105a26fc4da89790a16141c61982750982328c1e38dd3007e238c6e0891d1bce0b940ca8c4d06da0dbc14681c1001e029a6e0ca87013e2aae55587da989b0b940ca81e6804b04ac36186cd03360bf42cd85cd189a0dac284868d0daa23d44cf89a1115a21ac488827319e20b142c2892b144200943f08d85893a1a52626c5cd02561b0c366819b0b362404697882d136a271c2838ca315f212e426d8c4d11c60db41678dc095f312544df85cd1202166c58e804311c60b3c26286950fb61f845408a21162e2be44f5419b8256066c2eb8d850a1a0dac284860d18d209c41048daf03222f043f44d859a5e20b4664850b186609d46518783041206446d78bc10fdd066e2e68d850a1a0dac284860d18d21a3410486d51b5e066c5e087e9062605145784d859a5e20b424a8cc90a1630cc6c282090c961934453810306e20574685814e916f1434634836b04e214241aa88b703a2084c20548b7992e30b418684e309d20204257472783061c9c45b4df783fa10ea6f9cdf31aed37d663486ac98e725b448883c718e537ae1aa835906c2258c6f589349bdf14241b5850d0c1a37ba639ca8118e615f26f9c2710c1a36bc19e8de29be30b64036886d002d37be6098a07092d37b61018c8c9bd71c5416c8ab09b17328c6c5445f836e08f21f8c46508be0fc26f4ccc91bcd37961388de49bcf09d41728343076133262498cc89bcb0b941a083b0916f0f1c5408795116d281650284a69bc708245e081910fcd3786053828c9bbf0d0c6e942059436018419b81950472081410084f109da040c4f48077085d37766198ddb8ad6045c2784af1940e0836005864d0419081e21683c115e2203a0c8c191040e08e26ecc19504e2017403082e50686373c6e98d1d051a2e1c0534dd782ba15845d5867e9ba70bc46e8c1650771373e0ae87a49b932b844bc4dbf884a27f23afcbb30ebe00226d7c42d140e2ca40234dad81fa13da6d5c0fd09e12d8e48d832116c536a628484950ad61ab42b2812109b613c40818166947b))) (q (q (ReplayFast.packedGroup 6 0x33c449a844911fe17344bb83c70976262467988b70f021ee43fc807f0fda1ad41ec83db035e148c2a784af0e3a0fdc271870d018e0062224c189055a1ef41ebcbaf0f710f46346860d069e281c6bb8df30a1a369a0a0c5090d5a19c40a0871a847f1b5428486ad0ce21c6c0c8814083ff093c18741418a12376a07dc0251a5e06440a08317004a27444168d2f025626cc4de88bf1072166c07d897703fe271411f89bd138a18f44d985f712ee0cc46518c3309262e0c1e38dc3141a0cb620c8584847f253431e85f7078e2bec50683db0f561ec451887f30bb6177435281f50a06140438741ff905a00946978141199207fc0b1815d0f06018c578822914121f9c5d5832c83ff009409589b31a5e20b40a080fb1312332465181ff1b8613c45f6822b823608fa0ffc025025626cc697882d028203ec4bb89891992328c4a68343123617642eb8275062e21f441c859b09f2142c6198783043208a41198dff007e238404f82230f261e643ce87630f621d5451a828103060aa415786f7076e079c49a874306ee0a5c0ff80f114e503ee4e889bd0b36173447f80fb138a17dc115831706620cbc56e891b02ca062413088e10f6a027c1618a9c840f09b43268c22828334bc0a085271b49050601289bd0282271431e812b136627444168d2f0b36081c2eb897704ea374c1e3803f11c228344c484c30f561ecc51b8a310e061fb451981a10832370c27c8c33094e313404f891a840f34bc0958025105a05044d982070b361734115c22b13110e8e27684730cfe323c6a284f08457253447f849513a227142fb89bd099a15b458e815d008623845b184cd1ad219142574207892a081c2b284cd1311081e4e889c50bee2624619850b0b9a23fc24a89bd0b3613342b68b1d02ba081c48d82610f5628dc03f83d9095d081e2e68043040e08ac6ab823517820e8c6f04207800e304c20783e3145e2f5c102c201061905060128d2f028206462938988828334bc664802513a220b409589b3137a03ec2eb897707ae09d46e983c7007e23844c484c3028225340c88dc3172e13c45f680f1040a246c04f820702c608fe56484b6840f0c841dc83b505520d541408bdb1541081613a8cc91bd21e946e7829702c63134031419184ea05044a68dd311c2166c27c850b18661e0c0c881b112360c8404f84a70f261e7451b8755040e0a043f382a91bae0ee20d8cc3304ea142c3c181911bd21e94626865d1bae00d20a0c141161232b43088de28283142c61987831b5e378a07dccc91b3219943ea8988804b1b34095859b004a03ec28f820507a21b544cf89a1104e22b4435868d158e0d3c4d1863d08920c5c19a86a91286149447a85cd04ea06e44b68dd50472236c17881b106aa0d841db892b02822e942a541b192da0f1c292894310d6209c35a87fb0ff21ebc3dd87dd0e2e31cc2be8593195e0bfc39c8183047e06c2292c189058a09fc5d787510fb61ec45f1869488930d3c4d186ad0be219cc22488f50b9a25b4570883f0f56106452b84f50d6a0d54109434f8c1a281c1a786ad09ea2fcc67589fb0692047a1e8c20501f60094095859b0d1a149c294852d0a4a2b1c4ef83d1062e1c543548493000e115c21085830ab2175c65f827519a619fc40d8ad70ede05941d4803f119e079c0be87d68edf09d460c83b705e213822acc5270926001c22b8421166e14b429485cd0ab21dba3ebca4104fd1dbe2e68583062e04ac3eb876f13011f5e1368cc08edf166c3b787d68ab315640b28ca68faf0edc15486950fb62a2c42e88f08b0712e4120816518310f4601282050a4a277c07d85270d1a04ac2cd86ad0ce619c438d81630ade0ee41da84b905521a543ec8a5707a2160c2eb8dd309c1160e2e684db05f10f461aa852d0a52147c1ba83d10b06002400586b50c7a1f5a4efccc90c1a335a292c0fb0a4e2122102cc4701f7009409586cd01f6081436a899f13421a3456384f109da10641a789a30c7a14944b68bed107e17c4356833506922b2425b897e907f2b842c2c5db14621eaa292c4f10b36173447a8189058a1124356833506922b245d781cf0fb6276c34a44498be2317a1a7c60d084a335a102c0fb004a081427884ed050e0d3c2928bed0d5a0cd438a83491592124c25b8b82869f0a1c278868d0b36173424a83bd1b2615940b2815d0c4212e426686ad16ea0eac1d4839f0cfe0a843188b950d2a1f845108be6850f188c1a386ac840b03ec346802502561b3c4ad895d040a0a1c2eb84490a4a1ab41a7811b000514963388ddd0e3511264a984c10d1a24242cd8a1b1b56297438d8bd9092613c427686ad107e040c1848307083e077c50f892313be05f46428cae850f12542b284cd12a9085e664860d00c6085c356420580ba188c356833d09e213b4564819b17da12dc4aa419b892a0ef42b2813b09b6059a080c6230d5a0cf402e84f1159208a45848d6f140e17a41e9866b0c9a12dc2b58565023e056c27040fb804a04ac3618d2f105a26fc4da819b129e040407d89c7050e17344bc8525040a16146838493170615ac222815d073e00fc471844905ca124c2e6897904ea166c00384570cfe107c210881b03ce05f40c98a350fde1ec443687e1126e0aec34a45859186220441e859b0686247411c8584840b1734292897904ea271c4a7812b136a26fc4618881107a) (ReplayFast.packedGroup 6 0x44600c8a7d004901fe326867e804b04ac00c89b71382274c4428841118e166c0cd80250d1a247c03f89ab097a04442e6827512f60f1c0898951032213b4278834f17da272411c88e505e206c41a48ac9067906c635683b902be1c6a0c8c68d123e25ec13a89ab097a13e41b586ab0d4e370467b88e518260bc455883b919a605646678a2f08e62afc4c641138d1a247c2cd8335032227241e888851082231c27c836b19e208646fd8938822300644e9802500fe26ac25e868d123e04ac2cd890302030b1434a89b712060624642407f803200940cd868d123e04ac4db89c113a6221442088c70b3614240a08101062e0cd438a89c912a2124c2b581cd0a4a059448188e50b9a08e44bd40259a5e01fc00c802513aa066c09589d3042e17340888113088a2632089c951123e0c844bd84c1144d044600c812b136e066c012807f042e17344bd83c713a613042cd81110f621f8434a811306863324249856b02ca05741cf8a4709da2b5c16a841f0479044e0cd82e504ea173400c89d31b9e1e946e983b102c6239415d893906ea333c2468b83172e28541d18062822326dc2e6897b078e166c5708d4b0be233246ec834300c6058c3d2407f803200944a889d5033604ac4db89c113a6166c27c807f123e0c8429289030b9a25ec26083c71b8223944c68d2f04ea26dc4e0859b1866374c1148237179237fc49c8d4b145232ba03fcd2f003200940cd812b136e274c2cd850b0a0e30cc1a1827300fe17346e782e50f4a06546e9897b0abe0a3401f88d5078e029c0d88a47001e32245da898c80ff066c00c812b136e274c2cd85d7120612540e6807f02ca05742af88e500860b3c34a87db0fc22a045108b17081e0f643a68645131901fe088856c804b00644ea812b033601fc0128b311a5e26dc4e089d30b36044c48f81c70b9a09d44bd84c115c21ec43f08695150e0aa469488e506da3172089c0190256066c03f80251a5e26dc4e9859b065e0cac2e6827505ca374c4bd811307610cae00c812b042f175c24a8565022313344c6407f9a5e00644ea819b025626dc4e989c109f2141c6198ca304e601fc5988111123e071c2e68dd312f6239446a83c71b81071e4db89d31382166c2eb8903092a098416281cd14a5044600c89d50256066c6978507186601fc59882730432328c27c82fd136e274c2cd81110b9a37946e9897b02270db446a83c7148d04460cd812b003226dc4e985d7120612540e6811105520b3c61b83b882231254481827d072a270442088c70b361a543ed87e10fc62a045368a210e5a2c5c1e4857b0d4a0cac0888113131a333426688e50086033c20781c713cd009650d80251612328c3ef81df8c1e36fa03fc3310c2208246d7807f0625073625c84c50399066e00c882d042e077c19d86d509e213b408d8ac903362fb419ec4b713190cee28486d483bf085c18b882d0032259c09589d30b360cf4634833f06760dac5ec8621123e337450d80070fbe1b542498da90006159422b85d706120c1c08184b9083e077c50f8695127205f43ed8a8b0121085e41681410da9064630680251b5e0dac03f80fb84120c4a03fc4e9020a2c6c3ef402594362c243ef821116ba0c4c0a280fd0f062bc200cc02501f6006403f82170e2a1aac3548007032211c42358456832300944de812b136603ec03f8019042e1c543558335129a0d14563834f138a18f40c889a70866147c45f887d1072166c2a785d712ee12ec35a835506c224d416c8ad7184a117a25dc4bb078e1fec3fc87af0cae1c9c2be454f804a04ac07d807f0032085c38a86ab066a0d141a781910d52001c1a3859b0b9a12440cf87f708ae10842a7887b0a96197c61283a70cfd153e29e8bd704da334c33f881b1716316403a423f86ca1ad210bc1910da901fe00c80fb004a01fc19a834706921aac00184ed1592156410b407f803203ec012812b0daa01fc28484f109da046c0cd8ac9042f2fb425b89888203040410b407f93661a3448d850912c60c5c2cd833d18d20cfc50d86a917b2000c2768da90fce0c241838103083e175c4bb800b0366077c0bd83c7126a05f42be8a5b0121006607d812b004a26cc4de859b047e1a3456380190a3e160c356834f0be2188438d89c50c7a153c4a6807f11fe17346f589770d6a0f1c54b407f937a271431e88bf107209843d58a57146e28c435a807f0fda176c1b284610ee9153e07e84f508e2153a2c1c68d0b3614341b5850f0a12139427386a704e637542a785830cba2f5c2c287f70b9a21d424b8cd28cbb05345dd458597ae0dd41da83b105b6015a2c1c9fb1a7e2eec5eb454f9b460c3a00cc0fb004a26f409589b3047e1a3456388bf10fa166c00c86ad069e13b42f8871b138a1064085863d0bb61f143d7829b8af2009c2bd40198032009407d812b136608fc0a089a70d1a2b1c45f887d1072166c27c836b043209cc2a789c50536175c4bb84bb131233cc3dc807f07b212bc25b84e301b20bc41dc429b8b3617343fb8989039e2aec05d805707720a6c1da454f81f60dac012812b047e1a9c2878141140e153c2ac85d7131212dc5f683d309ee362443f4559839e26222a7c273157633b46f68a44803303ec00c83d18d5a36ac38d4019804a26f409580fb136608fc1e889c50c7a05044d3868d158e22fc43e88390b3613e41b5821904e6)) (q (ReplayFast.packedGroup 6 0x2c7c08b81110b7e172c2e4859b0902271c4c589b51202275443f8937089217ba43fcbc70d120f32240c1110b7e097c08b84811a8226da240c111022e097c2e4887f0b3604442e5811704be2c1c1e388a70cc2120436389a2904f00ec1b082b7149112061e385f70c7a220c57d87ab0f6600bc1ec83db146e28c43c384af0fda28cc2ee86c70972135c0b888f5104e120446d48a7822216fc08b859b12a22cc444389ab0f6213f43f986a5064217ba43fc97b0d8e25b212fc11104be045c2e4879d106521ee18c8b0a90ab25543f3c6c913191ed6364895a8dd30f1c69c4481976e282c21ac4350f221202238c0110181097e08b81110b9616fc2e4859b0f3a097c4c6898312d2262c4c2898108e20f1c44187ab146e2f9c3f682dd1ad5097e08b81110b921e742a685cb0b7e166c1aa87b508b21ba4318898d127e23c44c18969131626144c085f7078e220c69d87ab0ece1fec51b86b5034e097c0998aa10bdd1ed64c18969131626144c084710bee0f1c2bc87ab146e2f9c1ba837719811e762678a850ed712bc5f687048dd3045c08885bf0b92166c24686e912d2262c4c289810bee0f1c69d87c5130626142fb847115f60f64610847a8dd3133c54284af08de1c12238c98d0c7a261222bc9730c7a25ea0a0cb9f136d045e08886b90ca234b422b86bd022e0e2c66041178b7e172c2e4859b0c6225a44c5898117ce20141e38ade8223001c0888141154e1adc08b84708d6f2a9c35b89cb134e1ba44b187398d721af432987d48d6f2a9c3da86b70d721af432a865306fa002c004800d197105060038141072e349c088879d0e721f545bb4739800e04440a083970f3a349c5bb84bb86f60df439c800b001200343b5414182222a9c0034111822212ec0a0868b0ba51f764a186e7127512ee08880070976173422f898908be0ef437b47b58dca1b9c4d246b78d6e256237bc9870dc625fa332c6e3125515664a586e3128512ee088814108e31a2c2e8445f8d721f7435e41418cca001c088814108ae32dc22b8a2b0ab105060a08470888b262c36c897e8223001c3f387b5088a215422b859b022217044c1898b0db61b644bf8985127e23c440f88a510c6249c4c089551996117c3ed87e10fb22a0451089ff17722f9c37b81810dde18fc680445f9722090434a41118fce001c3da845713161b644bf87e70db6001c3da845712aa001c3f387b5088a21542eb84570b360444318868f172a25a45f384c114a90446387811108bd111622286db097521d64a7885d8db2250a42ac7b5000e215422b898490ab1ed4003845713161f9c3da800708ae1b6436d84bb130621544bf44bb956e12ec35e8d2d0716160242ac7e70db61ed4003845712aa1f9c3da800708ae249c00384570b9a215413a85c30b3625a44c084c10bee2b843d887e10d2a32bc15d890d1bbe235a42ac4930a0e2e0a41fc49306851ed63f38007072e1ed46e2482592961b5c4a747e78cca1f9a3fbc2ad12351f9e003839713121ed63da86b88fbb1da4462470589da1c1427b47d586f60df45eb444188e610ba1dec6b90a1213b423988c50d79045e28483bd0d72194c32a811709e110f621e84408f6b1da44628a6e8f3b194c215879d186613b23b4c4770ed11e7e20c8a908f3b10ac42a476f84ae0df466047558d7a095c1e881cf145e1da452247439b7202dc0ec473986f60df4453472784de0eba387c65106f61afa25dc3890d79047e1c38bb300e5045e09d8117023d117e25d8b8309da124c246845e897730cc28585070c3e09cc53b84ba8e1b04fc1c646f7904223c415c89268ce718346a84665800e115c4c445e386422d9a2c2c783140d050629581410a121c5435c86bd092632922c1c37b19bd156635e86b906fa14122a7c2c510c914961c186bc88af14ec292845688e3142423845258256073c69686bd0ca2365a282c651198112ee08f800d15d111c669686b90d7a199432886ad0d1a2d242768c5108bf27a421744578a7604ac69686bd0ca20f4456c44459a5a1ae435e86510716229a1e8c53b0292051427b81cf1649085e0b1856a839b0bc41db4071885a01c20cdc37b1aa504ae29d86b882230df42a086be803302d40194007825600642e8819b000e35d4088898c838f0c5c1404007833604ac00c85d10ba6001c4e586d1134e04444c440078b361b2c5778825042e142446f868d1232001c0e385f11386047416384c50d2a1f6c3e185db0832370c4c341c78a121a3448c82c70b361ab418b809f098a016a003c0070c2e18646278d92800f142400381c719ad044628484cd0221061e121850f030e0732088c52702210e8e27d84a6867b241c16388d086770dac13783b0865709340bc81c084730ac4499421785e20104284816509b62ad41de8c010a5214b45688cfb1489073607e85e31821071e2478d348337006468f411383663342027c04f0f3e1412088c56507fe12ba080c2c1119901fe26684ae804b141c2478564803304ac2cd80191382274c4db8025022204042e6897b022609d43468d05123e263429385390a7a333c03f87db0d2a2a1c1548d2911ca0dd45d2407f935625ec4428841118e2a0457085f1033610cc388849700fe27220cdca81146a062c3934191866a0dbc109830e82030444012812b0032274c2cd89030d1a3414080891e822700640128d030da9) (ReplayFast.packedGroup 6 0x31b435c876f08e613b427c8689121a0c8440e8acc85d3136434f82f505e6010c6368ad318de0dec37c8d710826122400683e884bf358409ec0a7071a0aa409e8aff05d20bcc3ce8981127e07864b4890d116e23c209ec38d014e04440f084cf09621e7424a80e181c215b42b28123027a059a0f0c1e104be029a0f0c1e1127d0bb6328874883c3260c4c080a7071a04441fa89550636078417782f701c228244b441e192aa04440f082ed12d1078624a81e10ada31b435c8d2d027e1412070c49515661594070834c83c312542b68565024630cc0b3807b00f2078434186810c22197a1fac0a7071a15344aa8acd05db1f9c49383570b420f1c452881f05522a9c35c89850c622014441848115f61eac17683db146e27fc3b1890d07ea164a1c6c0a702221a7c267893f014e044434f84dd09b200fc267854d071a1a2427e8acf0ac7231456644fd84ea07bc0f88175193206741dc82350ac50e36053811109fa1a7c2a68acf0d3e133c42a869f099e31b455386b90c6219443448637071a34640a284f109f2201435244fd82221a7c267825f90aa31b455386b91a5a0e241c5862e814f029c26480a710d21ae43188ab70ed6097c15482e905e623ac69185a70dba18044d0891109fa24aa2d3c9bb123224cc47e88650b4628e458844fd8bc623d212fc76b04be1dac6918111014e21a434f887109be22bc2f7832111361eac3f584fd134226942d3896c90e31dac12f876b014e21a455b88af0bde0c8444d87eb0e9613f4495805311b513f636e84fd14a621c4352489b822217bc34f86bd06f60d5435c8763154203c427b84730f6e1dba434c76b10d11ede2698ad9028a052459284f68c6f0e3431b8145083213da3b5c0a70d7219443188aa71a5a1af434485ef099218bc0a2814906fa13dc278841909f2111c22083bf14a218dc3b586e1064e267c3db89a28ed724ec4ad895f1a321eda31bc7f30f8e260451989848c5f00240068ae70882017c223810709e1029e0538c768233137c02088af1166105a053cb1f0ed61a2405382a905e60b7417a81191352267c4a189ab122223d44958bf710ca0d845358290823318dc08c84b10dd613c208cc4d31135029e3b580a712fe1dac31b80a782221a7c26984f109da29f45f684b7017e2b2402f805d08120dd4522842b08e6119c3178678812b025408c80a694bb168c5dc476b8ed62c7a4a9c95311a6027c111476b8bde1a2434981110ed60aa417982dd05ea1a6c43f8abf095e0f6456b899f11ea236c52e892a95af2b5c3638ca1120226e46bf85a315bb2ebc3ac4ad7936e240c472893914bb168c52e476b8d3e296c13a8abf09a6135c56b85ef0d120f341908add133e2b343b588f495bb0f3444d86c712060b0c4724ad792a236d44a74abf8c6e25fa54fc6c713152a364cf89ab122223d44d1892b150b168c2244a5b944e296c28e4a2788aa289a52dc12902460ee2513c44d0d0522de1908b0a91370f343aa88218d8e25423aac6c707a230e44db8903161625ea31bc98b0d8e26321e8c32118710cee561896f022f16b447b411182221a1408b41cf86d6143c28682e10e2a09bc19d83b906ee05a208bc1110d0e073c31b8111022e1d542e783d113051d5631b86b9039e045c2ea8755130518de0e789bf022e357a0e7c1110d0e073a240cbe7144620821fac35707e9073e08b8111090218dc0e783d08c6f22dc31b81171136262c4c081110b9e23ac4c386010b9e243447885e3124d226e4c58981022e358449f8117116e120435c89870c021af43b7847309da13e448689690642207644d85a68c6f120408b8ab70c6e35844c546378222073c22f86bd151a275c1c58ad88903045c08886370b9e1a5c2408cc48c6f22dc08b81110b3617546358a2709b2207454f8c3107b20ffc2b681650bde29dc474890113aa24dc6c68637168123a66a386c5136e240c52d8938903b044408b85d5144e136463582dd153e01fc45e8a8507c202f405f881d06ea23a254fc98b022e2a764c38a978d8a263253ec4f109da2fb46c049cd84a6070231bc9cd0c6e275253bc8fd136224cc46f891914bb062404f8a3a94b718042f14a5584ae0e4a319c11d0c662722529cad30d7a1ae442c837d06f6194c524c00b1ab9291e54f859087a31af422f86b907a2275c12b8ad8839f134c0e7888f095d29061e3897a944f045c63b4a1f8d8a26da50dc4250a0e13b212fc94b0dba250a08bc25f137e044408b8aa70b92260c3ce8a1593821b1c4d049598d8e270212fc1110b7e045c553825f136e17244bd89d512a2172c48188b7123e0c8432c8b0b11ca0ab44c68bcd1271097e12f81110b7e17242e588b7123a346c4c584d7090122de344811084bf04442e4825f0f3a1b244aa81110b921e742df8981022217243ce893f0b9617244ac8689116e277e462896892b3172c2e4859b12b2277c4b44a0d916e2562504c8f112aa284448649df91e2249c46b83c70986209a4acc5c90b9600c417a816509ba03b42b68ad1029236ea462c8f111ae243419082c3161522de16e85c90b9600c40b284dd01da03bc2b480b30a1602a2453c1750069097e0888117154e172c2e4825f0d8e23d44b6894312fe1a242408c3909ae0c843b5cb0b0586236a240c76b0961097e08885bf1a81045e12f8117090221fe4d089c10d8e26fa240c25f022e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x166c34c86310b120c5c4ac859108a21ee20d9c037006612da08cc685002e2294462811909a6204445b81b30a7214f441881cf03be20220d9c4b1117a2a5c37581b30816003c1b880c08677067c5c541b392c2024c51e836f0ebd046634280ab002e229446286871022046429c853d1062073c34481b303bf002c1b7873e836713ac26b81b2839f14f429c8a3d06de00220d9c7650f9e1dc43c586590f4504664628a7d0d3a0cec08c80130422077c51c819f07a605ec6c081bf000607fa08cc8c5023210943078ad71b5e00da08cc8c5039e29f2055c689118a229434282f3002e1a1c05585390a7a046421d84d30b9e1c2c28c873d06de09a42138447041606cc6a1444795be04146168315033a29da213c0410c8207bc0228175084d10ee1798c77101609d42e584d7007e07bc0f88297047a09340d9842799320c3208cc8c5114a0bcc5aa88c5015614f429c88a50d0a0bcc63b880b04ea172c41884d7007e07bc0f88297147a229a055c8c5114a1a141798017084e1a1c46288a50d0a0bcc00b84d30b9e22f438584b102321bac205837106de1cf204cc099066602aa213ca7d18ee09d42e58a5a879b01ec03c810300e6011c10a844704cd0cee51e810506e20dbc5398ad8839f147407e84f7090210b401940178d1222941b688c505ba2a3c05f829f174a005c29c81cf1b71005e452836d002e1a1434385ef05ba0a7c0d088c5151e02fc5d2840b16b2109c21d83cd18ee0edc1d9826d062e328c11e841f090e13b427c8a1508a21ee419d4451950229b43528b310d8e2bca19dc451095611ec318833b0b25114634f84af0b36279a21dc4d3087622f45f8800a884f362c0308425195a11544fe876c839f091c126831516b20eda00bc8c5114a0b7454780bf06da21b414f8ba5153a225c036823d002e109c1f284f709da03f40e7851d089a114422a847b10b2146413a85cb0d050b8e05d82e312fe2e9257cc26b15eb06dc0f74a9f937e2a7c4da41ff83fe0c4a418c42d16e219344184af391ea268c4cf85f704c12bc63418679049609da577c9b512f20f1c6434ae9817e291256fc80901822d6a56bcd8109ed2a7e2d08a3492a7254c4ad4a9d85c2225c54e82e1112e2a7a566c4af09622a5c1f18acc95a712bc2588bed15192b3e20a84130896126a24fc49f05012b363758acb89ee2bcc2784abf85c22d5254fc5390a7a12a411e8a5e953b14e429e8d16912f0dfc44b4a97895e12c41df8a8d8dd613da543c4af17da13b24bfc29705450c461888390918b1a4c37c897f151a2a1c34288c4952b0edc1d8812102d12a364bf898d0d0a2a7a543cb3f1a5a28ec66041df84222a1c686864b0016040c18981df06712a1e326820f1a1929de12681e8862313a41884a6b985a085251dc541070e1af208fc10313f201e42a08a3b023d294e1c283870b0128ee2168046947310ac6d6858486a701e408184f109ee111c1a9869d0a3a0c4c093875f147210bc0098214947310b41088072943f0ee412483b2940f368449b49a98f0619fa37cc8771352246c6988a07135221dc48d868d072e1be46968b350faa337a504c1f103da091c0e04a07935221dc48d868d1a65277e36389b6935321dc2f749a58be219ea478c38919bd23ae136860b1137193433d487783c22622339c67319bd16fe1798b5283c3078449f456392761b244a741e18d0a21dc44d81e11315016602c85c911d5078629685290a562a7413e883300b207842df85cb0b92260413e89de83c323ac0f086871301078601f854d04fa15c427e85630d3e0aa40f048eb89b21254405804314fd0166177816505ea137445b85cb00622b4407780ed01662914054826d06ea016227ec2f309fa202a474c96718162392459c681159619ea44dc877113622cc47448b986f622e2474c68512fe23164c586dd130d22de17a84df0e1522ce3428abf0a7e1504457c5831981226e44d88a58d0a2c7a44dc4c912fe1b844aa488f89b6056c2b4488b954e349a43bc0a7131118562488a948c07180c30a41cf8a12073a3a1c4c11b810b5616a87428c671984319475f820a1d7a0c8c26903211d0e1758742838b1a340e2458986de162239ec00d187512ee25d873c834f168c0d348718a1e36aa2abc0610aad21a62608af490cb132c543408f85ae023a42ac26f1899210e3118c1290430b6467d481d8b3e1a52402c4d117591f9e1628bea869b149c1a6479d8a561ae23b7c43719b50aae13e82aa8ed710dc20e413b8276210a3a3c23710ed1be669687d50d791906178888a8c6f19042d3c1af0b2514163058a06890312c45cd84b68877134c2588747095d0fd654689a0871b1a0c5be8496814f1a1434380a686371ae435e8d2d0ca21eda17bc1fb08750ba640d81ee84bf20844a1413d89ba0bdc34f40a78222029c09e89bf136a097c61884cf07b20ba417786890d3e238c2f782dd05e6027c49b89011372168c51d42e9869a133c258811118d61e74070c49501c21a7a12fc98b027b029c088813d04be30c426783d9069a0c6c17786890d3e17bc16e82f30f3a357c17488e911fa168c53b434d899e12c44478c308637097c053813d112631aa12fc25f13010ba64d882e9143d097e49f825f13050bbe26e82f50d3d097e053825f027a0444177869f130e2a5c63686b91ae211b43b742ef8a9a261c3628601131a) (ReplayFast.packedGroup 6 0x249c158890c860724cc158891883eb282c37987f50e5e07d418e80f50605089e1138214862310ec4e58311136110ee2dd85af11fd109e4bb83c71365102e4fa899e87eb00441fa43fb897a250a1fac3e119150f5e3e8864682430ec41db8ca3068608dc090835087a30dec19a830d04a21aea1e6c19d12e20d4e2da89ac869b22e4699432784e619ea06ec3b501ba0ec218dc05707690ba617484f6810f2244043888c862316dc47e42ab8556278448d430b919e2ccc46642ef832e07a2174c46f077e2b2a171cce7028a1b02170c2f11711041e02f842100e6041a11ec37b0caa1afa11accb512b9078635c864f18de18ba0efc26f16f106f6138819503e106762cf85a912dd059e52683f682571bac25b411982b22cba08bc9c5136617dc4e840e18a7e150400640ab844a0852053ca6b0629026610486110bd102060068059801606ca012c50d18d20dac287824304120c4200ac003002a0d342958c6d014e0164696802480b3005426480030a56029c61e834d1ac100961c383851981005600186930bde00540f08527014d005634386890d0a000c00a8527099e30c425880ab00b2020445e8aff004a29141b780988103149c25880ab150e2fb42838c3319460204186836d06de2b4c56c816508d215b202cc003002a149c26784b10d0e016417185c901c102ae08181490815016600a80030a4e30c41ec84cf09620bf434386890bde1a145438bed09f2142c61984f70102040c02c8ad318d604f411e811715de33543da80ab064e0672055c11919a9016600180150a4e30c45f684f70206133c5438c330102142c27c83d909621a1c34485ef0d0a2f340b382e3047a15b423e848d15b202ac1bf8117061a0c5c02c811912f6259c4db8a111205046608b812b0fe21ebc3dd81190dd225c419d8590823326b40a0859080b325e44df89d513c62404471803b0986291a00ac6890d0a000c1858119002a14a429681bd00b233120dec1bd06de33020dec2fd0d0e1a243428cc5033e2bbc660873f0379005618580030d0e1a1400a8aff19890266651840b17660ba4186810301fa14643148234802b0c2c08c82fd0d0e1a24342800305c22bbc00a81bd1472026430882e916520dc466041bd822e26340de81df13090ba61748d8a802b0bf4343830b02321a2434282e115de312c00a42e180060c2c34286870d12067c662411980060db416e8a8f053e0b8408c85290a5a36e208cc2dd06da000c18d811902ca136c0128ca307650b861268247062a0edc0b2855282330b741b680030d0e1a24205831b16ca0bbc0b284dd141a046407740ab85c202aa19dc45712e10c6e2058553054102ae52280aa86171a14419413d8b9604f2170c2e1112d0ba6030850719590b8e3428c6a847b33b43c185ea846b011403185e507f6316c39e848907be27a469b41e5891a14a43408273074a30cc2b541179586045c4b741bd837a260437487ab146e2f9a0efc63d130506f64858971124a25cc4b7844911dd067e2e584fd027a00fa08bc117135906764ae88ed1212257c224892282572bf435285f70f69047e11a819c823317540f283b68183082430985ec81570b8452f8297054102666198cac80072314001853b014e30f43428689013202ac18d8d9f0d79026629d868515c6030409586bd070a0e0c51780990f6d030603d8a1d070e047c67340ab80f60d4a04cc47315ad000e4628693114a000c05385390a7a1a142f786890d0e02ac26988110b920264405887f0182254448189d5127226dc66785e304da17c444d8b30818321fc08c8ca11202168c06041198d8e250c1fa892b11ea267c6c7864d0bc609b44d240ab8d0e1a242f78685118a000c053853d0a7222943498811013202ac43f81191582267c4ef8ca0823304644a889ab1206275449c82ad0ea9046606086c7128624ac47a896d133e0f441568b0a8183328449b890113720ab456e8d7e81570bcc40582750b96135c459803f05d1026616e82e3002e08f4663401784da0dd454a4003914a231400b80ab0d0a000c26980c10a7214f4344868718ee22dc2e4804301322b7c005820b06de09b41868ca306620cec5b640998a7a14e400881050012227c0ff84ad01310306462800309a61a1408c8017114a2b3445b8c768007046434280ab002e0bf445288c50062000c29c853d18ee17bc344868715de0fd418581bd018200445b8836f04da067c12c88b30d2e1a642c483b719460ccc1848169084202a407584f5095a34420cfc25103bd03061e9819f01810c2e1fa82fd15de002c1b7820b03bf0c3418b86c71382240c49c89b716622d9a0cfc105001207fc1b7826d06660c5412888b30d2e1a6425983b7016a05a2060c7df1ace1fba001c6850156005c45288c514fa1a743448687033e000c00781df06e20dbc0df817b061613dc2408bed0182135c25741df8006004c08c868705fa02ac00b86850d122bbc2f78811118a29f420580fd1b0214741ec83d308ee11a422a86790b360fd43638903127226dc3a682ad03120f5a0e7c82b10de22c437640038d0a231400b8a7d0d3a046445281cf06e20dbc56c8215000606cc4f483e515ad000e08280031781073e08c86870156005c34483f505fa1a1457785ef114a20444628a7d0d3a13e45d983cd081606cc07e8d810a3a0f641f28455089a00341368a270cfe)) (q (ReplayFast.packedGroup 6 0x2d82089c03300820bc40ac80e500f2024c26d84df08a2037432080b305120ddc08c40dd84ea0e5a059c2f1008210ec0f740358126136c26f82f1008200d40518009047a09a422881ef10360e5c248867d08a6104201ac09309b6137c228804105e202cc04984db09be0e5c1788041037a018c178804104ea12444228411079600d2049c03305e201040758ab505aa0b8405181590d1a024c08980b3032a03740d98a7f08262b3c22581bd00c5037601980410d1a2ad40d9803305c2010417880eb0146044c0ac80b3006e003437f8269141207bc144829701b9065625a83e112c1044e587868d0066010417880eb01462ad4228839705e2010413a848b03de190420a817507be00d2049c68d0066010455a809303662e4a088c6c5132d024e01982e102b2010417880eb01462ad402380b30dea010401982e102b22ad404940b38326044c00540938966011e2a380e10a9500ce3468047017202d405985cf0b9a171c22282f10082024c0198629032a0e5c68f81110a62349458e4033808e02e405a80b30b9e001c22282d5021202ec178804103da0ef4134825303ce21540c9806300660f2c2118d3c877b29141c983e3065e0c4c104821100c600cc1e58b8483db0dec4eb8a44832b111416a8047017602cc2e780070b8e010400983e103da103c1e5834300c6065442a8d6d03810b5617880a502be2dea0f6cd250782110c2338430812702cc2e78047017202d42e6844505e20104049811107c2103c0f6848f072d07b622282f103da2dec0af823c83db0bc405280d108ad04460198193022629141f1840f08d622f2049c0b30b9e17340888092836b21540314093808e02cc2e38d250b9e173468f8a43072d011e1788047016e024c05280d10d1a06d40f68489091e29141ba845683db111405980470d1a06d42e785cd1a3e2c741bc853505a906d605981b38b9e1142049c0b30b9e173422282f101262dea088c165072d011e05985cf0b9a11141788041008e2b44049c1651631001e0708006808f02cc2e78d090b9a1114178804100f601e40a4815902962dec052809307fe0f9c1df81b5163a04440238a790a29044608881b30a2906d60a4814b0ace0e5c0d9c3450765024e0a484570b9e17340d980930796103c2478b188367052422b814b0b9e171c2e680130d1a0e5c247840f07d2159a059c445008202cc03d80b90d1e06cc00988a28367111417880b302b22dec05b80410292282414483b281671114178804107a22dec1de81650d1206cc52283e317260f7c23b81b5001e02cc34681c103de0e9435f8d2e836711141de82f1008209a432081ef032606dc0f680b507c212b40d943d1888a0bc402080a3014a034422f809307a2104c1ef83e1148a03141348af488bf004c0c9868f155e002c0da83e3113d0f4604983cb0686018c13783d088af0d0c3938062888b137c26d80d9088a1e9458c4445888a0bc406c84db09be0d14228839704ea2ae44228aa306fa0a5a228c5cd072d111626d84df1a610f461e881ef075e0a740e043d180fa01e413481ef052e0eba1dec2f100822dec20a841302be112c11ec34319ca018a0f6c1c100fa01e411e41b5806603140c981b503d90d3622986831a3d08f61f38011018908761bd83b683cb11b423c856c810312c405c8080830f00544ce41458c662702083ca41136d038600a80e10a56041c629814501c214ac08387390d721af432a864917ae07946934145820e03842958c5301c214ac083821d030e2a9c070852b047a320c0a24187820e0384295818711150876070852b020e061c33084bb0d79061e070852b0f3a1424553834d0d7a061c0f28009028a1b942c08ae71436178466b41e587a203820c3c18709e61ab20a2c00d1491041e0a2810703ca34b44e541e5828a01ec070852b0cc2079453786b908be367c23984770a4a11120a2c107069a03842958bd703ca051453741e59312041e070852b043a0ef408387690d71041e10e80e10a560ef4088845103ca352408344519952041a0f2c64f03ca1afa1dec34d01c214ac1de8a6f028a02021dec34d01c20ef46608c8312a9111652884d1151908761a683bd088a34b408380e10a5630f410e4445947603842958c3d0b010ef636d8107869a0384295810714de1ae40a28081145e11cc6cf876914a213dc26883830dd5041e4c58445069a03842958451077a315c006800b020d114622280e10a561af4284879d08a2196c00688710e363554565445181c214ac2848a2d0f391116070852b0d7a0f462848c50870b1d043c68df6869b0384295879d04ae1af20f0c37b076105ae6bc8a6e81c300541a681e101c20e5c0b58aa681c3078435b853f0a822cd422880e10c1a0d3c32484e50bcd0d360f0834d03c222e433986de83c3078429d86b90d7a095c0a280810ed234b400a83730dbd078600a81e1070907360ac81cc870b11144c441e1870a0f4423784570e1e0782237c3d10a7e15044578457870a1bdc37c40e18a8214fc0708cba87a30e1465b86f8870b0e1461e853f0a820f446604385802a1b7c22b8a3b1a5a0e1435e4457802a1b7c29f8541167e11465eb8cbd1b1d0e161c28a5317ae1b9c6c7410780122b2c5738009020e10ba224c4c5097a236a174c0b918e905160a4814505d22942040c0090101111e31d85a6887719040ba81c0863b) (ReplayFast.packedGroup 6 0x125a2e2c4db185d158e08b8547802a06f21f3c37506ee00221efc34307660ec40b1833d84e6018a0a1c33d0286003a19ecdb702860422176c15d0a8d04e658e85c509f9016e09c893d0caa1a2c4a283c70d3225342da868d120e1a8402d84c1102a22642b189510d9a1b2c6338943129624fc4a08c050a120d3c268894911a20cf404f86950fb62a043ca87110cae013c253425f89a217aa02dc05b120e1a344a78699129a1b5c4a588750d860bb41ef405b8d32253409c893d0c8e028434c894d027224f4260825f128a1a2c4a783290dba21d41f389210562016a1f3c94f0d32253441286c30846254212fc94707ce04e449e83c701421a644a684c11286097c27f8aab195d0f9e34c894d027224f41e383e711a209f42b88691127e13444a085090a4e2a1a1f3c0a110ca1d0c3ed811515160f9a321c643149d1b7634c894d0db624ea32ac699129a253c43a88250db61b0c49d82ed92a2320c17685358d761ae429a84ba85db193c1764139827224fa2acc6a90ca904e634c894d0ab2254409c86cd12851a760b284008273133409c869d129e30144a0469d8d3225342ac8ba68bd70b6c2f541398272156636e85590a622b8a2acc6dd11821a644a687dd0d3a156236ec699129a13343ee85590d6f150c34ec583097610ec35e469b8292030a34cc015128104e609c89508d2f060c5d7467d82ca0b6c1db467389761af232dc3790cb30b641d8465584ea12542e68a830d06183430d86230e361cd4329c21702c611e432e83b504ae0022323c5a9128d097e3238653129a250c490825f0caa373455b83790d76310c28a46558caa0de46e5465596a21954150869b0962151464a4655817e1d2447886dd1295097e12f86468ca72174323c943129e1a144a686cd12a2158e07089408273158c3428c66826704cc09c8d728c771d3c605460389a22ea22cec5a1104d0b8e0a382e2888f1a146f544458b561112082c59d0c0503fe2ce844680e703fc03940bd817a01ca051c0a300e502a6082807280230044054410980220422007c00f0211030e00780c2818b003c0624633932e266c362899c8c5f1b844ab46178dba265a309c163180d09661078258845b0ee411683b28acf1a1c68f4225896212dc26683d28277059426d8566812f1334556402586da31fc40183350b120ec41d9840908a208940318a8f00da025c03982150276185c012807084630a7c1238516824711541d983b1024608c4031422d849208b206ec0bb05ea03722f5c0bb01b9178e1b983b28bc326845e589aa80af0ee41d8813f00ad0e1e1c38008837f094c0df422984e608a432e42bd857a25c22a1c5431455175632986550011022e46c899312d6243c494808b11e5173e2af853e8b7f144438a42a581b20a9215ec915135a257447c8947057a21ea2ddc4eb0cfd0e36139838c8b5f1ec451a45a780f601e432f458198ae1604478838a8b03337c2a5c4fd0d79151e1be83b48a6f0d846b2401780f2005a211c8f10a2d0876136821c81270aa44738b9505960b1c465853711ea024c36686e30176240c47e8423156e160c671453f8a961e6a29bc8e7058e232c1658165172a0aa429b89030d861b2c48088fd0a7614fc004848d0a961e6c2a3856a8a970d1c5e245478a5223ca2a0c6ad073a375229fc16506ee114c2888493184a15aa29dc26d19f114de0b2824b86f2092c1db4517956e320c28b424b86f22adc64186bb0a6a092c004409391ea1b34371890311fa2adc1bc8b390c9e024c150452b82ca147626d856e8a330d1435645178a6a00221fcc3f91a2513f629a84fc8a2b11e4023427987660ee4124827889fb14dc00444f382960022275c64b0c9a002226fc6c912ad13661568261154a285a26bc98f0d8e2672269c5e908e617b2264c14d00110c4e16c8a8e8423084418944bb86fa0dec00444ab873e330a245c4c511bd11262248d9a890f235447084c312ed120e0a58ad089030dc4004447b80c6145c1378dd288df239415d893880ef0534596407582ba31241d9407380e601dc03a800888db328c1b883b488d7059426d82e088bf0bd426b869e88af15ac2b4849509c1114e38a83b288a3089413c444b8a621afa218c4db008210c201bc3e1006d11163de8a2300b110ee2a28543001110061788a6487170e2c004416b8a6205aa02cc2b90352072a006c36d054d00260048d8f08262f5c20086cd199d0026006843b1982002402c443b9982149c4554431892a173420a442386f20a92209c0151155100607088aa801712e4005800d00121002208c495081d10064048cc087ff01741048c8c816b02b4258403789aa010417580b9016a117c01b43fd9442371a1f3c2c705010f7e49d86db0d1a253a1e8c47708290ef626c85be869b03844948957132e26543248b3885ab22a407088c6851326340f6c0e112f9077659889d4837b26444cd85f7132906ce4bc83c7136906562498af0823324e44e081a90529044e1ed89ee81bf23244cd40dd97520a8c15085330a5e0a5a049c14b008d00ce3468032806b07741dc40338126136c26f8033006a10041fe839704ea34bc5348b3d016500d6049819501be0464089803500fa136c26f845101ba02cc32082890f81065608c8113006a01f404984db09be00cc1788041047a114406e848301661044534834c823300cc17880a502be))) (q (q (ReplayFast.packedGroup 6 0x128c37489cb02ca23fc20083551afa086c0b7854b10fa1554536832105fa043c0c2814d03b61a9427c8d630ad1076e302858a830b059447f840104a60bc413a829707261f3c00381db160a25f2087c4a311fe0bc405b817d0dd2272c13a828503d1039e350854b094634bc36180971ac60c84536855509461ba405b80970d861a842a58d2f03122a2c27982a90502026c38b82db126a2d3408783611afa15fc0f98165030a27140c489b31396182c2f480e709d50616536818509421a920c2c87d0bfa0612073c1c30062039c05c89888aff26cc0b289cb092a136c2e08c2f09f21a942f8868304e61f72279c4a30a9602dc04b86e90d86272c3508d2f038606244d98165151629b41908755126a0ab4140809b0fde1da424a8ccb09b617042bf8c2f0a3613ca3b4c1c30062358c07747558946152c05b80970dd21b0c4e586a11a5e070c0c489b302ca29b4190853b13122c140188ccb0b8215fc37ac5330011025e2a584a30d42347c25186a11a56128c19086c3012e238454588b4853b18f42ed409789461b0c470829d012e1a8413e82fd11fe1d5449a82af0de91d5616c87b68deb1b0c25188e115160c8456d458b803a280a04bc097053b1b0c2518285800e266204bc6c3091a02dc0be84a315160c84350827d05fa238404f88b50dbe0a0447f8935055209d40f881e90d0600fc3aa829d1332025c43b40b78a96128c545832104fe0a1404d87a30f82152c2518321151609fc142809b0f461a846978ce9016e23fc1568935100a26222bfc48d199614ac23c84f90dea19e205bc6a10a96128c6978ce902ca02dc1908a8b04fe0a1404d87690f460aa413a85c308021f3c2bf8009052e095c0f4858b0cf515fe0b287b5080102de2a584a306422a2c13f828501361da43d186a11a5e33a41548a8105fa02dc49a82ad055e23fc470827502ca0edc554857f0f6b05246b18cb08aff23840b28275076e002414b825711c221144bb89b3084e28d42bf859b134902de251854b06422a2c13f828501361da43d189b30d4234bc67482a914da2a043da88ff058623840b288050a761fbc05b8009091a1f7c3e8859b09f22ee435289c50be213ac60987dc8fdf039407484db00611f7e251854b15160c84142809b0d4234bc674827f0ed21e8c4d987b511fe0b0c4708805055212343e782730fa21f7661989988fa305942b5852912f91f3e0b2879d1ba11ed62a584a306422a2c13f828501361e8c3da87c1813e23823dbc27507ce0edc3aa815d03ba002401f8af88407080c00447b58946152c674876904ea0c84545827f050a026c3d186a11a5e0aa4540877102ca37441f3879d0b36173451a89768f471a846978ce904fa0b1c3618d2911ca20144c6479d891a2df43408b7f0e8e31523c5c27d058a024c158892b12461a74467477184ea19f23b4c54b09462d12374c54b09461a843308d1e8a97038425189990a961b5c37447558762341c090454b89461d7c3b4864f0ca2002407086db0a960df44ab454b8ed21d54328854a8edb21f441c89ee8ecb1d944cc47698eaa128c29a80e10ebe1d9636d89568ebf03844cc475581c2128c324c9990db2263a30bc617131d128e2518187002a1a1c38b8a6d06421a841c380df0d4a17c408b87550c921aec1aa8cab1af91d566918601132d128e00a84a30d0e2642251c9930d921abc19086c512fa255c4cb84a311e6202c26784d689472a2c54081890b46128c142473f858a0ac4163888d112a222413a83790cf9187e00a88a88aab22a42aa8015117d155636182d48a3709b40b28dd1076e1d1c669427180c2017428d4199851a065e3478198816b1a1c070868b1a3e1cfc619855501c2274c0cb868b13aa02d430f827110522df434182d907ce15841db473f8d16159e0708d2e8aab1a2c0708d2f01c21a2c28585550c56347a2aac0e11866065c34589d5016a15544a8868f123e0c8439f8d1f04e62df41f385668e7f038467445679206274c4ea8ce91a3e09cc33e868311ca364424a84c5151625ec3ed8af68aab038461981970d1602d44ea8b4519d209cc1b68331182d02d60708197016a33ba0cbc0e1030e001a08cc4c511c902d635080e10ace038434389d30d42270439f87551a5e30cc139861f16fa1a0c24a85550aba25ec26085a90d2a02d448181970b1e2a64257898c816b1f644ff8119016a26323aac0e1002a33a239fc68b0d1e038434389d319ba247c39c875504ea0aa40038d29058e239423f873f14b609d461982ef14262df440d475581c21d26343868b1a3d1cfe070868713a61a2c39e8c330c3e347a39ec6931a5d1ce60c38903058a274a39ac9390572240a385c10314311be61f38bbc846708cc09280628def19342f482031a1d1bd62f886a48ddb057423646e981c2265a0a2c145139d1b7e19080528007133c00188c88dbb167c4e046358c6a28021e8c2571b2d0e1e357889305110d4e0ae80088327027c46c415b967e0d4c27e864f01d70e1c35e403787a2197a005c3e107c6010425c803701d603b4051815b03262abc00546558a66201a323c4fd0a49125e1de819e83bb09d40dec4951785045e3508497022e1b0c0ee80e1037917ae2d1818904fe1d443a58a2113fe2c443588a168827160c2a1883b08250d4e59f84fd0d7106760ce83528a8f19ec5be865e892f1a842a3444d889a) (ReplayFast.packedGroup 6 0x6fc0bd824f087634ba0cdc3cb081e110c1e04197805e0184019819702ee05d4125868d03da1cf40cd843a852b1a4c1cb419b8d26066c1cb425382b202e4074424b83da1a3426a869304a612bc17483e300121c3c1cb402f83da00bc12982e7049610ec1bd829502be018c13283b0852b10ec1bd82e70765092e26a803305ce12bc17483f509620f8c004868f0e1e0dec1ea849b082e03541d7826518f21b02017c1ed09aa00cc349824b02b2094c16a84af052a0f8c01742d582be018c173843b04ca078214ac68f0ba5034614680d10965092e0f684d505ce092c1f1840301da03bc05c80a50012018c13283b884971a340f684d505ce1a4c6978397095e087421d40a38d1a1a4c2b3401981460064074410981c20b9c19789f706e60a5420483b102b209cc084800f01460662122c24508a107b60f6824a852b0cbc2f1424b8496094e3498d30849725f4349824b19961a3468f424b85ce1a4c294852d0012092c3468d4e8497136c0b284950a3630ba118c16505ce15a4129852b0a5e123c0048343143d08a629885688437125458e851b039f14bc37a418f82ca1712017c70f001100ae439802b002a219a015c87d005622140708866805b130434a402b839e092c429802b108e0aec114802d005e167c2ca87bf0eae0a52015c21b0496214c0c7802d005608c43ae8c4510ae0a5415482b1056a0ae4427885b10960cbc5304295805600b414a424b85aa218c125821b0a5e180a16ac21b10c6092c268865500121b2c367887910b60f9c136867c84a714cc447424b908e092c42582cf098a16ac016802f04a61a52125c8470496213c016802f0d961b0c36686cf10f22204435885b0112217c2d4886504a71f84510859484971b0c3468880846328846c3422990de1b0c345888084371b34435418f831e1b0c44041cf8d9621e20c7c59f0d1621ba0c2c4c112d105be30686850d1a246c0c7816f0d5a073c2f385ed09d602cc1b581850e1608a443b87051579073e059860d0d0a1a3448d818f02de1ab41b5850f0b0a1bdc0c284e504e6002455d870b157a21da0c7c6850c1a05bc35680b3000e14341b5850907190616342800717aa0daa0b7c715016614341a741678b9a284a059c68513310126024861f117d012e12a80b280930b5402488a1009622c4361835080971304025404980920b52087c5cd092a2cf427e8a8303ba09d4327800902ba0bb43a3856a810709d404140498092223436686cf0d861b2c456889d118622ec044c55903b9021e310871481070bc442240698a5e22f2025c04b010602241e385b502ce1a52026c5b50d29012e026889d00961002026c04b115a013437188ba809b012c4568049111a09d40268891058e0ac444488950d9a231c55b83790b061aec0e6843b0a29013602588ad0d1a1b64461404b85520124446804b112a0ac415d82b51122222444e8165009a09d434e809706860d1446180670d86231a033c493043a0df427e80090ad611546a6404d91761b5c10d404b8552013444482c7059a224444e806711760124446804b118e0de408782310cb5019e211868d030901962e18a92809b0aa40268891058222740b28049111a019445d82750d3a374439f83e7118e123436188c30e2a188429f85410ad50136129889d02ca013445d80658d96092c463404d84a62274024888d0f4a108c1a281848093187c45f8049058a224416a868d02dd012616a861f117e01240b7404b8d9622ea024c18f0c3e22fc13e806500ce012c0348049009a20bc2d581c30d16073c04381890e761c045408a8b0fc215f434a84a50505100637388ac879f027c2618ac486a31a2c46142858b6e1a52129c6db04371a3446141db8812050a0c7c68d11210616463816f8d86230a087c3450dae230a073c6dd136d02de5fe81a50b2a11941ee40b582ba15842dd409785ce3742038c4bd135501561378062803b2a2c2a58055012e1ce45df80e715160c842a58055012e128c4e989030a9e26dc13e86a11a5e1ba44e780b702fa29b44ce8007003a01c428086a480e310cc05a85f10bfa163c4e488eb0a0a01c400483cf0a5a332c6c8401d816e0074545854b094601544e9809712062ec42aa87f502fe221450540e78946152c67440978a96128c073809719d1039e2a584a31a41025e2a586e900aa273c13a84a313a609f4073854b00aa2a2c190828102de152c3748055139e025c4db85c3064202dc0be8a8b0502026c13a816505e21a743e781e9052e052407484d10511025e2a58055064202dc0be84a313a61ba44e78a8b050206144bd809b04ea16d404b810f11ca0594178869d0f9e07a41aa829707ce06840a4893901d20a4425c87a8821f1554251854b016e015437489cf03062a2c1908281012e05f44e9818512f616d413a801d018e132c01f869503e207ac3ec82d9034227fc49c8295052202bc1ae810e830b09d42e6864102df027c472410f834222142da86950fc228844e081130b29039e15482c71a5223943b883e70f9e025e003899c80ab152c2518ce9016e0074374854b09461c5c35080970d86272c697816501ce23fc20083551afa05bc10d8055031e1cdc43e8a0a80ab128c37489cb02ca23fc20082f104ea374405b817d0d4209f417e810f02160d444cc8237000e1f3c0f4867b1ac60f9c1e88cb100aa2732087c0b70e2e)) (q (ReplayFast.packedGroup 6 0x59400189990d86208428b899c881b000c324440381d62672047c08f00310e2635e8a2b071110060018999098213144b5801911b10ef6345899a870f264407089b686d70dd41da434d802a24d419dc6d7126d0cae3af86d4836b12342498de706861e9409f8163052e06d2193c8d9058e064c24a896b09260b5c66b84f906560c9c3ed432b90ca264a193c96b0f2a088c17ac68b13210b5e26085f10c3626442da8b4b0d2908a6268816504510ab60b282d7065e0db41d9425b86f60df4004839d0e8e35320edc1dd0d3a13820cec2f1170105061698493091a0f9c1ef4007823a18c43578685173a050415681db04b60bd40b2800705ba1e6c29f82f3190209cc15482db06760ed443483550339096e3428b9d0d5e1c54288825a82831abc08e832706561c54356861b028217c46408685173a1a3462f8b26865704743428b9d0d5e1b342f08165000e3062193c11d0d0a2e7431886af04ea0bc40d887150c4219fc249825a85eb1a145ce86af04b50bce24a8b01185d06763ec89ff132618f450b8930800f047431880070f361574421400789a204743428631033a1884533800712f9067635784db067612e408e8685173a1c5466b85f10c3605040ce868d164e0b7464082c503122bb434a42dd84ea374a156c11d0d0a2e74357871b0a26096e36685e083b7001c193836a839b245c04f88dc832b086c3c6406180c206520e4c009091a14bc60641c1878e16e42bc40eb967e150c21d80ea802b0054001419f85261c1c065411184361d02039c073061d037e23a82a3029a0a5a06ec11b02850286050828a818f1af435c864f097502ce1be81cc81170704195864d0bd100164cc89570d9e16044ce400380061a144cd4003800a000c1c38616800b000c1c3898f0d0a266c3178003082625f2001c1870d2602cc4cd84df0bde264c04586990d26037c059899b0642000c47986871322265c063898f030e096c49482dd000a25ac58582c311b2137406e897c81bf198406f408b830e11444cd84df08a218cc0e483331946031c4c783170d12243c0cf8187000623cc343899103b6022c1d38111102e264c12d826d03760acc494425b855a17aa088c66d0d3e133c4be408b8c1e124c088800311e61a1c4c8890f031219fc34184eb0b92057459183b705ea022a0edcca30c1e0dc41b7839d09d60a520e4c689121e000c47986871322076c494825b0be207241aa84008393061c228899b09be037c063898f033e096c3c181630391096e0c384511336137c0cf825b05e60dbc5b4425b830e11444cd84df018e263c06f819f09d60dc40ae81c993260ed412d81c885e7037c0c384511336137c063898f052a096c4c981c98d12243c00188f303b624a415681110d0e26440c481a903922ebc39d42958cfe123424986ed0011076e228899b030e137c16e8a8f06da076c66c40df88a2037a0cfc5ef08a226544cd818709be1a1c4c884511336000c47981110f421eac51b818713261ef43f6892903420b741594111800623cc34389910b46264a06fc99b0222061a063c19f030d000e34280c701be0e1c0c3899b0d8a265c4be80031016137a09ec68d1335031e06388d9027a1a144cd829512ae185c2e5845f12f90a5609e840d131d067e3428294827b1a1406388d9027a067a063c0c70bdd067e1c38632818f09f406386870d0a266c22a834d062e0c8434c82f3070e0ef40cf863285e70bcc201837307662d64187446586e213aa1a6c6851336115404f827d0d0e264423282af12520d343f88797044625f455f896a869b0e54343834d13211196342899b08aa0bcc04f868713220a044be87530e06088c5aa896a869b1a942fb8601132e0d3424b84d688ab255c3648187070e1b844c744518d2602ca206c6850dc2266a204cab71251100e26b899a880313644c943f58c16170c2f384670cf10f2e03e8079008d0f0615b8a16875f1884356438d80f601e41e9801303810e2e0a68b4687130e241c5435188c22a4219cc33903fd0d3e4e28917056224c2174c3790d7d0b562ff85fd01b50a6e5ca88ff0fee24d214ac6c713350a2e0f680da84f32c342c9404980921db2089c0490f9900ae0158049022507d6024802b03e9013e024804e84e30124015829a849f01240158722849701240158a04804700ac0248022804f00ac0248026846300ac377421d805601245f440018056000210dc02b0de507b60158a0a83c300ac02489ec837f00ac024871c833701240158718832f00ac02486fa80d700ac024806a82f7012437840db80921fd206ac0490ee9034e02489f081a32ee44da81b30af9028e151869b053d00be2e6840c80330b9c0f6801900661a34349802f01c2347a017c1ed00321a4c017403382ca135410d8c2e805f1a340b284d500660b9c11882710436347c13c8a43091e0d0a00cc019068607b434680a309aa0b9c349828b04a60a5401780ef01a20e7c0048cdf1a5d00be26a849101a20024017826d01aa12cc258840316761522068c693118234ba017c69300120874697401981461a340f684d505ce1a4c0cb828d00320f8c01780db01a612c414a80d10a8a34ba068c009043a1522017c693072e00bc25880ed02b21524004826d03c100be34980b9095a00243878d2e80330b9c0cb828d005e07b434684d500661a4c06884af0966034c0cd80190766) (ReplayFast.packedGroup 6 0x19c043890e80cf000c4cc803d12ae0ad4147899700ce208c36d86cf133626740ad894101ea03fc26284c112fa23644b58a6f02d61c3455940ff9326000c4cc8caf05e903d61ab83190fb61f64545871713fe0c943d68b4310260c0409880f504361cba033c06712f9021e001803d010d019e01e895700062664298806681bb037418a40878d1a1d944cd40678d9e267201ec0031332019c4cb8249007a14c44be403d827a243c00189990326267401e82b1081100f60438193133a019c0018999132e1b5c4cd8c6f0baa26543458991027a243c55b89291326169431883950a9a00f43dc8a2115021f846c286fc807b17cc00189990b4a03fc2c88b11020a1f1c1a8803c820b0f6400189990fc21a5425c84af12f900f62f985a50f621f4c3e381050dfa2a443b584370f1e1e24399879104ba198c1f6803c83270ba4033c08700ce04e4200899a8273199c33486210e361c54289865280cf000c4cc806712d607744798be1073613e4033896b03ba04f448783a10fb61e54545819305ae266c001899900ce25ac24a84db02720bb20c9c003133223cc162849511b2010c0c984c5094e25f41e18b13099a105c0c485c113210e8616b899b0006266409e890f00ce25ac0ee88f3058a12543618695133a12e409c84c511b10e6e0018999027a243c033896b03ba23cc16284950a5623641cd83a1098a1a521d0c2d7133604f448787db003a25044be82d71336000c1d089988737019c4b581dd08a10b5e0018999027a243c033896b03ba23cc162849505ae1ab4295831711b2131445a8a8b0fb60a1417a42d78006266409e890f00ce25ac0ee88f3058a1254043879b068e09cc341859b0b82264416b8695098a23644be81651996104c1da42d7827a243c0c4800313320b146424067827a243c0018999077a26442da84011336115403388f3031228d4514886880cf0ef4200899b08aa26444c98003133204f448782d70d5a0c5c033869d11b221943ed8a8b03260a02033c3bd0802266c4c8899305ae1ab419a8cd704ea021c12b845f08a6112c1cd8067029a0e4a16bc13d121e000c4cc84f905ae23641e3874288a7021c1de8401133611544c8813d121e05741cf84eb0d5a114c4ca445f877a10044cd84551322021c09e890f07ce192c23c899508a61ab41cf844a88ab04f4487800313320ac416282c7125223cc46c877102ca0b5c1f385410895114e00189990b6a208c27c879b043213041e386950fb62a043ca86970e22092a225cb7319ad0ef620083bc80cb09d4032441384ae073a201c80101a51006043800313321b0c4ce897d0a62193c33943a18d86100a193c4950b8219e2043c0871336000c4cc86c30741021e17a8087064e265c1be8413089610042ad86750769112e2098327132e021c0018999027a243c58086ad0be21c6c0b183b3076a15bc1548275097223cc14285b703122bb2209c327132e000c4cc813d121e0c5c38a85110926188433c867f0b3609d41d588f30ade0b140c484b90fad0df61be87150a22124c310856b075619fa1bec37d08021c6c33a8b6a8803124c5338cd70cee2e321becb010d5a085c38d40558e2a114c1d8816300a90926365899c810f000c4cc813d121e092420982b1058a0b1c4cd892911e623641bc83e7133a021c22a42d78a261e6c288834708f5021e13a848d0cfe021c16e42498006266429a899d06fa14d44ce824906aa000c4cc82d7064e265c33f86811602183438d859b132a058c10b856f0a3e12e434a87d914ae35944c943278a6a117c4ce42d78a6a26741aa8003133210041f3892905ae1c54249845485af117c4cb813d121e000c4cc849512d60b5c2608a670b361a543ec89ff1326285c47982dd064d10361b784808803000c4cc848d08a9092629a899d0492000c4cc82e90cee19d4533837c8493092417483a18a6a2672174c45f132d09261d2839d0492000c4cc827511e60ba427e899d074226441be8b010c361ab21d0c003133204f448781890b6e1b0c4cd8b010d5a15bc2f884b915da0a121bec6c313350ba613a88f3074a0e840018999027a243c2b6856b0b9e266c17482ed8d862672174c35505d20dcc4948941003a1d6450b8992827b264c23389970006266409e86c3133a108c494840d06fa18c4328864f09fa12ec004815d154623cc2d58b1114421f8434a84b90ada124c337834305d90df623389970006266409e86c3133a108c494840d08960df41bd849709fa128424d87570fca100413a83a511e615b42d58c7a8803000c4cc813d0d86267423389970846103423a84010d29128623389970006266409e86c3133a112c1be8497084624a40d488f304ea043c347867f12d626442f884a10eb22a0457044a188ce265c0018999027a1b0c4ce8423125212ec22c837b09fa0df424b8355081a208c149897d181a236405780d28897000c4cc813d0d862674225897c89370d541484497891a124c00483430e1e0dec1368db2892309d417283b088eb166c2338997000626643408b6d169e0d0c4b580970b7a00fc0da88f288cf000c4cc86d70279117e00186cb133111563658996881b103420982a90006266436b86c30eca265c4ce842312520aec15c88d911e6059434e82750f4a019c1a1445191e6000c5f089988827243c206800313320b1c46c82b112520b1447982c112ae)))) (q (q (q (ReplayFast.packedGroup 6 0x9cc00480a907620ed41f2816901ae12da0b9c1950be215c42b18057010e13bc0b9823506560cd45e88c1d10060db427084d916b2300a0b9c0f500ce00540a18057010e09342b884ef0ac617ec16b85f1051e05cc29086b50ff61fe43ad87bb0f86078413c82910b36168c17181a70d1a0aaa0f0c067002a050c043824d056a06a40d682e304361d040fe85df08c227ac2cd832b034f09d40c8854682e7065404385fb05ae0ad40b985230d6a1fe43e181a7035a086c1c241a785ae148c35a87fb0f761d6c13c829914f6168405680af07b206ec0a384d5096505ce14781950be20ad406981730f7e28843ab87fd05320a4435a80ad05520cac346851f066a2f4414d84e109b22ac403184b7081a11a423b884282e717e453d87ed0b4215cc1ee87790efa1c941188197083a07dc2ef87130f91054e542823480af15c412680f509de158c2fd85f90be2015c346816b032a0b5c03385210a46147c12682b5002a054c3b387c50d661484291851f02e607e40fd81a5846207820b9c3050bbe03c420c845082a7093403380150656050c3a787bb02a608ec0d382e304ea151c2cd85cd0c6e16440dd823507b213c40bb84ae82a70ad40f0804902f6060c5e740f389ae10b40044057849a15c42b184ef01ea019c0a1801500ae1a3411a85370ff21c5c3fd87bb0e9e0d843ff85fb0bf20ad40b58a8505c6054c0f6801b01b60c7c5e78b4d00a60bfc2b980f3028e07e413c8591034200ac0dd808309e5054e0fd8183035a1c4a02bc5710ac6093407a806709de00540a1868d02d60cac1ca828f056a0b5c2fd85f9032a015c00d823103da1d843bc80db09fe054c17184470d6a1fec3cb874f179e2efc2bb82d1097e129a0a9c4ff032a168c0c48bcf0ea21d2c3a987b11442295c3d38bdd146a164c2c886b5093a06841ee835508b633842a88153028d015e0fd818300ae0b8c2d181a517fa1c4c3df405783f609d422386b50ff61fe40b987170f8606842ef841900ad111e16c827506aa111c1db805f192e0a8405f816880af0b6418282ff01e20c5c00182a300ad13ce0b582ab050113c62d081950b26068415144ef849a08b42f98130887709342fa822c87130e24478843a89db18fc52744e986161a7414d438f85360dec13482a918ba0c2a074c2f107720494074430780d20022165c90908aa0aac16582c711a611244aa416189460024246856b02c21c6c35684e305420c1c1c744e7839e180a05bc5a3016d0fd632583f481830174060400389ea000a272c4ed0005138e2788002815302a400144e18a1e000a26fc4e9000503e607c800289bb139c00140fd81fa000a081c10300051086210800289b3143400144d78a7a000a267c52d0005130e29480028957149c00144a58a16000a251c509000512862838002885710ac001442d8a72000a20fc41f00051096216800285d7109400140d18ae20342005c2eb0015126e6d8822c892f017c30940a187f21d3200dc01b0141122e160878a890f0dd460f448185a6161a091c747024508f6172823c80d31334034447b8dba019a23ac48b04590c7618e819487f70fec0434137826e06ea233cbd30261117e694806688af337403343f9971e019a1ddc3bb07f104fe09f84aa8127024c171445581ea0e0a229c4ef0005114627b80028893180c0e781b7054510de48486db123a082c1608964884f12dc2348abd07a50a8e05d82df0545005600a8b9c882700543af432b802a0caa0edc01503b50d3e00a834e85570054155429b802a0a6a188c0150621012600a8048881300546b14405802a1b4a099c0150265100600a845687db005424343cb802a11221dec015084d0e8600a8d9c873700543ea41d1802a07421cbc0151a4d0e0e00a86d486a300545c14313802a347a184c0151ab10c0600a8d2e85f700546b942f9802a27ca120c01504810bd600a8d2a85db005441642e9802a0bea171c01511fd0b5e00a89a6856b005441c425d802a258a126c0151389092600a82f8846b005449a422d802a272a113c0150d21082e00a89d0837700544bb4195802a26220c9c01513b5061e00a84e082ef0054271416b802a246a0a3c01511c1050e00a89bc827b00542e84131802a26ca075c0150bad038600a89dc81bb0f0c64d40c7802a08d44de40a78db6256a007c015001e30a41c180dd054e09345af80a702b604c40dd40a7802a003c614838301ba0a9c5af824d042a031c5b780e10809003e1c180dd054e003c0bc824d0612029a007c01501d6037400780e18626349a007c0eb07060c5406e82a701c20b8c0078dbd07063252075c0dd027a03ac0ad8383054e050c0dd8255079632ca0a1c383062a038400781470a4904f600a815b02630c4c69940dd8706038409880dd061904c6098838301c204f41288b20827b029c10a805d028504c61c180e1027a082c098413d9a16003a098c6470a4a052c21d85151641003e186800f0629041600a839681ff194400440f581c2000a063c177044d00d601a822c810f1a644a64067830e274a01ec3e3001100160ca841c8007000c4cc8005131e019c4be803d000a263c00189990d9a021c4ce843b018d021e002898f0006266436686e3133a160c4cb40678dce255a01ec005131e000c4cc86e3132d003e08d800e800b000c4cc803d12ae1b94001803d132e019c002892880cf) (ReplayFast.packedGroup 6 0xdd41f383a50a8e12342cd85c30b8215941f681870296327201bc571193a05940a3816302a21ab4105801d0e5205e42b281db05c60f3c01b81ba83b704fc0ed417982ca051c0b18151092a124c0dd8063079e09cc32c82e28253015c2518563019a055402b80910be204a40ca842302f2068c34185470ac20daa0bcc06702f2068e139812a82f3170c17181bb00622c140a3803b07da166c0a1824d03ee027c161814b010e0db41da81510abe033c1fe872a82970b8c161809f037600ec105801d06421ca40d1412b8942129403141298ac6055402b80910be200de0ca85c1092a1a0c13681dd1996010c1938423099a00da066c15500ae02442f88195025616fc2b180cd092a17042668683075615b2066c129027e0b8c2118067002a050c2df820b062e06ec01885ad160a051c1f6803b02960cc41a0808702d600740bc82c30e521fe41b280cd0d69052e09484a100c504fe30182d90b860774032803f03be018a095c1fd032a055402b80910be2108c09f812b0c060b6413a81dd007e2be42a3413f86ea0e742a3412b83fa02440ca80570be204ac33c867b091a09b41d3843f001104ae2f88057012206540958571193a0b8c2118067002a050c0fe83170b4e04fc13682550cfa1a0c549814b028e125466b8087013e0b0c0dd820b050216b400e874b02f21fe43b18133047d04fe0ca81550122015c2f8800917be003c09f41fd825615c40ca831700ae02442cd85c30b820b8c01881bb160a051c00783ed0076021c64e809f058622d43a9872d03470f3c065812d02f30b8c45a87510f8e2884126814303761adc2768cff00ce00540cb413f891a085c2b5813f07520eac150867f159211cc229412b812206540aa80570be2158c1a287150896124c0ae8165027e0ea41d5856506fa1a0c26680eb007e01b464c81e70256206a0aac05709560652061c48d042d003e02b80910be20db4007829319b20c3407e80c300c609cc1008295001211e409540c386da003c18682930926068c00484c30147107c272400f97a2003c1b68ca30926028c18a81030186154c255814b09ca055420f80088187124c15082a7074e0ea40aa80c30ad5055613682550cfd052e651849306da0acc15383a9183212a42b540c3892619fc6ea865e8147328c249833106da068c10a815502f2028c15383a90186052c2b541a384da094433f4155866208540e781790ad60ea4159409182aa1a3c048419b8942129419e81a2825711cc27240918122015c09581550d16082c21d80f500ce005411a85f103fa066c25084a51946018c13981a30b36170c0a182e303520a6451241a396fa1a0c2068b8c833708d40b580f500ce024402b812b02aa1a2c1058015049a17fc21d82fd056a068c1aa819b060a051c029875114421f1c0a181950956138c08886eb153629ea0c9c5c303250ca608184cf09c50c160b28249060a002426782930ad6124c651430582ca09b43f482d588123062124c48d098615aa0cdc0f500ce08d40d1836906ce0d540b5809100ae04ac0aa868b041610ec12682b50be20c5c19482d503361164124816514e20024149c103061d09261498009060a057412483b2852703d413683b1047609220d1c5f100ae04ac04881550d16082c21d81fd046a05ac07a8067002a093435181a283fb05ac11a829b055e170c13a814716fa103434e41a38d16082c2ff81a300a6051c0b281d1881206540d5c4ab0ad1068e07a806705fa0ad43a8874b0f8e295c4ff86b50522147c088c4e50832177c0fe817102210556048812b00ae17c42b184a317a1024612680f5025608d402b85f104ba07441c2816b05560f942b1813109de128c2f985f90bf61ab418b8c6909260244192874b13fe0a4c0568195095612c4271856b08122e62048c2b501b605ec3a281ed01ea019c0c180910e962a2c4ff87730522068c0d5819502aa12ac620839887cb03d40338c9f0d9209721c2c0f50d1a0bb2195c495147d0c162e1827502ba2a4c236412b81ea04aa17bc34309263032095c057046a019c182820b0ac60bfc17b85f1070a0654255812b08a2138c25084a500c60d5c13984b7095e2aec268855d08e21104609412b832a12ac11a832b00be058c252856909ca13441ab812a8657021c1b0832b03ed0e1604383610709064e0c982e2877f0abc0a34385832a12ac2b8820b010e1a3c64e8d07003a1d6408d8129065611441ab835b895e12dc26880ad028e0abc1494357877e2fe2195c08701e22b2455084b10ece13443a786df028d046e25584e509c6046c5648a8916490c1617b80570be2128c3568cd70692065425584e509c6108420f8ac904490bfe277843b193d0bde17b80f505d90bde043825d05ee05ac18c82ab046a0d5c02b824d0d42128c65085f90bf60b4417f818303f6292c04842d182d60a043a58763032a0bec25582d085ff006c0b542f78d1e1a342b142d181e2138a14cc355076a0ec40b2824880af015c147c0f500cd09e607984e28477170c2a3867b04ae09441864197832e01243c782f680af015c098868b05e9078627081e083ef1a3c0b541938b36064a055c36d061a0acc2c483b116be02aa0f0c4d900c5064e3de814282e712e45d4819280af15c42b18057010e13bc2f8819502e60d5419580458d1a0cd45e88c7f061e138426c804502061374031835b0bca)) (q (ReplayFast.packedGroup 6 0x3bc11682d70da20a3a09ec0ed0b7e14ac2478714827708241c8840d09be099a094c523005500d607780f5025203fc155813b0e2a0d1c17c8035090a06540b284d10956324a01ac165081200d209dc0f5025201d407f829b055603b417c412981ea0c4a015c6390b2616440d7802a8247134404040558856030402a40e981d2179a076cdd30d5a09bc3cd40998bce0264074c2eb00c502060e780808097012c0b340c589461ab2059c6cd122101d600880b300e9020e203891e80eb03d4155829b01fe020c090830105560a6c07f8083055201d420482751ba21d1c076869d02ca30642b4856f00c60534246867101d20a5c0f48c9909560312090c275029d03fe008830b077e05aa041c0ef01060aac14d807501ea0c7417c816509a20414184861901fd020e07a829b008203bc03a82ab05520be426d8105061201460b2824300a206743538ad504d2073c041410582ca18a4076862d089e00d207fc79b006a125c227806281df02cc0084075802201d4059c2b1158d01d603a861b02d60aac14d8011055e051c315815f01de117c17a82dd0e8e074203ac0ef062600440b582af028e02cc14d82ab0552189c312834901fe04142898dd304d2002403a814908d61262082c0ef05f103fe155801102d60abc0a3862702be0d2415483b2817302e426a82e081df1a2c15580b307360a6c15480ef04ea187409040ef855602cc1cd801102d60abc0a3829b055204140b283b7024609a400484fd111e15ac2278498816703d405940ed84de08dc6e940b38e92004414d82ab055209d42e1861b016603b4077816b05ae0abc3e7814681df0a6c155827500220aa418582b10f9e2442076c45f0a9a0bd2059cac70562104a008c2ab05360aa411a830b002203bc49982750b8604a449c80b301fe186c30e812106f6002407687cf125503fe13a8a1316fa03fa094c23502761abc14d80ef12660aac13a8235120a0c2c15481291256122c0b281371ba104a6366823481df0044345834c80ab04ac01cc42b09861392008c235007201541558129126e08d401c830300220c2c14d8dd304de1e6c0774129846a00e418186a1069900e601c823506160aa400882ab053609d46e886cd1255049e17584e4802308d4482830b0556004449981271256122c0b2812908be04dc09dc6c3126d04de38a8349066a1c6c2df84931552334c264844a82530c2c1558165071e13f425d848d04b615aa093c2350d9a00e607a8938802300e40088661027900e611a803906060cec11a82ab01de16fc33240ef863a08d4371892b046a0c2c15582290d96117a01cc467125e004409b82350b6a0c2c155829b055209d407781510e2a0d1c23e849316da2c0c49586310072131c1e383f70f021dfc5408a37146a1c7c2c940ef85360aac13a8235120a0c2c49b80ed1256122c0b2879d09761b0c22f40ed926e1b6411a408381da120c2b44011846a0c2c008892b01de1b3422f404b8106173413a804a81df08d4185829b00820aac15480ef04ea173404180b3157207c440d8b6d052e05d450981210c36047a077c2350616004402ac1291255004614d82ab046a03bc15481550022123c02a833b060503be185815500220a6c15584db0552049c077845e824f0c2c155838f09fa2c72077c4db02ca0edc1378a07006b1e6c2b7401189b60aa414d8041055605940778ab502922b440ab8127081e004429781cf052e09a467e8034824f0a6c15582a9091e12240048269052e00d60f781e7046600d2008c4db008204ec20a840f024e171c00883e882af0a6c02084db05520aac0b28ab502922b441f184ad00120a5c1348c9103dd0556185829b055613a466584310716020a0a8c275106e053e310871b0e2a06720a5c0fd000504a656386e30471049613e82c50125038e206830e806f00dc17f40cd82ca0902048c2c90586097428c816a80f30f641ed84af099a06ea01bc00f006e1a2c06682ec80af180c32a8cc30ad100de01b800f0122015c2f885630d5a01e4261848d00fa01ec2c0856b0aca330c06c80e302c101e62b1868d0be2015c0078563006e1ab403c80910b02197c09284950cfe19e411785cd04ed049604880570ac6160403c865f0012019c2f880370d5a003c12e83bd029e04a40928493169219e41c081e303ae0a7a092c22f062e31a4031815102aa055c092814703a6075461a41298be2015c0078563006e1ab4048858100f2197c033831704ba19fc2498c6902a2051c273819480f3024402b85630be200dc35681310286003c06b83bd029e1a3413581b70be2035c03c858100ce1ab418b825d02d6052c0aa8c69067e0e8424981d902520a7c16f8c2b095206520aac151028e0a8c0ca415182d6021c1ac809f057e0b420a5c1b70376052c18b867b04ae065464b8147007e302c0f5875102fa16ba0a7c1310286097417180eb00c231a41a58087183605aa06bc49519a6053c0de867f04aa035a0a7c49519a609ac12380d7892a1a34153829f05d2035c28e414b8b46168417181bb04d606f2094c56b0aca330c07182a4806f015c007825d01ea128c01b8066819b02442c08056806f1b24105400f82aa015c04880cd0252003c2b58493091a0f9c1da83b304e609b416d80630012100405f80f9029d003e06685f100ae04a435685630ae205540488165028e003c043803706f2) (ReplayFast.packedGroup 6 0x3e44db891f0222097c08e88e50d2a027c3ed8a811516128c0e380250d5a25442f88153977e09c2088c0ef028a047a07cc111023e03bc0a286cb02a50096005833506da009463f86ad05b2091407c4153801603843468919037a1a543ed84a3175e03ac09381890012121c47e41458016128c0aa84ab024e138c175842518120456375822481df047c005811501de273c4db89c913820514346891f023a20743ed87c302c2280208ec739058e054c47240ef81de044636589b081df1b2c08a811f001620d44e180e1023a26ec3468919037a20743ed87e115022a2c3e186971442128c25587110cae07b4077801b00ae2fbc08841bd858e049446f815382ca20842734115823e054c4e789b7139217cc4e0868d002220740ba87da809f045402741538d960474070811f106a26c44dd89c30d1a004448c881d0fb61f845d78a8115161f0c34b8a2103161c440f680ef0036036c25184ab02220c7c24d4127894600e208fc98d02371b2c4c340f996d6090a075c0eb001503de005833506e21ab418780f7048503ae267804d09c6335c07c8242801703d40054047826a011a005c00b0705035e02684e309c2018a05bc4bd1255018625e89a280471f8451087db1502036c011877703da28d405b40578e22046a026c4d9024d004e1ff80e909c20cfc07e84e303fe03ca005c405009a002c030860d00260654251805702aa12ac35684cd17da08ac27140618016019c12e804d0026021c1268015006e1a340b58319032a055425584190c06176c0a3863b0f89004e00584050946013434581bf030e03ac0e886ad092601840ca84ab037a330c2b5400b809a1014005860d0026035c25c80571319035e009868b136e11ec346891f08ae259c02686950fb62a2c06b89510632218447489030892263206bc40502a6002a009c40500161834026801309721b3c4aa8057894612ac02b86ac80271014026800b0d161a340a986cf1032256c4ae893b12120b2c2cf881d0fb62ebc540879515161a5c0c58189177e07b406d88ed0946255421e84490956298c4a9400b8d16004c4b3804d080a26dc4e0811f097213044c6897b01ae25443468457123e0c640e987db0016240c24e8c1a83a72a2c24f411f802627244db89c1023e1a344a8859f1082115c48f881d02671f6c5408a8b0d2e1c4432b8bbf0515047e00989b71382167c4e4868d08ae247c40e87db15021e5454587110cae1014346891f08ae26dc4b38841009a153435081bf12f6041c51a818304960c9402740138d16004a06bc655092a01a4004837f023e15bc06b871b0d522d5a08fc79b0d56081208dc65701b504062f8871b0af615e4085802680270134202868d09462124255815509c6298c301841917da04041f6803f173212dc124856b017e0024249842f002603ac08d86ad0be2047c33886750266283c15e86950fb61f0c367829d12bd03ae25181871be901860758060837f128c0c386ad18d2124c0e881d30986035c004418783a2128c38d86a901fa07fc0c384e2809b06fc20281d50329002e20289b7009a20744bd84b9098a12542e688e5086201041f0800b082e0f541f481d6809b130402641d796920eba0dfc405037e075625184ab02aa138c5318bed035e12dc26886ea82a7183425181531be9074e2b2856b1746138a0e8c4a3065106fe4248288837b325c1bf84e6835f12ac2574187898600220bcc4cf001103a612180e882eb1f0c54881618832055625584a309c901ae03583d70055054e1758003006b00d408184ea826706dc0f5410185960b3408040ff85820b2a077c597139d0366275880f191a10a41014049856a06fc02480d50ef62ff42cc85ad07b902460a1809109461a2c0dd81310b4218f42ec8037077a15e40ca87ab095628c413184e48123050c06c81470bb200dc25180910e3604e40b182f3099a0652048c08905c61464356868b012205ac18b88510261036606c871505ba0b8c0b284a30d5a03bc30d8675091a04c434686f902a605aa077c4090add03660b2851105a902d621584e481531284095834304e6184405a83b880eb079c0f485cd007d00d607e80ed102e02a2008c31d055600d435b815505360aac01a8275002203bc0b5807501fe0aa406c816f041604cc530869d06aa057c33f8493091a328c043801d0eb203b425583d306b5057e268869d14c209d4275864b07a214cc1b88253096a30346838233071a19ac0f4413381de0aac01a80d902de0c02076c4250bcd036622f834f01de00d4155800f02aa00440b580ff0286005406c808701da1a8400e832105ea1b1c3fc816509a214dc28f856909f21a943f987eb02531f1c3b185db0bba04cc23181f9049d03b601a80ef00ea03fc14d82ab041604a40b280ed026f04dc34e412981de021c07782d7006a0aac105834f0286117c00a800f0376004415a868b19420ef42d085790f56295c51b81290a6d055e1cf8aa907261ab42268cd281b303bc0a1845f002a00d4155800f02aa06ec14d827501fe0aa40ab820b066a32841dc83b115f610341ec842d095e036425b415788be0a6c155803504ea01d407f86a105ea059434e84d1081a0dbc0f2829482ab0a6c155803500ea012c07f403581de00d414740b982b202e201ac0ef006a082c362822c82a3134c09d414f81ea0be201ac03505560a6c07f8075027a))) (q (q (ReplayFast.packedGroup 6 0x5741d94017888a26b2009c68d0d1603d4009800b002e05bc17c40178026019c098816b002e08d400282e3049a2a140a140138d16004c1448005002e004c4ec801e8027009407a8017002200140148071016e283c013801307f60d8456386cd133e23d45fb818915ba0a42013c00500c21b344cf88f512222a144d040138016004c2328026805303d400b8011000a01044db8029123d01060028017003f1b3400f402780160cd4022830f01fa1c6a00fc011133e23d40208910802f1a34345800b029e007c1c48017000a2b1c0928027009626dc014c90307f200a2025c1250d9a267c47a80418b6e00a60c48c850509009e25c83cb02e6279405d82db01be2f7a00fc0f5002e2ffc4c64017829e05ac098801700ce0e240ca4017829e002c0b7800f05ae00141718017010e093415a8143002a168c13087ab14ae28dc518859117fa164c2ed823108c2035410e85230d69005e005833506da200c07b80fd02060b6c38d816917a20ed413981e0800b1a2c00b80050511005e00f8027002e00860058335030e031200bc029003e009c00580890d5e00843468011000a2fec0208017103e26044938985127e24344b488d70b6a1a543ed87d9151627fc04e88010e2e2a04388869703e90086010800a8083007c013803d8016183425180c5050e03ac1a484eb01d100a600f8027001609d416c80b5011200142518487001212342618350804f005c0028bfe8043059409b82dc803f009400bc0050329001e0128194800b1a3434580b900fe03040058275000a048400b8027000e26ac03389b712f6041c0dc83cd0042272448f884100ce004434a87db15021e5432b8a350e22060c12584ff03da015a003c0b9001601fc0028121004e001c00b8275003e008605d86ff01e612dc23f8c97145e0024234867e803f0f340dc86a100221a543ed86cd1502007c54587950022267c48889a30816195c38886970036092c0278280800f005c002800b000e01fc09080270172003c12682d70042050a013c03d0095008609882b503760ef42d08afb0af20f6c3d58a57146e1fb40d082a3046a034c29183690d69005e00280b900fe005c00582f10242030413a804101f203cc0268715036206741dc8ab103c205640ab80d909d602ec213867e800b02e403f80c10796001400b80290be21c6c085802100ce247c4db88e513820b1c02e402180fe030405c8005002e00a438d810b0c46002c13a85cd0c2a1c541f583cb03c2014c013805b0042026c008871b021617c43668911134201762cf881d145209c2010c3cb026200840a3402785b2121c1dc80f316b2138a010c16b002a050c16b82b5002208d4013802100b9014e00580fd032209e2010c09f0f2a2a2c02982830042087c2ba81ed0746036a02ec3610eb21fe414884030a421ad2014c00b04ea173430a871502ce151c35685a704ae0c6a013c1c305ae093400a81430016003c15a8027010e069c311871b02020784196814a804f027c1b08a25035a07b43848029033e02bc06985210a6e1fec3d7874f02a5005e00582750b9a185438a860d02ce20dc2758abb0cba2af2002c07f01820014033891f136e25ec08388e513820f344328743058e027c3ed84f90185001605c8177079601fc0058105000a009c00582d900da005c07984b1095e2fb4272845109c22b22013c0b9016602e404d83cd00221a543ed8a81003e02e4545879515020044005805d01e6064402d8697175e2efc0f6818b004e015c06d85791346073427d8c62800b0ad4098816b03760ef4007824d028e050c00a85a10af2027c57d87ab0f660f6c51b8a310e061fb42ee85db044605c421c8004820b02e40bb807f01f203cc25884af00ba02fc5f684eb187d03e6306800b0c9a27ec5f2827a81872a045458101038e1ab2060c6b7001502e605c807f0016022413a80c105b2047c05a84a302aa138c5f684b7090e03dc56480c3001103de00583350155035e0be81a100e903060ea807e8123002c048824c817301fc0ea800b0c1a09d416c8487016a13ac53a8008816b05741bb83b681371b344cf408f881a0ed203fc68b0016053c03f808f090e128c07581270011023e0a7814500ff00940a1814f01ea019c1268037026208b40ba87b9109a0f6404781bb095601fa047c5b10f560554518879e80db002c16c833506da200c44b806d18fe2d643938214804b03d401282f881030b1c6074051827610ac060403d8176014405c86ff0079014626a89e4808f026c11e404180160cd4020805118ca020407981350a2a011c1ff80e8810302d427181030011017625784b117da1bac228404780160cd402e80fd0296035c215804680a301040058243032203dc0a5842b0011010600584e109b2090c031820902a1009634580f9004a002c26288e5131a097c07c8025131a002c26288e5098225ec0b284b9008201a404080510b7e1e6c35382651aa20ed2028c00b02ca06aa020c0f9004a12e426288e5098225ec0208903131a002c047891f136e273c4e485f318bd010600582f1008204f4028810481f31a2c08880250016046c12f80f8823f002c24381ce8223046c0a281110d1a1b2c4d88933138626ec47e8a851231044601286cb0972002c23a84c1020a04f44ba40f98d9611d2077c4a302aa12ac0d7856508860d5a012c68b0016047c077868d01c2) (ReplayFast.packedGroup 6 0xc1a01dc00502820b4c05a802f8be216ec08b401d800a133432a8645035d006e002811705a6006c05480128037001416985f1022e00460548058801f09f4002c005001b03d4048400b865200e4004400581ea00340ca800b007a0014163812501fe003c4728005058e049407f801d001f09d400280110d3a0b740b283e70f3a170c00d400d807a003c01a816b000a00441548021028e0b0c1718275016a006c2e18065001a00fc57c81df039e0024031848d0256085a007c00b000a0aa401e800f00220084163811d003b1b0c038400d892a13340ee800d00521634017400f81fe02e2006c3e107c60f9c6f8400581ea0012003c15d092a14cc266856c800b00d400e814300ce05ac002803d0036011400a800705c60654022800f049a12ac03b804103760fb40a385ad013e00ec02487290f72032c3de87ed015a08d40d0800c80932a2c3e185dd0bb607cc20c84e5094a04ac3158b150aad0076002803d0036007448f8035138201140038903131a16ac02289c9108201dc020897b07da2394016809f00761f6c3f087e31516288439687e719fe13b41e780cb025a069200eca59006a0074361806c803b007404240458c160154206804509d60ca4250805102550076002803d003612ac03b801d00820fb400386c3010601c4029805d10ca00ec2d587e10fc6288439689eb15ca0202003c0650b86001c65184a50c56066a020c4ab02ca30342688569092612340958ca3081a305200ec4ab0c1600940268d5b0942138a002c03d003600144e0891f12a200d40338061003a1f6c016897b00ee2632016c5a90059001601e8041006a0654039816b010e00743fc87b90eb20c840a1854d00360014126800f002a012435a808b028e027c140875102521d2a045c4ab02ca13445d48569046a04ac50b81cb032609cc17181a105e20bba024c4ab00e60c8415a836306c20d9411a8603028e027c14087510e961d3c3e387630fe2065c2ee85db0d4a106c0fd850303e90016255801b02d6021c04581bb00e600743dc87590e520c840a182b50ae219842ec860b013201240028147013e0a043a587530e9e1d8c38187f105f635f407881f309c617a427c812b0c62129c3528219078a044c304810d0f96033c064872103da0fbc31c80b0800b006c305814309a22ea400282348093182c25581bb00e600743dc814306c61ac41b08365046a0164252813f05c616b432180488133006c305807302d600743ac814309720fb45d4823506c2001650b82e30b86284c1788004811701dc0ca404180820216361805a808300d452c801b007a01dc02086c3011201b402e804f012616a426086950fb61f843ec87e31516288452b872d0b26190c0d080850062014c04780d5160a0d9403886b5025e0f3a042c0770956170c13a808502ca1344178856905de04aa042c03f00e22c540f540778956298c04584a50c5501060208a5880b312ac01c84e517da109425b80bf041a02f2020c01b007a182c045839509561534361808900da017402785a909821a543ed87e10fb21f8c545878513fe1cb45df80410062014c5d8805900fe2c1403883cf00760204056812d096e02141ec873117ea0f140bd40418c16170c13a83f511d60104341815d024601c404f8b13050205f418b858f076a0eec03b408b8956298c0d1832a800f09d40328ca3047618ac0b18249000d01063058040809b0094045833319460264175864d0099022e04580c104da03ca045c0250182084421680f3011610343268258808b00944fc85e90bce0264076820f08560ccc02240c1804a114421580e280fb01f4325829481770db41864005800a057a05cc005086d02de00280d0816700140d940af800a031a04ec005153d026e0028396812700144f14091800a0c4a047c0051b050226002883c810700144e3407f800a24da039c005041501c600288e280db00144df4061800a275202ec00512f1016e002898a80af00144da4053800a2402027c005129d01360798450809712540ee802f0be20372020c4eb0cf219ec2468040808b01cc004404184da002201ec005060100d600282ec805309d454182d9016a01d40db881b039e22f2013c6c3136d009607e8783006900860b2853b09cd006e0028226802f1b0c4e04013899a1254531856f040e073a005c0050105001e199808e800b1a2c3468013000a005c01282e302d6006c00882c3028e002c12f80068037006c00b8025026205ac0028311002600840a28194804300940098127094603ac004800b000a0b8c0c483e70042051c5898751032a1ec40aa857b05d617c466b402185b619f4123829e8037005c012813102d60a3c012822d000a0b8c12685b30f5628c40098635083205540ca4017802600f4009801701ea0244033401780260014010805b0052283c00b88f711f6024c406802711cd005e0098029000a005c1c38ac7024a317c00d85f10189009e0998694802f004c02080290042016c0138913135e006c02280171259006e009802100b6001400583170e2a10cc00d87db141e1a5200dca8b176209fc140817f00350116251800b018a04e438d816304920f9c1da837d04da05e2020c00500160aa409281c48053128c00584b901de09040c78184804f16dc00984a300162b1c0c48c5f175e17c43ed8cd7050a124c25c80ef019a15ba00fc40d0012)) (q (ReplayFast.packedGroup 6 0x1ac2068195000e002c0a1813100d206ec1de803f0b42220c3d58a3714621fb42ed81a10832017409580188013000c018805901550016003803d00ce021c0048235000a0b8c0ca8007028606a409885a306c200441268037002a1ef451287b905520adc5408147038200cc0dd4011800e04c42d18361004e051c1e0875d14422c44318801103760ef41f6859c802312540098d95025500160038195000e002c0068067000a005401b824d0046002411a803d028604c402084ab002206ec1de803f0b422bec032888307b61eac51b8a310fda18e42ed81a1043601743c6812b083a085c575401189562a0c53184a1009d00160038009007a06540118005008212ac00c803909c6109408a4009800e00f40a180670cc2016402a8009049a00dc00a801105c60654003800b001a04c42d181470a9a007425581bb077a0fb457d81c100f21eac3d98a3714621e1c5fe8a33176e07b421a4011800e0654003805900aa051c098801d03760ef42d080468013016402a8063002e00143c180110056011413a8008801b001c15a400b80e6001e007800b001a00a400583cd141e0384003801b021e00ba00dc00d0d86039c005400d8016015c2cf806c8017003c07a800b0069000e001803b0049002e048802d003e01b4048800d01060184049803d00ae002c00d80210fb61f845408a210b26023c0d0802304ea01d40be80b70af617c40ee402d800e00c4016836d00d5009601280fb000500b6005800719b202ec02c809500de014a00fc0f5012200d400f804b022e013400580430d8600f448189b700920a143ed87e1150228842bc802d07860a24266801d08220f64050404d8d86002c08c404b812200d4006c0070062003406080510079007e07a8035003e1b0c144401f800e008c018800b003e045c3618091007a01ac4db89c111ca09d41b684c508de1a543ed804d15020f6401684cd0095007e011800700620034048803d00b609d400f81630f0601f2006c36f041e017a005c00d0016026a002c0a9000901ae248800480cb06d400240638282001202fcc7d0009017642a800480b71e94002405985a60012029c28d000900ee19b800480630cbc002402385ca0012005c00b000e056c0068454800704ac001400b801a00d2001c005004a000c00582eb0671006625584e4801b0034002800700760424173832f003200c401e8165012e29c41d983710392008a00cc005000e00ec0848019055a00f201dc005000e0b9c1978a61007a00be0028275065e27dc1b98212800f03d40038090803701fc15d8070800f00d40028007007601b40178071059e0aec029807f0d1e015c2cf805900ba132c01e801b00b5011627589a880370014347805d01660014347805700e2198402287930f3228dc3d88785003615e202cc03b000e00bc03882cf00a60aec03f8275055200f405a805b090e0c1a017c03b000e0aa4017807f0572014c01e804100b500be00382a900aa00f2011c00504da09cc028812b005e20fc1a84009800a015400b826d04e601440958063080200ac1d58009083e114c011809503310156002814102ca14ec028856b094204ac1a18273012d01462618178809f00141a18de70f4a2aa412b8352807700ec6bd404d8fb61f845408a210af6035c2ca403b800e00ec02686c30e69013601d803d000e097c361804992060b3c472403b807a001c154803b0092010600284d102ca1a745308041029a0e4c1a184930a363062024c6c308dd010600282f714c100ee002868f04ea00f400382a904be00ec05a8041090e0c1c36189b7020e23944bd80478af21ecc3818045800a121c02281cf04be005c02484f90942011c1114049802e028c002823d012a138a01cc005015200e2022c00515d21202017c00505ce025c0b2826d04e609241d980090292133c0728351014a1172016c107110d00ae0ae84cf0801001e07a80068053029c2cf80ae800f00143478006804701ec261808d08a5005e00282d300be058c25283df04920f9a007c68f0009001e003805b1af6001e00b803d006a001c036804f00ae003c010c005103a00b4262805d003201c2007c00f00fe015c036806101121f6c3ec8a8113fe072c5d081ad015a07b439b802100ba02745708221165500862558a88800f00d400b86c3138226dc0038005103a00b4262897b00322392003c00f0d86254400b8939136e27042cf8841012200d401e87db0fb22a044ff80230522285c0d6890303da1cdc003897b15c228d43038b2a800f2544003802114aa2a0a011c7e114421e144db89c10fb62a042cf88410cc20d541af835d004225ec083802b11060fc40354021800a26dc3ed8a81079229b425588410042298c27c812b0d4a08646f283230046240a013c0050956059417384d1015215a2010c0050956045c2668495000e004c2b6802f075a02a200bc005007a005c036806100ae167c01a80910d960b4c010814100e2131434a87db1502009c64d857b078602cc0be84cd000e00a43228ca6804f1f8451087850fb62a0400dc005001e17c4169802100e2015c03680610112153400e805d0166027411080110126020c2c985f902da07b439b879107e60632008c005003a0b4c0084017806a009c00b8005007a010416980910d86008447284c50d2a1f6c540801d0036041c64d404181c2283c1e68487000e) (q (ReplayFast.packedGroup 1 0x54004823500220b8c2d187bd0f72288454087c30ffa297444185db0bba06040f9800100be1e3c1aa876f0d6900460038003002a00dc126803105ba) (ReplayFast.packedGroup 0 0x3d404880f5001e00d4003800b001a050c0988067007a0014001824d006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462028 : (runProg 6 (evenMask 217) (s2462028,get4 s2462028 0) p2462028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  intro h41 h42 h58 h59 h64 h115 h122
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u105 := (R u41 Z2064 41)
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u43 := (R u57 (R u42 (R u41 Z2067 41) 42) 57)
  have u45 := (R u57 (R u42 (R u41 Z2070 41) 42) 57)
  have u33 := (R u57 (R u42 (R u41 Z2072 41) 42) 57)
  have u9 := (R u57 (R u42 (R u41 Z2074 41) 42) 57)
  have good : Claims4 f s2462028 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33),Z3897,(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33),(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33)⟩,Z1032,Z1833,Z2764⟩,⟨⟨Z315,Z3975,Z315,Z315⟩,(R (R Z1292 u25 25) u58 58),Z2035,(R Z2910 u128 128)⟩,⟨⟨Z619,Z4046,Z619,Z619⟩,(R (R Z1451 u25 25) u61 61),(R u42 Z2346 42),Z3335⟩,⟨⟨Z849,(R Z4125 u43 43),Z849,Z849⟩,Z1572,(R Z2567 u58 58),Z3653⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3920 u43 43),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1076 6),Z1883,Z2793⟩,⟨⟨(R u42 Z440 42),Z3991,(R u42 Z440 42),(R u42 Z440 42)⟩,(R (R Z1371 u89 89) u123 123),(R u42 (R u41 Z2124 41) 42),Z3158⟩,⟨⟨(R u70 Z673 70),Z4063,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1488,Z2390,Z3388⟩,⟨⟨Z898,(R Z4141 u115 115),Z898,Z898⟩,Z1618,Z2650,Z3754⟩⟩,⟨⟨⟨Z187,Z3937,Z187,Z187⟩,(R u7 Z1124 7),(R u6 Z1925 6),Z2819⟩,⟨⟨Z521,Z4010,Z521,Z521⟩,Z1388,(R u42 Z2237 42),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z721 71),(R Z4081 u45 45),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1518,Z2424,Z3521⟩,⟨⟨(R Z950 u115 115),(R Z4157 u115 115),(R Z950 u115 115),(R Z950 u115 115)⟩,(R (R Z1687 u105 105) u113 113),Z2685,Z3801⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3956,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1187,(R u7 Z1971 7),Z2859⟩,⟨⟨Z570,Z4029,Z570,Z570⟩,Z1410,(R Z2273 u106 106),(R u64 Z3280 64)⟩,⟨⟨Z778,Z4098,Z778,Z778⟩,Z1547,Z2476,Z3582⟩,⟨Z994,Z1774,Z2729,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,Z1841,Z2776⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3979,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1312,Z2042,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R Z628 u69 69),Z4050,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1462,Z2358,Z3351⟩,⟨⟨Z860,(R Z4129 u43 43),Z860,Z860⟩,Z1578,Z2583,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3924,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1091 70),Z1890,Z2800⟩,⟨⟨(R Z472 u106 106),(R Z3997 u45 45),(R Z472 u106 106),(R Z472 u106 106)⟩,Z1375,Z2203,(R u122 Z3202 122)⟩,⟨⟨(R u70 Z679 70),(R Z4068 u45 45),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1500,Z2410,Z3433⟩,⟨⟨Z907,Z4145,Z907,Z907⟩,Z1625,Z2655,Z3763⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3944,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1144 71),(R u70 Z1941 70),Z2834⟩,⟨⟨Z550,Z4014,Z550,Z550⟩,Z1392,Z2242,(R u64 Z3268 64)⟩,⟨⟨(R u71 Z729 71),Z4085,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1523,Z2432,Z3551⟩,⟨⟨Z973,Z4161,Z973,Z973⟩,(R u42 Z1710 42),Z2690,Z3809⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3962 u45 45),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1194,(R u71 Z1991 71),Z2889⟩,⟨⟨Z576,Z4033,Z576,Z576⟩,Z1414,Z2311,(R u64 Z3284 64)⟩,⟨⟨Z787,(R Z4103 u43 43),Z787,Z787⟩,Z1553,(R Z2484 u128 128),Z3598⟩,⟨Z999,(R Z1798 u115 115),(R (R Z2748 u113 113) u125 125),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3908,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1048,Z1848,Z2783⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3983,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1344 u25 25) u59 59),Z2049,(R u122 (R Z2998 u106 106) 122)⟩,⟨⟨(R u6 Z647 6),Z4055,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1478 u125 125),Z2369,Z3373⟩,⟨⟨Z872,(R Z4133 u45 45),Z872,Z872⟩,Z1585,(R (R Z2615 u49 49) u59 59),Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3928 u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1099 70),(R Z1902 u69 69),Z2806⟩,⟨⟨(R (R Z500 u9 9) u43 43),Z4001,(R (R Z500 u9 9) u43 43),(R (R Z500 u9 9) u43 43)⟩,Z1379,(R (R Z2219 u105 105) u123 123),(R u64 Z3220 64)⟩,⟨⟨(R u7 Z697 7),Z4072,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1509,Z2414,Z3470⟩,⟨⟨Z919,Z4149,Z919,Z919⟩,(R Z1635 u128 128),Z2659,Z3780⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3948,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1152 71),(R u70 Z1949 70),Z2841⟩,⟨⟨Z554,Z4018,Z554,Z554⟩,Z1400,Z2256,(R u64 Z3272 64)⟩,⟨⟨Z739,Z4089,Z739,Z739⟩,Z1532,Z2457,Z3568⟩,⟨⟨Z981,Z4165,Z981,Z981⟩,Z1742,(R Z2694 u115 115),Z3824⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3966,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1202,(R u71 Z1999 71),Z2897⟩,⟨⟨Z580,(R Z4038 u43 43),Z580,Z580⟩,Z1418,(R (R Z2325 u105 105) u125 125),Z3320⟩,⟨⟨(R u1 Z804 1),(R Z4107 u115 115),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1563,Z2541,Z3613⟩,⟨Z1003,Z1820,Z2753,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3913,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1057,Z1852,Z2788⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3987,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1348 u25 25) u59 59),Z2060,(R u122 Z3093 122)⟩,⟨⟨(R u70 Z664 70),Z4059,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1482,(R Z2378 u106 106),Z3382⟩,⟨⟨Z894,(R Z4137 u45 45),Z894,Z894⟩,Z1608,(R (R Z2620 u49 49) u59 59),Z3712⟩⟩,⟨⟨⟨Z141,Z3933,Z141,Z141⟩,Z1105,(R u6 Z1914 6),Z2812⟩,⟨⟨Z507,Z4006,Z507,Z507⟩,Z1384,Z2223,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z706 7),Z4076,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1513,Z2419,Z3500⟩,⟨⟨Z935,(R Z4153 u115 115),Z935,Z935⟩,(R Z1639 u128 128),Z2663,Z3786⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3952,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1158,Z1958,(R Z2854 u115 115)⟩,⟨⟨Z560,(R Z4023 u45 45),Z560,Z560⟩,Z1406,Z2266,(R u64 Z3276 64)⟩,⟨⟨Z771,Z4094,Z771,Z771⟩,Z1538,Z2468,Z3574⟩,⟨Z986,Z1746,Z2700,Z3858⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3971,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1212,(R u71 Z2004 71),(R Z2906 u128 128)⟩,⟨⟨Z610,(R Z4042 u115 115),Z610,Z610⟩,Z1425,Z2329,Z3327⟩,⟨⟨(R u65 Z830 65),Z4111,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1567,(R (R Z2562 u49 49) u58 58),Z3644⟩,⟨Z1019,Z1826,Z2759,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3898,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1034,Z1835,Z2766⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3976,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1293 u25 25) u58 58),Z2038,(R Z2911 u128 128)⟩,⟨⟨Z622,Z4047,Z622,Z622⟩,(R (R Z1453 u25 25) u61 61),(R u42 Z2348 42),Z3337⟩,⟨⟨Z854,(R (R Z4126 u43 43) u115 115),Z854,Z854⟩,Z1573,(R u122 Z2578 122),Z3654⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3921 u45 45),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1077 6),Z1884,Z2794⟩,⟨⟨Z450,Z3992,Z450,Z450⟩,(R (R Z1372 u89 89) u123 123),(R u42 (R u41 Z2126 41) 42),(R u64 Z3173 64)⟩,⟨⟨(R u70 Z674 70),Z4064,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1491,Z2392,Z3390⟩,⟨⟨Z900,Z4142,Z900,Z900⟩,Z1619,Z2651,Z3756⟩⟩,⟨⟨⟨Z188,Z3938,Z188,Z188⟩,(R u7 Z1129 7),(R u70 Z1935 70),Z2823⟩,⟨⟨Z522,Z4011,Z522,Z522⟩,Z1389,(R u42 Z2238 42),(R u64 Z3265 64)⟩,⟨⟨(R u71 Z723 71),Z4082,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1519,Z2425,Z3524⟩,⟨⟨Z951,Z4158,Z951,Z951⟩,Z1693,Z2686,Z3803⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3959 u43 43),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1190,(R u7 Z1973 7),Z2882⟩,⟨⟨Z572,Z4030,Z572,Z572⟩,Z1411,(R Z2275 u106 106),(R u64 Z3281 64)⟩,⟨⟨Z781,Z4099,Z781,Z781⟩,Z1549,Z2479,Z3589⟩,⟨Z995,Z1777,Z2736,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3904,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,Z1842,Z2780⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3980,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u122 Z1314 122),Z2043,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z633,Z4051,Z633,Z633⟩,Z1468,Z2359,Z3352⟩,⟨⟨Z863,(R Z4130 u43 43),Z863,Z863⟩,Z1579,(R u122 Z2585 122),Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3925,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1093 70),Z1892,Z2801⟩,⟨⟨(R Z473 u106 106),(R Z3998 u45 45),(R Z473 u106 106),(R Z473 u106 106)⟩,Z1376,Z2205,(R u122 Z3203 122)⟩,⟨⟨Z686,Z4069,Z686,Z686⟩,Z1502,Z2411,Z3436⟩,⟨⟨Z909,Z4146,Z909,Z909⟩,Z1627,Z2656,Z3775⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3945,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1146 71),(R u70 Z1944 70),Z2835⟩,⟨⟨Z551,Z4015,Z551,Z551⟩,Z1393,Z2243,(R u64 Z3269 64)⟩,⟨⟨(R u71 Z730 71),Z4086,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1525,Z2433,Z3563⟩,⟨⟨Z975,Z4162,Z975,Z975⟩,Z1720,Z2691,Z3810⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3963,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1196,(R u71 Z1993 71),Z2891⟩,⟨⟨Z577,Z4034,Z577,Z577⟩,Z1415,Z2317,Z3317⟩,⟨⟨Z789,(R Z4104 u45 45),Z789,Z789⟩,Z1558,(R Z2485 u128 128),Z3602⟩,⟨Z1000,Z1799,(R Z2750 u125 125),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3910,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1051 u69 69),Z1849,Z2785⟩,⟨⟨(R u65 Z396 65),Z3984,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1345 u25 25) u59 59),Z2051,Z3052⟩,⟨⟨(R u6 Z650 6),Z4056,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1479 u89 89) u125 125),Z2371,Z3376⟩,⟨⟨Z873,(R (R Z4134 u45 45) u115 115),Z873,Z873⟩,Z1586,(R (R Z2616 u49 49) u59 59),Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3930,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1100 70),Z1905,Z2807⟩,⟨⟨Z503,Z4002,Z503,Z503⟩,Z1380,(R (R Z2220 u105 105) u123 123),(R u64 Z3221 64)⟩,⟨⟨(R u7 Z701 7),Z4073,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1510,Z2415,Z3481⟩,⟨⟨Z925,Z4150,Z925,Z925⟩,(R Z1636 u128 128),Z2660,Z3782⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3949,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1153 71),(R u70 Z1950 70),Z2846⟩,⟨⟨Z555,Z4019,Z555,Z555⟩,Z1402,Z2257,(R u64 Z3273 64)⟩,⟨⟨Z752,Z4090,Z752,Z752⟩,Z1533,Z2462,Z3569⟩,⟨⟨Z982,Z4166,Z982,Z982⟩,(R Z1743 u106 106),(R Z2695 u115 115),Z3829⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3967 u115 115),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1204,(R u71 Z2000 71),Z2898⟩,⟨⟨Z583,(R Z4039 u45 45),Z583,Z583⟩,Z1419,(R Z2326 u125 125),Z3321⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4108,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1564,Z2554,Z3615⟩,⟨Z1004,Z1823,Z2754,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3914,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1063 6),Z1855,Z2790⟩,⟨⟨Z421,Z3988,Z421,Z421⟩,Z1354,Z2061,(R u122 Z3094 122)⟩,⟨⟨(R u70 Z667 70),Z4060,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1485,(R Z2380 u106 106),Z3384⟩,⟨⟨Z895,(R Z4138 u45 45),Z895,Z895⟩,Z1614,Z2647,Z3713⟩⟩,⟨⟨⟨Z161,Z3934,Z161,Z161⟩,Z1110,(R u6 Z1915 6),Z2813⟩,⟨⟨Z510,Z4007,Z510,Z510⟩,Z1385,(R u42 Z2234 42),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z714 71),Z4077,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1514,Z2420,Z3509⟩,⟨⟨(R Z947 u115 115),(R Z4154 u115 115),(R Z947 u115 115),(R Z947 u115 115)⟩,(R u65 Z1670 65),Z2665,Z3787⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3953,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1163,(R u7 Z1965 7),(R Z2855 u115 115)⟩,⟨⟨Z564,Z4024,Z564,Z564⟩,Z1407,Z2267,(R u64 Z3277 64)⟩,⟨⟨Z772,Z4095,Z772,Z772⟩,Z1541,Z2470,Z3575⟩,⟨Z987,Z1752,(R (R Z2721 u49 49) u61 61),Z3859⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3972,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1214,Z2005,(R Z2907 u128 128)⟩,⟨⟨Z613,Z4043,Z613,Z613⟩,Z1427,(R u42 Z2340 42),Z3328⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4112,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1569,(R (R Z2563 u49 49) u58 58),Z3645⟩,⟨Z1022,Z1828,Z2760,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3900,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1035,Z1837,Z2770⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3977,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1294 u25 25) u58 58),Z2039,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z625,Z4048,Z625,Z625⟩,(R (R Z1454 u25 25) u61 61),(R Z2353 u45 45),Z3339⟩,⟨⟨Z856,(R Z4127 u43 43),Z856,Z856⟩,Z1575,(R u122 Z2581 122),Z3656⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3922 u45 45),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1086 70),Z1886,Z2796⟩,⟨⟨Z459,(R Z3995 u43 43),Z459,Z459⟩,(R Z1373 u123 123),(R u42 Z2132 42),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u70 Z676 70),Z4065,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1493,(R (R Z2404 u43 43) u45 45),Z3422⟩,⟨⟨Z902,Z4143,Z902,Z902⟩,Z1621,Z2652,Z3757⟩⟩,⟨⟨⟨Z189,Z3940,Z189,Z189⟩,(R u71 Z1139 71),(R u70 Z1938 70),Z2824⟩,⟨⟨Z526,Z4012,Z526,Z526⟩,Z1390,(R u42 Z2239 42),(R u64 Z3266 64)⟩,⟨⟨(R u71 Z726 71),Z4083,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1520,Z2427,Z3546⟩,⟨⟨Z953,Z4159,Z953,Z953⟩,(R u42 Z1704 42),Z2687,Z3805⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3960 u43 43),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1191,(R u7 Z1977 7),Z2886⟩,⟨⟨Z574,Z4031,Z574,Z574⟩,Z1412,Z2304,(R u64 Z3282 64)⟩,⟨⟨Z784,Z4100,Z784,Z784⟩,Z1550,(R Z2482 u128 128),Z3591⟩,⟨Z996,Z1783,Z2742,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3905,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1043,Z1846,Z2781⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3981,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1316 u89 89),Z2045,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u6 Z635 6),(R Z4053 u43 43),(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1476 u89 89) u125 125),Z2363,Z3353⟩,⟨⟨Z866,(R Z4131 u43 43),Z866,Z866⟩,Z1581,Z2586,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3926,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1095 70),Z1895,Z2802⟩,⟨⟨Z474,Z3999,Z474,Z474⟩,Z1377,Z2214,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u7 Z691 7),Z4070,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1505,Z2412,Z3437⟩,⟨⟨Z913,(R Z4147 u115 115),Z913,Z913⟩,Z1630,Z2657,Z3776⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3946,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1148 71),(R u70 Z1946 70),Z2836⟩,⟨⟨Z552,Z4016,Z552,Z552⟩,Z1394,Z2254,(R u64 Z3270 64)⟩,⟨⟨(R u71 Z732 71),Z4087,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1526,Z2435,Z3564⟩,⟨⟨Z976,Z4163,Z976,Z976⟩,Z1725,Z2692,Z3817⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3964,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1198,(R u71 Z1994 71),Z2892⟩,⟨⟨Z578,Z4035,Z578,Z578⟩,Z1416,(R (R Z2323 u105 105) u125 125),Z3318⟩,⟨⟨(R u1 Z795 1),Z4105,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1561,(R Z2486 u128 128),Z3603⟩,⟨Z1001,Z1800,(R (R Z2751 u113 113) u125 125),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3911,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1053 u69 69),Z1850,Z2786⟩,⟨⟨(R u65 Z399 65),Z3985,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1346 u25 25) u59 59),Z2054,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R u6 Z653 6),(R Z4057 u115 115),(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1480 u89 89) u125 125),(R Z2376 u106 106),Z3378⟩,⟨⟨Z882,(R Z4135 u45 45),Z882,Z882⟩,Z1587,(R (R Z2618 u49 49) u59 59),Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3931,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1102 70),(R u6 Z1909 6),Z2808⟩,⟨⟨Z504,(R Z4003 u115 115),Z504,Z504⟩,Z1382,(R Z2221 u123 123),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u7 Z703 7),Z4074,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1511,Z2416,Z3486⟩,⟨⟨Z926,Z4151,Z926,Z926⟩,(R Z1637 u128 128),Z2661,Z3783⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3950,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1155 71),(R u70 Z1951 70),Z2847⟩,⟨⟨Z558,Z4020,Z558,Z558⟩,Z1403,Z2258,(R u64 Z3274 64)⟩,⟨⟨Z763,(R Z4092 u43 43),Z763,Z763⟩,Z1534,Z2463,Z3570⟩,⟨⟨Z983,Z4167,Z983,Z983⟩,(R Z1744 u106 106),(R Z2696 u115 115),Z3830⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3968 u115 115),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1207,(R u71 Z2002 71),Z2901⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u45 45),Z4040,(R (R (R Z602 u5 5) u9 9) u45 45),(R (R (R Z602 u5 5) u9 9) u45 45)⟩,Z1420,(R (R Z2327 u105 105) u125 125),Z3323⟩,⟨⟨(R u65 Z821 65),Z4109,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1565,Z2557,Z3620⟩,⟨Z1013,Z1824,Z2755,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3916,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1071 6),(R (R (R Z1874 u5 5) u33 33) u45 45),Z2791⟩,⟨⟨Z433,Z3989,Z433,Z433⟩,Z1365,(R u42 (R u41 Z2119 41) 42),Z3098⟩,⟨⟨(R u70 Z668 70),Z4061,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1486,(R Z2381 u106 106),Z3385⟩,⟨⟨Z896,(R Z4139 u45 45),Z896,Z896⟩,Z1615,Z2648,Z3715⟩⟩,⟨⟨⟨Z162,Z3935,Z162,Z162⟩,(R u7 Z1120 7),(R u6 Z1923 6),Z2817⟩,⟨⟨Z516,Z4008,Z516,Z516⟩,Z1386,(R u42 Z2235 42),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z717 71),Z4078,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1516,Z2421,Z3512⟩,⟨⟨(R Z948 u115 115),(R Z4155 u115 115),(R Z948 u115 115),(R Z948 u115 115)⟩,(R u65 Z1673 65),Z2667,Z3789⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3954,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1184,(R u7 Z1967 7),(R Z2857 u115 115)⟩,⟨⟨Z565,Z4027,Z565,Z565⟩,Z1408,Z2268,(R u64 Z3278 64)⟩,⟨⟨Z775,(R Z4096 u115 115),Z775,Z775⟩,Z1545,Z2472,Z3577⟩,⟨Z990,(R (R Z1768 u33 33) u43 43),(R (R Z2722 u49 49) u61 61),Z3860⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3973,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1269,Z2011,Z2908⟩,⟨⟨Z616,Z4044,Z616,Z616⟩,Z1428,(R u42 Z2341 42),Z3331⟩,⟨⟨Z845,(R (R Z4123 u43 43) u45 45),Z845,Z845⟩,Z1570,(R (R Z2565 u49 49) u58 58),Z3651⟩,⟨(R Z1025 u5 5),Z1830,Z2761,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3901,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1037,Z1839,Z2771⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3978,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1295 u58 58),Z2040,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R Z627 u69 69),Z4049,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1457,Z2357,Z3341⟩,⟨⟨Z858,(R Z4128 u43 43),Z858,Z858⟩,Z1576,(R u122 Z2582 122),Z3658⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3923,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1089 70),Z1889,Z2797⟩,⟨⟨(R Z469 u106 106),(R Z3996 u43 43),(R Z469 u106 106),(R Z469 u106 106)⟩,(R (R Z1374 u89 89) u123 123),(R (R u42 Z2143 42) u58 58),(R u122 Z3201 122)⟩,⟨⟨(R u70 Z677 70),(R Z4067 u43 43),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1494,Z2409,Z3432⟩,⟨⟨Z905,Z4144,Z905,Z905⟩,Z1624,Z2653,Z3762⟩⟩,⟨⟨⟨Z190,Z3943,Z190,Z190⟩,(R u71 Z1142 71),(R u70 Z1940 70),Z2830⟩,⟨⟨Z527,Z4013,Z527,Z527⟩,Z1391,Z2240,(R u64 Z3267 64)⟩,⟨⟨(R u71 Z727 71),(R Z4084 u115 115),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1522,Z2430,Z3550⟩,⟨⟨Z954,Z4160,Z954,Z954⟩,(R u42 Z1707 42),Z2689,Z3806⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3961 u45 45),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1193,(R u71 Z1988 71),Z2888⟩,⟨⟨Z575,Z4032,Z575,Z575⟩,Z1413,Z2306,(R u64 Z3283 64)⟩,⟨⟨Z786,Z4101,Z786,Z786⟩,Z1552,Z2483,Z3593⟩,⟨Z998,(R Z1795 u115 115),(R (R Z2747 u113 113) u125 125),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3906,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1045,Z1847,Z2782⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3982,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1322,Z2048,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u6 Z638 6),(R Z4054 u45 45),(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1477 u89 89) u125 125),Z2365,Z3372⟩,⟨⟨Z868,(R Z4132 u45 45),Z868,Z868⟩,Z1584,(R Z2590 u113 113),Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3927 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1097 70),(R Z1901 u69 69),Z2804⟩,⟨⟨Z480,Z4000,Z480,Z480⟩,Z1378,(R (R Z2217 u105 105) u123 123),Z3211⟩,⟨⟨(R u7 Z695 7),(R Z4071 u115 115),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1508,Z2413,Z3445⟩,⟨⟨Z916,Z4148,Z916,Z916⟩,Z1634,Z2658,Z3778⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3947,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1150 71),(R u70 Z1947 70),Z2840⟩,⟨⟨Z553,Z4017,Z553,Z553⟩,Z1395,Z2255,(R u64 Z3271 64)⟩,⟨⟨Z735,Z4088,Z735,Z735⟩,Z1528,(R u64 Z2443 64),Z3566⟩,⟨⟨Z977,Z4164,Z977,Z977⟩,(R Z1741 u106 106),Z2693,Z3823⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3965,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1200,(R u71 Z1997 71),Z2895⟩,⟨⟨Z579,Z4036,Z579,Z579⟩,Z1417,(R Z2324 u105 105),Z3319⟩,⟨⟨(R u1 Z798 1),Z4106,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1562,(R Z2487 u128 128),Z3610⟩,⟨Z1002,Z1815,(R (R Z2752 u113 113) u125 125),Z3875⟩⟩⟩,⟨⟨⟨⟨Z35,Z3912,Z35,Z35⟩,(R Z1056 u69 69),Z1851,Z2787⟩,⟨⟨(R u65 Z405 65),Z3986,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1347 u59 59),Z2059,(R u122 Z3092 122)⟩,⟨⟨(R u70 Z661 70),Z4058,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1481,(R Z2377 u106 106),Z3380⟩,⟨⟨Z884,(R Z4136 u45 45),Z884,Z884⟩,Z1589,(R Z2619 u59 59),Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3932,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1103 70),(R u6 Z1912 6),Z2811⟩,⟨⟨Z506,(R Z4004 u115 115),Z506,Z506⟩,Z1383,(R (R Z2222 u105 105) u123 123),Z3257⟩,⟨⟨(R u7 Z704 7),Z4075,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1512,Z2418,Z3488⟩,⟨⟨Z929,Z4152,Z929,Z929⟩,(R Z1638 u128 128),Z2662,Z3784⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3951,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1156 71),Z1952,(R Z2853 u115 115)⟩,⟨⟨Z559,(R Z4022 u43 43),Z559,Z559⟩,Z1404,Z2259,(R u64 Z3275 64)⟩,⟨⟨Z769,(R Z4093 u45 45),Z769,Z769⟩,Z1535,Z2465,Z3572⟩,⟨Z984,(R Z1745 u106 106),(R Z2697 u115 115),Z3854⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3970,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1210,(R u71 Z2003 71),Z2904⟩,⟨⟨Z609,Z4041,Z609,Z609⟩,Z1421,(R (R Z2328 u105 105) u125 125),Z3325⟩,⟨⟨(R u65 Z824 65),Z4110,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1566,Z2560,Z3642⟩,⟨Z1017,Z1825,Z2758,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3919 u43 43),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1074 6),Z1880,Z2792⟩,⟨⟨(R u42 Z437 42),Z3990,(R u42 Z437 42),(R u42 Z437 42)⟩,(R (R Z1370 u89 89) u123 123),(R u42 (R u41 Z2121 41) 42),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u70 Z670 70),Z4062,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1487,Z2382,Z3386⟩,⟨⟨Z897,Z4140,Z897,Z897⟩,Z1616,Z2649,Z3749⟩⟩,⟨⟨⟨Z164,Z3936,Z164,Z164⟩,(R u7 Z1122 7),(R u6 Z1924 6),Z2818⟩,⟨⟨Z519,Z4009,Z519,Z519⟩,Z1387,(R u42 Z2236 42),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z720 71),(R Z4080 u43 43),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1517,Z2422,Z3515⟩,⟨⟨(R Z949 u115 115),(R Z4156 u115 115),(R Z949 u115 115),(R Z949 u115 115)⟩,(R u65 Z1679 65),Z2684,Z3792⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3955,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1186,(R u7 Z1968 7),(R Z2858 u115 115)⟩,⟨⟨Z566,Z4028,Z566,Z566⟩,Z1409,Z2269,(R u64 Z3279 64)⟩,⟨⟨Z777,Z4097,Z777,Z777⟩,Z1546,Z2474,Z3579⟩,⟨Z992,Z1773,(R (R Z2726 u49 49) u61 61),Z3861⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3974,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1291 u25 25) u58 58),Z2033,(R Z2909 u128 128)⟩,⟨⟨Z618,Z4045,Z618,Z618⟩,(R (R Z1450 u25 25) u61 61),(R u42 Z2342 42),Z3333⟩,⟨⟨Z847,(R Z4124 u43 43),Z847,Z847⟩,Z1571,(R (R Z2566 u49 49) u58 58),Z3652⟩,⟨(R Z1027 u5 5),Z1831,Z2762,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462028 ok2462028)
